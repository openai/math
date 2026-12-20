module

public import OAI.NumberTheory.BSD.C12.Recover.Realization
public import OAI.NumberTheory.BSD.C12.Recover.Series
public import OAI.NumberTheory.BSD.C12.Diag.Spec
public import OAI.NumberTheory.BSD.C12.BLex.XPDefs
import OAI.NumberTheory.BSD.C12.BLex.XPBasic
import OAI.NumberTheory.BSD.C12.Recover.Alignment
import OAI.NumberTheory.BSD.C12.Action.FormBase
import OAI.NumberTheory.BSD.C06.Match.IntegralAct
import OAI.NumberTheory.BSD.C03.Form.TensorMaps
import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable

/-!
# Priming the experiments

Fix a realization. First, on each program's base tensored with
its spectator, the left snapshot events act by Decor-allowed arrows:
this is a closed predicate so we can use `Core.left_all`. At any
rotation we thus have integral left snapshot events. Reflect through
tensor to obtain the integral action on the original program by the base
criterion. Then pair realizations are primed as well.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C12.Recover
open AC

variable {a : ℕ}

lemma Core.PairTest.primed {A : AC} [A.Tensor] [A.Ntensor] {c : Core A.G a}
    {m₁ m₂ : BLex.Form A c.F} {n : BLex.Form A c.H} {z z'}
    (h : c.PairTest z z' m₁ m₂ n)
    (d : c.xp.EndMaps) (h₁ : m₁.Primed c.snap) (h₂ : m₂.Primed c.snap) :
    n.Primed c.snap₂ := by
  let e := n.base.bundle.transportFormIso
    (m₁.base.bundle ⊗ᵦ m₂.base.bundle) c.xp.base (by
      rw [Bundle.tens_form, Form.bundle_form, Form.bundle_form, Form.bundle_form, h.base])
  exact
    ⟨c.lines₂, h.exact_form, e.neutral_iff.mpr (h₁.neutral.tens h₂.neutral),
      h₁.act.xp_pair h₂.act c.xp d c.lines₂ h.exact_form e rfl⟩

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
  {c : Core s.B.G a} {f : Facet}

namespace Run
variable [DiagramAPI]

variable (r : Run s c f)

lemma allows_left (t : Set (Snapshot a)) :
    let d := (s.tensor f _ _).map r.d.base r.w
    d.Allows d (c.snap.proj t ⊗ₕ c.F.base.id) := by
  intro d
  rw [← Label.proj_left]
  refine c.left_all (d.closed_allows (Deck.Screen.isClosed_allows ..))
    r.allows_obs ?_ t
  intro u
  change d.Allows d ((c.U.right _).proj u)
  rw [Label.proj_right]
  exact (s.tensor ..).allows (.id _) (r.allows_u u)

lemma integral (z : f.Zs I G) :
    c.snap.Integral (r.d.turn z).base.bundle := by
  let M := (r.d.turn z).base
  let P := ((s.push _ _ z).map r.w).form
  apply (Label.integral_left_iff (D := P.bundle) c.pos_F).mp
  intro t
  apply Cell.integral_iff_proj.mpr
  -- tensor Form.Bundle, form
  rw [← Bundle.form_integral, Bundle.tens_form, Form.bundle_form, Form.bundle_form]
  change (M.tens P).Integral (M.tens P) ((c.snap.left _).proj t)
  rw [Label.proj_left]
  have h := ((s.push _ _ z).allows (r.allows_left t)).integral
  have hm : ((s.push f _ z).map r.d.base).form = M := by
    rw [s.push_form]
    exact (r.d.turn_obj ..).symm
  rwa [Deck.Screen.tensor, s.push_tensorAs_form, hm] at h

lemma primed (h : c.H.Act c.obs₂) (z : f.Zs I G) :
    (r.d.turn z).Primed c.snap :=
  ⟨c.lines, r.d.turn_exact z, r.neutral z,
   .of_base (c.act h) c.lines (r.d.turn_exact z) (r.integral z)⟩

end Run

open scoped Quaternion
open AG

/-- Expected XP properties; independent of Diagrams. -/
structure Core.Admissible {A : AC} [A.Tensor] (c : Core A.G a) : Prop where
  endMaps : c.xp.EndMaps
  exists_xp {m₁ m₂ : BLex.Form A c.F} {n : BLex.Form A c.H} :
    m₁.Exact → m₂.Exact → n.Exact →
    n.base.transport c.xp.base = m₁.base.tens m₂.base →
    ∃ f : BLex.XP₂ c.p c.q m₁.toBLex m₂.toBLex n.toBLex, f.gen = c.xp

structure Probe (I : Type) (G : PhaseGroup) where
  p : Program
  z : p.f.Zs I G

namespace Probe

def one (f : Facet) : Probe I G := ⟨.one f, 1⟩

variable (i : Probe I G) (u : Ultrafilter I)

def q : ℍ := i.p.q u i.z

lemma ne : i.q u ≠ 0 := smul_ne_zero i.p.hr (Z.mark_ne _)

lemma q_one (f : Facet) : (one (G := G) f).q u = 1 := by
  change (1 : ℝ) • ((1 : f.Zs I G).lim u).mark = 1
  rw [one_smul, Facet.Zs.lim_one, Z.mark_one]

lemma scale (m : ℤ) (hm : 0 < m) :
    ∃ j : Probe I G, (m : ℝ) • j.q u = i.q u := by
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm.ne'
  refine ⟨⟨⟨i.p.f, i.p.r / m, div_ne_zero i.p.hr hm'⟩, i.z⟩, ?_⟩
  change (m : ℝ) • (i.p.r / m) • (i.z.lim u).mark = i.p.r • (i.z.lim u).mark
  rw [smul_smul, mul_div_cancel₀ _ hm']

end Probe

namespace Realization

variable (r : Realization s a)

abbrev unary (i : Probe I G) := (r.run i.p).d.turn i.z

def binary (i j : Probe I G) : BLex.Form s.B r.c.H :=
  (r.pair i.p j.p i.z j.z).choose

lemma test (i j : Probe I G) :
    r.c.PairTest (i.q s.u) (j.q s.u) (r.unary i) (r.unary j) (r.binary i j) :=
  (r.pair i.p j.p i.z j.z).choose_spec

variable [DiagramAPI]

lemma primed (i : Probe I G) : (r.unary i).Primed r.c.snap :=
  (r.run _).primed r.act _

variable (d : r.c.Admissible)
include d

lemma primed₂ (i j : Probe I G) : (r.binary i j).Primed r.c.snap₂ :=
  (r.test i j).primed d.endMaps (r.primed i) (r.primed j)

lemma event_xp (i j : Probe I G) {u v}
    (hu : MeasurableSet u) (hv : MeasurableSet v) :
    Nonempty (BLex.XP₂ r.c.p r.c.q
      ((r.primed i).act.event u).toBLex
      ((r.primed j).act.event v).toBLex
      ((r.primed₂ d i j).act.event (u ×ˢ v)).toBLex) := by
  obtain ⟨a, ha⟩ := d.exists_xp (r.primed i).exact (r.primed j).exact
    (r.test i j).exact_form (r.test i j).base
  exact (r.primed i).act.event_xp (r.primed j).act r.c.xp d.endMaps
    (r.primed₂ d i j).act a ha hu hv

def series : Series r.c (Probe I G) where
  aligned := by exact r.c.aligned r.act
  z i := i.q s.u
  nz i := i.ne s.u
  scale i := i.scale s.u
  unary := r.unary
  binary := r.binary
  test := r.test
  compare := ⟨.one .hor, .one .ver, Probe.q_one .., Probe.q_one .., r.compare⟩
  primed := r.primed
  primed₂ := r.primed₂ d
  tensor i j L M _ _ hu hv := by
    obtain ⟨f⟩ := r.event_xp d i j hu hv
    let N := L.pull r.c.p + M.pull r.c.q
    exact ⟨f.via (.ofVB L.vb) (.ofVB M.vb) (.ofVB N.vb)
      (Line.addFrame (L.pull r.c.p) (M.pull r.c.q)).iso⟩

end Realization
end OAI.NumberTheory.BSD.C12.Recover
