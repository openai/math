module

public import OAI.NumberTheory.Langlands.BlochKato.PhaseScript
public import OAI.NumberTheory.Langlands.BlochKato.Tone.Chime.AddTone
public import OAI.NumberTheory.Langlands.BlochKato.Flow
public import OAI.NumberTheory.Langlands.BlochKato.AxisFresh
import OAI.NumberTheory.Langlands.BlochKato.Script.Products

/-!
# Charts with zero slots erased
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D}

namespace Script

structure Clear {ι : Type} (d : ι → B.D) (t : ι → Tone A) : Prop extends Good d t where
  active (j) : t j ≠ 0
  here (j) : d j ≠ 0

theorem Valid.clear {s : Script B.D A} (hs : s.Valid) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → B.D) (t : ι → Tone A),
      Clear d t ∧ chart d t = s := by
  classical
  obtain ⟨ι, _, d, t, h, rfl⟩ := hs
  let P j := t j ≠ 0 ∧ d j ≠ 0
  refine ⟨Subtype P, inferInstance, fun i => d i, fun i => t i,
    ⟨⟨fun i => h.slot i, fun _ _ n => h.sep (n ∘ Subtype.ext), fun i => h.tone i⟩,
      fun i => i.property.1, fun i => i.property.2⟩, ?_⟩
  refine Eq.trans ?_ (Fintype.sum_subtype_add_sum_subtype P (fun i => Script.single (d i) (t i)))
  rw [Finset.sum_eq_zero (s := Finset.univ (α := {i // ¬ P i})), add_zero]
  · rfl
  · rintro ⟨i, n⟩ _
    funext a b
    simp only [P, not_and_or, not_not] at n
    rcases n with e|e <;> simp [Script.single, e]

namespace Clear

variable {t : ι → Tone A} (h : Clear d t)

include h

theorem depth {w : LHom B.D ℝ} (no : (chart d t).see w = 0) (j) : w (d j) = 0 := by
  by_contra n
  rw [h.see_eq w n] at no
  exact smul_ne_zero n (h.active j) no

omit [Fintype ι] in
theorem exists_depth (j) : ∃ w : LHom B.D ℝ, 0 < w (d j) := by
  by_contra! e
  have z w := le_antisymm (e w) (w.nonneg (h.nonneg j))
  refine h.here j (B.extDiv ?_ (fun i => B.axis_ext (fun p => ?_)))
  · ext x
    simpa [Surface.readRel_apply] using z (B.readRel x)
  · ext x
    simpa [Surface.readAxis_apply] using z (B.readAxis i p x)

theorem relative (eqr : (chart d t).relOnly = chart d t) (j) :
    ∃ f, 0 ≤ f ∧ Surface.Short f ∧ d j = B.rel f := by
  have s := h.slot j
  generalize eq : d j = v at s
  cases s with
  | rel a b => exact ⟨_, a, b, rfl⟩
  | axis =>
    exfalso
    refine h.here j (B.extDiv ?_ (fun i => B.axis_ext (fun p => ?_)))
    · simp [eq]
    · ext x
      simpa [Surface.readAxis_apply] using
        h.depth (w := B.readAxis i p x) (by rw [← eqr]; ext; simp [relOnly, axis]) j

theorem sep_rel {f} (hf : 0 ≤ f)
    (hs : ∀ z, f z ≠ 0 → (chart d t).rel z = 0) (j) : d j ⊓ B.rel f = 0 := by
  apply le_antisymm _ (le_inf (h.nonneg j) (B.rel_nonneg.mpr hf))
  refine B.le_iff.mpr ⟨?_, by simp⟩
  simp only [InfHomClass.map_inf, Surface.age_rel, map_zero]
  intro z
  change min _ _ ≤ 0
  by_cases e : f z = 0
  · exact inf_le_of_right_le e.le
  · exact inf_le_of_left_le <| (h.depth (w := B.readRel z) (hs z e) j).le

theorem sep_axis (i : Bool) {p} {x : Mask (B.m p)} (hx : 0 ≤ x)
    (hs : ∀ z, (chart d t).axis i p z = 0) (j) :
    d j ⊓ B.axis i (B.prime p x) = 0 := by
  apply le_antisymm _ (le_inf (h.nonneg j) ((B.axis_nonneg_iff i).mpr
    (by simpa using (B.prime p).monotone hx)))
  refine B.le_iff.mpr ⟨by simp, fun k => ?_⟩
  rcases eq_or_ne k i with rfl|ne
  · simp only [InfHomClass.map_inf, Surface.side_axis_self, map_zero]
    refine B.axis_le.mpr fun q => ?_
    rcases eq_or_ne q p with rfl|ne
    · rw [InfHomClass.map_inf, map_zero]
      exact inf_le_of_left_le fun z => (h.depth (w := B.readAxis k q z) (hs z) j).le
    · simp [ne]
  · simp [ne]

end Clear

lemma Clear.chime {t : ι → Tone Y.lab} (h : Clear d t)
    (p : (chart d t).Positive Y) (j) : Tone.Chime Y (t j) := by
  obtain ⟨w, hw⟩ := h.exists_depth j
  have eq a b : w (chart d t a b) = w (d j) * t j a b :=
    congrFun (congrFun (h.see_eq w hw.ne') a) b
  have nn a b : 0 ≤ t j a b :=
    nonneg_of_mul_nonneg_right ((w.nonneg (p.nonneg a b)).trans_eq (eq a b)) hw
  refine ⟨nn, (h.tone j).self, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, e⟩ := h.tone j
    rw [← e]
    intro a b
    by_cases n : a = b
    · rw [n]
    exact le_antisymm ((Tone.ofParts_le _ _ n).mpr (fun _ ni => Tone.le_ofParts _ _ (Ne.symm ni)))
      ((Tone.ofParts_le _ _ (Ne.symm n)).mpr (fun _ ni => Tone.le_ofParts _ _ (Ne.symm ni)))
  · intro a b c
    by_cases n : a = c
    · subst a; rw [(h.tone j).self]
      exact le_max_of_le_left (nn ..)
    obtain ⟨_, _, _, p, s, e⟩ := h.tone j
    rw [← e, Tone.ofParts_le _ _ n]
    intro i ni
    by_cases nb : p.get i a = p.get i b
    · exact le_max_of_le_right (Tone.le_ofParts _ _ (nb ▸ ni))
    · exact le_max_of_le_left (Tone.le_ofParts _ _ nb)
  · intro a b u
    exact mul_left_cancel₀ hw.ne' (by rw [← eq, ← eq, p.invariant])

end Script
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Spacer, pad, fresh
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}

namespace Script

variable {t : ι → Tone A}

omit [Fintype ι] in
lemma Good.like (h : Good d t) {u : ι → Tone U}
    (g : ∀ j, (u j).Good) : Good d u := ⟨h.slot, h.sep, g⟩

omit [Fintype ι] in
lemma Good.blank (h : Good d t) (U : Lab finiteKit) :
    Good d (0 : ι → Tone U) := h.like fun _ => Tone.good_zero

lemma chart_blank (d : ι → B.D) (A : Lab finiteKit) :
    chart d (0 : ι → Tone A) = 0 := by
  funext a b; simp [chart, single]

end Script

namespace Remote

variable {X : Geo finiteKit} (R : Remote B X)

lemma no_bill (i) : R.bill (A := A) i 0 = 0 := by simp [bill]

end Remote
namespace Engine.Flow

open Analysis.Langlands

variable (h : E.Flow)
include h

lemma push (g : Gate A U) {m : Act E.remote A} (hm : m.Valid) :
    E.pay ⟨Script.pull g.symm m.s, E.remote.push g m.rig⟩ = E.pay m := by
  obtain ⟨s, z⟩ := m
  change s.Valid at hm
  obtain ⟨ι, _, d, t, ht, rfl⟩ := hm
  have e : Script.pull g.symm (Script.chart d t) =
      Script.chart d (fun j => (t j).pull g.symm) := by
    funext a b; simp [Script.pull, Script.chart, Script.single, Tone.pull]
  dsimp
  rw [e]
  exact h.relabel ht z g

lemma pad {m : Act E.remote A} (hm : m.Valid) (C : Lab finiteKit) :
    E.pay (A := A.prod C) ⟨m.s.product 0, E.remote.tens m.rig 0⟩ = E.pay m := by
  obtain ⟨s, z⟩ := m
  change s.Valid at hm
  obtain ⟨ι, _, d, t, ht, rfl⟩ := hm
  dsimp
  rw [← Script.chart_blank d C, Script.product_chart ht (ht.blank _)]
  exact h.spacer ht z C

lemma solo {u : ι → Tone U} (hu : Script.Good d u)
    {v : Tone V} (hv : v.Good) (x : E.remote.Refs U)
    {c : ι → ℝ} (hc : 0 ≤ c) :
    E.line d (fun j => (u j).product (c j • v)) (E.remote.tens x 0) =
      E.line d u x + dist (v.state E.X) 0 ^ 2 * B.form (∑ j, c j • d j) := by
  have g := h.gain hu hv x (.inl rfl) hc
  simpa [Remote.no_bill, h.spacer hu, sub_eq_iff_eq_add'] using g

lemma drift {u : ι → Tone U} (hu : Script.Good d u)
    {v : Tone V} (hv : v.Good) (x : E.remote.Refs U)
    {a} (ha : B.Slot a) (sep : ∀ j, d j ⊓ a = 0) :
    E.pay ⟨(Script.chart d u).product (Script.single a v), E.remote.tens x 0⟩ =
      E.line d u x + dist (v.state E.X) 0 ^ 2 * B.form a := by
  let D (i : Option ι) := i.elim a d
  let u' i := Option.elim i 0 u
  let c i : ℝ := Option.elim i 1 (fun _ : ι => 0)
  have h' : Script.Good D u' := by
    constructor
    · rintro (_|j); exact ha; exact hu.slot _
    · rintro (_|j) (_|k) n
      · exact (n rfl).elim
      · rw [inf_comm]; exact sep k
      · exact sep j
      · exact hu.sep (n ∘ congrArg some)
    · rintro (_|j); exact Tone.good_zero; exact hu.tone _
  have nn : 0 ≤ c := by rintro (_|j); exact zero_le_one; exact le_rfl
  have e : Script.chart D u' = Script.chart d u := by
    funext x y; simp [Script.chart, Fintype.sum_option, D, u', Script.single]
  have f : Script.chart D (fun j => c j • v) = Script.single a v := by
    funext x y; simp [Script.chart, Fintype.sum_option, D, c, Script.single]
  rw [← e, ← f, Script.product_chart h' (h'.like fun j => hv.smul (nn j))]
  have val := h.solo h' hv x nn
  rw [show ∑ j, c j • D j = a by simp [Fintype.sum_option, D, c]] at val
  simpa only [line, e] using val

lemma fresh {m : Act E.remote A} (hm : m.Valid) (C : Lab finiteKit)
    {f : Age G} (hp : 0 ≤ f) (hf : Surface.Short f)
    (apart : ∀ z, f z ≠ 0 → m.s.rel z = 0) (t : ℝ) :
    E.pay ⟨m.s.product (Script.single (B.rel f) (Tone.full C t)), E.remote.tens m.rig 0⟩ =
      E.pay m + t ^ 2 * E.face f C := by
  obtain ⟨s, z⟩ := m
  change s.Valid at hm
  obtain ⟨ι, _, d, u, hu, rfl⟩ := hm.clear
  dsimp
  rw [h.drift hu.toGood (Tone.good_full ..) z (.rel hp hf) (hu.sep_rel hp apart)]
  apply congrArg (_ + ·)
  rw [Tone.state_full, dist_anchor_zero_sq, face, ← B.cross_rel, B.cross_self]
  ring

omit h in
lemma _root_.OAI.NumberTheory.Langlands.BlochKato.Surface.axis_form_zero (B : Surface G) (i x) :
    B.form (B.axis i x) = 0 := by
  cases i <;> simp [Surface.form, Surface.cls_eq, Section.wp]

lemma axisFresh : E.AxisFresh where
  fresh {A m} hm C i _ hp _ hx ap t := by
    obtain ⟨s, z⟩ := m
    change s.Valid at hm
    obtain ⟨ι, _, d, u, hu, rfl⟩ := hm.clear
    dsimp
    rw [h.drift hu.toGood (Tone.good_full ..) z (.axis _ hp hx) (hu.sep_axis i hx ap),
      B.axis_form_zero, mul_zero, add_zero]
    rfl

end Engine.Flow
end OAI.NumberTheory.Langlands.BlochKato
