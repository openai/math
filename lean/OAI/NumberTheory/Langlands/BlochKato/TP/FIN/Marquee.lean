module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Glare
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.BladeAPI

/-!
# Wide Globe

Connect a tuned console to the PPBlade interface. For bounds use the
restored version with sharpened reflection; for detection the
unrestored version under strict hypotheses.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open scoped NNReal

section
variable {R : Type} [Ring R] {V E : Type} {x y : E → V} {M : Mill R x y}
  {p : ℕ} {X : Ob R}

abbrev Globe.bare (G : Globe M p X) : Globe M.unrestored p X := { G with }

lemma Globe.strict_bare {G : Globe M p X} (r : G.Rules)
    (s : ∀ a, G.a a ∈ G.read ↔ M.unrestored.Splits p a)
    (f : ∀ b, G.b b ∈ G.obs → M.Frayed p b) :
    G.bare.Strict where
  toRules := { r with zero := fun a => (s a).mp }
  reflect a := (s a).mpr
  lift := f

private lemma bare_splits (a : ∀ i, (M.A i).L p) :
    M.unrestored.Splits p a ↔
    ∀ i, ∃ h s, ((M.v i).hw.cycles 0).L p h + ((M.v i).sw.cycles 0).L p s = a i := by
  refine forall_congr' (fun i => exists_congr (fun _ => exists_congr (fun _ => ?_)))
  change (Tower.Hom.id (M.A i)).L p (a i) = _ ↔ _
  rw [Tower.Hom.id_L]
  exact eq_comm


private lemma span_here (z : ∀ i, (M.B i).L p) (h : M.Spanned p z) (i) :
    ∃ l r k, z i = ((M.w i).hw.cycles 0).L p
      (((M.aw i).h.cycles 0).L p l + ((M.bw i).h.cycles 0).L p r)
      + (M.ek i).L p k := by
  obtain ⟨l,r,k,e⟩ := h i
  refine ⟨l,r,k,e.trans ?_⟩
  rw [Mill.el,Mill.er,Tower.Hom.comp_L,Tower.Hom.comp_L,map_add]
  rfl

private lemma fray (z : ∀ i, (M.B i).L p)
    (h : ∀ i, ∃ h k, ((M.w i).hw.cycles 0).L p h + (M.ek i).L p k = z i ∧
      ((M.cy i).h.cycles 0).L p h ∈ LinearMap.range (((M.fa i).h.cycles 0).L p) ⊔
        LinearMap.range (((M.fb i).h.cycles 0).L p)) :
    M.Frayed p z := by
  intro i
  obtain ⟨a,k,e,hk⟩ := h i
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,eh⟩ := Submodule.mem_sup.mp hk
  exact ⟨_,_,e.symm,_,_,eh.symm⟩

end

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench.Console

variable {Q : Bench A p I} {ok : Holes → Holes → Prop} {g : Q.Cool ok}
  {E : Ob A.E.R} (C : Console g E)


def marquee (w h h' le) : Globe (Q.mill w h h' le) p E where
  P := C.P.VP
  Q := C.P.VQ
  d := C.cable.d
  read := C.cable.read
  obs := C.cable.obs
  a := C.a w h
  b := C.b w h'
  T := C.T
  μ := C.μ
  flash := C.pitch.flash
  nom := C.pitch.nom
  paper := C.pitch.paper

namespace Tuned

variable {C} {k reflection strict} (f : C.Tuned k reflection strict)
  {w : VPlace} {h h' : ℝ≥0} (d : Q.Dummy w)

include f d in
lemma splits (le : h ≤ h') (z) :
    (Q.mill w h h' le).Splits p z ↔ C.Matte (C.a w h z) :=
  (forall_congr' (fun i => (f.floor.splits d i (z i)).trans
    (exists_congr fun _ => exists_congr fun _ => eq_comm))).symm

private lemma take_left (le : h ≤ h') (e) :
    (Q.mill w h h' le).evx e =
    ((Q.east e (Q.wide w h')).comp
      ((Q.left e _).comp ((Q.vm e.x).up (Q.wide_anti le)))).Γ := by
  rw [← Q.fits_left e _ _ (Q.wide_anti le) (Q.wide_anti le)]
  rfl


variable (t : Q.Hot w h) (m : LongTrip Q.toRoute ok w h h')
  (le : h ≤ h')
include f d t m

lemma rules : (C.marquee w h h' le).Rules where
  send := f.settled.send
  period := f.settled.period
  solve := f.settled.solve
  rigid := f.settled.rigid
  exam := f.right.exam
  joint := f.right.joint
  cover := f.cover d t
  zero a ha := (f.splits d le a).mpr (C.matte _ ha)
  move a b bnd := f.move d (Q.wide_anti le) m.wide a b (fun e => by
    have r := bnd e
    rw [take_left] at r
    exact r)
  ample b hb := by
    change C.b w h' b ∈ C.cable.obs
    refine (C.obs _).mpr (fun e => ?_)
    change (C.P.y e (Q.wide w h')).tag g.night (b e) ∈ _
    obtain ⟨x,y,k,r⟩ := span_here b hb e
    rw [r]
    exact f.floor.ample f.works d m.hot e x y k


lemma split : Q.SplitReflection (C.marquee w h h' le) reflection where
  toRules := f.rules d t m le
  beam e re := by
    obtain ⟨a,ha⟩ := f.frame d t e
    have hr := f.framed_read ha
    refine ⟨a,hr,?_, fun s => f.fade re hr ((f.splits d le a).mp s), fun b bnd => fray b ?_⟩
    · intro i
      obtain ⟨x,y,r⟩ := f.floor.splits_day d i (a i) (f.diffDay re a hr i)
      exact ⟨x,y,r.symm⟩
    · have eq : C.b w h' b = C.P.diff (C.a w h a) :=
        (f.rules d t m le).move a b bnd
      intro i
      have front : C.b w h' b i ∈ pile (C.P.front i) :=
        eq.symm ▸ f.framed_front re ha i
      exact f.floor.fray_front d m.hot i (b i) front


lemma strict_bare (s : strict) : (C.marquee w h h' le).bare.Strict :=
  Globe.strict_bare (f.rules d t m le)
    (fun a => (f.exact_read s d a).trans (bare_splits a).symm)
    (fun b hb => fray b fun e =>
      f.floor.open_tag (f.strict_info s) d m.hot e (b e) ((C.obs (C.b w h' b)).mp hb e))

end Tuned
end Bench.Console


open Filter
namespace Bench

variable {W : Nominal A.E.R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {B : Album W} {ink : Ink p ι κ} {h : ℝ} {strict : Prop}

private lemma lightup [BladeAPI]
    (Q : Bench A p I)
    (c : B.Checked A.b) (hs : Scene Q.S h) (v : ↥Q.S) (hi : ink.Good Q.S v)
    (z : ↥Q.S)
    (s : Q.Sounding ((c.toOperates.examTower hs v hi Q.J).L p)
      (c.toOperates.Reflected hs v hi Q.J z) strict)
    (w : VPlace) (hw : w ∈ Q.S) (ne : w ≠ arch) :
    ∀ᶠ t in atTop, ∀ᶠ t' in atTop, ∀ le : t ≤ t',
      Q.Pod c hs v hi w t t' le ∧ 2 ≤ Q.S.card ∧
      ∃ G : Globe (Q.mill w t t' le) p ((c.toOperates.examTower hs v hi Q.J).L p),
        Q.SplitReflection G (c.toOperates.Reflected hs v hi Q.J z) ∧
        (strict → G.bare.Strict) := by
  obtain ⟨ok,g,hx,C,k,f⟩ := s
  have d : Q.Dummy w := ⟨hw,ne.symm⟩
  filter_upwards [BladeAPI.pod Q c hs v hi g.card.ge (g.tour hx) hw ne] with t P
  filter_upwards [P] with t' H
  obtain ⟨a,_,m,le,D⟩ := H
  exact fun _ => ⟨D,g.cardS,C.marquee w t t' le,f.split d a m le,f.strict_bare d a m le⟩

end Bench


theorem criteria [BladeAPI]
    {W : Nominal A.E.R} {ι κ : Type} [Fintype ι] [Fintype κ]
    {B : Album W} {ink : Ink p ι κ} (tier : ENV.Staff (A.spools.warp p) I)
    {S : Finset VPlace} {h : ℝ} (J : Finset ℕ)
    (c : B.Checked A.b) (hs : Scene S h) (v : ↥S) (hi : ink.Good S v)
    (z : ↥S) (strict : Prop)
    (s : ∀ᶠ b in boards, ∀ᶠ D in atTop,
      Bench.Sounding (A := A) ⟨⟨J,S,b,D⟩,tier⟩ ((c.toOperates.examTower hs v hi J).L p)
        (c.toOperates.Reflected hs v hi J z) strict) :
    (B.Lit → ∀ r, ink.Seed z r → Criteria.V A p B ink tier S h J v r) ∧
      (strict → Criteria.Tate A p B ink tier S h J v) := by
  constructor
  · intro lit r seed
    unfold Criteria.V
    filter_upwards [s] with b sb
    filter_upwards [sb] with D sD w hw ne
    filter_upwards [Bench.lightup (A := A) ⟨⟨J,S,b,D⟩,tier⟩ c hs v hi z sD w hw ne] with t P
    filter_upwards [P] with t' H le
    obtain ⟨pod,card,G,g,_⟩ := H le
    exact pod.bound z r lit card seed G g

  · intro tate
    unfold Criteria.Tate
    filter_upwards [s] with b sb
    filter_upwards [sb] with D sD w hw ne
    filter_upwards [Bench.lightup (A := A) ⟨⟨J,S,b,D⟩,tier⟩ c hs v hi z sD w hw ne] with t P
    filter_upwards [P] with t' H le
    obtain ⟨pod,_,G,_,g⟩ := H le
    exact pod.detect G.bare (g tate)


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
