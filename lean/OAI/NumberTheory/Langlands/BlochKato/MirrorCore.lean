module

public import OAI.NumberTheory.Langlands.BlochKato.Mirror
public import OAI.NumberTheory.Langlands.BlochKato.EngineCore
public import OAI.NumberTheory.Langlands.PairBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-! # Mirror symmetry: core laws -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.MeasureTheory TimeGroup

namespace Grades

variable {K : LabelKit} {X : Geo K} (D : Grades X)

lemma flip_obj (A) : D.flip A = (D A).swap := rfl

lemma flip_mix (a b : ℝ) : D.flip.mix a b = D.mix b a := by
  have ext {A} (f g : Concave (State X A)) (d : f.dom = g.dom)
      (v : ∀ x, f x = g x) : f = g := by
    have : f.val = g.val := funext v
    cases f; cases g; simp_all only
  exact congrArg Family.mk (funext fun _ => ext _ _ (DegreePair.swap_dom _) (fun _ => add_comm ..))

lemma Law.flip {D : Grades X} (h : D.Law) : D.flip.Law where
  h := h.v
  v := h.h
  pad := by rw [flip_mix]; exact h.pad
  regular := by rw [flip_mix]; exact h.regular
  dense A := by rw [flip_obj, DegreePair.swap_dom]; exact h.dense A
  reserve A := (h.reserve A).swap

end Grades

lemma Eye.Basic.change {X : Geo finiteKit} [IsCone X]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {e : Eye X Ω}
    (h : e.Basic μ) {f} (hf : MeasurePreserving f μ μ) (hi : Function.Involutive f)
    {c : Ω → ℝ} (hc : Measurable c) (hp : ∀ z, 0 < c z) :
    (e.change f c).Basic μ where
  meas x t ht := by
    simp only [Eye.change]
    have ht' := (hc.inv.aemeasurable.smul ht).comp_quasiMeasurePreserving hf.quasiMeasurePreserving
    have hm := (h.meas x _ ht').comp_quasiMeasurePreserving hf.quasiMeasurePreserving
    simp only [Function.comp_def, hi _] at hm
    exact hc.aemeasurable.mul hm
  zero_left t z := by simp [Eye.change, h.zero_left]
  zero_right x z := by simp [Eye.change, h.zero_right]
  lip x y := by
    filter_upwards [hf.quasiMeasurePreserving.ae (h.lip x y)] with z hz
    intro t ht
    simp only [Eye.change, ← mul_sub, abs_mul, abs_of_pos (hp _)]
    have hn := (inv_pos.mpr (hp z)).le
    refine (mul_le_mul_of_nonneg_left (hz _ (ht.smul hn)) (hp _).le).trans_eq ?_
    rw [Tone.state_smul _ ht hn, dist_dilate_zero _ hn]
    have := hp z
    field_simp

namespace Engine

open Analysis.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (E : Engine B) {A : Lab finiteKit}

lemma flip_Jrel (s : Script B.D A) (x z) :
    E.flip.Jrel s x z = Age.u z⁻¹ * E.Jrel s.flip x z⁻¹ := by
  simp [flip, Jrel, Eye.change]

lemma flip_Jaxis (s : Script B.D A) (j x p z) :
    E.flip.Jaxis j s x p z = E.Jaxis (!j) s.flip x p z := by
  simp [flip, Jaxis]

lemma flip_value (s : Script B.D A) (j x) :
    E.flip.value j s x = E.value (!j) s.flip x := by
  simp only [value, flip_Jaxis]
  rw [← integral_inv_eq_self]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hp : Age.u z ≠ 0 := (Real.exp_pos _).ne'
  cases j <;> simp [flip_Jrel, ← mul_assoc, hp]

lemma flip_extra (P : Plan E.remote.flip A) (j) :
    E.flip.extra P j = E.extra P.unflip (!j) := by
  funext x
  simp only [extra, ordinary, flip_value]
  cases j <;> rfl

lemma flip_obj (P : Plan E.remote.flip A) :
    E.flip.obj P = (E.obj P.unflip).swap := by
  unfold obj
  rw [E.flip_extra P false, E.flip_extra P true]
  rfl

lemma flip_test (j) {ι : Type} [Fintype ι] (d : ι → B.D) :
    E.flip.test j d = E.test (!j) (fun a => B.turn (d a)) := by
  simp only [test, Surface.deg_turn, Bool.not_not]; rfl

lemma flip_free : E.flip.free = E.free.flip := rfl

variable {E}

private lemma slots {ι : Type} {d : ι → B.D} (h : B.Slots d) :
    B.Slots (fun a => B.turn (d a)) where
  slot a := (h.slot a).turn
  sep _ _ ne := by dsimp only; rw [← map_inf, h.sep ne, map_zero]

lemma CoreLaw.flip (h : E.CoreLaw) : E.flip.CoreLaw where
  cone := h.cone
  free := h.free.flip
  zero A := by
    have e : (0 : Act E.remote.flip A).unflip = 0 := by
      refine Act.ext Script.flip_zero ?_
      funext j; cases j <;> rfl
    rw [E.flip_pay, e]; exact h.zero A
  remote j := h.remote (!j)
  site j _ hd := h.site (!j) hd.turn
  admits j _ _ _ hd := by
    rw [flip_free, Grades.flip_side, flip_test]; exact h.admits _ (slots hd)
  rel := by
    let := h.cone
    have hm : Measurable (Age.u : TimeGroup G → ℝ) :=
      (show Measurable (fun z : TimeGroup G => z.1.toAdd) from measurable_fst).exp
    exact h.rel.change (Measure.measurePreserving_inv _) inv_inv
      (hm.comp measurable_inv) (fun _ => Real.exp_pos _)
  axis j := h.axis (!j)
  ray hp _ hr := by
    let := h.cone
    exact (h.ray hp (inv_pos.mpr hr)).change Measure.measurePreserving_swap
      Prod.swap_swap measurable_const (fun _ => hr)

  single j _ hd _ _ ht x := by
    rw [flip_value, Script.flip_single, h.single _ hd.turn ht, Surface.deg_turn, Bool.not_not]
    rfl

lemma Works.flip (h : E.Works) : E.flip.Works where
  toCoreLaw := h.toCoreLaw.flip
  works j _ _ _ hd := by
    rw [flip_free, Grades.flip_side, flip_test]; exact h.works _ (slots hd)

end Engine
end OAI.NumberTheory.Langlands.BlochKato
