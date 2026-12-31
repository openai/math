module

public import OAI.Geometry.PlaneColoring.Cover.PersistentRecurrentCover

/-!
# Returning analytic markers
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Marker

open _root_.MeasureTheory

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

def Seen (P : X → Prop) : Prop := AnalyticSet {x | P x}

namespace Seen

lemma borel [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {P : X → Prop}
    (h : Measurable P) : Seen P :=
  (measurableSet_setOfPred.mpr h).analyticSet

lemma all [Countable ι] [Nonempty ι] [T2Space X]
    {P : X → ι → Prop} (h : ∀ i, Seen fun x => P x i) :
    Seen fun x => ∀ i, P x i := by
  rw [Seen, ofPred_forall]
  exact AnalyticSet.iInter h

lemma and [T2Space X] {P Q : X → Prop} (h : Seen P) (k : Seen Q) :
    Seen fun x => P x ∧ Q x := by
  simpa using all (P := fun x b => cond b (Q x) (P x)) (by rintro (_|_); exact h; exact k)

lemma ex [Countable ι] {P : X → ι → Prop} (h : ∀ i, Seen fun x => P x i) :
    Seen fun x => ∃ i, P x i := by
  rw [Seen, ofPred_exists]
  exact AnalyticSet.iUnion h

lemma proj [TopologicalSpace ι] {P : X → ι → Prop} (h : Seen fun t : X × ι => P t.1 t.2) :
    Seen fun x => ∃ i, P x i := by
  unfold Seen
  convert AnalyticSet.image_of_continuous h continuous_fst using 1
  ext; simp

end Seen

theorem far [Countable ι] (law : Cover.HasLaw) (P : ι → Cover → ℂ → Prop)
    (h : ∀ i, Seen fun t : Cover × ℂ => P i t.1 t.2)
    (shift : ∀ i H x z, P i (H.shift z) x → P i H (x + z)) :
    ∃ H : Cover, H.Good ∧ (∀ i x, P i H x → ∀ R : ℝ, ∃ y, P i H y ∧ R < ‖y‖) := by
  let Q (j : ι × ℕ) H := ∃ x, P j.1 H x ∧ ‖x‖ < j.2
  have he j : Seen (Q j) :=
    .proj ((h j.1).and (.borel (measurable_snd.norm.lt measurable_const)))
  obtain ⟨H,good,ret⟩ := Cover.exists_good law (fun j => {H | Q j H}) he
  refine ⟨H,good,fun i x hx R => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  obtain ⟨m,⟨y,hy,yn⟩,hm⟩ := ((ret (i,n) ⟨x,hx,hn⟩).and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R + n)))).exists
  refine ⟨_,shift i _ _ _ hy,?_⟩
  have := norm_sub_le (y + m) y
  rw [add_sub_cancel_left, Complex.norm_natCast] at this
  linarith

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Marker
