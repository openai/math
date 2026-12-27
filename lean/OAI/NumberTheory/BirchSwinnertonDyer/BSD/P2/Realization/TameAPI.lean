module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Reindex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyMotion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.BoxReal

/-!
# Integral jet masks: tame bounds

Global: any mask at a cheap shift. Local: arbitrary patching of masks
within one pencil and index type per arrow;
need full local cost through these sectors only.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open P4.Masks P3 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable (R : Realization) [R.World]
variable {ι : Type} {b : Budget ι} (x : ι → ℝ)

lemma tidy_mask_of_pays {I : ι → Type} [∀ i, Fintype (I i)]
    (s : ι → PencilSlot) (hs : ∀ i, (s i).P.Fit)
    {T : ∀ i, Table (s i).P (s i).a (I i)} {p : ι → Pole} {A : ∀ i, Set (I i)}
    (h : ∀ i, (T i).Pays (A i) (p i)) (hp : WidthOK b p) :
    TidyMotion R.plot b (fun i => R.mask (x i) (s i) (T i) (A i)) := by
  exact R.tidy_mask_aux x s hs h hp

lemma tidy_mask {I : ι → Type} [∀ i, Fintype (I i)]
    (s : ι → PencilSlot) (hs : ∀ i, (s i).P.Fit)
    {T : ∀ i, Table (s i).P (s i).a (I i)} {p : ι → Pole}
    (h : ∀ i, (T i).Admissible (p i)) (hp : WidthOK b p)
    (A : ∀ i, Set (I i)) :
    TidyMotion R.plot b (fun i => R.mask (x i) (s i) (T i) (A i)) :=
  R.tidy_mask_of_pays x s hs (fun i => (h i).pays (A i)) hp

lemma good_transport_mask_local
    {v : ι → Place ℚ} {S U : ∀ i, Pane (v i)}
    {a : ∀ i, LocallyConstant (PlaceOver (v i)) (Motion (R.sWire (x i)) (R.sWire (x i)))}
    {B : ι → ℝ} (hB : ScaledModerate b.v b.T B)
    (hS : WidthOK b (fun i => (S i).depth)) (hU : WidthOK b (fun i => (U i).depth))
    (h : ∀ i, ∃ (s : PencilSlot) (I : Type) (_ : Fintype I) (p : Pole),
      s.P.Fit ∧ 0 ≤ p ∧ (S i).CanMove p (U i) ∧
      ∀ y ∈ (U i).region, (S i).depth y.lab + p y.lab ≤ B i ∧
        ∃ (T : Table s.P s.a I), ∃ A,
        T.FitsAt y.val (p y.lab) ∧ a i y = R.mask (x i) s T A) :
    (∀ i, (S i).Allows (U i) (a i)) ∧
    R.plot.GoodOver b (fun i => (S i).transport (U i) (a i)) := by
  exact R.tame_transport_aux x hB hS hU h

lemma good_transport_mask
    {v : ι → Place ℚ} {S U : ∀ i, Pane (v i)}
    {a : ∀ i, LocallyConstant (PlaceOver (v i)) (Motion (R.sWire (x i)) (R.sWire (x i)))}
    {B : ι → ℝ} (hB : ScaledModerate b.v b.T B)
    (hS : WidthOK b (fun i => (S i).depth)) (hU : WidthOK b (fun i => (U i).depth))
    (h : ∀ i, ∃ (s : PencilSlot) (I : Type) (_ : Fintype I) (T : Table s.P s.a I) (p : Pole),
      s.P.Fit ∧ T.Admissible p ∧ (S i).CanMove p (U i) ∧
      ∀ y ∈ (U i).region, (S i).depth y.lab + p y.lab ≤ B i ∧
        ∃ A, a i y = R.mask (x i) s T A) :
    (∀ i, (S i).Allows (U i) (a i)) ∧
    R.plot.GoodOver b (fun i => (S i).transport (U i) (a i)) := by
  apply R.good_transport_mask_local x hB hS hU
  intro i
  obtain ⟨s,I,t,T,p,hs,hT,hm,h⟩ := h i
  refine ⟨s,I,t,p,hs,hT.nonneg,hm,fun y hy => ?_⟩
  obtain ⟨le,A,h⟩ := h y hy
  exact ⟨le,T,A,hT.fitsAt _,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
