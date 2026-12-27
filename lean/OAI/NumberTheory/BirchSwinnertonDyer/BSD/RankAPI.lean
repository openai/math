module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SyntheticRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Reindex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.Transport


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Masks.Table
open P2

variable {P : Pencil} {a : ℚ} {I I' : Type}
variable {T : Table P a I} {T' : Table P a I'}
variable {x : AbsoluteValue (AlgebraicClosure ℚ) ℝ}

lemma Collides.mono {i q r d d'} (h : T.Collides x i q r d) (hd' : d' ≤ d) :
    T.Collides x i q r d' := by
  obtain ⟨K,nK,hK,e,he,hr,D,hD,s,hs,h,hu⟩ := h
  refine ⟨K,nK,hK,e,he,hr,D,hD,s,hs,?_,hu⟩
  exact lt_of_le_of_lt (add_le_add le_rfl (by gcongr)) h

lemma Coupled.mono {A B d d' c c' η η'} (h : T.Coupled T' x A B d c η)
    (hd' : d' ≤ d) (hc' : c' ≤ c) (hη' : η ≤ η') :
    T.Coupled T' x A B d' c' η' := by
  obtain ⟨K,nK,hK,e,he,D,hD,f,hf,h,r,r',hr,hs⟩ := h
  refine ⟨K,nK,hK,e,he,D,hD,f,hf,lt_of_le_of_lt ?_ h,r,r',hr.trans (by gcongr),hs⟩
  gcongr

end BSD.P4.Masks.Table

namespace BSD.P2.Realization
open P4.Masks P3 SharedCat

variable (R : Realization) [R.World] (x : ℝ) (s : PencilSlot)
variable {I J : Type} [Fintype I] [Fintype J]
variable {T : Table s.P s.a I} {T' : Table s.P s.a J}
variable {v : Place ℚ} {S U : Pane v}
variable {a : LocallyConstant (PlaceOver v) (Motion (R.sWire x) (R.sWire x))}
variable {p p' : Pole}

lemma mask_collision (hs : s.P.Fit) (hT : T.Admissible p) (hT' : T'.Admissible p')
    (hmove : S.CanMove (p+p') U)
    (h : ∀ y ∈ U.region, ∃ A B,
      a y = R.mask x s T A * R.mask x s T' B ∧
      ∀ i ∈ A, ∃ j ∉ B, T.Collides y.val.abs i (T'.pt j) (T'.dep j) (S.depth y.lab)) :
    S.Allows U a ∧ S.transport U a = 0 := by
  exact R.mask_collision_aux x s hs hT hT' hmove h

lemma mask_atFee (hs : s.P.Fit) {y : AbsPlace} {d} (h : T.FitsAt y d) (A : Set I) :
    (R.mask x s T A).AtFee (.inl y) d := by
  exact R.mask_atFee_aux x s hs h A

lemma mask_coupled_local (hs : s.P.Fit)
    (hmove : S.CanMove p U) {E : Pole} (hE : 0 ≤ E)
    (h : ∀ y ∈ U.region,
      ∃ (T : Table s.P s.a I) (T' : Table s.P s.a J), ∃ A B η,
      T.FitsAt y.val (p y.lab) ∧ T'.FitsAt y.val (p y.lab) ∧
      a y = R.mask x s T A - R.mask x s T' B ∧
      T.Coupled T' y.val.abs A B (S.depth y.lab) (p y.lab) η ∧
      η * (S.depth y.lab + p y.lab) ≤ E y.lab) :
    S.Allows U a ∧ R.rankA.raw (S.transport U a).raw ≤ E.width / R.b := by
  exact R.mask_coupled_aux x s hs hmove hE h

lemma mask_coupled (hs : s.P.Fit) (hT : T.Admissible p) (hT' : T'.Admissible p)
    (hmove : S.CanMove p U) {E : Pole} (hE : 0 ≤ E)
    (h : ∀ y ∈ U.region, ∃ A B η,
      a y = R.mask x s T A - R.mask x s T' B ∧
      T.Coupled T' y.val.abs A B (S.depth y.lab) (p y.lab) η ∧
      η * (S.depth y.lab + p y.lab) ≤ E y.lab) :
    S.Allows U a ∧ R.rankA.raw (S.transport U a).raw ≤ E.width / R.b := by
  apply R.mask_coupled_local x s (I := I) (J := J) hs hmove hE
  intro y hy
  obtain ⟨A,B,η,h⟩ := h y hy
  exact ⟨T,T',A,B,η,hT.fitsAt _,hT'.fitsAt _,h⟩

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
