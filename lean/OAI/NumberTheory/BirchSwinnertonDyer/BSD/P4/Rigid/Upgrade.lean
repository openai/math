module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid.Rank
import Mathlib.MeasureTheory.Measure.Regular

/-!
# From alignment in the closures to actual alignment

Sandwich the desired relation between smaller bands.
Certified for the actual sets implies closure-certified
for these compact subbands. Take rank limits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Filter
open scoped Topology ERankMetric


open P3 Common.Hodge
variable {p : Nat.Primes} {J : Slope}

section Block
open Preadditive
variable {C : Type*} [Category* C] [Preadditive C] {V W : C}
  (A : WindowActions p (End V)) (B : WindowActions p (End W)) (f : V ⟶ W)

private def defect (x y) := (A.t x).coeHom ≫ f - f ≫ (B.t y).coeHom

attribute [-simp] End.one_def End.mul_def

private lemma via_defect (a : A.Laws) (b : B.Laws) (U V x y) :
    ((code A [.time U,.t x]).coeHom ≫ f ≫ (code B [.time V]).coeHom =
      (code A [.time U]).coeHom ≫ f ≫ (code B [.t y,.time V]).coeHom) ↔
    block A B (defect A B f x y) U V = 0 := by
  simp only [code, WindowActions.eval, mul_one]
  rw [← (a.t_time ..).eq, (b.t_time ..).eq]
  simp [block, defect, sub_comp, comp_sub, sub_eq_zero]

end Block

variable {P C D : Type*} [Category* P] [Preadditive P]
  [Category* C] [Abelian C] [Category* D] [Preadditive D]
  [LengthInf C]
variable (L : Obj P ⥤ C) [L.Additive] {X Y : Obj P}

open MeasureTheory

structure ClearBand (A : WindowActions p (End X)) : Prop where
  rep : (reps P).essImage X
  laws : A.Laws
  time : (A.time.map (L.mapEndRingHom X)).IsCountablyAdditive
  ae {U V : Set ℝ} : MeasurableSet U → MeasurableSet V → U =ᵐ[Phase.uniform p 0] V → A.time U = A.time V

open Set in
private lemma approx {A : WindowActions p (End X)} (a : ClearBand L A)
    {U : Set ℝ} (m : MeasurableSet U) :
    ∃ seq : ℕ → Set ℝ, (∀ i, seq i ⊆ U ∧ IsCompact (seq i)) ∧
      Tendsto (fun i => L.map (A.time (seq i)).coeHom) atTop
        (𝓝 (L.map (A.time U).coeHom)) := by
  obtain ⟨r,-,pos,t⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  choose K sub compact sm using fun i =>
    m.exists_isCompact_sdiff_lt (μ := Phase.uniform p 0) (measure_ne_top _ _) (pos i).1.ne'
  have c (i) : IsCompact (accumulate K i) :=
    (finite_Iic i).isCompact_biUnion fun j _ => compact j
  refine ⟨accumulate K,fun i => ⟨iUnion₂_subset (fun j _ => sub j),c i⟩,?_⟩
  have b i := (c i).measurableSet
  rw [a.ae m (.iUnion b) ?_]
  · exact a.time b monotone_accumulate
  · rw [iUnion_accumulate]
    refine EventuallyLE.antisymm ?_ (Eventually.of_forall fun _ h => iUnion_subset sub h)
    change U ≤ᵐ[Phase.uniform p 0] (⋃ i, K i)
    rw [ae_le_set, ← nonpos_iff_eq_zero]
    exact ge_of_tendsto' t fun i =>
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K i))).trans (sm i).le

variable (S : C ⥤ D) (F : Obj P ⥤ Obj D) [S.Additive] [F.Additive]
  [HasLimitsOfSize.{0,0} C] [PreservesLimitsOfSize.{0,0} S]
  [HasColimitsOfSize.{0,0} C] [PreservesColimitsOfSize.{0,0} S]

private theorem upgrade_core (e : reps P ⋙ F ≅ reps P ⋙ L ⋙ S ⋙ reps D)
    {A : WindowActions p (End X)} {B : WindowActions p (End Y)}
    (a : ClearBand L A) (b : ClearBand L B)
    {f : F.obj X ⟶ F.obj Y}
    (sharp : Sharp closure J (A.map (F.mapEndRingHom _)) (B.map (F.mapEndRingHom _)) f) :
    Sharp id J (A.map (F.mapEndRingHom _)) (B.map (F.mapEndRingHom _)) f := by
  intro _ _ _ _ rule
  cases rule with
  | place s => exact sharp (.place s)
  | @block U V bu bv mu mv out cert x y rel =>
    have step := via_defect _ _ f (a.laws.map (F.mapEndRingHom _)) (b.laws.map (F.mapEndRingHom _))
    rw [step]
    obtain ⟨K,hK,k⟩ := approx L a mu
    obtain ⟨M,hM,m⟩ := approx L b mv
    refine through_rank L S e a.rep b.rep
      (u := fun i => (A.time (K i)).coeHom) (a := (A.time U).coeHom) k
      (v := fun j => (B.time (M j)).coeHom) (b := (B.time V).coeHom) m _ ?_
    intro i j
    refine (step (K i) (M j) x y).mp (sharp (.block (bu.subset (hK i).1) (bv.subset (hM j).1)
      (hK i).2.measurableSet (hM j).2.measurableSet ?_ rel))
    rw [(hK i).2.isClosed.closure_eq, (hM j).2.isClosed.closure_eq]
    rintro g ⟨θ,t,u,hu,v,hv,h⟩
    exact cert g ⟨θ,t,u,(hK i).1 hu,v,(hM j).1 hv,h⟩

/-- On representatives for the probe `L`, pass from closure alignment
to exact alignment after slicing along `S` (`F` on tests). -/
theorem upgrade (e : reps P ⋙ F ≅ reps P ⋙ L ⋙ S ⋙ reps D)
    {R : Type*} [Ring R] {A : WindowActions p R}
    {φ : R →+* End X} {ψ : R →+* End Y}
    (a : ClearBand L (A.map φ)) (b : ClearBand L (A.map ψ))
    {f : F.obj X ⟶ F.obj Y}
    (sharp : Sharp closure J (A.map ((F.mapEndRingHom _).comp φ))
      (A.map ((F.mapEndRingHom _).comp ψ)) f) :
    Sharp id J (A.map ((F.mapEndRingHom _).comp φ))
      (A.map ((F.mapEndRingHom _).comp ψ)) f :=
  upgrade_core L S F e a b sharp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid
