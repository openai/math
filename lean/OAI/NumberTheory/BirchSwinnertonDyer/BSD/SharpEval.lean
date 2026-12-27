module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerateAPI

/-!
# Sharp price for raw matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Real BSD.Log BSD.Bound BSD.P3.Vol

namespace BSD.P5
variable {ι C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {X Y : ι → C} {F : ∀ i, X i ⟶ Y i} {r : Rate} {T : ι → ℝ}

theorem Affordable.of_ocost_le
    {D : Type*} [Category* D] [Preadditive D] [CostCat D]
    {A B : ι → D} {G : ∀ i, A i ⟶ B i}
    (h : Affordable r T G) (le : ∀ i t, ocost (F i) t ≤ ocost (G i) t) :
    Affordable r T F := by
  rw [affordable_iff_ocost] at *
  intro M
  obtain ⟨_,k,p⟩ := h M
  exact ⟨_,k,fun i => (le i _).trans (p i)⟩

theorem Affordable.of_ocost_le_sum
    {K : ι → Type*} [∀ i, Fintype (K i)]
    {A B : Sigma K → C} {G : ∀ p, A p ⟶ B p}
    (h : Affordable r (fun p => T p.1) G)
    (hk : ExpLin T (fun i => Fintype.card (K i)))
    (le : ∀ i t, ocost (F i) t ≤ ∑ j, ocost (G ⟨i,j⟩) t) :
    Affordable r T F := by
  rw [affordable_iff_ocost]

  intro M
  obtain ⟨M',g⟩ := allocation hk M
  obtain ⟨s,k,_,p⟩ := h.envelope M'
  refine ⟨_,k.comp T,fun i => ?_⟩
  refine (le i _).trans ((Finset.sum_le_sum fun j _ => (price_iff_ocost.mp (p ⟨i,j⟩)).2).trans ?_)
  simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal (g i)

end BSD.P5

namespace BSD.P3.Vol
open BSD.P5
variable {ι : Type*} {T : ι → ℝ} {rate : Rate}

namespace Ban

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {W W' : Ban 𝕜 P}
variable {R S : Type*} [Ring R] [Ring S] {ρ : R →+* End W} {σ : S →+* End W'}
variable {X Y : ι → Raw R} {Z : ι → Raw S} {A : ι → Ban 𝕜 P}

theorem affordable_evalProj_iff
    {F : ∀ i, A i ⟶ (evalRaw ρ).obj (X i)}
    (hc : ExpLin T (fun i => Fintype.card (X i).shape)) :
    Affordable rate T F ↔
    Affordable rate (fun p : Σ i, (X i).shape => T p.1)
      (fun p => F p.1 ≫ evalProj ρ _ p.2) := by
  constructor
  · intro h
    exact (h.reindex Sigma.fst).of_ocost_le (fun _ _ => ocost_comp_evalProj_le ..)
  · intro h
    exact h.of_ocost_le_sum hc (fun _ _ => ocost_le_evalProj ..)

theorem affordable_of_eval_matrix
    {F : ∀ i, (evalRaw ρ).obj (X i) ⟶ (evalRaw σ).obj (Z i)}
    (M : ∀ i, (Z i).shape → (X i).shape → (W ⟶ W'))
    (cond : ∀ i j, F i ≫ evalProj σ _ j = ∑ k, evalProj ρ (X i) k ≫ M i j k)
    (hc : ExpLin T (fun i => Fintype.card (X i).shape))
    (hd : ExpLin T (fun i => Fintype.card (Z i).shape))
    (h : Affordable rate (fun p : Σ i, (Z i).shape × (X i).shape => T p.1) (fun p => M p.1 p.2.1 p.2.2)) :
    Affordable rate T F := by
  rw [affordable_evalProj_iff hd]
  simp_rw [cond]
  refine .sum (hc.comp Sigma.fst) ?_
  let r (p : Σ q : Σ i, (Z i).shape, (X q.1).shape) :
      Σ i, (Z i).shape × (X i).shape := ⟨p.1.1,p.1.2,p.2⟩
  exact (h.reindex r).of_ocost_le (fun _ _ => ocost_evalProj_comp_le ..)

/-- Affordability on the individual entries. The indexing convention matches
`Plot.Good`. -/
abbrev PaidEntries {m n : ι → BSD.Log.Shape} (ρ : R →+* End W)
    (rate : Rate) (T : ι → ℝ) (M : ∀ i, Matrix (m i) (n i) R) : Prop :=
  Affordable rate (fun p : Σ i, m i × n i => T p.1) (fun p => ρ (M p.1 p.2.1 p.2.2))

theorem affordable_evalRaw
    {F : ∀ i, X i ⟶ Y i}
    (hc : ExpLin T (fun i => Fintype.card (X i).shape))
    (hd : ExpLin T (fun i => Fintype.card (Y i).shape))
    (h : PaidEntries ρ rate T (fun i => (F i).matrix)) :
    Affordable rate T (fun i => (evalRaw ρ).map (F i)) :=
  affordable_of_eval_matrix _ (fun _ _ => evalRaw_map_proj ..) hc hd h

theorem affordable_evalIncl
    (hc : ExpLin T (fun i => Fintype.card (X i).shape))
    (h : PaidEntries ρ rate T (fun i => (X i).proj)) :
    Affordable rate (fun p : Σ i, (X i).shape => T p.1)
      (fun p => evalIncl ρ _ p.2) := by
  refine (affordable_evalProj_iff (hc.comp Sigma.fst)).mpr ?_
  simp_rw [evalIncl_proj]
  exact h.reindex (fun p : Σ q : Σ i, (X i).shape, (X q.1).shape =>
    ⟨p.1.1, p.2, p.1.2⟩)

theorem paidEntries_of_evalRaw
    {F : ∀ i, X i ⟶ Y i}
    (hc : ExpLin T (fun i => Fintype.card (X i).shape))
    (hx : PaidEntries ρ rate T (fun i => (X i).proj))
    (h : Affordable rate T (fun i => (evalRaw ρ).map (F i))) :
    PaidEntries ρ rate T (fun i => (F i).matrix) := by
  let K := Σ i, (Y i).shape × (X i).shape
  have g : Affordable rate (fun p : K => T p.1)
      (fun p => (evalRaw ρ).map (F p.1) ≫ evalProj ρ _ p.2.1) :=
    (h.reindex Sigma.fst).of_ocost_le (fun _ _ => ocost_comp_evalProj_le ..)
  simpa using ((affordable_evalIncl hc hx).reindex (fun p : K => ⟨p.1,p.2.2⟩)).comp g

theorem affordable_evalRaw_iff
    {F : ∀ i, X i ⟶ Y i}
    (hc : ExpLin T (fun i => Fintype.card (X i).shape))
    (hd : ExpLin T (fun i => Fintype.card (Y i).shape))
    (hx : PaidEntries ρ rate T (fun i => (X i).proj)) :
    Affordable rate T (fun i => (evalRaw ρ).map (F i)) ↔
    PaidEntries ρ rate T (fun i => (F i).matrix) :=
  ⟨paidEntries_of_evalRaw hc hx,affordable_evalRaw hc hd⟩

theorem affordable_evalRaw_of_matrix
    (F : ∀ i, X i ⟶ Y i) (M : ∀ i, Matrix (Y i).shape (X i).shape R)
    (cond : ∀ i, M i * (X i).proj = (F i).matrix)
    (hc : ExpLin T (fun i => Fintype.card (X i).shape))
    (hd : ExpLin T (fun i => Fintype.card (Y i).shape))
    (h : PaidEntries ρ rate T M) :
    Affordable rate T (fun i => (evalRaw ρ).map (F i)) :=
  affordable_of_eval_matrix _ (fun i => evalRaw_map_proj_of_matrix ρ _ _ (cond i)) hc hd h

abbrev OrdinaryEntries {m n : ι → BSD.Log.Shape} (ρ : R →+* End W)
    (T : ι → ℝ) (M : ∀ i, Matrix (m i) (n i) R) : Prop :=
  Ordinary (fun p : Σ i, m i × n i => T p.1) (fun p => ρ (M p.1 p.2.1 p.2.2))

theorem ordinary_evalRaw_iff
    {F : ∀ i, X i ⟶ Y i}
    (hc : Moderate T (fun i => Fintype.card (X i).shape))
    (hd : Moderate T (fun i => Fintype.card (Y i).shape))
    (hx : OrdinaryEntries ρ T (fun i => (X i).proj)) :
    Ordinary T (fun i => (evalRaw ρ).map (F i)) ↔
    OrdinaryEntries ρ T (fun i => (F i).matrix) := by
  simp only [OrdinaryEntries, ordinary_iff_weight] at hx ⊢
  exact scaledWeight_evalRaw_iff (hc.scaled _) (hd.scaled _) hx

end Ban
end BSD.P3.Vol

namespace BSD.P5.Price
variable {R : Type*} [Ring R]
    {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {W : Ban 𝕜 P}

/-- Price on raw matrices by evaluation, using the subspace max gauge. -/
abbrev evalRaw (ρ : R →+* End W) : Price (Raw R) :=
  Price.pull (Ban.evalRaw ρ)

instance : Price (Raw (End W)) := evalRaw (.id _)

instance : Price (Lat P) := Price.pull (Lat.archFunctor P)

instance {X : Lat P} : Price (Raw (End X)) :=
  evalRaw (Raw.pushRing (Lat.archFunctor P) (RingHom.id _))

instance subring [Price (Raw R)] (S : Subring R) : Price (Raw S) :=
  Price.pull (Raw.baseChange S.subtype)

instance subalgebra [Price (Raw R)] {k : Type*} [CommRing k] [Algebra k R]
    (S : Subalgebra k R) : Price (Raw S) :=
  Price.pull (Raw.baseChange S.val.toRingHom)

instance over [Price (Raw R)] (S : Subring R) : Price (RawOver S) :=
  Price.pull (RawOver.forget S)

end BSD.P5.Price

end OAI.NumberTheory.BirchSwinnertonDyer
