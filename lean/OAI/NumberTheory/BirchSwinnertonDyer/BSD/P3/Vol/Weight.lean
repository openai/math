module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.BanEvalCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerateAPI

/-!
# Weights versus matrix entries on raw evaluations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Log BSD.Bound

namespace BSD.P3.Vol

variable {ι : Type*} {v T w : ι → ℝ}

theorem ScaledWeight.of_ocost_le_sum
    {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {K : ι → Type*} [∀ i, Fintype (K i)]
    {X Y : ι → C} {F : ∀ i, X i ⟶ Y i}
    {A B : Sigma K → C} {G : ∀ p, A p ⟶ B p}
    (h : ScaledWeight (fun p => v p.1) (fun p => T p.1) (fun p => w p.1) G)
    (hk : ScaledModerate v T (fun i => Fintype.card (K i)))
    (le : ∀ i t, ocost (F i) t ≤ ∑ j, ocost (G ⟨i,j⟩) t) :
    ScaledWeight v T w F := by
  obtain ⟨P,h⟩ := h
  refine .of_test (fun _ _ r hr t ht ht' => ?_)
  refine ⟨_, (hr.abs.add (ht.add (hr.trans (Poly.comp hk r)))).growth P, fun i => ?_⟩
  refine (le _ _).trans (sum_allowance _ _ _ fun j _ => ?_)
  rw [Finset.card_univ]
  exact h ⟨_,j⟩ _ ((ht' i).trans (le_add_of_nonneg_right (by positivity)))


namespace Ban

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {W W' : Ban 𝕜 P}
variable {R S : Type*} [Ring R] [Ring S] {ρ : R →+* End W} {σ : S →+* End W'}
variable {X Y : ι → Raw R} {Z : ι → Raw S} {A : ι → Ban 𝕜 P}

theorem scaledWeight_evalProj_iff
    {F : ∀ i, A i ⟶ (evalRaw ρ).obj (X i)}
    (hc : ScaledModerate v T (fun i => Fintype.card (X i).shape)) :
    ScaledWeight v T w F ↔
    ScaledWeight (fun p : Σ i, (X i).shape => v p.1) (fun p => T p.1) (fun p => w p.1)
      (fun p => F p.1 ≫ evalProj ρ _ p.2) := by
  constructor
  · intro h
    exact (h.reindex Sigma.fst).of_ocost_le (fun _ _ => ocost_comp_evalProj_le ..)
  · intro h
    exact h.of_ocost_le_sum hc (fun _ _ => ocost_le_evalProj ..)

theorem scaledWeight_of_eval_matrix
    {F : ∀ i, (evalRaw ρ).obj (X i) ⟶ (evalRaw σ).obj (Z i)}
    (M : ∀ i, (Z i).shape → (X i).shape → (W ⟶ W'))
    (cond : ∀ i j, F i ≫ evalProj σ _ j = ∑ k, evalProj ρ (X i) k ≫ M i j k)
    (hc : ScaledModerate v T (fun i => Fintype.card (X i).shape))
    (hd : ScaledModerate v T (fun i => Fintype.card (Z i).shape))
    (h : ScaledWeight (fun p : Σ i, (Z i).shape × (X i).shape => v p.1) (fun p => T p.1)
      (fun p => w p.1) (fun p => M p.1 p.2.1 p.2.2)) :
    ScaledWeight v T w F := by
  rw [scaledWeight_evalProj_iff hd]
  simp_rw [cond]
  refine .sum_scaled (hc.comp Sigma.fst) ?_
  let r (p : Σ q : Σ i, (Z i).shape, (X q.1).shape) :
      Σ i, (Z i).shape × (X i).shape := ⟨p.1.1,p.1.2,p.2⟩
  exact (h.reindex r).of_ocost_le (fun _ _ => ocost_evalProj_comp_le ..)

/-- Weight on the individual entries. The indexing convention matches
`Plot.Good`. -/
abbrev ScaledEntries {m n : ι → BSD.Log.Shape} (ρ : R →+* End W)
    (v T w : ι → ℝ) (M : ∀ i, Matrix (m i) (n i) R) : Prop :=
  ScaledWeight (fun p : Σ i, m i × n i => v p.1) (fun p => T p.1)
    (fun p => w p.1) (fun p => ρ (M p.1 p.2.1 p.2.2))

theorem scaledWeight_evalRaw
    {F : ∀ i, X i ⟶ Y i}
    (hc : ScaledModerate v T (fun i => Fintype.card (X i).shape))
    (hd : ScaledModerate v T (fun i => Fintype.card (Y i).shape))
    (h : ScaledEntries ρ v T w (fun i => (F i).matrix)) :
    ScaledWeight v T w (fun i => (evalRaw ρ).map (F i)) :=
  scaledWeight_of_eval_matrix _ (fun _ _ => evalRaw_map_proj ..) hc hd h

theorem scaledWeight_evalIncl
    (hc : ScaledModerate v T (fun i => Fintype.card (X i).shape))
    (h : ScaledEntries ρ v T w (fun i => (X i).proj)) :
    ScaledWeight (fun p : Σ i, (X i).shape => v p.1) (fun p => T p.1) (fun p => w p.1)
      (fun p => evalIncl ρ _ p.2) := by
  refine (scaledWeight_evalProj_iff (hc.comp Sigma.fst)).mpr ?_
  simp_rw [evalIncl_proj]
  exact h.reindex (fun p : Σ q : Σ i, (X i).shape, (X q.1).shape =>
    ⟨p.1.1, p.2, p.1.2⟩)

theorem scaledEntries_of_evalRaw
    {F : ∀ i, X i ⟶ Y i}
    (hc : ScaledModerate v T (fun i => Fintype.card (X i).shape))
    (hx : ScaledEntries ρ v T (fun _ => 0) (fun i => (X i).proj))
    (h : ScaledWeight v T w (fun i => (evalRaw ρ).map (F i))) :
    ScaledEntries ρ v T w (fun i => (F i).matrix) := by
  let K := Σ i, (Y i).shape × (X i).shape
  have g : ScaledWeight (fun p : K => v p.1) (fun p => T p.1) (fun p => w p.1)
      (fun p => (evalRaw ρ).map (F p.1) ≫ evalProj ρ _ p.2.1) :=
    (h.reindex Sigma.fst).of_ocost_le (fun _ _ => ocost_comp_evalProj_le ..)
  simpa using ((scaledWeight_evalIncl hc hx).reindex (fun p : K => ⟨p.1,p.2.2⟩)).comp g

theorem scaledWeight_evalRaw_iff
    {F : ∀ i, X i ⟶ Y i}
    (hc : ScaledModerate v T (fun i => Fintype.card (X i).shape))
    (hd : ScaledModerate v T (fun i => Fintype.card (Y i).shape))
    (hx : ScaledEntries ρ v T (fun _ => 0) (fun i => (X i).proj)) :
    ScaledWeight v T w (fun i => (evalRaw ρ).map (F i)) ↔
    ScaledEntries ρ v T w (fun i => (F i).matrix) :=
  ⟨scaledEntries_of_evalRaw hc hx,scaledWeight_evalRaw hc hd⟩

abbrev evalEnd (W : Ban 𝕜 P) : Raw (End W) ⥤ Ban 𝕜 P := evalRaw (.id _)

instance : (evalEnd W).Faithful := faithful_evalRaw _ Function.injective_id
instance : (evalEnd W).Full := full_evalRaw _ Function.bijective_id

theorem matrix_preimage {X Y : Raw (End W)} (f : (evalEnd W).obj X ⟶ (evalEnd W).obj Y)
    (j i) :
    ((evalEnd W).preimage f).matrix j i =
      evalIncl (.id (End W)) X i ≫ f ≫ evalProj (.id (End W)) Y j := by
  have h := evalIncl_map_proj (.id _) ((evalEnd W).preimage f) i j
  rw [(evalEnd W).map_preimage] at h
  exact h.symm

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
