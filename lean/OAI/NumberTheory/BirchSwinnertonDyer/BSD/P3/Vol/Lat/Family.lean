module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End.EndChain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-!
# Long finite sums and products of tame maps
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

attribute [-simp] End.one_def End.mul_def

namespace Lat

variable {P : Probe.{u}}

section

variable {n : ℕ} {X : Fin (n+1) → Lat P} (f : ∀ i : Fin n, X (src i) ⟶ X (tgt i))

@[simp] theorem chain_arch :
    (chain f).arch = chain (X := fun i ↦ (X i).arch) (fun i ↦ (f i).arch) :=
  map_chain f (archFunctor P)

theorem denom_chain : (chain f).denom ≤ ∑ i, (f i).denom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [chain_cons, sum_tgt]
    exact (denom_comp ..).trans (add_le_add le_rfl (ih _))

theorem integral_chain (hf : ∀ i, (f i).Integral) : (chain f).Integral := by
  induction n with
  | zero => simpa only [chain_nil] using integral_id (X fstV)
  | succ n ih =>
    rw [chain_cons]
    exact (hf fstV).comp (ih _ (fun i ↦ hf (tgt i)))

theorem chain_disc (hf : ∀ i, (f i).Integral) :
    (chain f).disc (integral_chain f hf) =
      chain (X := fun i ↦ (X i).disc) (fun i ↦ (f i).disc (hf i)) := by
  apply Hom.disc_eq
  rw [chain_arch, ← Ban.forget_map, map_chain]
  exact chain_naturality _ _ (fun i ↦ (X i).incl) (fun i ↦ Hom.disc_incl _)

end

variable {I : Type*} {u : I → ℝ}

section

variable {n : I → ℕ} {X : ∀ i, Fin (n i + 1) → Lat P}
  {f : ∀ i (j : Fin (n i)), X i (src j) ⟶ X i (tgt j)}

theorem DenomTame.chain (hn : Poly u (fun i ↦ n i))
    (hf : DenomTame (fun k : Σ i, Fin (n i) ↦ u k.1) (fun k ↦ f k.1 k.2)) :
    DenomTame u (fun i ↦ BSD.chain (f i)) := by
  apply of_prod_bound f (by simpa using hn) hf
  intro m i
  simpa [chain_smul] using denom_chain (X := X i) (fun j ↦ m • f i j)

variable [P.Saturated]

theorem chain_weight_zero {T : I → ℝ} (hn : Poly u (fun i ↦ n i))
    (hf : ScaledWeight (fun k : Σ i, Fin (n i) ↦ u k.1) (fun k ↦ T k.1)
      (fun _ ↦ 0) (fun k ↦ (f k.1 k.2).arch)) :
    ScaledWeight u T (fun _ ↦ 0) (fun i ↦ (chain (f i)).arch) := by
  simpa using ScaledWeight.chain (Z := fun i j ↦ (X i j).arch)
    (F := fun i j ↦ (f i j).arch) (b := fun _ _ ↦ 0) hn hf

theorem Tame.chain (hn : Poly u (fun i ↦ n i))
    (hf : Tame (fun k : Σ i, Fin (n i) ↦ u k.1) (fun k ↦ f k.1 k.2)) :
    Tame u (fun i ↦ BSD.chain (f i)) :=
  ⟨chain_weight_zero hn hf.weight, .chain hn hf.denom⟩

end

namespace Tame

variable [P.Saturated] {X Y : I → Lat P}

theorem pow {f : ∀ i, End (X i)} (hf : Tame u (fun i ↦ (f i).coeHom))
    {n : I → ℕ} (hn : Poly u (fun i ↦ n i)) :
    Tame u (fun i ↦ (f i ^ n i).coeHom) := by
  simp only [End.coeHom_pow]
  apply chain (X := fun i _ ↦ X i) hn
  exact hf.reindex Sigma.fst

theorem prod_ofFn {n : I → ℕ} (f : ∀ i, Fin (n i) → End (X i))
    (hn : Poly u (fun i ↦ n i))
    (hf : Tame (fun k : Σ i, Fin (n i) ↦ u k.1) (fun k ↦ (f k.1 k.2).coeHom)) :
    Tame u (fun i ↦ (List.ofFn (f i)).prod.coeHom) := by
  simp only [End.coeHom_prod_ofFn]
  apply chain (X := fun i _ ↦ X i) hn
  exact hf.reindex (fun k : Σ i, Fin (n i) ↦ ⟨k.1, k.2.rev⟩)

variable {κ : I → Type*}

theorem sum [∀ i, Fintype (κ i)] {f : ∀ i, κ i → (X i ⟶ Y i)}
    (hc : Moderate u (fun i ↦ Fintype.card (κ i)))
    (hf : Tame (fun k : Σ i, κ i ↦ u k.1) (fun k ↦ f k.1 k.2)) :
    Tame u (fun i ↦ ∑ j, f i j) := by
  refine ⟨?_, .sum f hc hf.denom⟩
  simp only [sum_arch]
  apply ScaledWeight.sum hc
  exact hf.weight

theorem finset_sum (s : ∀ i, Finset (κ i)) {f : ∀ i, κ i → (X i ⟶ Y i)}
    (hc : Moderate u (fun i ↦ (s i).card))
    (hf : Tame (fun k : Σ i, ↥(s i) ↦ u k.1) (fun k ↦ f k.1 k.2)) :
    Tame u (fun i ↦ ∑ j ∈ s i, f i j) := by
  have H := sum (f := fun i (j : s i) ↦ f i j) (by simpa) hf
  refine H.congr fun i ↦ ?_
  exact Finset.sum_attach _ _

/-- Fixed finite sum. -/
theorem sum_const {ι : Type*} (s : Finset ι) {f : ι → ∀ i, X i ⟶ Y i}
    (hf : ∀ j ∈ s, Tame u (f j)) :
    Tame u (fun i ↦ ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (X := X) (Y := Y) (u := u))
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (by simp)).add (ih fun j hj ↦ hf j (by simp [hj]))

/-- Finite union via labels. -/
theorem cases_finite {ι : Type*} [Finite ι] (r : I → ι) {f : ∀ i, X i ⟶ Y i}
    (hf : ∀ j, Tame (fun i : {i // r i = j} ↦ u i) (fun i ↦ f i)) :
    Tame u f := by
  classical
  cases nonempty_fintype ι
  have H (j : ι) : Tame u (fun i ↦ if r i = j then f i else 0) := by
    apply cases (fun i ↦ r i = j)
    · exact (hf j).congr (fun i ↦ (_root_.ite_eq_left i.property).symm)
    · exact zero.congr (fun i ↦ (_root_.ite_eq_right i.property).symm)
  exact (sum_const Finset.univ (fun j _ ↦ H j)).congr (by simp)

theorem of_finite [Finite I] {f : ∀ i, X i ⟶ Y i}
    (hf : ∀ i, (f i).IsTame) : Tame u f := by
  apply cases_finite (fun i ↦ i)
  intro j
  apply of_surjective (r := fun _ : Unit ↦ ⟨j, rfl⟩)
  · rintro ⟨i, rfl⟩
    exact ⟨(), rfl⟩
  · exact (hf j).const _

end Tame

theorem Hom.IsTame.sum [P.Saturated] {X Y : Lat P} {ι : Type*} (s : Finset ι)
    {f : ι → (X ⟶ Y)} (hf : ∀ j ∈ s, (f j).IsTame) :
    (∑ j ∈ s, f j).IsTame :=
  Tame.sum_const s (f := fun j _ ↦ f j) hf

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
