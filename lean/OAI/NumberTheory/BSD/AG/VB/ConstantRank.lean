module
public import OAI.NumberTheory.BSD.AG.VB.Subquot
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Constant rank

If a vector bundle morphism tests at constant rank on samples detecting
closed sets and vanishing, it factors as a surjection followed by an
injection, through a vector bundle of that rank.

Rank on modules is taken here in a split sense (equivalent to dimension
of image over fields), for testing also on nonreduced spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG
open Function Module

variable {R : Type*} [CommRing R] {n : ℕ}
  {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]

def SplitRank (f : A →ₗ[R] B) (n : ℕ) : Prop :=
  ∃ (i : (Fin n → R) →ₗ[R] B) (p : A →ₗ[R] (Fin n → R)),
    SplitInj i ∧ Surjective p ∧ i.comp p = f

namespace SplitRank

variable {f : A →ₗ[R] B}

theorem finrank_range [Nontrivial R] (h : SplitRank f n) :
    finrank R f.range = n := by
  obtain ⟨i, p, hi, hp, rfl⟩ := h
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hp),
    ← (LinearEquiv.ofInjective i hi.injective).finrank_eq]
  simp

theorem of_comp [Nontrivial R] [Free R C] [Module.Finite R C]
    {i : C →ₗ[R] B} {p : A →ₗ[R] C}
    (hi : SplitInj i) (hp : Surjective p) (hn : finrank R C = n) :
    SplitRank (i.comp p) n := by
  let e := (finBasisOfFinrankEq R C hn).equivFun
  exact ⟨i.comp e.symm, e.toLinearMap.comp p, hi.comp (.of_bijective e.symm.bijective),
    e.surjective.comp hp, LinearMap.ext fun x => congrArg i (e.symm_apply_apply (p x))⟩

theorem of_field {K : Type*} [Field K] [Module K A] [Module K B] [Module.Finite K A]
    {f : A →ₗ[K] B} (h : finrank K f.range = n) : SplitRank f n :=
  of_comp (p := f.rangeRestrict) (i := f.range.subtype) (.of_field Subtype.val_injective)
    (LinearMap.range_eq_top.mp f.range_rangeRestrict) h

theorem range_comp (h : SplitRank f n) (b : (Fin n → R) →ₗ[R] A)
    (hb : SplitInj (f.comp b)) :
    (f.comp b).range = f.range := by
  obtain ⟨i, p, _, hp, rfl⟩ := h
  rw [LinearMap.comp_assoc] at hb ⊢
  rw [LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (hb.of_comp.bijective le_rfl).surjective),
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hp)]

theorem select_cols [IsLocalRing R] {ι : Type*} [Fintype ι] (h : SplitRank f n)
    (a : Basis ι R A) (e : Basis (Fin n) R (Fin n → R)) :
    ∃ k : Fin n → ι, SplitInj (f.comp (e.constr R (fun j => a (k j)))) := by
  classical
  obtain ⟨i, p, hi, hp, rfl⟩ := h
  obtain ⟨k, hk⟩ := (splitSurj_iff_minor p a e).mp (SplitSurj.of_projective hp)
  refine ⟨k, ?_⟩
  rw [LinearMap.comp_assoc]
  refine hi.comp ((splitInj_iff_minor _ e e).mpr ⟨id, ?_⟩)
  convert hk using 2
  ext j j'
  simp only [Matrix.submatrix_apply, LinearMap.toMatrix_apply, id_eq, LinearMap.comp_apply,
    Basis.constr_basis]

end SplitRank

open VB Filter Topology

variable {X : Space} {s : Set (Point X)} {E F : VB X} {p : Point X} {f : E.RawLin F}

private theorem select_cols (h : SplitRank (f p) n) :
    ∃ b : (triv X (Fin n)).RawLin E, HomAt p b ∧ SplitInj ((f p).comp (b p)) := by
  let T := triv X (Fin n)
  obtain ⟨k, hk⟩ := h.select_cols (E.vecBasis p p) (T.vecBasis p p)
  let b : T.RawLin E := fun q => (T.vecBasis p q).constr q.R fun j => E.vecBasis p q (k j)
  refine ⟨b, homAt_vec fun j => ?_, hk⟩
  refine (E.regAt_vec p (k j)).congr (.of_forall fun q => ?_)
  rw [evalRaw_rawAct, ← vecBasis_apply, ← vecBasis_apply]
  exact (Basis.constr_basis (T.vecBasis p q) q.R (fun j => E.vecBasis p q (k j)) j).symm

theorem DetectClosed.local_range (hd : DetectClosed s) (hz : DetectZero s)
    (f : E ⟶ᵥ F) (n : ℕ) (h : ∀ q ∈ s, SplitRank (f.fiber q) n) (p : Point X) :
    ∃ a : (triv X (Fin n)).RawLin F, HomAt p a ∧ SplitInj (a p) ∧
      ∀ᶠ q in 𝓝 p, (a q).range = (f.fiber q).range := by
  let T := triv X (Fin n)
  let U := {p | ∃ b : T.RawLin E, HomAt p b ∧ SplitInj ((f.fiber p).comp (b p))}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro q ⟨b, hb, hi⟩
    filter_upwards [hb.eventually, ((f.atFiber q).comp hb).eventually_splitInj hi] with r hr hi
    exact ⟨b, hr, hi⟩
  obtain ⟨b, hb, hi⟩ := hd.subset isOpen_univ ho
    (fun q hq => select_cols (h q hq.2)) (Set.mem_univ p)
  have ha := (f.atFiber p).comp hb
  refine ⟨_, ha, hi, ?_⟩
  filter_upwards [ha.eventually, ha.eventually_splitInj hi] with q ha hi
  refine (LinearMap.range_comp_le_range (b q) _).antisymm ?_
  obtain ⟨c, hc⟩ := ha.exists_lift hi hz (f.atFiber q)
    ((ha.eventually_splitInj hi).mono fun r hi hr => ((h r hr).range_comp _ hi).ge)
  simpa only [hc] using! LinearMap.range_comp_le_range c (rawComp f.fiber b q)

/-- Constant-rank image theorem. -/
theorem DetectClosed.image (hd : DetectClosed s) (hz : DetectZero s)
    (f : E ⟶ᵥ F) (n : ℕ) (h : ∀ q ∈ s, SplitRank (f.fiber q) n) :
    ∃ (G : VB X) (i : G ⟶ᵥ F) (π : E ⟶ᵥ G),
      i.Inj ∧ π.Surj ∧ i.comp π = f ∧ G.rank = n := by
  obtain ⟨G, i, hrk, hi, hr⟩ := glue_range (fun q => (f.fiber q).range) (hd.local_range hz f n h)
  obtain ⟨π, rfl⟩ := hi.exists_lift f fun q => (hr q).ge
  refine ⟨G, i, π, hi, ?_, rfl, hrk.trans (Fintype.card_fin _)⟩
  intro q v
  obtain ⟨x, hx⟩ := (hr q).le ⟨v, rfl⟩
  exact ⟨x, hi q hx⟩

end OAI.NumberTheory.BSD.AG
