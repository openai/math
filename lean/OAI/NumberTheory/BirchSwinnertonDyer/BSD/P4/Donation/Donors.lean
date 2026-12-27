module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation.GoodDonation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieElementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.LatticeImpl

/-!
# Geometric lattice inclusion

Crystalline-basis to Lie coordinates, for Gm and good AV.
This proves the inclusion (direction needed for positivity of λ)
even at a single good odd prime, given integrality in the disk frame.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation
open Common Hodge Module GS CategoryTheory AlgebraicGeometry Filter

variable {p : Nat.Primes}

def Captures (p : Nat.Primes) (Y : GS ℚ) [Y.IsSplitSemiAV]
    {ι : Type} (b : Basis ι ℚ Y.Lie) : Prop :=
  ∀ x : Y.primary.dR p, Y.primary.Stored x → ∀ i,
    ‖(Y.lieBasisOver ℚ_[p] b).coord i (Y.cofLieChart p (Y.primary.tan p x))‖ ≤ 1

private lemma span_bound {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    [Module (LocalInt ℚ_[p]) V] [IsScalarTower (LocalInt ℚ_[p]) ℚ_[p] V]
    {ι : Type} (b : Basis ι ℚ_[p] V) {x : V}
    (hx : x ∈ Submodule.span (LocalInt ℚ_[p]) (Set.range b)) (i : ι) :
    ‖b.coord i x‖ ≤ 1 := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    by_cases i = j <;> simp_all
  | zero => simp
  | add _ _ _ _ hy hz =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hy hz)
  | smul a _ _ hy =>
    rw [← algebraMap_smul ℚ_[p], map_smul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) a.property).trans hy

theorem captures_av (hp : 2 < p.val) (A : AV ℚ) (h : A.GoodAt p) :
    Captures p A.toGS A.neronBasis := by
  let M : GroupModel (LocalInt ℚ_[p]) (A.toGS.bc (algebraMap ℚ ℚ_[p])) :=
    (A.locAV p).localNeron
  have : IsProper M.scheme.scheme.hom := h.proper
  intro x s i
  refine donate hp _ _ (small M _ (fun _ _ _ => cPoint_surjective M _) ?_) _ s
  intro w
  apply span_bound
  rw [Neron.Impl.basis_spans p A A.neronBasis_spec]
  exact ⟨w,rfl⟩

def gmBasis : Basis Unit ℚ (Gm ℚ).Lie :=
  Basis.ofEquivFun ((Gm.dlog ℚ).trans (LinearEquiv.funUnique Unit ℚ ℚ).symm)

private lemma gm_coord (i : Unit) :
    ((Gm ℚ).lieBasisOver ℚ_[p] gmBasis).coord i =
      (Gm.dlog ℚ_[p]).toLinearMap := by
  refine (Gm ℚ).lie_ext ?_
  intro x
  rw [Basis.coord_apply, lieBasisOver_repr, gmBasis,
    Basis.ofEquivFun_repr_apply]
  exact (Gm.dlog_lieExtend (S := ℚ_[p]) x).symm

private abbrev model (p : Nat.Primes) :
    GroupModel (LocalInt ℚ_[p]) (Gm ℚ_[p]) :=
  ⟨Gm _,𝟙 (Gm ℚ_[p])⟩

open scoped BSD.LocalIntAlgebra

private lemma lift_unit (x : (Cp p)ˣ) (hx : ‖x.val‖ = 1) :
    Additive.ofMul x ∈ Set.range (cPoint (model p)) := by
  let u : (CpInt p)ˣ :=
    ⟨⟨x.val,hx.le⟩,⟨x.inv,by
      change ‖(x⁻¹).val‖ ≤ 1
      rw [Units.val_inv_eq_inv_val,norm_inv,hx,inv_one]⟩,
      Subtype.ext x.val_inv,Subtype.ext x.inv_val⟩
  exact ⟨Additive.ofMul u,rfl⟩

private lemma small_gm :
    Small (Gm ℚ_[p]) (Gm.dlog ℚ_[p]).toLinearMap := by
  refine small (model p) _ (fun x n h => lift_unit (Additive.toMul x) ?_) ?_
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n p.prop.ne_zero)).mp ?_
    have t : (Additive.toMul x).val ^ (p.val ^ n) = 1 := congrArg
      (fun y : Additive (Cp p)ˣ => (Additive.toMul y).val) h
    rw [← norm_pow]
    exact (congrArg norm t).trans norm_one
  · intro w
    exact (Gm.dlog (LocalInt ℚ_[p]) w).property

theorem captures_gm (hp : 2 < p.val) :
    Captures p (Gm ℚ) gmBasis := by
  intro x s i
  rw [gm_coord]
  exact donate hp (Gm ℚ) _ small_gm _ s

private lemma odd : ∀ᶠ p : Nat.Primes in cofinite, 2 < p.val := by
  filter_upwards [eventually_cofinite_ne (⟨2,Nat.prime_two⟩ : Nat.Primes)] with p hp
  exact p.prop.two_le.lt_of_ne fun h => hp (Subtype.ext h.symm)

lemma eventually_av (A : AV ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, Captures p A.toGS A.neronBasis :=
  (odd.and A.eventually_goodAt).mono fun _ h => captures_av h.1 A h.2

lemma eventually_gm :
    ∀ᶠ p : Nat.Primes in cofinite, Captures p (Gm ℚ) gmBasis :=
  odd.mono fun _ => captures_gm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation
