module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Num
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Pow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.H1.TateH1
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Word
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.Apply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Port
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Weil
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pure
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.Complex

/-!
# Harvesting common tensors
-/

@[expose] public section
noncomputable section

/-! ## Exterior powers as retracts of tensor powers -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Numeric
open _root_.Matrix Matrix Sato
open scoped Kronecker Topology

namespace Harvest

open _root_.exteriorPower exteriorPower
variable {n m : ℕ}

abbrev Vec (n m : ℕ) := (Fin m → Fin n) → ℂ

def fold (n m : ℕ) : Vec n m →ₗ[ℂ] Coh n m where
  toFun y := ∑ J, y J • wedge J
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

theorem fold_apply (y : Vec n m) :
    fold n m y = ∑ J, y J • wedge J := rfl

theorem rollup (x : Fin m → Fin n → ℂ) :
    ιMulti ℂ m x = fold n m (fun J => ∏ i, x i (J i)) := by
  let f i j : Fin n → ℂ := x i j • Pi.single j 1
  have w : x = fun i => ∑ j, f i j := by ext; simp [f, Pi.single_apply]
  nth_rw 1 [w]
  exact ((ιMulti ℂ m).toMultilinearMap.map_sum f).trans (Finset.sum_congr rfl fun J _ =>
    (ιMulti ℂ m).map_smul_univ (fun i => x i (J i)) _)

theorem pull_fold (R : Matrix (Fin n) (Fin n) ℂ) (y : Vec n m) :
    pull m R (fold n m y) = fold n m ((mpow m R)ᵀ *ᵥ y) := by
  rw [pull, fold_apply, map_sum]
  simp_rw [wedge, map_smul, map_apply_ιMulti]
  conv_lhs =>
    arg 2; ext J
    rw [rollup]
  simp [fold_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp [mulVec, dotProduct, mpow_apply, Finset.sum_smul, smul_smul, mul_comm]

def knot (n m : ℕ) : MultilinearMap ℂ (fun _ : Fin m => Fin n → ℂ) (Vec n m) :=
  .pi fun J => (MultilinearMap.mkPiAlgebra ℂ _ ℂ).compLinearMap (fun i => LinearMap.proj (J i))

def release (n m : ℕ) : Coh n m →ₗ[ℂ] Vec n m :=
  (m.factorial : ℂ)⁻¹ • alternatingMapLinearEquiv (MultilinearMap.alternatization (knot n m))

theorem release_spec (x : Coh n m) :
    fold n m (release n m x) = x := by
  suffices fold n m ∘ₗ release n m = LinearMap.id by exact DFunLike.congr_fun this x
  have h : (fold n m).compMultilinearMap (knot n m) = (ιMulti ℂ m).toMultilinearMap :=
    MultilinearMap.ext fun _ => (rollup _).symm
  rw [release, LinearMap.comp_smul, ← alternatingMapLinearEquiv_comp,
    ← LinearMap.compMultilinearMap_alternatization, h, AlternatingMap.coe_alternatization,
    Fintype.card_fin, map_nsmul, alternatingMapLinearEquiv_ιMulti,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by exact_mod_cast m.factorial_ne_zero)]

private theorem knot_apply (x : Fin m → Fin n → ℂ) (J) :
    knot n m x J = ∏ i, x i (J i) := rfl

private theorem release_i (x : Fin m → Fin n → ℂ) :
    release n m (ιMulti ℂ m x) =
      (m.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin m), (σ.sign : ℤ) • knot n m (fun i => x (σ i)) := by
  rw [release, LinearMap.smul_apply, alternatingMapLinearEquiv_apply_ιMulti,
    MultilinearMap.alternatization_apply]
  rfl

theorem release_pull (R : Matrix (Fin n) (Fin n) ℂ) (x : Coh n m) :
    release n m (pull m R x) = (mpow m R)ᵀ *ᵥ release n m x := by
  let L := (mpow m R)ᵀ.toLin'
  have h (y) : L (knot n m y) = knot n m (fun i => Rᵀ.toLin' (y i)) := by
    ext J
    simp [L, knot_apply, mulVec, dotProduct, Fintype.prod_sum, mpow_apply, Finset.prod_mul_distrib]
  suffices release n m ∘ₗ pull m R = L ∘ₗ release n m by exact DFunLike.congr_fun this x
  refine linearMap_ext (AlternatingMap.ext fun y => ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, pull, map_apply_ιMulti,
    release_i, map_smul, map_sum, map_zsmul, h, Function.comp_apply]

abbrev q := (Rat.castHom ℂ).fieldRange

theorem fold_rat (y : Vec n m) (h : ∀ i, y i ∈ q) : fold n m y ∈ rat n m := by
  rw [fold_apply]
  refine Submodule.sum_mem _ fun J _ => ?_
  obtain ⟨a, ha⟩ := h J
  change (a : ℂ) = _ at ha
  rw [← ha, Rat.cast_smul_eq_qsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, rfl⟩)

theorem release_rat (x : Coh n m) (hx : x ∈ rat n m) (J) :
    release n m x J ∈ q := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact q.add_mem a b
  | smul a _ _ h =>
    rw [← Rat.cast_smul_eq_qsmul ℂ, map_smul]
    exact q.mul_mem ⟨_, rfl⟩ h
  | mem _ h =>
    obtain ⟨I, rfl⟩ := h
    rw [wedge, release_i, Pi.smul_apply, Finset.sum_apply]
    refine q.mul_mem (q.inv_mem (natCast_mem q _)) (q.sum_mem fun σ _ => ?_)
    rw [Pi.smul_apply, zsmul_eq_mul, knot_apply]
    refine q.mul_mem (q.intCast_mem _) (q.prod_mem fun i _ => ?_)
    rw [Pi.single_apply]
    split
    · exact q.one_mem
    · exact q.zero_mem

end Harvest

end BSDSpec.Trace.Numeric

/-! ## Exterior powers and Hodge spans from the common tensors -/

namespace BSDSpec.Trace.Numeric
open Sato Abelian _root_.Matrix Matrix Module Filter BSD
open scoped Topology Kronecker

namespace Harvest

section
/-! Parent tensor representations -/

variable {G : Type} [Group G]
  {n : Type} [Fintype n] [DecidableEq n] (V : G →* GL n ℂ)

abbrev coplay : Rho G := .of (E := n → ℂ) {
  toFun g := (V g⁻¹).valᵀ.toLin'
  map_one' := by simp; rfl
  map_mul' _ _ := by simp [Matrix.toLin'_mul]; rfl
}

theorem coplay_iso : (Rho.ofGL V).dual.Iso (coplay V) := by
  let b := Pi.basisFun ℂ n
  refine ⟨.ofLinearEquiv b.dualBasis.equivFun fun g x => ?_⟩
  funext i
  simp only [coplay, Basis.equivFun_apply, Basis.dualBasis_repr]
  change x ((V g⁻¹).val *ᵥ b i) =
    ∑ j, (V g⁻¹).val j i * b.dualBasis.equivFun x j
  rw [show (V g⁻¹).val *ᵥ b i = ∑ j, (V g⁻¹).val j i • b j from by ext; simp [b, Pi.single_apply]]
  simp [Basis.equivFun_apply, Basis.dualBasis_repr]

open Schur

theorem ofGL_word (m : ℕ) :
    Word (fun _ : Unit => Rho.ofGL V) m (Rho.ofGL (tpow m V)) := by
  induction m with
  | zero =>
    rw [tpow_zero]
    apply Word.triv.equiv
    refine ⟨.ofLinearEquiv (LinearEquiv.funUnique _ _ _).symm fun g x => ?_⟩
    symm
    exact one_mulVec _
  | succ m ih =>
    rw [tpow_succ]
    have h := (Word.letter ()).tprod ih
    rw [add_comm 1] at h
    exact h.equiv ((kron_iso ..).trans (relabel_iso ..))

theorem coplay_word (m : ℕ) :
    Word (fun _ : Unit => coplay V) m (coplay (tpow m V)) :=
  ((ofGL_word V m).to_dual.equiv (coplay_iso _)).replace (fun _ => coplay_iso _)

end

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ}

section

variable (M : Mark A η) (v : View) (m : ℕ)

abbrev parent : Rho (Galois K) := coplay (tpow m (M.rho v))

def takeWedge : (parent M v m).ρ.IntertwiningMap (wedgeRep M v m).ρ :=
  .ofLinearMap (fold _ m) (fun _ y => (pull_fold _ y).symm)

def giveBack : (wedgeRep M v m).ρ.IntertwiningMap (parent M v m).ρ :=
  .ofLinearMap (release _ m) (fun _ x => release_pull _ x)

omit [NumberField K] in
theorem word :
    Schur.Word (fun _ : Unit => coplay (M.rho v)) m (wedgeRep M v m) :=
  (coplay_word _ _).summand (giveBack M v m) (takeWedge M v m) release_spec

theorem letter (hA : A.IsAV) :
    ∃ H : H1 A v.ℓ, (Rho.of H.ρ).Iso (coplay (M.rho v)) := by
  let B := hA.av
  obtain ⟨H⟩ := H1.nonempty B v.ℓ
  have e : (B.tateRep v.ℓ).Iso (Rho.ofGL (M.rho v)) :=
    ⟨.ofLinearEquiv (M.basisC B v).equivFun (fun g x => (M.coord_action B v g x).symm)⟩
  exact ⟨H, (H.iso_dual_tateRep _ _).trans (e.dual.trans (coplay_iso _))⟩

end

section
/-! Newton recipe -/

open Schur Finset

theorem newton (m : ℕ) : ∃ r : Recipe Unit,
    ∀ s : Multiset ℂ, s.esymm m = r.trace (fun _ i => (s.map (· ^ i)).sum) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m = 0
    · subst m
      exact ⟨⟨fun _ => 1, fun σ _ => (map_one σ).symm⟩, esymm_zero⟩
    choose r hr using ih
    let u := {i ∈ antidiagonal m | i.1 < m}
    have lt (i : u) := (mem_filter.mp i.prop).2
    let f (t : Unit → ℕ → ℂ) := (m : ℂ)⁻¹ * ((-1) ^ (m + 1) * ∑ i ∈ u.attach,
      (-1) ^ i.val.1 * (r _ (lt i)).trace t * t () i.val.2)
    have eqv (σ : ℂ →+* ℂ) t : f (fun a i => σ (t a i)) = σ (f t) := by
      simp only [f, Recipe.equivariant, map_mul, map_sum, map_inv₀, map_natCast, map_pow,
        map_neg, map_one]
    refine ⟨⟨f, eqv⟩, fun s => ?_⟩
    dsimp only [f]
    rw [eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast h), newton_mul_esymm, ← sum_attach u]
    simp only [← hr]

theorem wedge_realizes (hA : A.IsAV) (M : Mark A η) (m : ℕ) :
    ∃ r : Schur.Recipe Unit, ∀ v : View, Schur.Realizes (fun _ => A) r m v.ℓ (wedgeRep M v m) := by
  obtain ⟨r, hr⟩ := newton m
  refine ⟨r, fun v => ?_⟩
  have model : Model (fun _ => coplay (M.rho v)) r m (wedgeRep M v m) := by
    refine ⟨word M v m, fun g => ?_⟩
    change ((coplay (M.rho v)).wedge m).char g = _
    simp_rw [Rho.char_wedge, hr, Rho.sum_roots_pow]
  obtain ⟨H, e⟩ := letter M v hA
  obtain ⟨h, hc⟩ := model.replace (fun _ => e.symm)
  exact ⟨fun _ => H, h, hc⟩

end

section
/-! Hodge span on exterior powers -/

theorem fixed_recipe {G : Type} [Group G] (U : Rho G)
    (χ : G →* ℂ) (j : ℕ) (g : G) (x : U) :
    (U.twist (χ ^ j)).ρ g x = x ↔ U.ρ g⁻¹ x = χ g ^ j • x := by
  change (χ ^ j) g • U.ρ g x = x ↔ _
  rw [MonoidHom.pow_apply]
  constructor
  · intro h
    apply_fun U.ρ g⁻¹ at h
    rwa [map_smul, ← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, End.one_apply,
      eq_comm] at h
  · intro h
    rw [← map_smul, ← h, ← End.mul_apply, ← map_mul, mul_inv_cancel, map_one, End.one_apply]

omit [NumberField K] in
private theorem drift (M : Mark A η) (v : View) (j : ℕ) (x : Coh M.n (2*j)) :
    (∀ᶠ g in 𝓝 1, (tateRep M v j).ρ g x = x) ↔ Adrift M.rho v (release _ _ x) := by
  have inj : Function.Injective (release M.n (2*j)) :=
    Function.LeftInverse.injective release_spec
  refine eventually_congr (.of_forall fun g => ?_)
  rw [← release_pull, ← map_smul, inj.eq_iff, fixed_recipe]
  change pull _ (M.rho v g⁻¹⁻¹).val x = _ ↔ _
  rw [inv_inv]

theorem orbit (hA : A.IsAV) (M : Mark A η) (v : View) (j : ℕ) (x : Coh M.n (2*j)) :
    (∀ᶠ g in 𝓝 1, (tateRep M v j).ρ g x = x) ↔
      x ∈ Submodule.span ℂ {y : Coh M.n (2*j) | Hodge M y} := by
  let := choices K
  obtain ⟨s⟩ := M.stow hA
  constructor
  · intro hx
    rw [drift] at hx
    refine (Submodule.map_span_le (fold _ _) _ _).mpr ?_
      ⟨_, s.warp hx, release_spec x⟩
    rintro u ⟨hq, hr⟩
    exact Submodule.subset_span ⟨fold_rat u hq, fun z =>
      (pull_fold _ u).trans (congrArg _ (hr z))⟩
  · intro hx
    induction hx using Submodule.span_induction with
    | zero => exact .of_forall fun _ => map_zero _
    | add _ _ _ _ a b =>
      filter_upwards [a, b] with _ a b
      rw [map_add, a, b]
    | smul _ _ _ a =>
      filter_upwards [a] with _ a
      rw [map_smul, a]
    | mem x hx =>
      rw [drift]
      exact s.eve_row (release_rat x hx.1) (fun z =>
        (release_pull _ x).symm.trans (congrArg _ (hx.2 z))) v

end

end Harvest

end BSDSpec.Trace.Numeric

end OAI.NumberTheory.BirchSwinnertonDyer
