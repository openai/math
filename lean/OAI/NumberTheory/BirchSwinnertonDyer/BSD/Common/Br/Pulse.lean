module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerInvariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Symbol
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Extend the invariant to arbitrary cochains

`Br.pulse` is an additive functional on all degree-two cochains (even
arbitrary functions) extending the invariant on Brauer cocycles. Useful
for calculations like identifying Kummer cups with cyclic symbols, where
we can work solely with function formulas without constructing cocycles
and classes at intermediate steps.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Function
variable (K : Type) [NontriviallyNormedField K]
local notation "G" => GalAbs K
local notation "U" => unitsRep K

private def bare : (U).cochains.cycles 2 →+ (G → G → U) where
  toFun x g h := (U).cochains.iCycles 2 x ![g,h]
  map_zero' := by funext g h; rw [map_zero]; rfl
  map_add' x y := by funext g h; rw [map_add]; rfl

private lemma bare_inj : Injective (bare K) := by
  intro x y e
  apply (U).cochains.iCycles_injective 2
  refine ContinuousMap.ext fun v => ?_
  have a : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  rw [← a]
  exact congrFun (congrFun e (v 0)) (v 1)

private lemma pulse_exists : ∃ f : (G → G → U) →+ QModZ,
    ∀ x, f (bare K x) = bhn.inv K ((U).cochains.homologyπ 2 x) := by
  obtain ⟨f,h⟩ := QModZ.dual_surjective _ (bare_inj K)
    ((bhn.inv K).comp ((U).cochains.homologyπ 2).hom.toAddMonoidHom)
  exact ⟨f, DFunLike.congr_fun h⟩

def pulse : (G → G → U) →+ QModZ := (pulse_exists K).choose

variable {K}

lemma pulse_eval (x : (U).cochains.X 2) (hx : (U).cochains.d 2 (2+1) x = 0) :
    pulse K (fun g h => x ![g,h]) = bhn.inv K ((U).cochains.cls 2 x hx) := by
  refine Eq.trans ?_ ((pulse_exists K).choose_spec ((U).cochains.cyc 2 x hx))
  refine congrArg (pulse K) ?_
  funext g h
  change _ = (U).cochains.iCycles 2 _ _
  rw [CochainComplex.iCycles_cyc]

lemma pulse_mu {n : ℕ} (x : (muRep K n).cochains.X 2)
    (hx : (muRep K n).cochains.d 2 (2+1) x = 0) :
    pulse K (fun g h => muRep.toUnits K n (x ![g,h])) =
      muInv K n ((muRep K n).cochains.cls 2 x hx) := by
  rw [muInv_apply, muRep.toBr_apply]
  change _ = bhn.inv K (HomologicalComplex.homologyMap (muRep.toUnits K n).cochains 2 _)
  rw [CochainComplex.homologyMap_cls, ← pulse_eval]
  rfl

lemma pulse_symbol (χ : Char K) (u : Kˣ) :
    pulse K (fun g h => carry (χ.val g) (χ.val h) • unitsRep.includeBase (.ofMul u)) =
      bhn.inv K (χ.symbol u) :=
  pulse_eval (χ.cycle u) (χ.d_cycle u)

lemma pulse_d (c : G → U) (hc : Continuous c) :
    pulse K (fun g h => (U).ρ g (c h) - c (g*h) + c g) = 0 := by
  let z : (U).Cochain 1 := ⟨_, hc.comp (continuous_apply (0 : Fin 1))⟩
  have t := pulse_eval ((U).cochains.d 1 2 z) ((U).cochains.d_d_apply ..)
  rw [CochainComplex.cls_d, map_zero] at t
  refine Eq.trans (congrArg (pulse K) ?_) t
  funext g h
  rw [show (U).cochains.d 1 2 = _ from (U).cochains_d 1]
  exact (CRep.d_one z ![g,h]).symm

section Array
attribute [local instance 1500] AddCommGroup.toIntModule
variable {I : Type*} [Fintype I] (τ : GalAbs K → Equiv.Perm I)

lemma pulse_d_sum (c : G → I → U) (hc : ∀ i, Continuous (c · i)) :
    pulse K (fun g h => ∑ i, ((U).ρ g (c h (τ g i)) - c (g*h) i + c g i)) = 0 := by
  refine Eq.trans (congrArg (pulse K) ?_)
    (pulse_d (fun g => ∑ i, c g i)
      (continuous_finsetSum _ (fun i _ => hc i)))
  funext g h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, Equiv.sum_comp (τ g) (c h)]

open Filter Topology

/-- Trace a cup of a Kummer cocycle with χ, using weights k:
this equals negative invariant of the cyclic symbol. Here a are roots,
u is the total product of N•a, and k/N are rational representatives
up to a *rational-valued* coboundary. (Array form for finite label sets.) -/
lemma pulse_cross
    (tmul : ∀ g h i, τ (g*h) i = τ h (τ g i))
    (tlc : ∀ i, IsLocallyConstant (fun g => τ g i))
    (χ : Char K) (u : Kˣ) (N : ℕ)
    (a : I → U) (ha : ∑ i, N • a i = unitsRep.includeBase (.ofMul u))
    (k : G → I → ℤ) (q : I → ℚ)
    (hk : ∀ g i, (k g i : ℚ) = N * (rep (χ.val g) + q (τ g i) - q i)) :
    pulse K (fun g h => ∑ i, k h (τ g i) • ((U).ρ g (a (τ g i)) - a i)) =
      -bhn.inv K (χ.symbol u) := by
  have c_cont (i : I) : Continuous (fun g => k g i • a i) := by
    apply Char.continuous_eventual
    intro g
    filter_upwards [(tlc i).eventually_eq g, χ.eventual g] with g' e f
    rw [show k g' i = k g i by apply Int.cast_injective (α := ℚ); rw [hk,hk,e,f]]
  rw [← pulse_symbol, eq_neg_iff_add_eq_zero, ← map_add]
  refine Eq.trans (congrArg (pulse K) ?_)
    (pulse_d_sum τ (fun g i => k g i • a i) c_cont)
  funext g h

  simp only [Pi.add_apply]
  rw [← ha, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have b : carry (χ.val g) (χ.val h) * N = k g i + k h (τ g i) - k (g*h) i := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, cast_carry, Int.cast_natCast, Int.cast_sub, Int.cast_add,
      hk,hk,hk, tmul, χ.val_mul]
    ring
  rw [map_zsmul, zsmul_sub, ← natCast_zsmul, ← mul_smul, b, sub_zsmul, add_zsmul]
  abel


omit [Fintype I] in
private lemma orbit_primitive
    (tmul : ∀ g h i, τ (g*h) i = τ h (τ g i))
    (η : G → I → QModZ)
    (add : ∀ g h i, η (g*h) i = η g i + η h (τ g i))
    (zero : ∀ g i, τ g i = i → η g i = 0) :
    ∃ q : I → QModZ, ∀ g i, η g i = q (τ g i) - q i := by
  let orbit (i : I) := Set.range (τ · i)
  have ne (i : I) : (orbit i).Nonempty := ⟨_, 1, rfl⟩
  have inv (g : G) (i : I) : orbit (τ g i) = orbit i := by
    ext j
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨g*h,tmul ..⟩
    · rintro ⟨h,rfl⟩
      refine ⟨g⁻¹*h, ?_⟩
      dsimp only
      rw [← tmul, mul_inv_cancel_left]
  have const (g h : G) (i : I) (e : τ g i = τ h i) :
      η g i = η h i := by
    have t (x : G) : τ (x*h⁻¹) i = τ h⁻¹ (τ x i) := tmul ..
    have eh : τ (h*h⁻¹) i = i := by
      apply (τ h).injective
      rw [← tmul, mul_inv_cancel, one_mul]
    have eg : τ (g*h⁻¹) i = i := by rw [t, e, ← t, eh]
    have : η (g*h⁻¹) i = η (h*h⁻¹) i := by rw [zero _ _ eg, zero _ _ eh]
    rwa [add,add,e,add_left_inj] at this
  choose x hx using show ∀ s : Set I, s.Nonempty → ∃ j, j ∈ s from fun _ h => h
  choose r hr using show ∀ i, ∃ g, τ g i = x (orbit i) (ne i) from
    fun i => hx (orbit i) (ne i)
  refine ⟨fun i => -η (r i) i, fun g i => ?_⟩
  have e : τ (r i) i = τ (g * r (τ g i)) i := by
    rw [tmul, hr, hr]
    congr 1
    exact (inv g i).symm
  dsimp only
  rw [const _ _ _ e, add]
  abel

lemma pulse_cross_of_stabilizers
    (tmul : ∀ g h i, τ (g*h) i = τ h (τ g i))
    (tlc : ∀ i, IsLocallyConstant (fun g => τ g i))
    (χ : Char K) (u : Kˣ) (N : ℕ) [NeZero N]
    (a : I → U) (ha : ∑ i, N • a i = unitsRep.includeBase (.ofMul u))
    (an : ∀ g i, N • ((U).ρ g (a (τ g i)) - a i) = 0)
    (k : G → I → ℤ) (d : G → I → QModZ)
    (kd : ∀ g i, (↑(k g i / N : ℚ) : QModZ) = d g i)
    (add : ∀ g h i, d (g*h) i = d g i + d h (τ g i))
    (stab : ∀ g i, τ g i = i → d g i = χ.val g) :
    pulse K (fun g h => ∑ i, k h (τ g i) • ((U).ρ g (a (τ g i)) - a i)) =
      -bhn.inv K (χ.symbol u) := by
  obtain ⟨q,hq⟩ := orbit_primitive τ tmul (fun g i => d g i - χ.val g)
    (by intro g h i; rw [add, χ.val_mul]; abel)
    (by intro g i e; rw [stab g i e, sub_self])
  have l (g : G) (i : I) : ∃ z : ℤ,
      (z : ℚ) = (rep (χ.val g) + rep (q (τ g i)) - rep (q i)) - (k g i / N : ℚ) := by
    apply int_of_coe_zero
    rw [AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_add,
      coe_rep, coe_rep, coe_rep, kd, ← sub_add_cancel (d g i) (χ.val g), hq]
    abel
  choose z hz using l
  refine Eq.trans (congrArg (pulse K) ?_)
      (pulse_cross τ tmul tlc χ u N a ha (fun g i => k g i + z g i * N)
        (fun i => rep (q i)) (by
          intro g i
          rw [Int.cast_add, Int.cast_mul, hz, Int.cast_natCast, sub_mul,
            div_mul_cancel₀ _ (NeZero.ne _)]
          ring))
  funext g h
  exact Finset.sum_congr rfl (fun i _ => by
    rw [add_zsmul, mul_zsmul, natCast_zsmul, an, smul_zero, add_zero])

end Array

lemma pulse_kummer_character
    (χ : Char K) (u : Kˣ) (N : ℕ) [NeZero N]
    (a : U) (ha : N • a = unitsRep.includeBase (.ofMul u))
    (k : G → ℤ) (hk : ∀ g, (↑(k g / N : ℚ) : QModZ) = χ.val g) :
    pulse K (fun g h => k h • ((U).ρ g a - a)) = -bhn.inv K (χ.symbol u) := by
  have e := pulse_cross_of_stabilizers (fun _ => Equiv.refl Unit) (by intros; rfl)
    (fun i => IsLocallyConstant.const i) χ u N (fun _ => a)
    (by rw [Fintype.sum_unique]; exact ha) (by
      intro g i
      rw [nsmul_sub, ← map_nsmul, ha, unitsRep.fixed_includeBase, sub_self])
    (fun g _ => k g) (fun g _ => χ.val g)
    (fun g _ => hk g) (fun g h _ => χ.val_mul g h) (by intros; rfl)
  simpa only [Fintype.sum_unique] using e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br
