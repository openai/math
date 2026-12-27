module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TPower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil

/-!
# Periods and Tate twists
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge
open Module

variable {p : Nat.Primes} (K : Base p)

variable (V : CRep ℚ_[p] (GalAbs K)) [ContinuousSMul ℚ_[p] V]

lemma Periods.gal_twist (n : ℤ) (g : GalAbs K) (x : Periods p V) :
    gal K (V.tateTwist p n) g x = tateChar K p ℚ_[p] n g • gal K V g x := by
  ext l
  rw [gal_apply, smul_apply, gal_apply, smul_comm, ← map_smul x (tateChar K p ℚ_[p] n g)]
  congr 2
  exact LinearMap.ext fun v => map_smul l (tateChar K p ℚ_[p] n g) (V.ρ g v)

lemma Periods.gal_twist_period (n : ℤ) (g : GalAbs K) (x : Periods p V) :
    gal K (V.tateTwist p n) g (BDR.t p ^ (-n) • x) =
    BDR.t p ^ (-n) • gal K V g x := by
  rw [gal_twist, gal_smul, BDR.iota_smul_t, ← smul_assoc, smul_smul,
    ← tateChar_add, add_neg_cancel, tateChar_zero, one_smul]

end BSD.Common.Hodge

namespace BSD.Common.Hodge
open Module

variable (k : Kind) {p : Nat.Primes} (K : Base p)
  (V : CRep ℚ_[p] (GalAbs K)) [ContinuousSMul ℚ_[p] V] (n : ℤ)

variable (p) in
lemma Kind.t_power (i : ℤ) : BDR.t p ^ i ∈ k.ring p := by
  cases k
  · trivial
  · exact BDR.t_power_cris p i
  · exact BDR.cris_le_st p (BDR.t_power_cris p i)

lemma mem_D_twist (x : Periods p V) :
    BDR.t p ^ (-n) • x ∈ D.space k K (V.tateTwist p n) ↔ x ∈ D.space k K V := by
  rw [mem_D, mem_D]
  have hn := zpow_ne_zero (-n) (BDR.t_ne_zero p)
  apply and_congr
  · apply forall_congr'
    intro g
    rw [Periods.gal_twist_period, smul_right_inj hn]
  · apply forall_congr'
    intro l
    rw [Periods.smul_apply, smul_eq_mul]
    refine ⟨fun h => ?_, (k.ring p).mul_mem (k.t_power ..)⟩
    have := (k.ring p).mul_mem (k.t_power p (- -n)) h
    rwa [zpow_neg, inv_mul_cancel_left₀ hn] at this

def D.twist : D k K V ≃ₗ[k.coeff K] D k K (V.tateTwist p n) where
  toFun x := ⟨BDR.t p ^ (-n) • x.val, (mem_D_twist ..).mpr x.property⟩
  invFun x := ⟨BDR.t p ^ n • x.val, (mem_D_twist k K V n _).mp (by
    rw [zpow_neg, inv_smul_smul₀ (zpow_ne_zero n (BDR.t_ne_zero p))]
    exact x.property)⟩
  left_inv x := D.ext (show BDR.t p ^ n • BDR.t p ^ (-n) • x.val = _ by
    rw [zpow_neg, smul_inv_smul₀ (zpow_ne_zero n (BDR.t_ne_zero p))])
  right_inv x := D.ext (show BDR.t p ^ (-n) • BDR.t p ^ n • x.val = _ by
    rw [zpow_neg, inv_smul_smul₀ (zpow_ne_zero n (BDR.t_ne_zero p))])
  map_add' x y := D.ext (smul_add _ x.val y.val)
  map_smul' a x := D.ext (smul_comm _ a x.val)

lemma D.val_twist (x : D k K V) : (twist k K V n x).val = BDR.t p ^ (-n) • x.val := by
  rfl

lemma D.val_twist_symm (x : D k K (V.tateTwist p n)) :
    ((twist k K V n).symm x).val = BDR.t p ^ n • x.val := by
  rfl

abbrev DR.twist : DR K V ≃ₗ[K] DR K (V.tateTwist p n) := D.twist .dr K V n

abbrev Cris.twist : Cris K V ≃ₗ[K.unr] Cris K (V.tateTwist p n) := D.twist .cris K V n

abbrev ST.twist : ST K V ≃ₗ[K.unr] ST K (V.tateTwist p n) := D.twist .st K V n

lemma DR.twist_mem_fil (x : DR K V) (i : ℤ) :
    twist K V n x ∈ fil K (V.tateTwist p n) i ↔ x ∈ fil K V (i+n) := by
  rw [mem_fil, mem_fil, Periods.mem_fil, Periods.mem_fil, twist, D.val_twist]
  apply forall_congr'
  intro l
  rw [Periods.smul_apply, smul_eq_mul, mul_comm, BDR.mul_t_mem_fil_iff, sub_neg_eq_add]

variable {K V}

lemma DR.Adapted.twist {ι : Type*} {d : Basis ι K (DR K V)} {w : ι → ℤ}
    (hd : Adapted d w) :
    Adapted (d.map (DR.twist K V n)) (fun i => w i + n) := by
  intro a y
  obtain ⟨x, rfl⟩ := (DR.twist K V n).surjective y
  rw [twist_mem_fil, show -a+n = -(a-n) by omega, hd, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  simp only [sub_lt_iff_lt_add]

lemma Weights.twist {lo hi : ℤ} (h : Weights K V lo hi) :
    Weights K (V.tateTwist p n) (lo+n) (hi+n) := by
  constructor
  · ext y
    obtain ⟨x, rfl⟩ := (DR.twist K V n).surjective y
    rw [DR.twist_mem_fil, show -(hi+n)+n = -hi by omega, h.1]
    exact iff_of_true trivial trivial
  · ext y
    obtain ⟨x, rfl⟩ := (DR.twist K V n).surjective y
    rw [DR.twist_mem_fil, show 1-(lo+n)+n = 1-lo by omega, h.2]
    simp

variable (K V)

lemma D.span_twist : span k K (V.tateTwist p n) = span k K V := by
  have hn := zpow_ne_zero n (BDR.t_ne_zero p)
  unfold span
  apply congrArg
  ext y
  constructor
  · rintro ⟨x,hx,b,hb,rfl⟩
    refine ⟨BDR.t p ^ n • x, (mem_D_twist k K V n _).mp ?_, _, (k.ring p).mul_mem hb
      (k.t_power p (-n)), ?_⟩
    · rwa [zpow_neg, inv_smul_smul₀ hn]
    · rw [mul_smul, zpow_neg, inv_smul_smul₀ hn]
  · rintro ⟨x,hx,b,hb,rfl⟩
    exact ⟨_, (mem_D_twist k K V n _).mpr hx, _, (k.ring p).mul_mem hb (k.t_power p n),
      by rw [mul_smul, zpow_neg, smul_inv_smul₀ hn]⟩

lemma isAdm_twist_iff : IsAdm k K (V.tateTwist p n) ↔ IsAdm k K V := by
  constructor <;> rintro ⟨hf, hs⟩ <;> refine ⟨hf, ?_⟩
  · rwa [D.span_twist] at hs
  · rwa [D.span_twist]

lemma Base.cyc_res (L : Base p) (h : K ≤ L) (g : GalAbs L) :
    cyc K p (K.res L h g) = cyc L p g := by
  rw [← K.cyc_iota, K.iota_res, L.cyc_iota]

variable {K V k}

lemma IsAdm.twist (h : IsAdm k K V) : IsAdm k K (V.tateTwist p n) :=
  (isAdm_twist_iff ..).mpr h

lemma IsPotST.twist (h : IsPotST K V) : IsPotST K (V.tateTwist p n) := by
  obtain ⟨L,hL,h⟩ := h
  exact ⟨L,hL,(h.twist n).iso (V.tateTwistRes p (K.res L hL) (K.cyc_res L hL) n).symm⟩

end BSD.Common.Hodge

namespace BSD.Common.Hodge

variable (p : Nat.Primes)

lemma BDR.phi_t_zpow (n : ℤ) :
    phi (t p ^ n) = (p.val : ℚ_[p])^n • (t p ^ n) := by
  rw [Algebra.smul_def, map_zpow₀ (algebraMap _ _), map_natCast, ← mul_zpow, ← phi_t]
  have hm (i : ℤ) : t p ^ i ∈ st p := cris_le_st p (t_power_cris p i)
  have hn : phi (t p) ≠ 0 := by
    rw [phi_t]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero) (t_ne_zero _)
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add₀ (t_ne_zero _), phi_mul (hm _) (hm _), ih, zpow_add₀ hn,
      zpow_one, zpow_one]
  | pred i ih =>
    apply mul_right_cancel₀ hn
    rw [zpow_sub₀ hn, zpow_one, div_mul_cancel₀ _ hn, ← ih,
      ← phi_mul (hm _) (show t p ∈ st p by simpa using hm 1),
      zpow_sub₀ (t_ne_zero _), zpow_one, div_mul_cancel₀ _ (t_ne_zero _)]

variable {p}

lemma BDR.phi_t_zpow_mul (n : ℤ) {x : BDR p} (h : x ∈ st p) :
    phi (t p ^ n * x) = (p.val : ℚ_[p])^n • (t p ^ n * phi x) := by
  rw [phi_mul (cris_le_st p (t_power_cris p _)) h, phi_t_zpow, smul_mul_assoc]

variable (K : Base p) (V : CRep ℚ_[p] (GalAbs K)) [ContinuousSMul ℚ_[p] V] (n : ℤ)

lemma Cris.phi_twist (x : Cris K V) :
    phi K _ (twist K V n x) = (p.val : ℚ_[p])^(-n) • twist K V n (phi K V x) := by
  apply D.ext
  rw [D.val_smul, val_phi, twist, D.val_twist, D.val_twist, val_phi]
  exact Periods.ext fun l =>
    BDR.phi_t_zpow_mul (-n) (BDR.cris_le_st p (x.property.2 l))

lemma ST.phi_twist (x : ST K V) :
    phi K _ (twist K V n x) = (p.val : ℚ_[p])^(-n) • twist K V n (phi K V x) := by
  apply D.ext
  rw [D.val_smul, val_phi, twist, D.val_twist, D.val_twist, val_phi]
  exact Periods.ext fun l => BDR.phi_t_zpow_mul (-n) (x.property.2 l)

end BSD.Common.Hodge

namespace BSD.Common.Hodge
open Module

variable {p : Nat.Primes}

lemma Periods.apply_line (x : Periods p ℚ_[p]) (l : Dual ℚ_[p] ℚ_[p]) :
    x l = l 1 • x LinearMap.id := by
  rw [← map_smul]
  congr 1
  exact LinearMap.ext fun a => by
    simpa [mul_comm] using map_smul l a 1

lemma Periods.ext_line {x y : Periods p ℚ_[p]} (h : x LinearMap.id = y LinearMap.id) : x = y :=
  Periods.ext fun l => by rw [apply_line x l, apply_line y l, h]

lemma Periods.fil_line (x : Periods p ℚ_[p]) (i : ℤ) :
    x ∈ fil p ℚ_[p] i ↔ x LinearMap.id ∈ BDR.fil p i := by
  rw [mem_fil]
  exact ⟨fun h => h _, fun h l => by
    rw [apply_line x l]
    exact (BDR.fil p i).smul_of_tower_mem _ h⟩

variable (K : Base p) (n : ℤ)

lemma Periods.gal_tate (x : Periods p ℚ_[p]) (g : GalAbs K) :
    gal K (tateQ K p n) g x LinearMap.id =
      tateChar K p ℚ_[p] n g • K.iota g • x LinearMap.id := by
  rw [gal_apply, apply_line x (_ ∘ₗ _), LinearMap.comp_apply, LinearMap.id_apply,
    tateQ_ρ, mul_one, smul_comm]

end BSD.Common.Hodge

namespace BSD.Common.Hodge
open Module

variable (k : Kind) {p : Nat.Primes} (K : Base p) (n : ℤ)

private def gen : D k K (tateQ K p n) :=
  ⟨BDR.t p ^ (-n) • Periods.pure p ℚ_[p] 1, by
    constructor
    · intro g
      apply Periods.ext_line
      rw [Periods.gal_tate, Periods.smul_apply, Periods.pure_apply, LinearMap.id_apply,
        map_one, smul_eq_mul, mul_one, BDR.iota_smul_t, smul_smul, ← tateChar_add,
        add_neg_cancel, tateChar_zero, one_smul]
    · intro l
      rw [Periods.smul_apply, Periods.pure_apply, smul_eq_mul]
      exact (k.ring p).mul_mem (k.t_power ..) ((k.ring p).algebraMap_mem _)⟩

private lemma gen_apply :
    (gen k K n).val LinearMap.id = BDR.t p ^ (-n) := by
  simp [gen, Periods.smul_apply, Periods.pure_apply]

lemma isAdm_tate : IsAdm k K (tateQ K p n) := by
  refine ⟨inferInstance, fun v => Submodule.subset_span
    ⟨_, (gen k K n).property, _, (k.ring p).mul_mem ((k.ring p).algebraMap_mem v)
      (k.t_power p n), Periods.ext_line ?_⟩⟩
  rw [Periods.smul_apply, Periods.pure_apply, LinearMap.id_apply, gen_apply, smul_eq_mul,
    mul_assoc, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (BDR.t_ne_zero p)), mul_one]

def D.tate : D k K (tateQ K p n) ≃ₗ[k.coeff K] k.coeff K :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (gen k K n)) (by
    have hi : Function.Injective
        (LinearMap.toSpanSingleton (k.coeff K) _ (gen k K n)) := by
      have hn : gen k K n ≠ 0 := by
        intro h
        apply zpow_ne_zero (-n) (BDR.t_ne_zero p)
        rw [← gen_apply k K, h]
        rfl
      exact fun _ _ => (smul_left_inj hn).mp
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
    rw [finrank_self, (isAdm_tate k K n).finrank_eq]
    exact (finrank_self ℚ_[p]).symm)).symm

lemma D.val_tate_symm (a : k.coeff K) :
    ((tate k K n).symm a).val LinearMap.id =
      algebraMap _ _ a * BDR.t p ^ (-n) := by
  change (a • gen k K n).val LinearMap.id = _
  rw [val_smul, Periods.smul_apply, gen_apply, Algebra.smul_def]

lemma D.algebraMap_tate (x : D k K (tateQ K p n)) :
    algebraMap _ _ (tate k K n x) = x.val LinearMap.id * BDR.t p ^ n := by
  obtain ⟨a,rfl⟩ := (tate k K n).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, val_tate_symm, mul_assoc, zpow_neg,
    inv_mul_cancel₀ (zpow_ne_zero n (BDR.t_ne_zero p)), mul_one]

abbrev DR.tate : DR K (tateQ K p n) ≃ₗ[K] K := D.tate .dr K n
abbrev Cris.tate : Cris K (tateQ K p n) ≃ₗ[K.unr] K.unr := D.tate .cris K n
abbrev ST.tate : ST K (tateQ K p n) ≃ₗ[K.unr] K.unr := D.tate .st K n

lemma DR.tate_mem_fil (x : DR K (tateQ K p n)) (i : ℤ) :
    x ∈ fil K (tateQ K p n) i ↔ i ≤ -n ∨ x = 0 := by
  obtain ⟨a,rfl⟩ := (D.tate .dr K n).symm.surjective x
  rw [mem_fil, Periods.fil_line, D.val_tate_symm, BDR.mul_t_mem_fil_iff,
    Embedded.algebraMap_mem_fil_iff, sub_nonpos, LinearEquiv.map_eq_zero_iff]

lemma weights_tate : Weights K (tateQ K p n) n n := by
  constructor
  · ext x
    simp [DR.tate_mem_fil]
  · ext x
    simp [DR.tate_mem_fil, show ¬1-n ≤ -n by omega]

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
