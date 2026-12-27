module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilGroup.Hat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Residue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltExtra

/-!
# Cyclotomic charts

A chart consists essentially of a uniformizer t and its weight (valuation).
It exhibits t as a uniformizer of a discretely valued layer of the separable
closure of F. We specify the layer as a field of invariants of some subset S of
the cyclotomic inertia kernel J.

The essential subgroup H is recovered as the stabilizer of t in inertia,
equivalently of the whole layer.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.WeilGroup
open Common.Hodge

variable {p : Nat.Primes} (g : WeilGroup p)

private lemma localDegree :
    localDegreeMap ℚ_[p] (gal g) = ZHat.gen ^ g.deg := by
  have h := g.congruent
  rwa [← localDegreeMap_eq_one_iff, map_div, map_zpow, localDegreeMap_frob, div_eq_one] at h

lemma hatTilt_k0 (a : k0 p) :
    g.hatTilt (algebraMap _ _ a) = algebraMap _ _ a := by
  rw [hatTilt_apply, TiltInt.phi_zpow_k0, TiltInt.smul_algebraMap, k0.smul_eq _ _ (localDegree g),
    ← RingAut.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, RingAut.one_apply]

lemma hat_wk0 (a : Wk0 p) :
    g.hat (algebraMap _ _ a) = algebraMap _ _ a := by
  rw [hat_apply, AInf.phi_zpow_wk0, AInf.smul_wk0, Wk0.smul_eq _ _ (localDegree g),
    ← RingAut.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, RingAut.one_apply]

lemma hatTilt_inertia (h : g.deg = 0) (x : TiltInt p) : g.hatTilt x = gal g • x := by
  simp [hatTilt_apply, h]

@[fun_prop] lemma continuous_hatTilt (x : TiltInt p) : Continuous (fun g => hatTilt g x) := by
  simp only [hatTilt_apply]
  exact gal.continuous.smul
    ((show Continuous (fun d : ℤ => (TiltInt.phi ^ (-d)) x) from
      continuous_of_discreteTopology).comp continuous_deg)

end BSD.P3.WeilGroup

namespace BSD.P3.Cyc
open Common Common.Hodge WeilGroup

variable {p : Nat.Primes}

def fix (x : TiltInt p) : Subgroup (WeilGroup p) where
  carrier := {g | g.deg = 0 ∧ gal g • x = x}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨h1,h2⟩ ⟨h3,h4⟩
    exact ⟨by simp [h1,h3], by rw [map_mul, mul_smul, h4, h2]⟩
  inv_mem' := by
    rintro g ⟨h1,h2⟩
    exact ⟨by simp [h1], by rw [map_inv, inv_smul_eq_iff, h2]⟩

lemma compact_fix (x : TiltInt p) : IsCompact (fix x : Set (WeilGroup p)) :=
  (isCompact_deg 0).inter_right
    (isClosed_eq (gal.continuous.smul continuous_const) continuous_const)

def J (p) := fix (param p)

def χ : WeilGroup p →ₜ* ℤ_[p]ˣ := ⟨(cyc ℚ_[p] p).comp gal.toMonoidHom,
  (cyc_continuous _ _).comp gal.continuous⟩


lemma param_smul (g : WeilGroup p) :
    gal g • param p = epsPow p (χ g) - 1 := by
  rw [param, epsilon, smul_sub, smul_one, smul_epsPow, mul_one]; rfl

lemma epsPow_inj : Function.Injective (epsPow p) := by
  intro a b h
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [← v_epsPow_ge, h]; simp

lemma mem_J {g : WeilGroup p} : g ∈ J p ↔ g.deg = 0 ∧ χ g = 1 := by
  change _ ∧ _ ↔ _
  rw [param_smul, param, epsilon, sub_left_inj, epsPow_inj.eq_iff]
  simp

instance : (J p).Normal := ⟨fun g hg s => by
  rw [mem_J] at hg ⊢
  simp [hg.1, hg.2]⟩

open Polynomial

lemma k0_sep (a : k0 p) :
    (algebraMap _ (TiltInt p) a).val ∈ sep (F p) := by
  obtain ⟨n,hn,e⟩ := k0.periodic a
  have hs : (X ^ ((p:ℕ)^n) - (X : (F p)[X])).Separable := by
    refine (separable_def' _).mpr ⟨0,-1, ?_⟩
    simp [derivative_X_pow, CharP.cast_eq_zero, hn.ne']
    ring
  apply mem_sep.mpr
  apply hs.of_dvd
  apply minpoly.dvd
  change aeval (algebraMap _ (Tilt p) a) _ = _
  rw [_root_.map_sub, _root_.map_pow, aeval_X, ← _root_.map_pow, e, sub_self]

def SepInt (p) : Subring (TiltInt p) :=
  (sep (F p)).toSubring.comap (localSubring _).subtype

def layer (S : Set (WeilGroup p)) : Subring (TiltInt p) where
  carrier := {x | x ∈ SepInt p ∧ ∀ g ∈ S, gal g • x = x}
  zero_mem' := ⟨(SepInt p).zero_mem, fun _ _ => smul_zero _⟩
  one_mem' := ⟨(SepInt p).one_mem, fun _ _ => smul_one _⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun _ h => by rw [smul_add, hx.2 _ h, hy.2 _ h]⟩
  neg_mem' hx := ⟨neg_mem hx.1, fun _ h => by rw [smul_neg, hx.2 _ h]⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, fun _ h => by rw [smul_mul', hx.2 _ h, hy.2 _ h]⟩

variable {S T : Set (WeilGroup p)} {x y : TiltInt p}

lemma layer_mono (h : S ⊆ T) : layer T ≤ layer S :=
  fun _ hx => ⟨hx.1, fun g hg => hx.2 g (h hg)⟩

lemma layer_k0 (h : S ⊆ J p) (a : k0 p) :
    algebraMap _ (TiltInt p) a ∈ layer S :=
  ⟨k0_sep a, fun g hg => by rw [← hatTilt_inertia _ (h hg).1, hatTilt_k0]⟩

lemma layer_param (h : S ⊆ J p) : param p ∈ layer S :=
  ⟨le_sep (param_mem p), fun _ hg => (h hg).2⟩

lemma layer_cancel (hx : x ∈ layer S) (hx0 : x ≠ 0) (hm : x*y ∈ layer S) : y ∈ layer S := by
  constructor
  · change y.val ∈ sep (F p)
    rw [← inv_mul_cancel_left₀ (show x.val ≠ 0 from fun e => hx0 (Subtype.ext e)) y.val]
    exact (sep (F p)).mul_mem ((sep (F p)).inv_mem hx.1) hm.1
  intro g hg
  have he := hm.2 g hg
  rw [smul_mul', hx.2 _ hg] at he
  exact mul_left_cancel₀ hx0 he

lemma layer_smul (g : WeilGroup p) (h : ∀ a ∈ T, g⁻¹ * a * g ∈ S)
    (hx : x ∈ layer S) : gal g • x ∈ layer T := by
  refine ⟨smul_mem_sep (gal g) hx.1, fun a ha => ?_⟩
  have he := hx.2 _ (h a ha)
  rwa [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff] at he

structure Chart (p : Nat.Primes) where
  S : Set (WeilGroup p)
  sub : S ⊆ J p
  t : TiltInt p
  mem : t ∈ layer S
  wt : ℝ
  v_t : v t = ↑wt
  pos : 0 < wt
  minimal : ∀ x ∈ layer S, 0 < v x → v t ≤ v x

namespace Chart

variable (A : Chart p)

lemma ne : A.t ≠ 0 := ne_zero_of_v A.v_t

lemma v_pos : 0 < v A.t := A.v_t.symm ▸ WithTop.coe_pos.mpr A.pos

lemma sep : A.t ∈ SepInt p := A.mem.1

abbrev Poly (p : Nat.Primes) := (k0 p)[X]

variable {B : Subring (TiltInt p)}

private lemma near_res (hx : x ∈ B) (r : ℝ) :
    ∃ y ∈ B, ∃ a : k0 p, 0 < v (x-y) ∧ ↑r ≤ v (y - algebraMap _ _ a) := by
  let a := TiltInt.res x
  obtain ⟨k,hk,e⟩ := k0.periodic a
  have h (n : ℕ) : a ^ ((p:ℕ)^(k*n)) = a := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, e]
  let b := algebraMap _ (TiltInt p) a
  have vp : 0 < v (x - b) := (valp_pos p).mpr (TiltInt.res_eq.mp (TiltInt.res_algebraMap a).symm)
  obtain ⟨m,hm⟩ := (trunc_kills (r := r)).nil vp
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt m (one_lt_pow₀ p.2.one_lt hk.ne')
  rw [← pow_mul] at hn
  refine ⟨_, B.pow_mem hx ((p:ℕ)^(k*n)), a, (valp_pos p).mpr (TiltInt.res_eq.mp ?_), ?_⟩
  · rw [map_pow]
    exact (h n).symm
  · conv_rhs => rhs; rhs; rw [← h n, map_pow]
    rw [← sub_pow_char_pow, ← trunc_zero, map_pow]
    exact pow_eq_zero_of_le hn.le hm

/-- Polynomial approximation in any subring with cancellation by a uniformizer t. -/
lemma expand_aux {t : TiltInt p} (hne : t ≠ 0)
    (hmin : ∀ y ∈ B, 0 < v y → v t ≤ v y)
    (hc : ∀ z, t*z ∈ B → z ∈ B) (hx : x ∈ B) (n : ℕ) :
    ∃ P : Poly p, t ^ n ∣ x - aeval t P := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := v_real (pow_ne_zero (n+1) hne)
    obtain ⟨y,hy,a,hv,ha⟩ := near_res hx r
    rw [← hr, v_le_iff_dvd] at ha
    obtain ⟨z,hz⟩ := v_le_iff_dvd.mp (hmin _ (sub_mem hx hy) hv)
    obtain ⟨P,hP⟩ := ih (hc z (hz ▸ sub_mem hx hy))
    refine ⟨C a + X*P, ?_⟩
    rw [_root_.map_add, aeval_C, _root_.map_mul, aeval_X, ← sub_sub,
      ← sub_add_sub_cancel x y (algebraMap _ _ a), add_sub_right_comm, hz, ← mul_sub]
    refine dvd_add ?_ ha
    rw [pow_succ']
    exact mul_dvd_mul_left _ hP

lemma expand (hx : x ∈ layer A.S) (r : ℝ) :
    ∃ P : Poly p, ↑r ≤ v (x - aeval A.t P) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (r/A.wt)
  obtain ⟨P,hP⟩ := expand_aux A.ne A.minimal (fun _ => layer_cancel A.mem A.ne) hx n
  refine ⟨P, le_trans ?_ (v_le_iff_dvd.mpr hP)⟩
  rw [v_pow A.v_t, WithTop.coe_le_coe]
  exact ((div_lt_iff₀ A.pos).mp hn).le

lemma map_aeval {R : Type*} [CommRing R] (f : TiltInt p →+* R) (x : TiltInt p) (P : Poly p) :
    f (aeval x P) = (P.map (f.comp (algebraMap _ _))).eval (f x) := by
  rw [← map_map, eval_map_apply, eval_map, aeval_def]

lemma delta_dvd {R : Type*} [CommRing R] {f g : TiltInt p →+* R}
    (hf : Kills f) (hg : Kills g)
    (he : ∀ a : k0 p, f (algebraMap _ _ a) = g (algebraMap _ _ a))
    (hx : x ∈ layer A.S) :
    f A.t - g A.t ∣ f x - g x := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  obtain ⟨P,hP⟩ := A.expand hx (max r s)
  rw [WithTop.coe_max, max_le_iff] at hP
  rw [sub_eq_zero.mp ((_root_.map_sub f _ _).symm.trans (hr _ hP.1)),
      sub_eq_zero.mp ((_root_.map_sub g _ _).symm.trans (hs _ hP.2)),
      map_aeval, map_aeval, show f.comp (algebraMap (k0 p) _) = g.comp _ from RingHom.ext he]
  obtain ⟨z,hz⟩ := (P.map (g.comp (algebraMap _ _))).evalSubFactor (f A.t) (g A.t)
  rw [hz]
  exact dvd_mul_left ..

def H := fix A.t

lemma compact : IsCompact (A.H : Set (WeilGroup p)) := compact_fix _

lemma subset_H : A.S ⊆ A.H := fun _ h => ⟨(A.sub h).1, A.mem.2 _ h⟩

lemma H_le_fix (hx : x ∈ layer A.S) : A.H ≤ fix x := by
  intro g hg
  refine ⟨hg.1, ?_⟩
  rw [← hatTilt_inertia _ hg.1]
  refine eq_of_trunc_eq (fun r => ?_)
  have h := A.delta_dvd ((trunc_kills (r := r)).pre_equiv g.hatTilt) trunc_kills
    (fun a => congrArg _ (g.hatTilt_k0 a)) hx
  change trunc p r (g.hatTilt A.t) - trunc p r A.t ∣ trunc p r (g.hatTilt x) - _ at h
  rw [hatTilt_inertia _ hg.1 A.t, hg.2, sub_self, zero_dvd_iff, sub_eq_zero] at h
  exact h

lemma H_le_J : A.H ≤ J p := A.H_le_fix (layer_param A.sub)

instance instPreorder : Preorder (Chart p) where
  le A B := B.H ≤ A.H
  le_refl _ := le_rfl
  le_trans _ _ _ h k := k.trans h

lemma layer_le {A B : Chart p} (h : A ≤ B) : layer A.S ≤ layer B.S :=
  fun _ hx => ⟨hx.1, fun _ hg => (A.H_le_fix hx (h (B.subset_H hg))).2⟩

lemma hat_self_iff (g : WeilGroup p) : g.hatTilt A.t = A.t ↔ g ∈ A.H := by
  refine ⟨fun he => ?_, fun h => by rw [hatTilt_inertia _ h.1, h.2]⟩
  have hv := g.v_hatTilt A.v_t
  rw [he, ← v_eq, A.v_t, WithTop.coe_eq_coe] at hv
  have h0 : -g.deg = 0 := by
    apply (zpow_right_strictMono₀ (p_gt p)).injective
    apply mul_left_cancel₀ A.pos.ne'
    simpa only [zpow_zero, mul_one] using hv.symm
  rw [neg_eq_zero] at h0
  exact ⟨h0, by rwa [← hatTilt_inertia _ h0]⟩

lemma hat_eq (g h : WeilGroup p) :
    g.hatTilt A.t = h.hatTilt A.t ↔ h⁻¹*g ∈ A.H := by
  rw [← hat_self_iff, hatTilt_mul, hatTilt_inv, RingAut.mul_apply,
    hatTilt_inv_apply, RingEquiv.symm_apply_eq]

private lemma conj_smul (g h : WeilGroup p) :
    g⁻¹*h*g ∈ A.H ↔ h ∈ fix (gal g • A.t) := by
  change _ ∧ _ ↔ _ ∧ _
  rw [_root_.map_mul, _root_.map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff]
  simp


@[no_expose] def translate (g : WeilGroup p) : Chart p where
  S := {h | g⁻¹*h*g ∈ A.S}
  sub := by
    intro h hh
    have hm := A.sub hh
    rw [SetLike.mem_coe, mem_J] at hm ⊢
    simpa using hm
  t := gal g • A.t
  mem := layer_smul g (fun _ h => h) A.mem
  wt := A.wt
  pos := A.pos
  v_t := (v_smul ..).trans A.v_t
  minimal x hx h := by
    have hm := layer_smul g⁻¹ (T := A.S) (fun a ha => by
      dsimp
      simpa [mul_assoc]) hx
    simpa using A.minimal _ hm (by simpa)

@[simp] lemma translate_t (g) : (A.translate g).t = gal g • A.t := by rfl

@[simp] lemma translate_wt (g) : (A.translate g).wt = A.wt := by rfl

lemma translate_H (g h) : h ∈ (A.translate g).H ↔ g⁻¹*h*g ∈ A.H :=
  (A.conj_smul ..).symm

end Chart
end BSD.P3.Cyc

end OAI.NumberTheory.BirchSwinnertonDyer
