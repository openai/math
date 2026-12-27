module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Disc.GaussVal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi

/-!
# Frobenius at radius one

Frobenius even maps the outer envelope into A_cris since
p divides φ(ξ) there. We deduce the fixed elements of `Disc`
are precisely ℚ_p. Also φ is injective on `Disc`: it preserves
distinctness of monomial exponents, so the image of any nonzero
x has valuation no higher than that of the image of any initial
monomial of x.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable {p : Nat.Primes}

namespace DiscInt

private lemma exists_phi (p : Nat.Primes) :
    ∃ F : DiscInt p →ₐ[ℤ_[p]] ACris p, ∀ x : ACris p, F (algebraMap _ _ x) = ACris.phi x := by
  obtain ⟨F,hF⟩ := (isEnv p).exists_lift (ACris.regular_p p)
    (ACris.phi.toRingHom.comp (algebraMap (AInf p) _)) (fun n => by
      refine pow_dvd_pow_of_dvd ?_ n
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        ACris.phi_ainf] using ACris.dvd_phi_xi p)
  have he : ∀ x : ACris p, F (algebraMap _ _ x) = ACris.phi x :=
    DFunLike.congr_fun (ACris.hom_ext (ACris.regular_p p)
      (F.comp (algebraMap _ _)) ACris.phi.toRingHom (fun x => by
        rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hF]; rfl))
  exact ⟨⟨F, fun a => by
    change F _ = _
    rw [IsScalarTower.algebraMap_apply _ (ACris p), he, AlgHom.commutes]⟩, he⟩

/-- Frobenius maps the outer envelope into A_cris. -/
@[no_expose] def phi : DiscInt p →ₐ[ℤ_[p]] ACris p :=
  (exists_phi p).choose

lemma phi_acris (x : ACris p) : phi (algebraMap _ _ x) = ACris.phi x :=
  (exists_phi p).choose_spec x

end DiscInt

namespace Disc

open InvertP

def phi : Disc p →ₐ[ℚ_[p]] Disc p :=
  mapAlg p ((IsScalarTower.toAlgHom _ _ _).comp DiscInt.phi)

lemma phi_discInt (x : DiscInt p) :
    phi (algebraMap _ (Disc p) x) = algebraMap _ _ (DiscInt.phi x) :=
  (mapAlg_algebraMap ..).trans rfl

lemma phi_acris (x : ACris p) :
    phi (algebraMap _ (Disc p) x) = algebraMap _ _ (ACris.phi x) := by
  rw [IsScalarTower.algebraMap_apply _ (DiscInt p), phi_discInt, DiscInt.phi_acris]

lemma phi_ainf (x : AInf p) :
    phi (algebraMap _ (Disc p) x) = algebraMap _ _ (AInf.phi x) := by
  rw [IsScalarTower.algebraMap_apply _ (ACris p), phi_acris, ACris.phi_ainf,
      ← IsScalarTower.algebraMap_apply]

lemma norm_phi (x : Disc p) : ‖phi x‖ ≤ ‖x‖ :=
  norm_map_le _ x

lemma continuous_phi (p : Nat.Primes) : Continuous (phi (p := p)) :=
  continuous_map ..

lemma phi_pp (p : Nat.Primes) (j : ℤ) : phi (pp p j : Disc p) = pp p j := by
  rw [← algebraMap_zpow, AlgHom.commutes]

def Mon.frob (M : Mon p) : Mon p :=
  ⟨M.n, M.a ^ (p : ℕ), pow_ne_zero _ M.ne⟩

lemma phi_eval (M : Mon p) : phi M.eval = M.frob.eval := by
  rw [Mon.eval, map_mul, phi_pp, phi_ainf, AInf.phi_teich, TiltInt.phi_apply]
  rfl

lemma Mon.v_frob (M : Mon p) : M.frob.v = (p : ℕ) • M.v := by
  rw [← WithTop.coe_eq_coe, ← valp, WithTop.coe_nsmul, ← valp]
  exact Tilt.v.map_pow _ _

lemma Mon.wt_frob_eq {M N : Mon p} (h : M.wt = N.wt) :
    M.frob.wt = N.frob.wt := by
  have hv := congrArg tail h
  rw [tail_wt, tail_wt] at hv
  unfold wt
  rw [v_frob, v_frob, hv,
    show M.frob.n = N.frob.n from M.n_eq_of_wt N h]

lemma gauss_phi_le {x : Disc p} {M : Mon p} (hx : Initial x M) :
    gauss (phi x) ≤ M.frob.wt := by
  obtain ⟨n,hn⟩ := exists_nat_scale_gt (max M.wt M.frob.wt)
  obtain ⟨s,hs,h⟩ := expand x (scale n)
  obtain ⟨N,hN,hN'⟩ := initial_some (f := id) h hs (by
    rw [hx.mem_iff]; exact (lt_of_le_of_lt (le_max_left ..) hn).not_ge)
  have hNw : N.frob.wt = M.frob.wt := Mon.wt_frob_eq (hN'.unique hx)
  have hφ : phi x - ∑ i ∈ s, i.frob.eval ∈ band p (scale n) := by
    simp only [← phi_eval, ← map_sum, ← map_sub, scale_nat]
    exact (norm_phi _).trans ((scale_nat ..).mp h)
  obtain ⟨K,hK,hmin⟩ := s.exists_min_image (fun i => i.frob.wt) ⟨N,hN⟩
  have hle : K.frob.wt ≤ M.frob.wt := hNw ▸ hmin N hN
  have hi := initial_of_expansion (f := Mon.frob) hφ hs hK hmin
    (lt_of_le_of_lt (hle.trans (le_max_right ..)) hn)
  rw [hi.gauss_eq]
  exact WithTop.coe_le_coe.mpr hle

lemma phi_injective (p : Nat.Primes) : Function.Injective (phi (p := p)) := by
  refine (injective_iff_map_eq_zero phi).mpr fun x h => ?_
  by_contra hx
  obtain ⟨M,hM⟩ := exists_initial hx
  have := gauss_phi_le hM
  rw [h, AddValuation.map_zero] at this
  exact (WithTop.coe_lt_top _).not_ge this

end Disc

namespace ACris

open IsLocalRing

private lemma res_char (p : Nat.Primes) : CharP (ResidueField (ACris p)) p := by
  rw [CharP.charP_iff_prime_eq_zero p.2, ← map_natCast (residue (ACris p)), residue_eq_zero_iff]
  exact fun hu => one_ne_zero (adic_zero (p : ACris p) fun n => (hu.pow n).dvd)

lemma fixed_mod {x : ACris p} (hx : phi x = x) :
    (p : ACris p) ∣ x - x ^ (p : ℕ) := by
  have hp : LiftPhi (phi (p := p)).toRingHom := phi_ainf
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hx] using hp.mod x

lemma fixed_small {x : ACris p} (hx : phi x = x) (hr : residue _ x = 0) :
    (p : ACris p) ∣ x := by
  obtain ⟨n,hn⟩ : ∃ n, (p : ℕ) = n+1 := Nat.exists_eq_succ_of_ne_zero p.2.ne_zero
  have hu : IsUnit (1-x^n) := by
    apply (isUnit_map_iff (residue _) _).mp
    rw [map_sub, map_one, map_pow, hr, zero_pow (by have := p.2.one_lt; omega), sub_zero]
    exact isUnit_one
  rw [← hu.dvd_mul_left, sub_mul, one_mul, ← pow_succ, ← hn]
  exact fixed_mod hx

lemma fixed_digit {x : ACris p} (hx : phi x = x) :
    ∃ n : ℕ, (p : ACris p) ∣ x - n := by
  have := res_char p
  let f := ZMod.castHom (m := p) (n := p) (dvd_refl _) (ResidueField (ACris p))
  have hr : residue _ x ∈ f.fieldRange := by
    apply bot_le (a := f.fieldRange)
    rw [Subfield.mem_bot_iff_pow_eq_self _ p]
    have h := map_dvd (residue _) (fixed_mod hx)
    rwa [map_natCast, CharP.cast_eq_zero, zero_dvd_iff, map_sub, map_pow,
      sub_eq_zero, eq_comm] at h
  obtain ⟨a,ha⟩ := hr
  refine ⟨a.val, fixed_small (by rw [map_sub, hx, map_natCast]) ?_⟩
  rw [map_sub, ← ha, map_natCast, ← map_natCast f, ZMod.natCast_zmod_val, sub_self]

lemma fixed_approx {x : ACris p} (hx : phi x = x) (n : ℕ) :
    ∃ a : ℕ, (p : ACris p)^n ∣ x - a := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b,y,h⟩ := fixed_digit hx
    have hy : phi y = y := by
      have hh := congrArg phi h
      rw [map_sub, hx, map_natCast, h, map_mul, map_natCast] at hh
      exact (regular_p p).left hh.symm
    obtain ⟨a,ha⟩ := ih hy
    refine ⟨b+p*a,?_⟩
    rw [Nat.cast_add, Nat.cast_mul, ← sub_sub, h, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ ha

theorem fixed {x : ACris p} (hx : phi x = x) : ∃ c : ℤ_[p], algebraMap _ _ c = x := by
  have hc : Continuous (algebraMap ℤ_[p] (Disc p)) := by
    rw [IsScalarTower.algebraMap_eq _ ℚ_[p]]
    exact (continuous_algebraMap ..).comp (continuous_algebraMap ..)
  have hm : algebraMap _ (Disc p) x ∈ Set.range (algebraMap ℤ_[p] (Disc p)) := by
    rw [← (isCompact_range hc).isClosed.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := ((tendsto_rad_natCast p).eventually (gt_mem_nhds hε)).exists
    obtain ⟨a,y,h⟩ := fixed_approx hx n
    refine ⟨_,⟨a,rfl⟩, lt_of_le_of_lt ?_ hn⟩
    rw [dist_eq_norm, InvertP.norm_le_rad]
    exact ⟨algebraMap _ _ y, by
      rw [map_natCast, ← map_natCast (algebraMap (ACris p) _), ← map_sub, h, map_mul,
        map_pow, map_natCast, InvertP.pp_natCast, ← IsScalarTower.algebraMap_apply]⟩
  obtain ⟨c,hc⟩ := hm
  exact ⟨c, FaithfulSMul.algebraMap_injective _ (Disc p)
    (by rw [← IsScalarTower.algebraMap_apply, hc])⟩

end ACris

namespace Disc

open InvertP

theorem fixed {x : Disc p} (hx : phi x = x) : ∃ c : ℚ_[p], algebraMap _ _ c = x := by
  obtain ⟨n,y,h⟩ := clear p x
  let z := DiscInt.phi y
  have he : algebraMap _ (Disc p) z = (p : Disc p)^n * x := by
    unfold z
    rw [← phi_discInt, ← h, map_mul, hx, map_pow, map_natCast]
  have hz : ACris.phi z = z :=
    FaithfulSMul.algebraMap_injective _ (Disc p) (by
      rw [← phi_acris, he, map_mul, hx, map_pow, map_natCast])
  obtain ⟨c,hc⟩ := ACris.fixed hz
  refine ⟨(p : ℚ_[p]) ^ (-(n : ℤ)) * algebraMap _ _ c, ?_⟩
  rw [map_mul, algebraMap_zpow, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply _ (ACris p), hc, he, ← pp_natCast, pp_neg_mul_cancel]

end Disc

namespace BDR

lemma phi_pow {x : BDR p} (hx : x ∈ st p) (n : ℕ) : phi (x^n) = phi x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, phi_mul ((st p).pow_mem hx n) hx, ih, pow_succ]

lemma phi_lift_disc {x : BDR p} (hx : x ∈ cris p) :
    ∃ (n : ℕ) (y : Disc p),
      algebraMap _ _ y = x * t p ^ n ∧
      algebraMap _ _ (Disc.phi y) = phi x * (p * t p) ^ n := by
  obtain ⟨n,hn⟩ := (mem_cris _).mp hx
  obtain ⟨a,ha⟩ := (mem_acris_iff ..).mp hn
  refine ⟨n,algebraMap _ _ a, by rw [← IsScalarTower.algebraMap_apply, ha], ?_⟩
  rw [Disc.phi_acris, ← IsScalarTower.algebraMap_apply, ACris.algebraMap_phi, ha,
      phi_mul (cris_le_st p hx) ((st p).pow_mem (t_mem_st p) _), phi_pow (t_mem_st p), phi_t]

lemma eq_zero_of_phi_cris {x : BDR p} (hx : x ∈ cris p) (h : phi x = 0) :
    x = 0 := by
  obtain ⟨n,y,hy,hφ⟩ := phi_lift_disc hx
  rw [h, zero_mul, map_eq_zero_iff _ (Disc.inj p), map_eq_zero_iff _ (Disc.phi_injective p)] at hφ
  rw [hφ, map_zero] at hy
  exact (mul_eq_zero.mp hy.symm).resolve_right (pow_ne_zero _ (t_ne_zero p))

lemma phi_injOn_cris (p : Nat.Primes) : Set.InjOn phi (cris p : Set (BDR p)) :=
  fun _ hx _ hy h => sub_eq_zero.mp (eq_zero_of_phi_cris ((cris p).sub_mem hx hy)
    (by rw [map_sub, h, sub_self]))

end BDR

lemma BCris.phi_injective (p : Nat.Primes) : Function.Injective (phi (p := p)) :=
  fun x y h => inj p (BDR.phi_injOn_cris p (mem p x) (mem p y)
    (by rw [← algebraMap_phi, ← algebraMap_phi, h]))

lemma Cris.phi_injective (K : Base p) (V : CRep ℚ_[p] (GalAbs K)) :
    Function.Injective (phi K V) := by
  intro x y h
  refine D.ext (Periods.ext fun l => BDR.phi_injOn_cris p (x.property.2 l) (y.property.2 l) ?_)
  change (phi K V x).val l = (phi K V y).val l
  rw [h]

lemma Cris.bijective_phi_of_finite (K : Base p) (V : CRep ℚ_[p] (GalAbs K))
    (h : Module.Finite ℚ_[p] (Cris K V)) : Function.Bijective (phi K V) :=
  ⟨phi_injective K V, LinearMap.injective_iff_surjective.mp (phi_injective K V)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
