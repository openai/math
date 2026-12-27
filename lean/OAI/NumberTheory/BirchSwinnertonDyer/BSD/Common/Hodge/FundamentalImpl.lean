module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DiscPhi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil

/-!
# Kernel of the fundamental exact sequence

Here is a proof via Gauss valuation at a single radius.

Let S be our ring `Disc`, i.e., the p-completed outer envelope
with p inverted. We have A_cris ⊂ S ⊂ B_dR^+, and S has φ.
At its legs (evaluations via θφⁿ), kernels are generated
by the corresponding ξ's, by approximation (principal ideals are closed).

If an element vanishes at all legs it's divisible by t.
Indeed to get divisibility by d(−n+1), by the n-th leg,
it suffices to have divisibility by d(−n). Hence after multiplying
by d(−N) for arbitrarily large N we have divisibility by d(−1);
by the Gauss division lemma this means actual divisibility.
This implies divisibility by d(1), associate of t.

Now if x is regular and Frobenius-fixed in B_cris,
take tⁿx in S; it's φ-eigen (we use that φ on S restricts
to the crystalline Frobenius on A_cris).
Can reduce n→n−1 for n>0 by observing tⁿx vanishes at all legs.
Conclude by the computation of the φ-fixed points of S.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable {p : Nat.Primes}

namespace Disc

open BDR

def θ : Disc p →+* Cp p where
  toFun x := residue (algebraMap _ (BDR p) x)
  map_zero' := by rw [map_zero, map_zero]
  map_one' := by rw [map_one, residue_one]
  map_add' x y := by rw [map_add, map_add]
  map_mul' x y := by rw [map_mul, residue_mul (Disc.mem_plus p x) (Disc.mem_plus p y)]

lemma θ_apply (x : Disc p) : θ x = residue (algebraMap _ (BDR p) x) := rfl

lemma θ_ainf (a : AInf p) :
    θ (algebraMap _ (Disc p) a) = (AInf.θ a).val := by
  rw [θ_apply, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply _ (BDRPlus p),
    residue_plus, BDRPlus.θ_ainf]

variable {x : Disc p}

lemma θ_bound (hx : ‖x‖ ≤ 1) : ‖θ x‖ ≤ 1 := by
  have he : θ x = Jet.θ (jet 1 (algebraMap _ _ x)) := by
    obtain ⟨y,hy⟩ := (BDR.mem_plus ..).mp (Disc.mem_plus p x)
    rw [θ_apply, ← hy, residue_plus, jet_algebraMap, Jet.θ_algebraMap]
  rw [he]
  refine (Jet.norm_θ_le _).trans ?_
  obtain ⟨a,rfl⟩ := (InvertP.norm_le_one _).mp hx
  rw [← IsScalarTower.algebraMap_apply]
  exact (outer.norm_jet_wide ((DiscInt.isEnv p).wide a) 1).trans
    (by rw [show outer.e _ = 0 from rfl, pow_zero, inv_one])

def leg : ℕ → Disc p →+* Cp p
  | 0 => θ
  | n+1 => (leg n).comp Disc.phi.toRingHom

lemma leg_succ (n : ℕ) (x : Disc p) : leg (n+1) x = leg n (Disc.phi x) := by
  rw [leg]; rfl

lemma leg_bound (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖leg n x‖ ≤ 1 := by
  induction n generalizing x with
  | zero => rw [leg]; exact θ_bound hx
  | succ n ih => rw [leg_succ]; exact ih ((norm_phi x).trans hx)

lemma leg_ainf (n : ℕ) (a : AInf p) :
    leg n (algebraMap _ (Disc p) a) = (AInf.leg (-n) a).val := by
  induction n generalizing a with
  | zero =>
    rw [leg, θ_ainf, AInf.leg_apply, neg_neg, zpow_natCast, pow_zero]; rfl
  | succ n ih =>
    rw [leg_succ, Disc.phi_ainf, ih, AInf.leg_apply, AInf.leg_apply, neg_neg, neg_neg,
      zpow_natCast, zpow_natCast, pow_succ]; rfl

lemma leg_ainf_eq_zero (n : ℕ) (a : AInf p) :
    leg n (algebraMap _ (Disc p) a) = 0 ↔ AInf.xi p (-n) ∣ a := by
  rw [leg_ainf, ← AInf.leg_eq_zero]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

private lemma Rational.leg_dvd (hx : Rational x) {n : ℕ} (h : leg n x = 0) :
    algebraMap _ _ (AInf.xi p (-n)) ∣ x := by
  obtain ⟨m,a,ha⟩ := hx.clear
  have hd : AInf.xi p (-n) ∣ a := by rw [← leg_ainf_eq_zero, ← ha, map_mul, h, mul_zero]
  rw [← ((InvertP.isUnit_p p (DiscInt p)).pow m).dvd_mul_left, ha]
  exact map_dvd _ hd

lemma leg_dvd {n : ℕ} (h : leg n x = 0) : algebraMap _ _ (AInf.xi p (-n)) ∣ x := by
  apply mem_of_closed (isClosed_dvd _)
  intro g
  obtain ⟨m,hm⟩ := exists_nat_scale_gt g
  obtain ⟨y,hy,hb⟩ := approx x m
  obtain ⟨z,hz⟩ := (InvertP.norm_le_rad (x-y) _).mp hb
  let z' := algebraMap _ (Disc p) z
  obtain ⟨a,ha⟩ := AInf.leg_surjective p (-n)
    ⟨leg n z', leg_bound (InvertP.norm_algebraMap_le p z) n⟩
  let e := InvertP.pp p m * algebraMap _ (Disc p) a
  have he : leg n e = leg n (x-y) := by
    rw [hz]
    unfold e
    rw [map_mul, leg_ainf, ha, map_mul]
  refine ⟨y+e, (hy.add ((Rational.pp p _).mul (Rational.ainf a))).leg_dvd ?_,
    band_anti p hm.le ?_⟩
  · change leg n (y+e) = 0
    rw [map_add, he, map_sub, add_sub_cancel, h]
  · rw [← sub_sub]
    apply (band p _).sub_mem ((scale_nat ..).mpr hb)
    simpa using ((Raw.ainf a).pp_mul (m : ℤ)).mem

private def D (p : Nat.Primes) (n : ℕ) := AInf.d p (-n+1)

private lemma D_next (p : Nat.Primes) (n : ℕ) : D p (n+1) = AInf.d p (-n) := by
  rw [D, show -((n+1 : ℕ) : ℤ)+1 = -n by omega]

private lemma climb (hx : ∀ n, leg n x = 0)
    {m : ℕ} (hm : algebraMap _ _ (D p m) ∣ x) {k : ℕ} (hk : k ≤ m) :
    algebraMap _ _ (D p k) ∣ x := by
  induction hk using Nat.decreasingInduction with
  | self => exact hm
  | of_succ k _ ih =>
    rw [D_next] at ih
    obtain ⟨y,rfl⟩ := ih
    rw [D, ← AInf.d_mul_xi, map_mul]
    apply mul_dvd_mul_left
    apply leg_dvd
    specialize hx k
    rw [map_mul, mul_eq_zero, leg_ainf_eq_zero, AInf.xi_dvd_d] at hx
    exact hx.resolve_left (lt_irrefl _)

open Filter Topology

private lemma small_D (p : Nat.Primes) (k : ℕ) {ε : ℝ} (h : 0 < ε) :
    ∃ m ≥ k, ∃ r : ℝ, Tilt.v (AInf.red (D p m)).val = r ∧ r < ε := by
  have hp : (1 : ℝ) < p := by exact_mod_cast p.2.one_lt
  have ht : Tendsto (fun n : ℕ => (p : ℝ)⁻¹ ^ n / (p-1)) atTop (𝓝 0) := by
    have h' : 0 < (p : ℝ) := one_pos.trans hp
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr h'.le) (inv_lt_one_of_one_lt₀ hp)).div_const ((p : ℝ)-1)
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop k).and (ht.eventually (gt_mem_nhds h))).exists
  refine ⟨n+1,le_trans hn (Nat.le_succ n),_,?_,h⟩
  rw [D_next, AInf.valp_red_d, zpow_neg, zpow_natCast, ← inv_pow]

def t (p : Nat.Primes) : Disc p := algebraMap _ _ (ACris.t p)

lemma t_bdr (p : Nat.Primes) : algebraMap _ _ (Disc.t p) = BDR.t p := by
  rw [Disc.t, ← IsScalarTower.algebraMap_apply, ACris.algebraMap_t]

lemma t_ne_zero (p : Nat.Primes) : Disc.t p ≠ 0 := by
  intro he
  exact BDR.t_ne_zero p (by rw [← t_bdr, he, map_zero])

lemma t_dvd (hx : ∀ n, leg n x = 0) : Disc.t p ∣ x := by
  have hd : Disc.t p ∣ algebraMap _ _ (D p 0) := by
    rw [Disc.t, IsScalarTower.algebraMap_apply (AInf p) (ACris p), D,
        Nat.cast_zero, neg_zero, zero_add]
    exact map_dvd _ (ACris.t_associated_d p).dvd
  obtain ⟨m,hm,r,hr,hr'⟩ := small_D p 0 one_pos
  apply hd.trans
  refine climb hx (dvd_of_almost hr hr' ?_) hm
  intro ε hε
  obtain ⟨n,hn,s,hs,hs'⟩ := small_D p m hε
  exact ⟨_,_,hs,hs',climb (fun k => by rw [map_mul, hx, zero_mul]) (dvd_mul_left ..) hn⟩

lemma phi_t (p : Nat.Primes) : Disc.phi (Disc.t p) = p * Disc.t p := by
  apply inj p
  rw [map_mul, map_natCast, t_bdr, Disc.t, phi_acris, ← IsScalarTower.algebraMap_apply,
      ACris.algebraMap_phi, ACris.algebraMap_t, BDR.phi_t]

lemma t_dvd_of_eigen {c : Disc p} (hx : Disc.phi x = c * x) (hx₀ : θ x = 0) :
    Disc.t p ∣ x := by
  apply t_dvd
  intro n
  induction n with
  | zero => rw [leg]; exact hx₀
  | succ n ih => rw [leg_succ, hx, map_mul, ih, mul_zero]

end Disc

namespace BDR

private lemma strip {x : BDR p} (hx : x ∈ plus p)
    {n : ℕ} {y : Disc p} (hy : algebraMap _ _ y = x * t p ^ n)
    (he : Disc.phi y = p ^ n * y) : ∃ c : ℚ_[p], algebraMap _ _ c = x := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, one_mul] at he
    rw [pow_zero, mul_one] at hy
    obtain ⟨c,rfl⟩ := Disc.fixed he
    exact ⟨c, (IsScalarTower.algebraMap_apply _ (Disc p) _ _).trans hy⟩
  | succ n ih =>
    have hθ : Disc.θ y = 0 := by
      rw [Disc.θ_apply, hy]
      apply residue_eq_zero
      have ht := mul_mem_fil ((mem_fil_zero x).mpr hx) (t_zpow_mem_fil p (n+1 : ℕ))
      rw [zpow_natCast] at ht
      exact fil_anti p (by omega) ht
    obtain ⟨z,rfl⟩ := Disc.t_dvd_of_eigen he hθ
    refine ih (y := z) ?_ ?_
    · rw [map_mul, Disc.t_bdr, pow_succ', mul_left_comm x] at hy
      exact mul_left_cancel₀ (t_ne_zero p) hy
    · rw [map_mul, Disc.phi_t, pow_succ', mul_mul_mul_comm _ (_ ^ _)] at he
      exact mul_left_cancel₀
        (mul_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero) (Disc.t_ne_zero p)) he

lemma fundamental_inj_aux {x : BDR p} (h : x ∈ cris p) (hf : phi x = x) (hx : x ∈ plus p) :
    ∃ c : ℚ_[p], algebraMap _ _ c = x := by
  obtain ⟨n,y,hy,hφ⟩ := phi_lift_disc h
  refine strip hx hy (Disc.inj p ?_)
  rw [hφ, hf, mul_pow, mul_left_comm, map_mul, map_pow, map_natCast, hy]

end BDR
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
