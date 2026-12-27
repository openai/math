module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Signs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GaleTwo.Two
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Windy

/-!
# Positive shifts and Frobenius
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge

open Module Polynomial GaleTwo

variable {p ℓ : Nat.Primes}

private lemma card_one (d : ℤ) (hd : 0 < d) : 1 < (p : ℚ)^d :=
  one_lt_zpow₀ (by exact_mod_cast p.prop.one_lt) hd

lemma windy_signLine (χ : Gp p →ₜ* ℤ) {n : ℤ} (hn : 0 < n) :
    Windy (fun ℓ => (signLine p χ ℓ).tateTwist ℓ n) := by
  let Q (d : ℤ) (z : ℤ) : ℚ[X] := X - C ((p : ℚ) ^ (n*d) * z)
  let P (w : WeilP p) := Q w.deg (χ w.gal)
  have hu (w : WeilP p) : χ w.gal = 1 ∨ χ w.gal = -1 :=
    Int.isUnit_iff.mp ((Group.isUnit _).map χ)
  have h : OffOne P := by
    constructor
    · intro w hw
      have hd : 1 < (p : ℚ) ^ (n*w.deg) := card_one _ (mul_pos hn hw)
      unfold P Q
      rw [eval_sub,eval_X,eval_C]
      rcases hu w with h|h <;> rw [h] <;> push_cast <;> linarith
    · intro d _
      apply ((Set.finite_singleton (Q d (-1))).insert (Q d 1)).subset
      rintro _ ⟨w,rfl,rfl⟩
      exact (hu w).imp (congrArg (Q _)) (congrArg (Q _))
  refine AwaySpectrum.windy ⟨h,fun w ℓ hne => ?_⟩ ((signLine_pcris ..).twist _) (fun w => ?_)
  · have e : ((signLine p χ ℓ).tateTwist ℓ n).ρ w.gal =
        ((p : ℚ_[ℓ]) ^ (n*w.deg) * (χ w.gal : ℚ_[ℓ])) • 1 :=
      LinearMap.ext (signLine_twist_ρ χ hne n w)
    rw [e,P6.SampleSeed.charpoly_scalar (show finrank ℚ_[ℓ] _ = 1 from finrank_self _)]
    simp [P, Q]
  · have e : Air.weil p ((signLine p χ p).tateTwist p n) w =
        ((p : Snow p) ^ (n*w.deg) * (χ w.gal : Snow p)) • 1 :=
      LinearMap.ext (Air.weil_signTwist p χ w n)
    rw [e,P6.SampleSeed.charpoly_scalar (signLine_twist_dim ..)]
    simp [P, Q]

namespace High

/-- Characteristic polynomial after scaling by c; elliptic case. -/
def two (q c a : ℚ) : ℚ[X] :=
  X ^ 2 - C (c * a) * X + C (c ^ 2 * q)

variable {q c a : ℚ}

lemma two_pos (hq : 1 < q) (hc : 1 < c) (ha : a ≤ q + 1) : (two q c a).eval 1 ≠ 0 := by
  rw [two, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_C]
  apply ne_of_gt
  have h₁ : 0 < c := lt_trans zero_lt_one hc
  have h₂ : c < c * q := by simpa using mul_lt_mul_of_pos_left hq h₁
  nlinarith [mul_le_mul_of_nonneg_left ha h₁.le,
    mul_pos (sub_pos.mpr hc) (sub_pos.mpr (lt_trans hc h₂))]

section

variable {k : Type*} [Field k] [CharZero k]
  {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

lemma two_eq (M : End k V) (h : finrank k V = 2)
    (ht : LinearMap.trace _ _ M = a) (hd : LinearMap.det M = q) (c : ℚ) :
    ((c : k) • M).charpoly = (two q c a).map (algebraMap ℚ k) := by
  rw [charpoly_two _ h, LinearMap.det_smul, map_smul, hd, ht, h, smul_eq_mul]
  simp [two]

end

lemma offOne {n : ℤ} (hn : 0 < n) (a : WeilP p → ℚ)
    (ha : ∀ w : WeilP p, 0 < w.deg →
      (∃ b : ℤ, (b : ℚ) = a w) ∧ (a w)^2 ≤ 4 * (p : ℚ)^w.deg) :
    OffOne (fun w => two ((p : ℚ)^w.deg) ((p : ℚ)^(n*w.deg)) (a w)) := by
  have bd (w : WeilP p) (hd : 0 < w.deg) : |a w| ≤ (p : ℚ)^w.deg + 1 := by
    rw [abs_le]
    constructor <;>
      nlinarith [(ha w hd).2, sq_nonneg (a w - 2), sq_nonneg (a w + 2)]
  refine ⟨fun w hd => two_pos (card_one _ hd) (card_one _ (mul_pos hn hd))
    (abs_le.mp (bd w hd)).2, fun d hd => ?_⟩
  obtain ⟨b,hb⟩ := exists_int_gt ((p : ℚ)^d + 1)
  apply ((Set.finite_Icc (-b) b).image
    (fun x : ℤ => two ((p : ℚ)^d) ((p : ℚ)^(n*d)) x)).subset
  rintro _ ⟨w,rfl,rfl⟩
  obtain ⟨x,hx⟩ := (ha w hd).1
  refine ⟨x, ?_, congrArg _ hx⟩
  have h := (bd w hd).trans hb.le
  rw [← hx] at h
  exact abs_le.mp (by exact_mod_cast h)

end High

variable {n : ℤ}

lemma windy_both (χ : Gp p →ₜ* ℤ) (hn : 0 ≤ n) :
    Windy (fun ℓ => ((signLine p χ ℓ).tateTwist ℓ 1).tateTwist ℓ n) :=
  (windy_signLine χ (add_pos_of_pos_of_nonneg zero_lt_one hn)).iso
    (fun ℓ => (CRep.tateTwistIso ℓ _ 1 n _ rfl).symm)

variable {V : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ] (Gp p)}
    [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (V ℓ)]
    [∀ ℓ : Nat.Primes, IsModuleTopology ℚ_[ℓ] (V ℓ)]

lemma EllKit.windy (h : EllKit p V) (hn : 0 < n) :
    Windy (fun ℓ => (V ℓ).tateTwist ℓ n) := by
  rcases h.cases with g|⟨χ,t⟩
  · choose a ht ha hb using g.trace
    refine AwaySpectrum.windy ⟨High.offOne hn a hb, fun w ℓ hne => ?_⟩
      (g.pcris.twist n) (fun w => ?_)
    · have hd : LinearMap.det ((V ℓ).ρ w.gal) = (((p : ℚ)^w.deg : ℚ) : ℚ_[ℓ]) := by
        simp [h.det,tateChar_weil hne]
      refine Eq.trans ?_ (High.two_eq _ (h.dim ℓ) (ha w ℓ hne) hd _)
      congr 1
      push_cast
      ext x : 1
      rw [CRep.tateTwist_ρ, tateChar_weil hne]
      rfl
    · have hd : LinearMap.det (Air.weil p (V p) w) = (((p : ℚ)^w.deg : ℚ) : Snow p) := by
        simp [g.det]
      refine Eq.trans ?_ (High.two_eq _ (by rw [g.pcris.finrank_eq, h.dim]) (ht w) hd _)
      rw [← (Air.twist p (V p) n).charpoly_conj]
      congr 1
      push_cast
      ext x : 1
      obtain ⟨x,rfl⟩ := (Air.twist p (V p) n).surjective x
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, Air.weil_twist]
      exact (map_smul (Air.twist ..) _ _).symm
  · choose i s hi e hs _ using t.seq
    exact Windy.extension (fun ℓ => (i ℓ).tateTwist ℓ n) (fun ℓ => (s ℓ).tateTwist ℓ n)
      hi e hs (windy_both χ hn.le) (windy_signLine χ hn)

end BSD.Common.Hodge

namespace BSD.P6.SampleSeed

open Common Hodge

variable (Y : SampleSeed) (n : ℕ) {p ℓ : Nat.Primes}

/-- In the full positive range there is wind at every prime. -/
lemma windy (hm : Y.major (n+1)) (p : Nat.Primes) :
    Windy (fun ℓ => ((Y.obj n).atPrime p ℓ).V) := by
  refine Windy.iso ?_ (fun ℓ => (Y.coeff.shiftIso n p ℓ).symm)
  rcases Y.signed_or_ell p with ⟨χ,h⟩|⟨E,rfl⟩
  · refine (windy_both χ (Int.natCast_nonneg n)).iso (fun ℓ => ?_)
    let e := (h.iso ℓ).symm
    exact ⟨e.hom.tateTwist ℓ n, e.inv.tateTwist ℓ n,
      congrArg (CRep.Hom.tateTwist ℓ n) e.hom_inv_id,
      congrArg (CRep.Hom.tateTwist ℓ n) e.inv_hom_id⟩
  · have k : EllKit p (fun ℓ => ((ell E).coeff.atPrime p ℓ).V) := E.ellKit p
    change 2 ≤ n + 1 at hm
    exact k.windy (by omega)

open Filter

private lemma det_one_sub (A : P4.Coeff) {ℓ : Nat.Primes} (g : Gp p) :
    algebraMap ℤ_[ℓ] ℚ_[ℓ] (1 - (A.atPrime p ℓ).act g).det =
      LinearMap.det (1 - (A.atPrime p ℓ).V.ρ g) := by
  let f := algebraMap ℤ_[ℓ] ℚ_[ℓ]
  rw [f.map_det, map_sub, map_one, ← LinearMap.det_toLin', map_sub, Matrix.toLin'_one]
  rfl

/-- Wind even on the lattice, for almost all coefficient primes at
each fixed positive residue degree. -/
lemma residual_all (hm : Y.major (n+1)) (p : Nat.Primes) (d : ℤ) (hd : 0 < d) :
    ∀ᶠ ℓ in cofinite, ∀ w : WeilP p, w.deg = d →
      IsUnit (1 - ((Y.obj n).atPrime p ℓ).act w.gal) := by
  obtain ⟨P,s⟩ := (Y.windy n hm p).spectrum
  have hn : ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ Q ∈ P '' {w | w.deg = d},
      ‖algebraMap ℚ ℚ_[ℓ] (Q.eval 1)‖ = 1 := by
    apply (eventually_all_finite (s.finite d hd)).mpr
    rintro _ ⟨w,rfl,rfl⟩
    exact FPlace.eventually_norm_eq_one (s.ne w hd)
  filter_upwards [hn, eventually_cofinite_ne p] with ℓ hℓ hne w rfl
  rw [Matrix.isUnit_iff_isUnit_det, PadicInt.isUnit_iff]
  change ‖algebraMap ℤ_[ℓ] ℚ_[ℓ] _‖ = _
  rw [det_one_sub, det_one_sub_of_charpoly (s.away w ℓ hne)]
  exact hℓ _ ⟨w,rfl,rfl⟩

lemma dual_of_no_coinv (K : Base p)
    (c : ∀ l : ((Y.obj n).atPrime p ℓ).V →ₗ[ℚ_[ℓ]] ℚ_[ℓ],
      (∀ g y, l (((Y.obj n).atPrime p ℓ).V.ρ (K.iota g) y) = l y) → l = 0) :
    Subsingleton ((((Y.obj (n+1)).atPrime p ℓ).V.tateDual ℓ).res K.iota).ρ.invariants := by
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  generalize x - y = z
  obtain ⟨x,h⟩ := z
  refine Subtype.ext (c x fun g y => ?_)
  let U := ((Y.obj n).atPrime p ℓ).V
  let V := ((Y.obj (n+1)).atPrime p ℓ).V
  apply mul_left_cancel₀ (isUnit_tateChar ℚ_[p] ℓ ℚ_[ℓ] 1 (K.iota g)).ne_zero
  have e : V.ρ (K.iota g) y = tateChar ℚ_[p] ℓ ℚ_[ℓ] 1 (K.iota g) • U.ρ (K.iota g) y :=
    (Y.obj n).shift_tate 1 p ℓ (K.iota g) y
  have hx : (V.tateDual ℓ).ρ (K.iota g) x = x := h g
  have hxy := V.tateDual_ρ_apply ℓ (K.iota g) x y
  rw [hx, e, map_smul, smul_eq_mul] at hxy
  exact hxy

lemma dual_local (hm : Y.major (n+1)) (K : Base p) :
    Subsingleton ((((Y.obj (n+1)).atPrime p ℓ).V.tateDual ℓ).res K.iota).ρ.invariants :=
  Y.dual_of_no_coinv n K ((Y.windy n hm p).no_coinv K)

open Module Polynomial

lemma major_succ {n : ℕ} (hm : 0 < n) : Y.major (n+1) := by
  cases Y <;> simp only [major] at * <;> omega

lemma wind_inverse (n : ℕ) (hm : 0 < n) (w : WeilP p) (hd : 0 < w.deg)
    (hne : ℓ ≠ p) :
    ∃ P : ℚ[X], P.eval 1 ≠ 0 ∧
      aeval (((Y.obj n).atPrime p ℓ).V.ρ w.gal⁻¹) (P.map (algebraMap ℚ ℚ_[ℓ])) = 0 :=
  (Y.windy n (Y.major_succ hm) p).inverse w hd hne

lemma dual_of_surj (n : ℕ) (g : Gp p)
    (surj : Function.Surjective (1 - ((Y.obj n).atPrime p ℓ).V.ρ g : End ℚ_[ℓ] _)) :
    Subsingleton (((Y.obj (n+1)).atPrime p ℓ).V.tateDual ℓ).ρ.invariants :=
  Y.dual_of_no_coinv n (base p) (fun _ h => no_coinv_of_surjective _ g surj _ (h g))

end BSD.P6.SampleSeed

end OAI.NumberTheory.BirchSwinnertonDyer
