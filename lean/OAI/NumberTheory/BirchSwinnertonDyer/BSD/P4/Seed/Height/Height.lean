module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Sample
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Conjugate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Refund

/-!
# Height lemma for Laurent multipliers

First simultaneous approximation at p, then clearing away from p.
The uniform house bound is obtained by the Fekete–Szegő method,
applied in translated/rescaled coordinates via 'Round'.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open P2 P3 Common.Hodge Filter
open scoped NNRat

variable {p : Nat.Primes}

namespace Height

def house (p : Nat.Primes) := Real.log (2 * (p.val:ℝ)^2)

lemma gt (p : Nat.Primes) : (1:ℝ) < p.val := by exact_mod_cast p.prop.one_lt
lemma pos (p : Nat.Primes) : (0:ℝ) < p.val := zero_lt_one.trans (gt p)

lemma house_nonneg (p) : 0 ≤ house p :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (gt p).le))

open Pole

def beam (p : Nat.Primes) := house p • H

lemma beam_nonneg (p) : 0 ≤ beam p := smul_nonneg (house_nonneg p) H_nonneg

def err (p : Nat.Primes) := (p.val : ℝ)⁻¹ ^ 2


lemma small (p) : err p ≤ (p.val : ℝ)⁻¹ :=
  (sq _).trans_le (mul_le_of_le_one_left (inv_pos.mpr (pos p)).le
    (inv_le_one_of_one_le₀ (gt p).le))

lemma norm_sq : ‖(p.val : Cp p)^2‖ = err p := by
  rw [norm_pow,← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap', Padic.norm_p]
  rfl

lemma off {x : AbsPlace} (h : ¬x.IsArch) (ne : x.base ≠ .finite p) :
    x.abs p.val = 1 := by
  have a := growth_inl p.val x
  simp only [growth_prime,smul_apply,sub_apply,H_inl,ite_eq_right h,atBase_inl,ite_eq_right ne,
    sub_self,mul_zero] at a
  rw [← Real.exp_log (x.abs.pos (by exact_mod_cast p.prop.ne_zero)), ← a, Real.exp_zero]

lemma here (w : PhasePlace p) : ¬w.val.IsArch := by
  rw [AbsPlace.IsArch,w.2]
  exact nofun

lemma whole {a : Qbar} (h : IsIntegral ℤ a) (w : PhasePlace p) : ‖w.read a‖ ≤ 1 :=
  (w.norm_read _).trans_le (AbsPlace.abs_le_one (here w) h)


lemma clear {a : Qbar} (ha : ∀ w : PhasePlace p, ‖w.read a‖ ≤ 1) :
    ∃ m : ℕ, p.val.Coprime m ∧ IsIntegral ℤ (m * a) := by
  have alg : IsAlgebraic ℤ a := by
    let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
    exact (IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨n,hn,h⟩ := alg.exists_integral_multiple
  obtain ⟨i,m,c,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n.natAbs)
    (by simpa) p.val p.prop.ne_one
  refine ⟨m,p.prop.coprime_iff_not_dvd.mpr c,isIntegral_of_abs_le_one fun x hx => ?_⟩
  by_cases hp : x.base = .finite p
  · rw [map_mul]
    let w : PhasePlace p := ⟨x,hp⟩
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (x.abs.nonneg _) (AbsPlace.abs_le_one hx (isIntegral_natCast (R := ℤ) _)))
      ((w.norm_read _).ge.trans (ha w))
  have en : x.abs (n.natAbs : Qbar) = x.abs n := by
    cases n <;> simp
    rw [← neg_add_rev, AbsoluteValue.map_neg]
  have b := AbsPlace.abs_le_one hx h
  rw [zsmul_eq_mul,map_mul, ← en,e,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,off hx hp,
    one_pow,one_mul,← map_mul] at b
  exact b


lemma clear_close {a : Qbar} (ha : ∀ w : PhasePlace p, ‖w.read a‖ ≤ 1) :
    ∃ b, IsIntegral ℤ b ∧ ∀ w : PhasePlace p, dist (w.read a) (w.read b) ≤ err p := by
  obtain ⟨m,h,c⟩ := clear ha
  obtain ⟨x,y,e⟩ := h.isCoprime.pow_left (m := 2)
  refine ⟨_,(isIntegral_intCast (R := ℤ) y).mul c,fun w => ?_⟩
  have e' : x * (p.val:Qbar)^2 + y * m = 1 := by exact_mod_cast e
  have d : a - y * (m*a) = (p.val:Qbar)^2 * (x*a) := by
    linear_combination -a * e'
  rw [dist_eq_norm,← map_sub,d,map_mul,map_pow,map_natCast,map_mul,norm_mul,norm_mul,
    ← norm_sq]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (whole (isIntegral_intCast (R := ℤ) _) w)).trans (ha w)


lemma round (p) {b : Qbar} (hb : IsIntegral ℤ b) :
    ∃ z, IsIntegral ℤ z ∧ growth z ≤ beam p ∧
      ∀ w : PhasePlace p, dist (w.read b) (w.read z) ≤ err p := by
  obtain ⟨y,hy,g⟩ := Common.round_algInt (b / p.val^2)
  have i := hb.sub (hy.mul ((isIntegral_natCast (R := ℤ) p.val).pow 2))
  refine ⟨_,i,Fits.growth_le ?_ (beam_nonneg p),fun w => ?_⟩
  · intro x
    rw [beam,smul_apply,H_inl]
    split
    · rename_i hx
      obtain ⟨f,h⟩ := hx.exists_complex
      have hp : (p.val:Qbar)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
      let σ := f.toRingHom
      rw [mul_one,house,Real.exp_log (by have := pos p; positivity),← h,
        ← div_mul_cancel₀ b hp, ← sub_mul,map_mul,map_sub,map_pow,map_natCast,
        norm_mul,norm_pow,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (g σ) (sq_nonneg _)
    · rw [mul_zero,Real.exp_zero]
      exact AbsPlace.abs_le_one ‹_› i
  · rw [dist_eq_norm,← map_sub,sub_sub_cancel,map_mul,map_pow,map_natCast,norm_mul, ← norm_sq]
    exact mul_le_of_le_one_left (norm_nonneg _) (whole hy w)


theorem approximate (f : PhasePlace p → Cp p) (hf : Continuous f)
    (hf' : ∀ w, ‖f w‖ ≤ 1) :
    ∃ z, PGood p z ∧ growth z ≤ beam p ∧
      ∀ w : PhasePlace p, dist (f w) (w.read z) ≤ err p := by
  obtain ⟨a,ha⟩ := exists_approx_read hf (show 0 < err p from pow_pos (inv_pos.mpr (pos p)) _)
  obtain ⟨b,hb,d⟩ := clear_close (p := p) (a := a) (fun w => by
    rw [← dist_zero_right]
    refine (IsUltrametricDist.dist_triangle_max _ (f w) _).trans (max_le ?_ ?_)
    · rw [dist_comm]
      exact (((ha w).le.trans (small p)).trans (inv_le_one_of_one_le₀ (gt p).le))
    · rw [dist_zero_right]; exact hf' w)
  obtain ⟨z,hz,g,e⟩ := round p hb
  refine ⟨z,.inl (fun w => AbsPlace.abs_le_one (here w) hz),g,fun w =>
    (IsUltrametricDist.dist_triangle_max _ (w.read a) _).trans (max_le (ha w).le
      ((IsUltrametricDist.dist_triangle_max _ (w.read b) _).trans (max_le (d w) (e w))))⟩



def smoke (p : Nat.Primes) (t : ℚ≥0) := scorch p t • atBase (.finite p)

lemma smoke_nonneg (p t) : 0 ≤ smoke p t :=
  smul_nonneg (scorch_nonneg ..) (atBase_nonneg _)

structure Scale (p : Nat.Primes) (t : ℚ≥0) where
  y : Qbar
  root : y ^ t.den = p.val ^ t.num

namespace Scale

lemma exists_one (p t) : Nonempty (Scale p t) := by
  obtain ⟨_,h⟩ := IsAlgClosed.exists_pow_nat_eq ((p.val : Qbar)^t.num) t.den_pos
  exact ⟨⟨_,h⟩⟩

variable {t : ℚ≥0} (a : Scale p t)

lemma ne : a.y ≠ 0 := by
  intro h
  have e := a.root
  rw [h,zero_pow t.den_pos.ne'] at e
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero) e.symm

lemma bound : growth a.y⁻¹ ≤ smoke p t := by
  have hp : (0:ℝ) < t.den := by exact_mod_cast t.den_pos
  have de : (t.den:ℝ) * t = t.num := by
    rw [mul_comm]; exact_mod_cast t.mul_den_eq_num
  rw [← smul_le_smul_iff_of_pos_left hp,smoke,smul_smul,scorch, ← mul_assoc,de,
    Nat.cast_smul_eq_nsmul, ← growth_pow,inv_pow,a.root,growth_inv,growth_pow,
    growth_prime,← Nat.cast_smul_eq_nsmul ℝ,smul_smul, ← smul_neg,neg_sub]
  exact smul_le_smul_of_nonneg_left (sub_le_self _ H_nonneg)
    (mul_nonneg (by positivity) (Phase.period_pos p).le)


lemma good : PGood p a.y⁻¹ := by
  refine .inr (fun w => ?_)
  rw [inv_inv,← pow_le_pow_iff_left₀ (w.val.abs.nonneg _) zero_le_one t.den_pos.ne',
    ← map_pow,a.root,map_pow,one_pow]
  exact pow_le_one₀ (w.val.abs.nonneg _) (AbsPlace.abs_le_one (here w) (isIntegral_natCast (R := ℤ) _))

lemma match_norm (w : PhasePlace p) :
    ‖w.read a.y‖ = ‖algebraMap _ (Cp p) (pPower p t)‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) t.den_pos.ne',
    ← norm_pow,← norm_pow,← map_pow,a.root,map_pow,map_natCast,
    ← map_pow, ← pPower_mul_natCast,t.mul_den_eq_num,← one_mul (t.num : ℚ≥0),
    pPower_mul_natCast,pPower_one,map_pow,map_natCast]

end Scale


variable {k : ℕ} {r : ℚ≥0}

lemma norm_leg (a : Scale p (slim p r k)) (w : PhasePlace p) :
    ‖(AInf.leg k (AInf.zPow p r) : Cp p)‖ = ‖w.read a.y‖ := by
  rw [AInf.leg_apply,AInf.phi_zpow_zPow,AInf.θ_zPow,zpow_neg,zpow_natCast,← div_eq_mul_inv]
  exact (a.match_norm w).symm


structure Label (p : Nat.Primes) (k : ℕ) (r : ℚ≥0) where
  z : Qbar
  v : Qbar
  gz : PGood p z
  gv : PGood p v
  bounded : growth z ≤ beam p
  polar : growth v ≤ smoke p (slim p r k)

def Fits (L : Label p k r) (f : PlaceForm p) : Prop :=
  ∀ w, dist (AInf.leg k (f w) : Cp p)
    ((AInf.leg k (AInf.zPow p r) : Cp p) * w.read (L.z*L.v)) ≤ err p

theorem fits (k r) (f : PlaceForm p) : ∃ L : Label p k r, Fits L f := by
  obtain ⟨a⟩ := Scale.exists_one p (slim p r k)
  let x := (AInf.leg k (AInf.zPow p r) : Cp p)
  let h (w : PhasePlace p) := x * w.read a.y⁻¹
  have n w : ‖h w‖ = 1 := by
    unfold h x
    rw [norm_mul,norm_leg a w,map_inv₀,norm_inv,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr a.ne))]
  have nz w : h w ≠ 0 := norm_ne_zero_iff.mp (by rw [n]; exact one_ne_zero)
  let g (w) := (AInf.leg k (f w) : Cp p) / h w
  have cont : Continuous g :=
    ((AInf.continuous_leg p k).comp f.continuous).subtype_val.div
      (continuous_const.mul (PhasePlace.isLocallyConstant_read _).continuous) nz
  have whole' w : ‖g w‖ ≤ 1 := by
    rw [show g w = _ / h w from rfl, norm_div,n,div_one]
    exact (AInf.leg k (f w)).prop
  obtain ⟨z,hz,b,d⟩ := approximate g cont whole'
  refine ⟨⟨_,_,hz,a.good,b,a.bound⟩,fun w => ?_⟩
  have e : (AInf.leg k (f w) : Cp p) = g w * h w := (div_mul_cancel₀ _ (nz w)).symm
  change dist _ (x * w.read (z*a.y⁻¹)) ≤ _
  rw [e,map_mul,mul_left_comm x (w.read z),dist_eq_norm,← sub_mul,norm_mul,n,mul_one,← dist_eq_norm]
  exact d w


lemma Fits.chime {L : Label p k r} {f} (h : Fits L f) (K) :
    ∀ᶠ s in Sample.fine p, Chime K k (s.take f) (s.coal r) (L.z*L.v) := by
  filter_upwards [Sample.eventually_hear _] with s hs q _
  change dist _ (_ * q.readRep _) ≤ _
  rw [← hs q, ← inv_smul_smul (s q).adjust ((s q).readRep _),Phase.adjust_readRep,
    Sample.coal,Sample.take_apply,Sample.take_apply, AInf.leg_smul, AInf.leg_smul]
  change dist (_ • (_ : Cp p)) ((_ • (_ : Cp p)) * _) ≤ _
  rw [← smul_mul',dist_smul]
  exact (h _).trans (small p)

end Height
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
