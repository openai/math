module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial.Angle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ACrisLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Path

/-!
# Characterizing by Kummer lifts
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial

open Common Hodge

variable {p : Nat.Primes} (E : EC ℚ)
-- As in P4 on [periods of formal towers](../../../Common/GS/Arc.lean).
private lemma additive_continuity
    {U : Type} [AddCommGroup U] [Module ℤ_[p] U]
    (f : U →+ ACris p) (c : ℤ_[p]) (x : U) :
    f (c • x) = c • f x := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := Ideal.span {(p : ACris p)}) inferInstance _ (fun n => ?_)
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  let i := (PadicInt.toZModPow n c).val
  have hi : (p : ℤ_[p])^n ∣ c - i := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast]
    unfold i
    rw [ZMod.natCast_zmod_val, sub_self]
  obtain ⟨d, hd⟩ := hi
  rw [sub_eq_iff_eq_add.mp hd, add_smul, map_add, Nat.cast_smul_eq_nsmul, map_nsmul,
    add_smul, Nat.cast_smul_eq_nsmul, add_sub_add_right_eq_sub,
    mul_smul, mul_smul, ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul,
    Nat.cast_smul_eq_nsmul, ← smul_sub, nsmul_eq_mul]
  exact dvd_mul_right _ _

open ACris

lemma residue_of_slice
    (x : E.boundedOver ℚ_[p]) (z : Gp p → Stem E p)
    (hz : E.IsKummerLoc p (L := ℚ_[p]) (ratPlace p).prolong x.val
      (fun σ => E.tateCofEquiv p (z σ)))
    (r : Stem E p → TiltInt p)
    (near : ∀ a, ‖(TiltInt.sharp (r a)).val - 1‖ ≤ ‖(p : Cp p)‖)
    (add : ∀ a b, r (a+b) = r a * r b)
    (gal : ∀ (g : Gp p) a, g • r a = r (spray E g a) *
      epsPow p (bracket E (z g) (spray E g a))) (a) :
    ulog p (TiltInt.sharp (r a)).val =
      E.readingOver ℚ_[p] (E.padicLogOver ℚ_[p] x) •
        shadow E (base p) (j E _ a) := by
  have pr (b) := (residue_logTeich (r b) (near b)).1
  let u := AddMonoidHom.mk' (fun b => logTeich (r b)) (by
    intro b c; rw [add, logTeich_mul (pr b) (pr c)])
  let v : Stem E p →ₗ[ℤ_[p]] ACris p := { u with map_smul' := additive_continuity u }

  rw [← (residue_logTeich (r a) (near a)).2]
  refine calibrate_pair E (base p) _ _ (kum E x z hz)
    ((IsScalarTower.toAlgHom ℤ_[p] (ACris p) (BDR p)).toLinearMap.comp v)
    (fun _ => BDR.acris_cris p (ACris.mem p _)) (fun b => ?_) (fun g b => ?_) a
  · change BDR.phi (algebraMap _ _ (logTeich (r b))) = _
    rw [← ACris.algebraMap_phi, ACris.phi_logTeich (pr b), map_mul, map_natCast]
    rfl
  · rw [bracket_hull]
    change (g : Gp p) • algebraMap _ (BDR p) (logTeich (r b)) = _
    rw [← algebraMap.smul', smul_logTeich _ (pr b), gal,
      logTeich_mul (pr _) (principal_epsPow ..), logTeich_epsPow, map_add,
      algebraMap.smul, algebraMap_t, Algebra.smul_def, mul_comm,
      IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]]
    rfl

open Filter Topology

variable {E}

def Winds (u : ℕ → Cp p) (r : TiltInt p) : Prop :=
  ∀ n, Tendsto (fun k => u (n+k) ^ (p.val ^ k)) atTop (𝓝 (Tilt.coord n r))

lemma Winds.mul {u v : ℕ → Cp p} {r s : TiltInt p} (h : Winds u r) (h' : Winds v s) :
    Winds (u*v) (r*s) := by
  intro n
  simp only [Pi.mul_apply, mul_pow, show (r*s).val = r.val * s.val by rfl, map_mul]
  exact (h n).mul (h' n)

lemma Winds.gal {u : ℕ → Cp p} {r : TiltInt p} (h : Winds u r) (g : Gp p) :
    Winds (fun n => g • u n) (g • r) := by
  intro n
  simpa only [← smul_pow', TiltInt.coe_smul, Tilt.coord_smul] using (h n).const_smul g

lemma small (p : Nat.Primes) : ‖(p : Cp p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
  exact Padic.norm_p_lt_one

lemma Winds.eq {u v : ℕ → Cp p} {r s : TiltInt p} (h : Winds u r) (h' : Winds v s)
    (hu : ∀ n, ‖u n‖ ≤ 1) (hv : ∀ n, ‖v n‖ ≤ 1)
    (he : ∀ n, ‖u n - v n‖ ≤ ‖(p : Cp p)‖) : r = s := by
  refine Subtype.ext (Tilt.ext fun n => ?_)
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  exact le_of_tendsto_of_tendsto' ((h n).sub (h' n)).norm
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (small p)).comp
      (tendsto_add_atTop_nat 1))
    (fun k => LocalInt.pow_gain (hu _) (hv _) (he _) k)

lemma exists_winds (u : ℕ → Cp p) (hu : ∀ n, ‖u n‖ ≤ 1)
    (he : ∀ n, ‖u (n+1) ^ p.val - u n‖ ≤ ‖(p : Cp p)‖) : ∃ r, Winds u r := by
  have le (n m : ℕ) : ‖u n ^ m‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hu _)
  have c (n) : CauchySeq (fun k => u (n+k) ^ (p.val ^ k)) := by
    apply cauchySeq_of_le_geometric _ ‖(p : Cp p)‖ (small p)
    intro k
    rw [dist_comm, dist_eq_norm, pow_succ', pow_mul, ← pow_succ']
    exact LocalInt.pow_gain (le _ _) (hu _) (he _) k
  choose y hy using fun n => cauchySeq_tendsto_of_complete (c n)
  obtain ⟨r, hr⟩ := Tilt.exists_coord y (fun n => by
    refine tendsto_nhds_unique ((hy (n+1)).pow p.val)
      (((hy n).comp (tendsto_add_atTop_nat 1)).congr (fun k => ?_))
    rw [Function.comp_apply, pow_succ, pow_mul]
    congr 3
    omega)
  have : ‖r‖ ≤ 1 := by
    rw [← Tilt.norm_sharp, Tilt.sharp, hr]
    exact le_of_tendsto' (hy 0).norm (fun _ => le _ _)
  exact ⟨⟨r, this⟩, fun n => (hr n).symm ▸ hy n⟩

abbrev twist (a : ℤ_[p]) (n) := algebraMap _ (Cp p) (zetaPow p n a)

lemma winds_epsPow (a : ℤ_[p]) : Winds (twist a) (epsPow p a) := by
  intro n
  refine tendsto_const_nhds.congr (fun k => ?_)
  unfold twist
  rw [epsPow_coord]
  induction k with
  | zero => rw [add_zero, pow_zero, pow_one]
  | succ k ih =>
    rw [pow_succ', pow_mul, ← add_assoc, ← map_pow, zetaPow_succ_pow]
    exact ih

lemma twist_norm (a : ℤ_[p]) (n) : ‖twist a n‖ = 1 := by
  unfold twist
  induction n with
  | zero => simp
  | succ n ih =>
    apply pow_left_inj₀ (norm_nonneg _) zero_le_one p.prop.ne_zero |>.mp
    rw [← norm_pow, ← map_pow, zetaPow_succ_pow, ih, one_pow]

variable (E)

/-- Lifting a test point along the tower, with approximate unit values. -/
structure Lift (x : E.boundedOver ℚ_[p]) where
  z : Gp p → Stem E p
  kum : E.IsKummerLoc p (L := ℚ_[p]) (ratPlace p).prolong x.val
    (fun σ => E.tateCofEquiv p (z σ))
  u : Stem E p → ℕ → Cp p
  norm (a n) : ‖u a n‖ ≤ 1
  step (a n) : ‖u a (n+1)^p.val - u a n‖ ≤ ‖(p : Cp p)‖
  add (a b n) : ‖u (a+b) n - u a n * u b n‖ ≤ ‖(p : Cp p)‖
  gal (g : Gp p) (a n) : ‖g • u a n -
    u (spray E g a) n * twist (bracket E (z g) (spray E g a)) n‖ ≤ ‖(p : Cp p)‖

variable {E}

lemma Lift.steep {x : E.boundedOver ℚ_[p]} (w : Lift E x) (t : Cp p)
    (ht : ‖t‖ ≤ ‖(p : Cp p)‖) (ht' : ‖t‖ ≤ 1/2)
    (near : ∀ a n, ‖w.u a n ^ (p.val ^ n) - 1‖ ≤ ‖t‖)
    (a) (v : ℕ → Cp p) (d : Cp p) (lim : Tendsto v atTop (𝓝 d))
    (diff : ∀ n, ‖w.u a n ^ (p.val ^ n) - 1 - t * v n‖ ≤ ‖t‖ ^ 2) :
    ‖E.readingOver ℚ_[p] (E.padicLogOver ℚ_[p] x) •
      shadow E (base p) (j E _ a) - t * d‖ ≤ 3 * ‖t‖ ^ 2 := by
  choose r hr using fun a => exists_winds (w.u a) (w.norm a) (w.step a)
  have sharp (b) : Tendsto (fun n => w.u b n ^ (p.val ^ n) - 1) atTop
      (𝓝 ((TiltInt.sharp (r b)).val - 1)) := by
    rw [TiltInt.coe_sharp, Tilt.sharp]
    simpa using (hr b 0).sub_const 1
  have near' (b) := le_of_tendsto' (sharp b).norm (near b)
  rw [← residue_of_slice E x w.z w.kum r (fun b => (near' b).trans ht)]

  · refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      (le_trans (add_le_add (ulog_error p ((near' a).trans ht'))
        (le_of_tendsto' ((sharp a).sub (lim.const_mul t)).norm diff)) ?_)
    linarith [pow_le_pow_left₀ (norm_nonneg _) (near' a) 2]
  · intro b c
    refine (hr _).eq ((hr b).mul (hr c)) (w.norm _) (fun n => ?_) (w.add b c)
    rw [Pi.mul_apply, norm_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (w.norm _ _)) (w.norm _ _)
  · intro g b
    refine ((hr b).gal g).eq ((hr _).mul (winds_epsPow _))
      (fun n => ?_) (fun n => ?_) (w.gal g b)
    · rw [← dist_zero_right, ← smul_zero g, (isometry_smul _ g).dist_eq, dist_zero_right]
      exact w.norm _ _
    · rw [Pi.mul_apply, norm_mul, twist_norm, mul_one]
      exact w.norm _ _

lemma exact_slope {x : ℕ → E.boundedOver ℚ_[p]} {d : ℚ_[p]}
    (hx : ∀ n, E.readingOver ℚ_[p] (E.padicLogOver ℚ_[p] (x n)) =
      (p : ℚ_[p])^(n+1) * d)
    (w : ∀ n, Lift E (x n))
    (near : ∀ n a i, ‖(w n).u a i ^ (p.val ^ i) - 1‖ ≤ ‖(p : Cp p)^(n+1)‖)
    (a) (v : ℕ → Cp p) (D : Cp p) (lim : Tendsto v atTop (𝓝 D))
    (diff : ∀ n i, ‖(w n).u a i ^ (p.val ^ i) - 1 - (p : Cp p)^(n+1) * v i‖ ≤
      ‖(p : Cp p)^(n+1)‖ ^ 2) :
    D = d • shadow E (base p) (j E _ a) := by
  have h : Tendsto (fun n : ℕ => ‖(p : Cp p)^(n+1)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (small p)).comp
        (tendsto_add_atTop_nat 1)
  symm
  rw [← sub_eq_zero, ← norm_le_zero_iff, ← mul_zero (3 : ℝ)]
  refine ge_of_tendsto (h.const_mul 3) ?_
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1/2 by norm_num)] with n hn

  have hsmall : ‖(p : Cp p)^(n+1)‖ ≤ ‖(p : Cp p)‖ := by
    rw [norm_pow, pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (small p).le)
  have e := (w n).steep _ hsmall hn (near n) a v D lim (diff n)
  rwa [hx, mul_smul, Algebra.smul_def, map_pow, map_natCast, ← mul_sub,
    norm_mul, sq, mul_left_comm (3 : ℝ), mul_le_mul_iff_right₀ (by
      rw [norm_pos_iff]
      exact pow_ne_zero _ (NeZero.ne _))] at e
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial
