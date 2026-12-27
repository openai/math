module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

/-!
# The Kummer cocycle of p
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Filter Topology

variable (p : Nat.Primes)

lemma zetaPow_eq_iff (n : ℕ) (a b : ℤ_[p]) :
    zetaPow p n a = zetaPow p n b ↔ PadicInt.toZModPow n a = PadicInt.toZModPow n b := by
  refine ⟨fun h => ZMod.val_injective _ ((zeta_primitive p n).pow_inj
    (ZMod.val_lt _) (ZMod.val_lt _) h), fun h => ?_⟩
  rw [zetaPow, zetaPow, h]

lemma continuous_zetaPow (n : ℕ) : Continuous (zetaPow p n) := by
  refine continuous_iff_continuousAt.mpr fun a =>
    (continuousAt_const (y := zetaPow p n a)).congr ?_
  have he : 0 < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast p.2.pos) _
  filter_upwards [Metric.ball_mem_nhds a he] with b hb
  symm
  rw [zetaPow_eq_iff, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hb).le

lemma continuous_epsPow : Continuous (epsPow p) := by
  rw [continuous_induced_rng, Tilt.continuous_iff_coord]
  intro n
  simp only [Function.comp_apply, epsPow_coord]
  exact (continuous_algebraMap _ _).comp (continuous_zetaPow p n)

lemma epsPow_injective : Function.Injective (epsPow p) := by
  intro a b h
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  apply (zetaPow_eq_iff ..).mp
  apply (algebraMap (PadicAlgCl p) (Cp p)).injective
  rw [← epsPow_coord, ← epsPow_coord, h]

lemma exists_epsPow_tilt (x y : Tilt p) (h : Tilt.sharp x = Tilt.sharp y) :
    ∃ a, x = y * (epsPow p a).val := by
  by_cases hy : y = 0
  · rw [hy, map_zero, map_eq_zero] at h
    exact ⟨0, by rw [h, hy, zero_mul]⟩
  let S (n : ℕ) := {a : ℤ_[p] | Tilt.coord n x = Tilt.coord n (y * (epsPow p a).val)}
  have hcl n : IsClosed (S n) :=
    isClosed_eq continuous_const ((Tilt.continuous_coord n).comp
      (continuous_const.mul (continuous_subtype_val.comp (continuous_epsPow p))))
  have hanti n : S (n+1) ⊆ S n := by
    intro a ha
    change Tilt.coord n x = _
    rw [← Tilt.coord_succ_pow x n, ← Tilt.coord_succ_pow (_ * _) n]
    exact congrArg (· ^ (p : ℕ)) ha
  have hne n : (S n).Nonempty := by
    have hratio : (Tilt.coord n x / Tilt.coord n y) ^ ((p : ℕ)^n) = 1 := by
      rw [div_pow, Tilt.coord_pow, Tilt.coord_pow, h, div_self]
      exact (map_ne_zero _).mpr hy
    obtain ⟨a,_,ha⟩ := ((zeta_primitive p n).map_of_injective
      (algebraMap _ (Cp p)).injective).eq_pow_of_pow_eq_one hratio
    refine ⟨a, ?_⟩
    change Tilt.coord n x = _
    rw [map_mul, epsPow_coord, zetaPow_eq p n _ a (map_natCast ..), map_pow,
      ha, mul_div_cancel₀ _ ((map_ne_zero _).mpr hy)]
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    hanti hne (hcl 0).isCompact hcl
  exact ⟨a, Tilt.ext (Set.mem_iInter.mp ha)⟩

lemma exists_epsPow (x y : TiltInt p) (h : TiltInt.sharp x = TiltInt.sharp y) :
    ∃ a, x = y * epsPow p a := by
  obtain ⟨a, ha⟩ := exists_epsPow_tilt p x.val y.val (congrArg Subtype.val h)
  exact ⟨a, Subtype.ext ha⟩

lemma pFlat_ne_zero : pFlat p ≠ 0 := by
  intro h
  have he := sharp_pFlat p
  rw [h, map_zero] at he
  exact Nat.cast_ne_zero.mpr p.2.ne_zero he.symm

private theorem kappa_exists (g : Gp p) :
    ∃ a, g • pFlat p = pFlat p * epsPow p a := by
  apply exists_epsPow
  rw [TiltInt.sharp_smul, sharp_pFlat]
  exact map_natCast (MulSemiringAction.toRingHom _ (CpInt p) g) _

/-- Kummer cocycle for p (Betti normalization). -/
def kappa (g : Gp p) : ℤ_[p] :=
  (kappa_exists p g).choose

lemma smul_pFlat (g : Gp p) :
    g • pFlat p = pFlat p * epsPow p (kappa p g) :=
  (kappa_exists p g).choose_spec

lemma kappa_mul (g h : Gp p) :
    kappa p (g*h) = kappa p g + cyc ℚ_[p] p g * kappa p h := by
  apply epsPow_injective p
  apply mul_left_cancel₀ (pFlat_ne_zero p)
  rw [← smul_pFlat, mul_smul, smul_pFlat, smul_mul', smul_pFlat, smul_epsPow,
    mul_assoc, epsPow_add]

lemma continuous_kappa : Continuous (kappa p) := by
  have he : IsEmbedding (fun a => pFlat p * epsPow p a) :=
    ((continuous_const.mul (continuous_epsPow p)).isClosedEmbedding
      (fun _ _ h => epsPow_injective p (mul_left_cancel₀ (pFlat_ne_zero p) h))).isEmbedding
  rw [he.continuous_iff]
  simp only [Function.comp_def, ← smul_pFlat]
  exact continuous_id.smul continuous_const

lemma apply_pPower (g : Gp p) (n : ℕ) :
    g (pPower p (1 / (p : ℚ≥0)^n)) =
      pPower p (1 / (p : ℚ≥0)^n) * zetaPow p n (kappa p g) := by
  apply (algebraMap _ (Cp p)).injective
  rw [← Cp.smul_algebraMap, map_mul, ← pFlatPow_coord, ← epsPow_coord,
    ← Tilt.coord_smul, ← map_mul]
  exact congrArg (fun x : TiltInt p => Tilt.coord n x.val) (smul_pFlat p g)

namespace AInf

@[expose] def uPow (a : ℤ_[p]) : AInf p := teich (epsPow p a)

lemma uPow_add (a b : ℤ_[p]) : uPow p (a+b) = uPow p a * uPow p b := by
  rw [uPow, uPow, uPow, epsPow_add, map_mul]

@[simp] lemma uPow_zero : uPow p 0 = 1 := by rw [uPow, epsPow_zero, map_one]

lemma uPow_one : uPow p 1 = u p := rfl

lemma uPow_natCast (n : ℕ) : uPow p n = u p ^ n := by
  rw [uPow, epsPow_natCast, map_pow, u]

lemma uPow_mul_natCast (a : ℤ_[p]) (n : ℕ) : uPow p (a*n) = uPow p a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, uPow_add, ih, pow_succ]

lemma θ_uPow (a : ℤ_[p]) : θ (uPow p a) = 1 := by
  rw [uPow, θ_teich, sharp_epsPow]

lemma smul_uPow (g : Gp p) (a : ℤ_[p]) :
    g • uPow p a = uPow p (cyc ℚ_[p] p g * a) := by
  rw [uPow, ← teich_smul, smul_epsPow, uPow]

lemma smul_u (g : Gp p) : g • u p = uPow p (cyc ℚ_[p] p g) := by
  rw [← uPow_one, smul_uPow, mul_one]

lemma smul_z (g : Gp p) : g • z p = z p * uPow p (kappa p g) := by
  rw [z, ← teich_smul, smul_pFlat, map_mul, uPow]

lemma continuous_uPow : Continuous (uPow p) :=
  continuous_teich.comp (continuous_epsPow p)

lemma phi_uPow (a : ℤ_[p]) :
    phi (uPow p a) = uPow p a ^ (p : ℕ) := by
  rw [uPow, phi_teich, TiltInt.phi_apply, map_pow]

lemma d_dvd_uPow_sub (a : ℤ_[p]) : d p 1 ∣ uPow p a - 1 := by
  rw [← Ideal.mem_span_singleton]
  refine PadicInt.denseRange_natCast.induction_on a
    ((isClosed_span (red_d_ne_zero p 1)).preimage ((continuous_uPow p).sub continuous_const))
    (fun n => ?_)
  rw [Ideal.mem_span_singleton, d_one, uPow_natCast]
  exact sub_one_dvd_pow_sub_one _ _

lemma smul_d_associated (g : Gp p) (j : ℤ) : Associated (g • d p j) (d p j) := by
  have h (g : Gp p) : d p 1 ∣ g • d p 1 := by
    conv_rhs => rw [d_one, smul_sub, smul_u, smul_one]
    exact d_dvd_uPow_sub _ _
  have ha : Associated (g • d p 1) (d p 1) := by
    refine associated_of_dvd_dvd ?_ (h g)
    have hd : g • d p 1 ∣ g • g⁻¹ • d p 1 :=
      map_dvd (MulSemiringAction.toRingHom _ _ g) (h g⁻¹)
    rwa [smul_inv_smul] at hd
  have ha' := ha.map (phi^(j-1))
  rwa [phi_zpow_smul, phi_zpow_d, add_sub_cancel] at ha'

lemma uPow_linear (a : ℤ_[p]) :
    d p 1 ^ 2 ∣ uPow p a - 1 - algebraMap _ (AInf p) a * d p 1 := by
  have hd : red (d p 1 ^ 2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (red_d_ne_zero _ _)
  rw [← Ideal.mem_span_singleton]
  refine PadicInt.denseRange_natCast.induction_on a
    ((isClosed_span hd).preimage
      (((continuous_uPow p).sub continuous_const).sub
        ((continuous_algebraMap _ _).mul continuous_const)))
    (fun n => ?_)
  rw [Ideal.mem_span_singleton, map_natCast, uPow_natCast, d_one, sq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    convert dvd_add ih (mul_dvd_mul (sub_one_dvd_pow_sub_one (u p) n) (dvd_refl (u p - 1))) using 1
    ring

end AInf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
