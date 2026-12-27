module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Voyage

/-!
# Compatibility through the additive map
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

open Polar Gantry

namespace Yard
variable {E : EC ℚ} {D B M : ℕ} {t : Style} {s : Yard E.conductor t B M D}
variable {X : Mat (ZMod D)}

lemma Peg.chain (h : s.Peg X) (z) :
    s.chain (X, z) = span E (scale t.level • z) := by
  simpa [shaft] using s.chain_agree h.valid h.agree z

/-- Convenient upper triangular representatives. -/
def rafter (t : Style) (u v j : ℕ) : Mat ℤ := !![u, -((t.level : ℤ) * j); 0, v]

lemma rafter_diag (t : Style) (u v) : rafter t u v 0 = roof u v 0 := by
  simp [rafter, roof]

lemma intertwine {u v} (hu : 0 < u) (hv : 0 < v) (j) :
    scale t.level * back (rafter t u v j) =
      EC.shuttle u v j * scale t.level := by
  have d : 0 < (rafter t u v j).det := by simp [rafter, det_fin_two]; positivity
  ext a b
  rw [GQ.mul_apply, GQ.mul_apply, mat_back d, EC.shuttle_mat hu hv]
  fin_cases a <;> fin_cases b <;>
    simp [scale, rafter, adjugate_fin_two, mul_comm]

lemma Peg.rafter_agree (h : s.Peg X) (u v j) :
    s.Agree (X * (rafter t u v j).castInt (ZMod D)) 1 := by
  constructor
  · have top : trim s.band.extra (X 0 1) = 0 := by
      rw [←trim_trim s.rightExtra s.right, h.top, map_zero]
    simp [Matrix.mul_apply, Fin.sum_univ_two, rafter, top]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, rafter, h.bottom]

lemma Peg.rafter_valid (h : s.Peg X) (u v j) :
    s.Valid (X * (rafter t u v j).castInt (ZMod D)) ↔ u.Coprime M ∧ v.Coprime D := by
  obtain ⟨a, b⟩ := (s.triangular X h.bottom).mp h.valid
  rw [s.triangular]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, rafter, h.bottom, IsUnit.mul_iff, a, b,
      ZMod.isUnit_iff_coprime]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, rafter, h.bottom]

/-- Each summand after the additive translation. -/
lemma Peg.rafter (h : s.Peg X) (z) {u v} (hu : 0 < u) (hv : 0 < v) (j) :
    s.chain (course.act (X, z) (rafter t u v j)) =
      if u.Coprime M ∧ v.Coprime D then
        span E (EC.shuttle u v j • (scale t.level • z))
      else 0 := by
  rw [course_step]
  split
  · rw [s.chain_agree ((h.rafter_valid ..).mpr ‹_›) (h.rafter_agree ..),
      shaft, map_one, mul_one, ← mul_smul, intertwine hu hv, mul_smul]
  · exact s.chain_bad ((h.rafter_valid ..).not.mpr ‹_›) _

lemma change_reps (s : Yard E.conductor t B M D) (q : Cargo D)
    (u : ℕ) [NeZero u] (hu : u.Coprime t.level) :
    ∑ j ∈ Finset.range u, s.chain (course.act q (roof u 1 j)) =
      ∑ j ∈ Finset.range u, s.chain (course.act q (rafter t u 1 j)) := by
  symm
  rw [←EC.sum_zmod_range, ←EC.sum_zmod_range]
  obtain ⟨r, hr⟩ := (ZMod.isUnit_iff_coprime ..).mpr hu.symm
  refine Fintype.sum_equiv (-r).mulLeft _ _ fun j => ?_
  let i := (-r).mulLeft j
  obtain ⟨k, hk⟩ : (u : ℤ) ∣ -((t.level : ℤ) * j.val) - i.val :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [i, hr])
  have eq : rafter t u 1 j.val = roof u 1 i.val * (shear k).val := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, rafter, roof, shear]
    rw [ZMod.cast_eq_val, ZMod.cast_eq_val]
    linear_combination hk
  rw [eq, course.mul _ (by rw [det_roof]; simpa using NeZero.pos u) (by simp),
    s.stable]

variable {p : Primes}

lemma omitted (s : Yard E.conductor t B M D) (hp : p.val.Coprime M) :
    p.val.Coprime D ↔ ¬ p.val ∣ E.conductor :=
  ⟨fun h => p.prop.coprime_iff_not_dvd.mp (h.of_dvd_right s.base), fun h =>
    s.level.symm ▸ ((p.prop.coprime_iff_not_dvd.mpr h).of_dvd_right s.leftBase).mul_right hp⟩

lemma on_peg (h : s.Peg X) (z) (hp : p.val.Coprime M) :
    course.H p.val s.chain (X, z) = E.ap p * s.chain (X, z) := by
  rw [Orbit.H, panes_prime p.prop, s.change_reps _ _ (hp.of_dvd_right s.rightExtra),
    ←rafter_diag t, h.chain, ← span_hecke]
  simp_rw [h.rafter _ p.prop.pos one_pos, h.rafter _ one_pos p.prop.pos]
  simp [hp, s.omitted hp]

lemma center_peg (h : s.Peg X) (z) (hp : p.val.Coprime M) :
    s.chain (course.act (X, z) (p.val • (1 : Mat ℤ))) =
      if p.val ∣ E.conductor then 0 else s.chain (X, z) := by
  have eq : p.val • (1 : Mat ℤ) = rafter t p.val p.val 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rafter]
  have hz : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have eq' : EC.shuttle p.val p.val 0 = GQ.scalar (Units.mk0 _ hz) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [EC.shuttle_mat p.prop.pos p.prop.pos]
  have sc (a) (z : Leg) : GQ.scalar a • z = z :=
    Prod.ext (Buoy.scalar_smul a z.1) (Buoy.scalar_smul a z.2)
  rw [eq, h.rafter _ p.prop.pos p.prop.pos, h.chain, Nat.cast_zero, eq', sc]
  simp only [and_iff_right hp, s.omitted hp, ite_not]

variable (s)

lemma prime (hp : p.val.Coprime M) (q) :
    course.H p.val s.chain q = E.ap p * s.chain q := by
  obtain ⟨X, z⟩ := q
  by_cases h : s.Valid X
  · obtain ⟨γ, g⟩ := s.peg X h
    rw [← s.stable.H _ p.prop.pos _ γ, ← s.stable _ γ]
    exact on_peg g _ hp
  have e (A) : s.chain (course.act (X, z) A) = 0 :=
    s.chain_bad (fun k => h k.cancel) _
  simp [Orbit.H, panes, e, s.chain_bad h]

private lemma det_scalar (n : ℕ) : det (n • (1 : Mat ℤ)) = (n : ℤ) ^ 2 := by
  rw [← Nat.cast_smul_eq_nsmul ℤ, det_smul]; simp

lemma center (hp : p.val.Coprime M) (q) :
    s.chain (course.act q (p.val • (1 : Mat ℤ))) =
      if p.val ∣ E.conductor then 0 else s.chain q := by
  obtain ⟨X, z⟩ := q
  by_cases h : s.Valid X
  · obtain ⟨γ, g⟩ := s.peg X h
    have pos : 0 < det (p.val • (1 : Mat ℤ)) := by
      rw [det_scalar]
      exact pow_pos (by exact_mod_cast p.prop.pos) _
    have pos' : 0 < γ.val.det := by simp
    conv_rhs => rw [← s.stable _ γ]
    rw [← s.stable _ γ, ← course.mul _ pos pos',
      show p.val • (1 : Mat ℤ) * γ.val = γ.val * (p.val • (1 : Mat ℤ)) by
        rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one],
      course.mul _ pos' pos]
    exact center_peg g _ hp
  rw [course_step, s.chain_bad h, s.chain_bad (fun k => h k.cancel), ite_self]

/-! ### Determinant twist -/

variable (χ : DirichletCharacter ℂ M) (τ : ℂ →ₗ[ℝ] ℂ)

def hue (q : Cargo D) : ℂ :=
  χ (trim s.right q.1.det) * τ (s.chain q)

private lemma twist (q) (A) :
    s.hue χ τ (course.act q A) =
      (χ (trim s.right q.1.det) * χ A.det) * τ (s.chain (course.act q A)) := by
  cases q
  rw [hue, course_step, det_mul, cast_det, map_mul, map_intCast, map_mul]

lemma hue_stable : course.Stable (s.hue χ τ) := by
  intro q γ
  rw [s.twist, γ.property, s.stable, Int.cast_one, map_one, mul_one]
  rfl

private lemma twist_H (q) (d : ℕ) :
    course.H d (s.hue χ τ) q =
      (χ (trim s.right q.1.det) * χ d) * τ (course.H d s.chain q) := by
  rw [Orbit.H, Orbit.H, panes_index, panes_index, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [s.twist, (Fork.rep d i).property, Int.cast_natCast]

private lemma skip_prime (hp : ¬ p.val.Coprime M) : χ p.val = 0 :=
  χ.map_nonunit ((ZMod.isUnit_iff_coprime ..).not.mpr hp)

/-- All Euler coefficients through the map. -/
theorem spectral (d : ℕ) (q) :
    course.H d (s.hue χ τ) q = χ d * E.an d * s.hue χ τ q := by
  refine course.spectral (s.hue_stable χ τ) (fun p q => ?_) (fun p q => ?_) d q
  · rw [s.twist_H, hue]
    by_cases hp : p.val.Coprime M
    · rw [s.prime hp, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]; ring
    · simp [skip_prime χ hp]
  · rw [s.twist, hue, det_scalar, Int.cast_pow, Int.cast_natCast, map_pow]
    by_cases hp : p.val.Coprime M
    · rw [s.center hp]
      split
      · simp
      · ring
    · simp [skip_prime χ hp]

end Yard

/-! ### Geometric fiber sum -/

namespace Pin

open Spray
open scoped Common.Analytic

variable {E : EC ℚ} {D : ℕ} [NeZero D]

theorem fiber (c : Pin E) (t : Style) (b : Band E.conductor t.level D)
    (p : Primes) (hp : ¬ p.val ∣ D)
    (A : ℕ → Label D) (hA : ∀ i, (A i).val = !![(p.val : ZMod D), (i : ZMod D); 0, 1])
    (B : Label D) (hB : B.val = !![1, 0; 0, (p.val : ZMod D)])
    (M : Label D) (z : ℂ) (hz : 0 < z.im) :
    (∑ i ∈ Finset.range p.val, c.image t b (M * A i) ((z - i) / p.val)) +
      c.image t b (M * B) (p.val * z) = E.ap p • c.image t b M z := by
  have s : Yard E.conductor t 1 D D :=
    ⟨⟨(one_mul D).symm, Nat.coprime_one_left _⟩, b.base, one_dvd _,
      b.extra, fun _ => rfl, lt_of_lt_of_le (by decide) b.wide⟩
  let T := tagger D t.move
  let w : ℍ := ⟨z, hz⟩
  let q : Cargo D := ((T * M).val, .port ∞, .sea w)
  let f : ℂ →+ E.pt here := (E.expB here).comp c.purl.toAddMonoidHom
  have val (Y : Label D) (u) (v : ℍ) :
      f (s.chain ((T * Y).val, .port u, .sea v)) = c.image t b Y v := by
    rw [s.chain_lift (s.mark _), Band.stride, span, map_sub]
    change _ - E.expB here (c.purl (E.bob _)) = c.map b here (T * Y) v
    rw [c.exp_purl, sub_zero]
    exact (c.map_align b here (b.pick_align _) v).symm
  have pull (U) (Y : Label D) (h : U.castInt (ZMod D) = Y.val) :
      f (s.chain (course.act q U)) = c.image t b (M * Y) ((back U).real • w : ℍ) := by
    rw [course_step, h, ← Units.val_mul, mul_assoc]
    exact val _ _ _
  have e := congrArg f (s.prime (p.prop.coprime_iff_not_dvd.mpr hp) q)
  rw [Orbit.H, panes_prime p.prop, map_add, map_sum, ← zsmul_eq_mul, map_zsmul, val] at e
  refine Eq.trans ?_ e
  refine congrArg₂ (·+·) (Finset.sum_congr rfl (fun i _ => ?_)) ?_
  · rw [pull _ (A i), back_roof p.prop.pos one_pos, EC.shuttle_real p.prop.pos one_pos]
    · simp [w, sub_eq_add_neg]
    · rw [hA]
      ext i j; fin_cases i <;> fin_cases j <;> simp [roof]
  · rw [pull _ B, back_roof one_pos p.prop.pos, EC.shuttle_real one_pos p.prop.pos]
    · simp [w]
    · rw [hB]
      ext i j; fin_cases i <;> fin_cases j <;> simp [roof]

end Pin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
