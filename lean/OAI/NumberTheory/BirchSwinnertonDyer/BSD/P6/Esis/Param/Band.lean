module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Ground

/-!
# Aligned matrices for a marked map

For level divisible by R and N, and label M, choose an SL₂(ℤ)
element γ aligned with M: the first rows point in the same direction
modulo R, the second rows likewise modulo N. Equivalently
Mγ⁻¹ is respectively lower / upper triangular.

Then z ↦ γz / R depends only on M, modulo Γ₀(N).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open Polar Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

variable {N R D D' : ℕ}

def tagger (D) : Mob →* Label D := (incl D).comp (red D)

theorem tagger_apply (γ : Mob) (i j) :
    (tagger D γ).val i j = (γ.val i j : ZMod D) := rfl

def diagonal (u v : (ZMod D)ˣ) : Label D := (GL2.diag u v).gl

theorem split_label (M : Label D) :
    ∃ u γ, M = diagonal 1 u * tagger D γ := by
  let u := GeneralLinearGroup.det M
  let X := diagonal 1 u
  have e : GeneralLinearGroup.det X = u :=
    (GL2.det_diag 1 u).trans (one_mul _)
  have e' : GeneralLinearGroup.det (X⁻¹ * M) = 1 := by rw [map_mul, map_inv, e]; exact inv_mul_cancel _
  obtain ⟨γ, hγ⟩ := red_surjective D
    ⟨_, show (X⁻¹ * M).val.det = 1 from congrArg Units.val e'⟩
  have h : tagger D γ = X⁻¹ * M := Units.ext (congrArg Subtype.val hγ)
  exact ⟨u, γ, by rw [h]; exact (mul_inv_cancel_left X M).symm⟩

namespace Band

variable (b : Band N R D)

structure Lower (b : Band N R D) (M : Label D) : Prop where
  top : trim b.extra (M.val 0 1) = 0
  bottom : trim b.base (M.val 1 0) = 0

def Align (M : Label D) (γ : Mob) : Prop :=
  b.Lower (M * tagger D γ⁻¹)

theorem diag (u v) : b.Align (diagonal u v) 1 := by
  rw [Align, inv_one, map_one, mul_one]
  exact ⟨map_zero _, map_zero _⟩

theorem right {M γ} (h : b.Align M γ) (δ : Mob) :
    b.Align (M * tagger D δ) (γ * δ) := by
  rw [Align, _root_.mul_inv_rev, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  exact h

theorem exists_aligned (M) : ∃ γ, b.Align M γ := by
  obtain ⟨u, γ, rfl⟩ := split_label M
  exact ⟨1 * γ, b.right (b.diag ..) γ⟩

def pick (M : Label D) : Mob := (b.exists_aligned M).choose

theorem pick_align (M : Label D) : b.Align M (b.pick M) :=
  (b.exists_aligned M).choose_spec

include b in
theorem up (p : D ∣ D') : Band N R D' := ⟨b.base.trans p, b.extra.trans p⟩

theorem up_align (p : D ∣ D') (M : Label D') {γ}
    (h : b.Align (redLabel p M) γ) :
    (b.up p).Align M γ := by
  have ht : redLabel p (tagger D' γ⁻¹) = tagger D γ⁻¹ := redLabel_incl_red p _
  rw [Align, ←ht, ← map_mul] at h
  exact ⟨(trim_trim b.extra p _).symm.trans h.top,
         (trim_trim b.base p _).symm.trans h.bottom⟩

theorem lower_cancel {M A} (h : b.Lower M) (h' : b.Lower (M * A)) :
    b.Lower A := by
  have d : IsUnit M.val.det := (isUnit_iff_isUnit_det _).mp M.isUnit
  rw [det_fin_two] at d
  constructor
  · have u := d.map (trim b.extra)
    rw [map_sub, map_mul, map_mul, h.top, zero_mul, sub_zero] at u
    have e := h'.top
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add,
      map_mul, map_mul, h.top, zero_mul, add_zero] at e
    exact (IsUnit.mul_iff.mp u).1.mul_right_eq_zero.mp e
  · have u := d.map (trim b.base)
    rw [map_sub, map_mul, map_mul, h.bottom, mul_zero, sub_zero] at u
    have e := h'.bottom
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add,
      map_mul, map_mul, h.bottom, zero_mul, zero_add] at e
    exact (IsUnit.mul_iff.mp u).2.mul_right_eq_zero.mp e

end Band

def scale (R : ℕ) [NeZero R] : GQ := GQ.diag 1 R (by rw [one_mul]; exact_mod_cast NeZero.pos R)

def shaft (R : ℕ) [NeZero R] (γ : Mob) : GQ := scale R * GQ.int γ

section
variable [NeZero R]

theorem shaft_mul (γ δ : Mob) : shaft R (γ * δ) = shaft R γ * GQ.int δ := by
  simp [shaft, mul_assoc]

theorem shaft_real (γ : Mob) (z : ℍ) :
    (((shaft R γ).real • z : ℍ) : ℂ) = mz γ z / R := by
  rw [shaft, map_mul, mul_smul, GQ.moeb, mz_smul, GQ.real_int]
  simp [scale]
  rfl

open CongruenceSubgroup

theorem Band.compare_aux (b : Band N R D) {δ : Mob} (h : b.Lower (tagger D δ)) :
    ∃ g ∈ Gamma0 N, shaft R δ = GQ.int g * scale R := by
  have e := h.top
  have e' := h.bottom
  rw [tagger_apply, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  rw [tagger_apply, map_intCast] at e'
  obtain ⟨k, hk⟩ := e
  let g : Mob := ⟨!![δ 0 0, k;R * δ 1 0, δ 1 1], by
    have d := δ.property
    rw [det_fin_two, hk] at d
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
    linear_combination d⟩
  refine ⟨g, Gamma0_mem.mpr ?_, ?_⟩
  · change ((R * δ 1 0 : ℤ) : ZMod N) = 0
    rw [Int.cast_mul, e', mul_zero]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shaft, scale, GQ.mul_apply, g, hk, mul_comm]

theorem Band.compare (b : Band N R D) {M γ δ}
    (h : b.Align M γ) (h' : b.Align M δ) :
    ∃ g ∈ Gamma0 N, shaft R γ = GQ.int g * shaft R δ := by
  have low : b.Lower (tagger D (γ * δ⁻¹)) := b.lower_cancel h (by
    rw [mul_assoc, ← map_mul, inv_mul_cancel_left]; exact h')
  obtain ⟨g, hg, eq⟩ := b.compare_aux low
  refine ⟨g, hg, ?_⟩
  rw [←inv_mul_cancel_right γ δ, shaft_mul, eq]
  exact mul_assoc ..

end

/-! ### Marked map -/

namespace Pin

variable {E : EC ℚ} (c : Pin E)
variable [NeZero R] (b : Band E.conductor R D)

open UpperHalfPlane
open scoped Common.Analytic

/-- Transformed spool. -/
def spool (M : Label D) (z : ℂ) : ℂ :=
  E.spool ((shaft R (b.pick M)).real • ofComplex z)

theorem analytic_spool (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (spool b M) z :=
  (UpperHalfPlane.mdifferentiable_iff.mp
    (E.primitive_spool.comp (shaft R (b.pick M))).holo).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)

theorem spool_align {M : Label D} {γ} (h : b.Align M γ) :
    ∃ u, ∀ z : ℍ, spool b M z =
      E.spool ((shaft R γ).real • z) + E.bob u := by
  obtain ⟨g, hg, eq⟩ := b.compare (b.pick_align M) h
  refine ⟨GQ.int g • ∞, fun z => ?_⟩
  rw [spool, eq, map_mul, mul_smul, GQ.real_int, ofComplex_apply]
  exact E.spool_gamma hg _

theorem cusp_spool (M : Label D) (u : OnePoint ℚ) :
    Tendsto (fun z : ℍ => spool b M z) (cuspFilter u)
      (𝓝 (E.bob (shaft R (b.pick M) • u))) := by
  simp only [spool, ofComplex_apply]
  exact (E.tendsto_bob _).comp (tendsto_cuspFilter ..)

def run (M : Label D) (z : ℂ) := c.purl (spool b M z)

theorem analytic_run (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (c.run b M) z :=
  (c.purl.toContinuousLinearMap.analyticAt _).comp (analytic_spool b M hz)

variable (r : ℚ →+* ℂ)

def map (M : Label D) (z : ℂ) : E.pt r :=
  E.expB r (c.run b M z)

theorem map_align {M : Label D} {γ} (h : b.Align M γ) (z : ℍ) :
    c.map b r M z =
      E.expB r (c.purl (E.spool ((shaft R γ).real • z))) := by
  obtain ⟨u, hu⟩ := spool_align b h
  rw [map, run, hu, map_add, map_add, c.exp_purl, add_zero]

theorem map_cov (M : Label D) (γ : Mob) (z : ℍ) :
    c.map b r M ((γ • z : ℍ) : ℂ) = c.map b r (M * tagger D γ) z := by
  rw [c.map_align _ _ (b.pick_align M),
    c.map_align _ _ (b.right (b.pick_align M) γ), shaft_mul,
    map_mul, mul_smul, GQ.real_int]
  rfl

theorem map_cusp (M : Label D) (u) :
    Tendsto (fun z : ℍ => c.map b r M z) (cuspFilter u) (𝓝 0) := by
  rw [← c.exp_purl r (shaft R (b.pick M) • u)]
  exact ((E.expB_isCoveringMap r).continuous.tendsto _).comp
    ((c.purl.continuous_of_finiteDimensional.tendsto _).comp (cusp_spool b M u))

end Pin

namespace Band
variable {E : EC ℚ} [NeZero R] (b : Band E.conductor R D)

def hop (M : Label D) (u v : OnePoint ℚ) : ℂ :=
  E.bob (shaft R (b.pick M) • v) - E.bob (shaft R (b.pick M) • u)

theorem hop_align {M : Label D} {γ} (h : b.Align M γ) (u v) :
    b.hop M u v =
      E.bob (shaft R γ • v) - E.bob (shaft R γ • u) := by
  obtain ⟨g, hg, eq⟩ := b.compare (b.pick_align M) h
  rw [hop, eq, mul_smul, mul_smul, E.bob_gamma hg, E.bob_gamma hg (shaft R γ • u)]
  abel

theorem hop_up (p : D ∣ D') (M : Label D') (u v) :
    (b.up p).hop M u v = b.hop (redLabel p M) u v :=
  (b.up p).hop_align (b.up_align p M (b.pick_align _)) _ _

end Band

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
