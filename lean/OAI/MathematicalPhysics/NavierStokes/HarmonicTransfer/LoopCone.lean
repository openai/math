module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.PairOfPolynomialPrograms
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DiskBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.TransferOfMeridianPolynomials
import OAI.Analysis.AsymptoticField.GrowthTac.Col.Av.MagnitudeTactic

/-!
# Cone tests for the guard program (Paper II §A18.5)

These tests are used before a packet reaches the radius where the cap competes
with the guard. At short distances, cone protection is tested using the effective
velocity after averaging. At long distances, it is tested using the top-degree term,
allowing a small axial strain.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

@[expose] public section

namespace HarmonicTransfer.Capture
open Analysis.AsymptoticField Meridian

variable [Scale]

/-- Raw-to-strained coordinate change at strain parameter d. -/
def strain (d : 𝓡) (y : Avg.Pair) : Avg.Pair :=
  (d * y.1, d⁻¹ * y.2)

/-- Top homogeneous meridian velocity, normalized on the axis. -/
def lead (b : ℕ) : Avg.Pair → Avg.Pair :=
  ham (fun y => y.1 * (zon 𝓡 b).eval y)

def strainedLead (b : ℕ) (d : 𝓡) (y : Avg.Pair) :=
  strain d (lead b (strain d⁻¹ y))

/-- Barrier test on the upper half-plane (`y.2 ≥ 0`); negative is safe. -/
def cone (s Z : 𝓡) (y : Avg.Pair) : 𝓡 := y.2 ^ 2 - s * y.1 - Z ^ 2

def normal (s : 𝓡) (y v : Avg.Pair) : 𝓡 := 2 * y.2 * v.2 - s * v.1

/-- Strict sign of cone derivative near the boundary. At infinity we freeze
the homogeneous top with **positive** coefficient (the choice for actual
forward slot motion); hence no disk/neck sign here. -/
structure Guarded {b : ℕ} (s Z : 𝓡) (p : Avg.Program b) (sign : 𝓡) : Prop where
  small : ∀ (t : 𝓡) (y : Avg.Pair), Limited y →
    0 ≤ y.1 → 0 ≤ y.2 → cone s Z y ≺ₐ 1 →
      sign * normal s y (p.drift t y) < 0 ∧
      1 ≼ₐ normal s y (p.drift t y)
  large : ∀ (t : 𝓡) (y : Avg.Pair), Limited y → 1 ≼ₐ 2 * y.1 + y.2 ^ 2 →
    0 ≤ y.1 → 0 ≤ y.2 → cone s 0 y ≺ₐ 1 →
      normal s y (strainedLead b (p.d t) y) < 0 ∧
      1 ≼ₐ normal s y (strainedLead b (p.d t) y)

end HarmonicTransfer.Capture

end

namespace HarmonicTransfer.MovingLoop.Side

open Analysis.AsymptoticField Set Meridian Capture Disk
open scoped FastNormed FastCol FastAv

variable [Scale]

theorem fat_near {x y : 𝓡} (hy : Fat y) (h : x ≈ₛ y) : Fat x :=
  h.mem (U := {x | Fat x}) hy.eventually

/-- Project to the positive branch by square root. -/
theorem project {a z v : 𝓡} (hv : Fat v) (hz : 0 ≤ z) (h : z ^ 2 - v ≺ₐ 1) :
    ∃ y, Fat y ∧ y ^ 2 = v ∧ (a, z) ≈ₛ (a, y) := by
  let y := csqrt v
  have e : y ^ 2 = v := sq_csqrt hv.pos.le
  have hy : 0 < y := csqrt_pos.mpr hv.pos
  have f : Fat y := by
    refine ⟨hy, ?_, ?_⟩ <;> actrop [hv.unit, hv.limited, e]
  refine ⟨y, f, e, ?_⟩
  rw [← e, sq_sub_sq] at h
  have d : z - y ≺ₐ 1 := by ctrop [h, hz, hy, f.unit]
  unfold ANear
  rw [Prod.mk_sub_mk, sub_self]
  actrop [d]

/-- Normal velocity is stream differentiated along the cone. -/
theorem normal_eq (f : Plane → 𝓡) {a z c : 𝓡} (hc : c ≠ 0) (hz : z ≠ 0) :
    normal c⁻¹ (a, z) (ham f (a, z)) =
      2 * z * dirDerivWithin univ (1, (2 * c * z)⁻¹) f (a, z) := by
  rw [show (1, (2 * c * z)⁻¹) = ((1, 0) : Plane) + (2 * c * z)⁻¹ • ((0, 1) : Plane) by simp,
    dirDerivWithin_add_dir, dirDerivWithin_smul_dir]
  simp [normal, ham_dirDerivWithin]
  field_simp

/-! ## Test at limited radii -/

section
variable [Score] {s c Z β σ : 𝓡} {tol : ℝ} {p : Avg.Program voice}
variable {M : 𝓡 → PolyB voice 𝓡} (i : Side s c Z β tol p M σ)
include i

theorem stream_av (t) : AvReg (fun y : Plane => y.1 * p.eff t y) := by
  intro y hy
  exact (AvRegAt.id hy).fst.mul
    ((i.works.avr_eff (t, y) hy).comp_map (.prod (.const t) .id))

theorem drift_av (t) : AvReg (p.drift t) :=
  avReg_ham ((i.stream_av t).comp AvReg.id.snd) .id

theorem sign_exact (hc : Fat c) (hs : Limited s)
    (t) {a z} (ha : 0 ≤ a) (hla : Limited a) (hz : Fat z)
    (he : z ^ 2 = Z ^ 2 + a / c) :
    Fat (-s * normal c⁻¹ (a, z) (p.drift t (a, z))) := by
  rw [Avg.Program.drift, normal_eq _ hc.ne hz.ne, mul_left_comm]
  refine (fat_two.mul hz).mul ?_
  refine fat_near (i.cone t ha hla hz.pos he) ?_

  -- The stream discrepancy times ticks² is Av regular here; in particular
  -- its directional derivative is limited.
  let F (y : Plane) := y.1 * p.eff t y
  let v : Plane := (1, (2 * c * z)⁻¹)
  have hv : Limited v := limited_one.prod ((fat_two.mul hc).mul hz).inv.limited
  have l := hla.prod hz.limited
  have d : DifferentiableAt 𝓡 F (a, z) := (i.stream_av t l).reg.diff
  have g := (M t).diff_stream (a, z)
  have j : AvRegAt (fun y => ticks ^ 2 * (F y - (M t).stream y)) (a, z) := by
    simp_rw [F, PolyB.stream, ← mul_sub, mul_left_comm (ticks ^ 2)]
    exact (AvRegAt.id l).fst.mul
      ((i.works.error_eff (t, _) l).comp_map (.prod (.const t) .id))
  have b := (j.cd hv).limited
  rw [dirDerivWithin_univ, fderiv_const_mul (d.fun_sub g), fderiv_fun_sub d g,
    smul_apply, sub_apply, smul_eq_mul] at b
  change -s * dirDerivWithin univ v F (a, z) ≈ₛ _
  unfold ANear
  rw [← mul_sub, dirDerivWithin_univ, dirDerivWithin_univ]
  actrop [hs, b, ticks_squared]

omit i [Score] in
theorem normal_av {f : Plane → Plane} {x} (hc : Fat c) (hx : Limited x)
    (j : AvRegAt f x) :
    AvRegAt (fun y => normal c⁻¹ y (f y)) x :=
  (((AvRegAt.const fat_two.limited).mul (AvRegAt.id hx).snd).mul j.snd).sub
    ((AvRegAt.const hc.inv.limited).mul j.fst)

theorem sign_small (hc : Fat c) (hZ : Fat Z) (hs : Limited s)
    (t) {y : Plane} (hy : Limited y)
    (ha : 0 ≤ y.1) (hz : 0 ≤ y.2) (he : Capture.cone c⁻¹ Z y ≺ₐ 1) :
    Fat (-s * normal c⁻¹ y (p.drift t y)) := by
  have v : Fat (Z ^ 2 + y.1 / c) := (hZ.pow 2).mono (by actrop [hZ.limited, hy.fst, hc.unit])
    (le_add_of_nonneg_right (div_nonneg ha hc.pos.le))
  obtain ⟨z, b, e, d⟩ := project (a := y.1) v hz (by
    rw [add_comm, ← sub_sub, div_eq_inv_mul]; exact he)
  have h := hy.fst.prod b.limited
  exact fat_near (i.sign_exact hc hs t ha hy.fst b e)
    (((AvRegAt.const hs.neg).mul (normal_av hc h (i.drift_av t h))).anear d)

end

/-! ## Test at infinity -/

section
variable (k : ℕ)

def pure (y : Plane) := y.1 * (zon 𝓡 k).eval y

theorem pure_av : AvReg (pure k) := by
  intro y hy
  have j := AvRegAt.after Bin.avReg_eval (.prod (.const (limited_zon k)) (.id hy))
  exact (AvRegAt.id hy).fst.mul j

theorem lead_av : AvReg (lead k) :=
  avReg_ham ((pure_av k).comp AvReg.id.snd) .id

variable {d c : 𝓡}

theorem strain_av (hd : Fat d) : AvReg (strain d) := by
  intro y hy
  exact ((AvRegAt.const hd.limited).mul (AvRegAt.id hy).fst).prod
    ((AvRegAt.const hd.inv.limited).mul (AvRegAt.id hy).snd)

theorem top_av (hd : Fat d) : AvReg (strainedLead k d) :=
  (strain_av hd).comp ((lead_av k).comp (strain_av hd.inv))

def rayPt (c z : 𝓡) : Plane := (c * z ^ 2, z)

theorem top_normal (hc : Fat c) (hd : Fat d) {z} (hz : Limited z) :
    normal c⁻¹ (rayPt c z) (strainedLead k d (rayPt c z)) =
      c⁻¹ * dirDerivWithin univ 1 (fun w => pure k (strain d⁻¹ (rayPt c w))) z := by
  have r : Limited (rayPt c z) := by unfold rayPt; actrop [hz, hc.limited]
  have j := pure_av k (strain_av hd.inv r).limited
  have e : HasRegularDerivAlongAt z 1 (fun w => strain d⁻¹ (rayPt c w))
      ((d⁻¹ * (c * (2 * z))) • ((1, 0) : Plane) + d • ((0, 1) : Plane)) := by
    simp only [strain, rayPt, inv_inv]
    jets
    simp
  rw [(e.after (pure k) j.reg).eqn, dirDerivWithin_add_dir,
    dirDerivWithin_smul_dir, dirDerivWithin_smul_dir]
  have h := hc.ne
  unfold pure
  simp [normal, strainedLead, lead, ham_dirDerivWithin, strain, rayPt]
  field_simp

theorem ray_ok (hc : Fat c) (hd : Fat d) (hr : Fat (-(zon 𝓡 k).eval (c / d, d)))
    {z} (hz : Fat z) :
    Fat (-normal c⁻¹ (rayPt c z) (strainedLead k d (rayPt c z))) := by
  have e w : pure k (strain d⁻¹ (rayPt c w)) =
      (c / d * w ^ (k + 2)) * (zon 𝓡 k).eval (c / d, d) := by
    have v : strain d⁻¹ (rayPt c w) = (w ^ 2 * (c / d), w * d) := by
      simp [strain, rayPt]
      constructor <;> ring
    rw [v, pure, Bin.eval_scale]
    ring
  rw [top_normal k hc hd hz.limited, ← mul_neg]
  simp_rw [e]
  apply hc.inv.mul
  generalize (zon 𝓡 k).eval (c / d, d) = b at *
  have j : HasRegularDerivAlongAt z 1 (fun w => c / d * w ^ (k + 2) * b)
      ((c / d * ((k + 2) * z ^ (k + 1))) * b) := by
    jets
    simp
  rw [j.eqn, ← mul_neg]
  have fk : Fat ((k : 𝓡) + 2) :=
    fat_two.mono ((show Limited (k : 𝓡) by simp).add fat_two.limited)
      (le_add_of_nonneg_left (by positivity))
  exact ((hc.div hd).mul (fk.mul (hz.pow _))).mul hr

end

variable [Score] {s c Z β σ : 𝓡} {tol : ℝ} {p : Avg.Program voice}
variable {M : 𝓡 → PolyB voice 𝓡} (i : Side s c Z β tol p M σ)
include i

theorem d_ok (t) : Fat (p.d t) :=
  (fat_one.div fat_two).between fat_two.limited (i.works.range_d t).1 (i.works.range_d t).2

theorem sign_large (hc : Fat c)
    (t) {y : Plane} (hy : Limited y) (hn : 1 ≼ₐ 2 * y.1 + y.2 ^ 2)
    (ha : 0 ≤ y.1) (hz : 0 ≤ y.2) (he : Capture.cone c⁻¹ 0 y ≺ₐ 1) :
    Fat (-normal c⁻¹ y (strainedLead voice (p.d t) y)) := by
  simp only [Capture.cone, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
  have u : 1 ≼ₐ y.1 := by actrop [he, hn, hc.unit]
  have a : Fat y.1 := ⟨lt_of_le_of_ne ha (by ctrop [u]), limited_real.mp hy.fst, u⟩
  obtain ⟨z, fz, e, d⟩ := project (a := y.1) (hc.inv.mul a) hz he
  rw [show (y.1, z) = rayPt c z by simp [rayPt, e, hc.ne]] at d
  have r := d.symm.limited hy
  exact fat_near (ray_ok voice hc (i.d_ok t) (i.ray t) fz)
    ((normal_av hc r (top_av voice (i.d_ok t) r)).neg.anear d)

public theorem guarded (hc : Fat c) (hZ : Fat Z) (hs : Limited s) :
    Guarded c⁻¹ Z p s where
  small t _ hy ha hz he :=
    have f := i.sign_small hc hZ hs t hy ha hz he
    ⟨by simpa using f.pos, by actrop [f.unit, hs]⟩
  large t _ hy hn ha hz he :=
    have f := i.sign_large hc t hy hn ha hz he
    ⟨by simpa using f.pos, by ctrop [f.unit]⟩

end HarmonicTransfer.MovingLoop.Side

end

end OAI.MathematicalPhysics.NavierStokes
