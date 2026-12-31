module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.Prism.PrismLayer
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Charge and degree change for a bounded lattice
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open _root_.Filter _root_.Topology Place

variable {R : Arith} [LMS.CompletionTheory.{0}] [LengthComplete R.G]
  {v : R.Place} (s : Specialization v) [s.Good] (A : Row R.B)

theorem prismSystem_J [LMS.JTheory.{0}] (x : R.generic A) (z : v.system A) :
    (s.prismSystem A).J (A.toScore x) ⟨z⟩ = A.dim * s.solar.J x z := by
  apply Tendsto.limUnder_eq
  refine (tendsto_const_nhds.mul (s.solar.laws.J_seq x z)).congr' ?_
  refine .of_forall fun t => ?_
  have h := (s.sends_app (dilate t x)).send_eq
  rw [Row.toScore_dilate, Score2.dilate_eq] at h
  have h' : (s.prismSystem A).send ((A.toScore x).toScore.scale t) = ⟨s.solar (dilate t x)⟩ := h
  have d : (A.toScore x).d2 0 ^ 2 = A.dim * dist x 0 ^ 2 := Row.dist_toScore_sq x 0
  dsimp only
  rw [h', ← dist_eq_d₂, Weight.dist_sq, d]
  simp only [Row.coe_dimPos]
  ring

theorem J_lat {a b : ℝ} (hab : a ≤ b) (x : v.Lat A.bdl)
    (ha : v.scalarLat A.bdl a ≤ x) (hb : x ≤ v.scalarLat A.bdl b) (U : A.bdl.Cut) :
    (s.prismSystem A).J (.ind U) ⟨x.pt⟩ =
      rk (s.strip a b A.bdl U ⊓ x) - (A.dim - rk U) * a := by
  have := BTMetric.rankCC (v.Total A)
  have lo : shift (0 : v.Total A) a ≤ ⟨x.pt⟩ := by
    change shift 0 a ≤ x.pt
    rwa [← Lat.pt_scalarLat, Lat.pt_le]
  have hi : (⟨x.pt⟩ : v.Total A) ≤ shift 0 b := by
    change x.pt ≤ shift 0 b
    rwa [← Lat.pt_scalarLat, Lat.pt_le]
  rw [(s.prismSystem A).J_ind hab lo hi, Prism.fee_evaluate, Weight.rk_def,
    Weight.val_inf, s.strip_prismSystem _ hab, ← Lat.pt_inf, Lat.rank_pt,
    Row.coe_dimPos, mul_div_cancel₀ _ A.dim_ne_zero, rk_shift, Weight.mass_eq,
    Row.coe_dimPos, LMS.mass, mul_one]
  have h : rk (0 : v.Total A) = 0 := by simp [Weight.rk_def]
  rw [h]
  ring

theorem d_J_lat (x : v.Lat A.bdl) (U : A.bdl.Cut) :
    x.form.d U = A.bdl.d U + ↑(v.weight * (s.prismSystem A).J (.ind U) ⟨x.pt⟩) := by
  obtain ⟨a,ha⟩ := x.exists_scalar_le
  obtain ⟨b,hb⟩ := x.exists_le_scalar
  have hab : a ≤ b := by
    have h := rk_mono (ha.trans hb)
    rw [Lat.scalarLat_eq, Lat.scalarLat_eq, rk_shift, rk_shift] at h
    exact (mul_le_mul_iff_right₀ A.dim_pos).mp (le_of_add_le_add_left h)
  rw [s.d_lat hab _ U x ha hb, s.J_lat A hab x ha hb U]
  rfl

theorem d_solar_lat [LMS.JTheory.{0}] (x : v.Lat A.bdl) (U : A.bdl.Cut) :
    x.form.d U = A.bdl.d U +
      ↑(v.weight * (A.dim * s.solar.J (A.ofScore (.ind U)) x.pt)) := by
  rw [s.d_J_lat A x U, ← s.prismSystem_J A]
  rfl

theorem J_strip {t : ℝ} (ht : 0 ≤ t) (U V : A.bdl.Cut) :
    (s.prismSystem A).J (.ind U) ⟨(s.strip 0 t A.bdl V).pt⟩ =
      rk (s.strip 0 t A.bdl U ⊓ s.strip 0 t A.bdl V) := by
  have h : v.scalarLat A.bdl 0 ≤ s.strip 0 t A.bdl V := by
    simpa only [min_eq_left ht] using s.strip_lower 0 t A.bdl V
  rw [s.J_lat A ht _ h (s.strip_upper _ _ _ _)]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
