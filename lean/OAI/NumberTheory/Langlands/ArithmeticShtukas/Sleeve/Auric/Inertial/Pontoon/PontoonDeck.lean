module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Pontoon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Inboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Enamel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Tiptoe
import OAI.NumberTheory.Langlands.Reservoir.Fed.AqueductRate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Calibration

/-! # The pontoon carries peeled tips -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open Supply PIT DG UpperHalfPlane
namespace Auric.Inertial

variable {x : Auric K S A U} {t : ℚ} {w d : Width}

namespace Pontoon

variable {X : x.Inertial} (c : X.Pontoon w t)

lemma thin (M) :
    (c.dvt.P I).Icc (-1/128) (1/128) (c.L.obj ((Db.up (basin U (line A) w)).obj M)) :=
  c.fed.up_icc (fun a => c.slim (c.pack_post a)) M

lemma gloss : Gloss (X := X) c.L t where
  layer := c.f.tip_tight (X.ship.wet w) (X.pos.slice I) c.fed
  narrow := narrow_up (fun M => by rw [← neg_div]; exact c.thin M)
  fixed a := ⟨_, c.pack_post a, fun _ => c.tip_lands a⟩

open Real in
lemma bounded :
    ∃ C : ℝ, ∀ v, (c.dvt.P I).mass (c.L.obj v) ≤ C * c.dvt.Q.mass v := by
  have ps : 0 < sin (π * (1/4)) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  refine ⟨_, c.fed.mass_bound (a := -1/2) (d := 1/4) (by norm_num) (by norm_num) ?_
    (mul_div_cancel₀ _ ps.ne').symm.le⟩
  intro a
  exact (c.slim (c.pack_post a)).widen (by norm_num) (by norm_num)

lemma lower_exact : TriCat.Exact (C := c.dvt.Coef) (D := c.dvt.dial.C.triCat) c.lower :=
  c.cabin.exact.comp (c.dvt.view I).exact

lemma covers (z) : ∃ C : ℝ, ∀ v,
    ((x.dial w).price z).mass (c.lower.obj v) ≤ C * c.dvt.Q.mass v := by
  obtain ⟨i, bd⟩ := c.bounded
  obtain ⟨j, pos, pay⟩ := c.f.bay.tidal (X.pos.slice I) (X.pos.slice z)
  refine ⟨j * i, fun v => (pay _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (((c.dvt.view I).mass _).trans_le (bd v)) pos

lemma board : Inboard c.dvt.Q (c.dvt.home t) c.lower :=
  Inboard.of_tip c.lower_exact c.covers fun d e a =>
    ⟨_, ⟨_, c.pack_post a, d, e, rfl⟩, c.tip_lands a e⟩
