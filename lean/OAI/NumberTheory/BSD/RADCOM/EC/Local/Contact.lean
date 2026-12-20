module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height
import OAI.NumberTheory.RankCircuits.EC.Parameter
import OAI.NumberTheory.RankCircuits.EC.Metric
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Principal
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa

/-!
# Finite-place contacts

Ultrametric inequality, contacts of multiples, realizing contact
depths by scalars. Also separation at all places.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open OAI.NumberTheory.RankCircuits.EC

variable (E : Curve) {p : Nat.Primes} {r : RP}

public section

theorem contact_pos (v : Abs r) (P : E.Point KB) :
    0 < E.contact v P ↔ 1 < v.abs P.x := by
  rw [contact, div_pos_iff_of_pos_right (by norm_num),
    Real.log_pos_iff (by positivity), lt_max_iff]
  simp

theorem ne_zero_of_contact {v : Abs r} {P : E.Point KB} (h : 0 < E.contact v P) :
    P ≠ 0 := by
  rintro rfl
  simp at h

theorem contact_sub_swap (v : Abs r) (P Q) :
    E.contact v (P-Q) = E.contact v (Q-P) := by rw [← contact_neg, neg_sub]

end

section
variable (v : Abs (some p))

open Classical in
private def disk (P : E.Point KB) : ℝ :=
  if P = 0 then 0 else Real.exp (- E.contact v P)

private theorem disk_eq {P : E.Point KB} (hp : P ≠ 0) :
    E.disk v P = Real.exp (- E.contact v P) :=
  ite_eq_right hp

private theorem disk_world (g : ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p)
    (hg : ∀ x, (World.fin g).v (algebraMap KB ℂ x) = v.abs x) (P) :
    E.disk v P = E.geo.rho (.fin g) (E.uniform (E.uc P)) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp [disk]
  have e := E.geo.rho_x (.fin g) (P := E.uniform (E.uc P)) (by simpa)
  have pos := E.geo.rho_pos (.fin g) (P := E.uniform (E.uc P)) (by simpa)
  rw [x_uniform, x_uc, hg] at e
  have h := congrArg Real.log e
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_one] at h
  push_cast at h
  rw [E.disk_eq _ hp, ← Real.exp_log pos]
  congr 1
  unfold contact
  linarith

private theorem disk_lt_one (P) :
    E.disk v P < 1 ↔ P = 0 ∨ 0 < E.contact v P := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp [disk]
  rw [E.disk_eq _ hp, Real.exp_lt_one_iff]
  simp [hp]

private theorem disk_add (P Q) :
    E.disk v (P + Q) ≤ max (E.disk v P) (E.disk v Q) := by
  obtain ⟨g,hg⟩ := v.exists_finite
  simp only [E.disk_world _ g hg, map_add]
  exact E.geo.rho_ultra ..

public section

theorem contact_add {P Q} (hne : P + Q ≠ (0 : E.Point KB)) :
    min (E.contact v P) (E.contact v Q) ≤ E.contact v (P + Q) := by
  rcases eq_or_ne P 0 with rfl|hp
  · rw [zero_add]; exact min_le_right ..
  rcases eq_or_ne Q 0 with rfl|hq
  · rw [add_zero]; exact min_le_left ..
  simpa only [E.disk_eq _ hp, E.disk_eq _ hq, E.disk_eq _ hne, le_max_iff,
    Real.exp_le_exp, neg_le_neg_iff, ← min_le_iff] using E.disk_add v P Q

theorem contact_sub {P Q} (hne : P ≠ (Q : E.Point KB)) :
    min (E.contact v P) (E.contact v Q) ≤ E.contact v (P - Q) := by
  rw [sub_eq_add_neg]
  simpa using E.contact_add v (show P + -Q ≠ 0 by simpa [← sub_eq_add_neg, sub_eq_zero])

/-- Closed-point contact subgroup. -/
def closeGroup : AddSubgroup (E.Point KB) where
  carrier := {P | P = 0 ∨ 0 < E.contact v P}
  zero_mem' := Or.inl rfl
  neg_mem' := by simp
  add_mem' := by
    intro P Q hp hq
    exact (E.disk_lt_one v _).mp ((E.disk_add ..).trans_lt
      (max_lt ((E.disk_lt_one v _).mpr hp) ((E.disk_lt_one v _).mpr hq)))

theorem mem_closeGroup {P} :
    P ∈ E.closeGroup v ↔ P = 0 ∨ 0 < E.contact v P := by rfl

open Filter in
theorem closeGroup_cofinite {P : E.Point KB} (hne : P ≠ 0) :
    ∀ᶠ p in cofinite, ∀ v : Abs (some p), P ∉ E.closeGroup v := by
  filter_upwards [RP.cofinite_iff.mp (E.contact_cofinite P)] with p hp v
  simp [mem_closeGroup, hne, hp v]

theorem contact_nsmul {P} (h : 0 < E.contact v P)
    {n : ℕ} (hn : ¬p.val ∣ n) :
    E.contact v (n • P) = E.contact v P := by
  have hd := (E.disk_lt_one v P).mpr (.inr h)
  have e : E.disk v (n • P) = E.disk v P := by
    obtain ⟨g,hg⟩ := v.exists_finite
    simp only [E.disk_world _ g hg, map_nsmul] at hd ⊢
    exact E.geo.rho_unit _ hd ((World.v_nat_unit g n).mpr hn)
  rw [E.disk_eq _ (E.ne_zero_of_contact h)] at e
  rcases eq_or_ne (n • P) 0 with h0|hne
  · rw [h0, disk, ite_eq_left rfl] at e
    exact ((Real.exp_ne_zero _) e.symm).elim
  rwa [E.disk_eq _ hne, Real.exp_eq_exp, neg_inj] at e

theorem contact_zsmul {P} (h : 0 < E.contact v P)
    {n : ℤ} (hn : ¬(p.val : ℤ) ∣ n) :
    E.contact v (n • P) = E.contact v P := by
  cases n with
  | ofNat n =>
    change ¬ (p.val : ℤ) ∣ (n : ℤ) at hn
    simpa using E.contact_nsmul v h (n := n) (by exact_mod_cast hn)
  | negSucc n =>
    have : ¬(p.val : ℤ) ∣ ((n+1 : ℕ) : ℤ) := by simpa using hn
    rw [negSucc_zsmul, contact_neg]
    exact E.contact_nsmul v h (by exact_mod_cast this)

theorem contact_param {P} (h : 0 < E.contact v P) :
    v.abs (P.x / P.y) = Real.exp (-E.contact v P) := by
  obtain ⟨g,hg⟩ := v.exists_finite
  have hd := (E.disk_lt_one v P).mpr (.inr h)
  rw [E.disk_world _ g hg] at hd
  rw [← E.disk_eq _ (E.ne_zero_of_contact h), E.disk_world _ g hg, ← E.geo.v_param _ hd,
    Model.param, x_uniform, x_uc, y_uniform, y_uc, ← map_div₀, hg]

theorem exists_contact_value {F : NF} {P} (hp : P ∈ E.rational F) :
    ∃ a ∈ F, v.abs a = Real.exp (-E.contact v P) := by
  rcases (E.contact_nonneg v P).eq_or_lt with h|h
  · exact ⟨1, F.field.one_mem, by rw [← h, neg_zero, Real.exp_zero, map_one]⟩
  obtain ⟨hx,hy⟩ := E.mem_rational.mp hp
  exact ⟨_, F.field.div_mem hx hy, E.contact_param v h⟩

theorem contact_y (P) :
    Real.exp (3 * E.contact v P) = max 1 (v.abs P.y) := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  obtain ⟨g,hg⟩ := v.exists_finite
  have h := E.geo.rho_y (.fin g) (P := E.uniform (E.uc P)) (by simpa)
  rw [y_uniform, y_uc, hg, ← E.disk_world _ g hg, E.disk_eq _ hp,
    ← Real.exp_nat_mul, mul_neg, Real.exp_neg] at h
  push_cast at h
  exact (inv_mul_eq_one₀ (Real.exp_ne_zero _)).mp h

end
end

private theorem sep_arch (σ : Emb KB none) (x : ℝ) (hx : 0 < x) :
    ∃ C, ∀ P, x ≤ ‖E.arch σ P‖ → E.contact σ.av P ≤ C := by
  have hc : 0 < (E.geo.Cgeo : ℝ) := lt_of_lt_of_le one_pos E.Cgeo_ge
  refine ⟨- Real.log (x / E.geo.Cgeo) + Real.log E.geo.Cgeo / 2, ?_⟩
  intro P hp
  have hp0 : P ≠ 0 := by
    rintro rfl
    simpa using hx.trans_le hp
  have h : x / E.geo.Cgeo ≤ E.deltaV σ.av P :=
    (div_le_iff₀' hc).mpr (hp.trans (E.arch_bound σ P).2)
  have l := Real.log_le_log (by positivity) h
  have e := (abs_le.mp (E.contact_sub_lheight P σ.av)).2
  rw [lheight_apply, E.greenV_of_ne _ hp0] at e
  linarith

/-- Two translates cannot simultaneously have large contact at a fixed place. -/
public theorem contact_sep (v : Abs r) {D} (hd : D ≠ (0 : E.Point KB)) :
    ∃ C, ∀ P Q, P - Q = D → min (E.contact v P) (E.contact v Q) ≤ C := by
  cases r with
  | some p =>
    refine ⟨E.contact v D, ?_⟩
    rintro P Q rfl
    exact E.contact_sub v (sub_ne_zero.mp hd)
  | none =>
    obtain ⟨σ,rfl⟩ := Emb.av_surjective v
    have d := norm_pos_iff.mpr ((E.arch_eq_zero σ D).not.mpr hd)
    obtain ⟨C,hC⟩ := E.sep_arch σ _ (half_pos d)
    refine ⟨C, ?_⟩
    rintro P Q rfl
    rcases le_total ‖E.arch σ Q‖ ‖E.arch σ P‖ with h|h
    · apply min_le_of_left_le
      apply hC
      rw [map_sub]
      linarith [norm_sub_le (E.arch σ P) (E.arch σ Q)]
    · apply min_le_of_right_le
      apply hC
      rw [map_sub]
      linarith [norm_sub_le (E.arch σ P) (E.arch σ Q)]

end OAI.NumberTheory.BSD.RADCOM.Curve
