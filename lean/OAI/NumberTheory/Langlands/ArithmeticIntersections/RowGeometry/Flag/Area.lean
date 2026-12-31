module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Triangle area and envelope

After dropping duration D h the level goes down by h. This gives a rank
recurrence with quadratic error, hence exact area. It also proves
maximality under age bounds after all these drops.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag

private lemma quadratic {F : ℝ → ℝ} {b C : ℝ} (b0 : 0 ≤ b) (z : F 0 = 0)
    (step : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b →
      C * x * (y-x) ≤ F y - F x ∧ F y - F x ≤ C * y * (y-x)) :
    F b = C * b^2 / 2 := by
  let G := fun x => F x - C * x^2 / 2
  have aux (n : ℕ) (x y) (x0 : 0 ≤ x) (xy : x ≤ y) (yb : y ≤ b) :
      |G y - G x| ≤ (1/2:ℝ)^n * (C * (y-x)^2 / 2) := by
    induction n generalizing x y with
    | zero =>
      obtain ⟨l,r⟩ := step x y x0 xy yb
      unfold G
      rw [pow_zero,one_mul,abs_le]
      constructor <;> linarith
    | succ n ih =>
      have l : x ≤ (x+y)/2 := by linarith
      have r : (x+y)/2 ≤ y := by linarith
      refine (abs_sub_le _ (G ((x+y)/2)) _).trans ?_
      refine (add_le_add (ih _ _ (x0.trans l) r yb) (ih _ _ x0 l (r.trans yb))).trans_eq ?_
      rw [pow_succ]
      ring
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have h := ge_of_tendsto' (p.mul_const _) (fun n => aux n 0 b le_rfl b0 le_rfl)
  simpa [G,z,sub_eq_zero] using h

private lemma area {F : ℝ → ℝ} {a v C : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (z : F 0 = 0)
    (step : ∀ x y, 0 ≤ x → x ≤ y → y ≤ v →
      C * min a x * (y-x) ≤ F y - F x ∧ F y - F x ≤ C * min a y * (y-x)) :
    F v = C * (min a v * v - (min a v)^2 / 2) := by
  have q : F (min a v) = C * (min a v)^2 / 2 := by
    apply quadratic (le_min a0 v0) z
    intro x y x0 xy yl
    obtain ⟨ya,yv⟩ := le_min_iff.mp yl
    simpa only [min_eq_right ya, min_eq_right (xy.trans ya)] using step x y x0 xy yv
  obtain ⟨l,r⟩ := step (min a v) v (le_min a0 v0) (min_le_right ..) le_rfl
  rw [min_eq_right (min_le_left a v)] at l
  rw [q] at l r
  linarith

variable {α : Type*} [Lattice α] [OrderBot α] [Ranked α] [Flow α]
variable (E : Flag α) {a v D : ℝ} {x : α}

/-- Age bounds (duration can be arbitrary). -/
@[expose] def Sloped (D v : ℝ) (x : α) : Prop :=
  ∀ s, 0 ≤ s → s ≤ v → E.At (v-s) (skip (D*s) x)

lemma tri_sloped (pos : 0 < D) (v) : E.Sloped D v (E.tri D v) := by
  intro s s0 sv
  rw [E.skip_tri pos v s0]
  exact E.at_tri pos (sub_nonneg.mpr sv)

lemma sloped (pos : 0 < D) (h : x ≤ E.tri D v) : E.Sloped D v x :=
  fun s s0 sv => (E.tri_sloped pos v s s0 sv).of_le ((sends (mul_nonneg pos.le s0)).mono h)

private lemma area_cap (pos : 0 < D) (v0 : 0 ≤ v) (age : E.At a x)
    (slope : E.Sloped D v x) (cap : E.cap D a v ≤ x) :
    rk x = E.rate * D * (min a v * v - (min a v)^2 / 2) := by
  let y (t : ℝ) := skip (D * (v-t)) x
  have at_y {t} (t0 : 0 ≤ t) (tv : t ≤ v) : E.At (min a t) (y t) := by
    have b := slope (v-t) (sub_nonneg.mpr tv) (sub_le_self _ t0)
    rw [sub_sub_cancel] at b
    exact (age.after (mul_nonneg pos.le (sub_nonneg.mpr tv))).min b
  have yv : y v = x := by simp [y,skip_zero]
  rw [← yv]
  apply area (F := fun t => rk (y t)) age.1 v0
  · have h := at_y le_rfl v0
    rw [min_eq_right age.1] at h
    rw [h.zero,rk_bot]
  intro t u t0 tu uv
  have du := mul_nonneg pos.le (sub_nonneg.mpr uv)
  have de := mul_nonneg pos.le (sub_nonneg.mpr tu)
  have e : skip (D * (u-t)) (y u) = y t := by
    dsimp [y]
    rw [skip_skip du de]
    ring_nf
  rw [← e, ← rk_front de]
  constructor
  · have mn := le_min age.1 t0
    have inc : E.rect (min a t) (D * (u-t)) ≤ y u := by
      have h := (sends du).mono cap
      rw [E.skip_cap pos _ _ (sub_nonneg.mpr uv), sub_sub_cancel] at h
      exact (E.into pos mn de (min_le_left ..) (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (min_le_right a t) _) pos.le)).trans h
    refine le_trans ?_ (rk_mono (le_front de inc (E.skip_self mn de)))
    rw [E.rank mn de]
    exact le_of_eq (by ring)
  · have h := at_y (t0.trans tu) uv
    refine (rk_mono (h.front_bound de)).trans_eq ?_
    rw [E.rank h.1 de]
    ring

lemma rank_cap (pos : 0 < D) (a0 : 0 ≤ a) (v0 : 0 ≤ v) :
    rk (E.cap D a v) = E.rate * D * (min a v * v - (min a v)^2 / 2) :=
  E.area_cap pos v0 (E.at_cap pos a0 v)
    (E.sloped pos (E.cap_tri pos ..)) le_rfl

lemma rank_cap_high (pos : 0 < D) (a0 : 0 ≤ a) (av : a ≤ v) :
    rk (E.cap D a v) = E.rate * D * (a*v - a^2 / 2) := by
  rw [E.rank_cap pos a0 (a0.trans av), min_eq_left av]

lemma rank_tri (pos : 0 < D) (v0 : 0 ≤ v) :
    rk (E.tri D v) = E.rate * D * (v^2 / 2) := by
  rw [tri,E.rank_cap_high pos v0 le_rfl]
  ring

lemma rank_drop (pos : 0 < D) (a0 : 0 ≤ a) {s} (s0 : 0 ≤ s) (high : a+s ≤ v) :
    rk (E.cap D a v) - rk (E.cap D a (v-s)) = E.rate * D * a * s := by
  rw [E.rank_cap_high pos a0 (by linarith : a ≤ v),
      E.rank_cap_high pos a0 (by linarith : a ≤ v-s)]
  ring

lemma into_cap (pos : 0 < D) (v0 : 0 ≤ v) (age : E.At a x) (slope : E.Sloped D v x) :
    x ≤ E.cap D a v := by
  apply sup_eq_left.mp
  symm
  apply eq_of_le_of_rk_ge le_sup_left
  rw [E.rank_cap pos age.1 v0]
  refine le_of_eq (E.area_cap pos v0 ((E.at_cap pos age.1 v).sup age) ?_ le_sup_left)
  intro s s0 sv
  rw [(sends (mul_nonneg pos.le s0)).sup]
  exact (E.sloped pos (E.cap_tri pos a v) s s0 sv).sup (slope s s0 sv)

lemma le_cap (pos : 0 < D) (h : x ≤ E.tri D v) (age : E.At a x) : x ≤ E.cap D a v := by
  rcases le_total 0 v with v0|v0
  · exact E.into_cap pos v0 age (E.sloped pos h)
  · exact (h.trans_eq (E.tri_nonpos pos v0)).trans bot_le

lemma common (F : Flag α) (pos : 0 < D) (rate : E.rate = F.rate)
    (inc : ∀ v, 0 ≤ v → F.At v (E.tri D v)) (v : ℝ) : E.tri D v = F.tri D v := by
  rcases le_total v 0 with v0|v0
  · rw [E.tri_nonpos pos v0,F.tri_nonpos pos v0]
  apply eq_of_le_of_rk_ge
  · refine F.into_cap pos v0 (inc v v0) (fun s s0 sv => ?_)
    rw [E.skip_tri pos _ s0]
    exact inc _ (sub_nonneg.mpr sv)
  · rw [E.rank_tri pos v0,F.rank_tri pos v0,rate]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag
