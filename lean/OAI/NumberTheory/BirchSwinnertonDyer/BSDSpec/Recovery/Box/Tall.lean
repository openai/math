module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Band.Margin
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tall boxes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set FP
open Complex (I)

def bin (q : ℚ) : ℕ := ⌊q⌋.toNat

theorem bin_fast {α : Type} [Code α] {q : α → ℚ} (h : F q) :
    F (fun x => ((bin (q x)):ℤ)) := by
  simp only [bin,Int.ofNat_toNat]
  fun_prop

theorem bin_range (q : ℚ) {u v : ℝ} (hu : 1 ≤ u)
    (hl : 2*u ≤ q) (hh : (q:ℝ) ≤ v) :
    u ≤ (bin q:ℝ) ∧ (bin q:ℝ) ≤ v := by
  have qp : 0 ≤ q := by exact_mod_cast (show (0:ℝ) ≤ q by linarith)
  have z : (bin q:ℤ) = ⌊q⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr qp)
  have a := Int.lt_floor_add_one q
  have b := Int.floor_le q
  rw [← z,Int.cast_natCast] at a b
  have a' : (q:ℝ) < bin q + 1 := by exact_mod_cast a
  have b' : (bin q:ℝ) ≤ q := by exact_mod_cast b
  constructor <;> linarith

namespace Tall

def tune (z : Settings) (y l r : ℚ) (B : ℕ) : Band :=
  { y
    b := bin (r/8)
    d := bin (l/(128*z.2.2.2))
    h := scale z.1 z.2.2.2
    g := z.2.1
    fuel := B^2
    core := z.2.2.1 + 3^(3*scale z.1 z.2.2.2) }

abbrev Inputs := Settings × ℚ × ℚ × ℚ × ℕ × Tape × Query

theorem fast : Band.Fast (fun i : Inputs => tune i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1) := by
  constructor <;> dsimp only [tune,scale]
  · fun_prop
  · exact bin_fast (by fun_prop)
  · exact bin_fast (by fun_prop)
  · fun_prop
  · fun_prop
  · fun_prop
  · push_cast; fun_prop

theorem duration {M u : ℕ} (hu : 10 ≤ u) : (100:ℝ) ≤ scale M u := by
  unfold scale; push_cast
  grw [← show (10:ℝ) ≤ u by exact_mod_cast hu]
  linarith

theorem late (P h : ℕ) : exp (3*h) ≤ ((P + 3^(3*h) : ℕ):ℝ) := by
  push_cast
  rw [show (3:ℝ)*h = ((3*h : ℕ):ℝ)*1 by simp]
  grw [exp_nat_mul,exp_one_lt_three]
  linarith

theorem late_pow (P h g : ℕ) (hh : (100:ℝ) ≤ h) :
    exp (10*h) ≤ ((P + 3^(3*h) : ℕ):ℝ) ^ (8*h + 4*g) := by
  grw [← late, ← exp_nat_mul]
  apply exp_le_exp.mpr
  push_cast
  have hi : 10 ≤ 3*(8*(h:ℝ)+4*g) := by linarith
  linarith [mul_le_mul_of_nonneg_right hi (show (0:ℝ) ≤ h by positivity)]

theorem sparse {R W h : ℝ} (rw0 : 0 ≤ R) (wp : 0 < W) (hh : 100 ≤ h) :
    exp (-10*h) * R / W * exp (5*h+log W) ≤ R/32 := by
  have e : exp (-10*h) * exp (5*h) = (exp (5*h))⁻¹ := by
    rw [← exp_add,←exp_neg]
    congr 1; ring
  calc
    _ = R / exp (5*h) := by
      rw [exp_add,exp_log wp, div_eq_mul_inv R, ← e]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left rw0 (by norm_num) (by linarith [add_one_le_exp (5*h)])

theorem error {R W h : ℝ} (rw0 : 0 ≤ R) (w1 : 1 ≤ W) (hh : 100 ≤ h) :
    exp (-10*h) * R / (W * Real.sqrt W * log (2 * W)) * log W * exp (5*h+3*log W/2)
      ≤ R/32 := by
  have wp : 0 < W := by linarith
  have lp : 0 < log (2*W) := log_pos (by linarith)
  have sl : log W ≤ log (2*W) := log_le_log wp (by linarith)
  calc
    _ ≤ exp (-10*h) * R / (W * Real.sqrt W * log (2 * W)) * log (2*W)
        * exp (5*h+3*log W/2) := by gcongr
    _ = exp (-10*h) * R / W * exp (5*h+log W) := by
      rw [show 5*h+3*log W/2 = 5*h+log W+log (Real.sqrt W) by rw [log_sqrt wp.le]; ring,
        exp_add (5*h+log W),exp_log (by positivity)]
      generalize log (2*W) = t at lp ⊢
      field_simp
    _ ≤ _ := sparse rw0 wp hh

theorem fuel {R W h B : ℝ} (lo : exp (10*h) ≤ W) (hi : W ≤ B)
    (k : 1 ≤ exp (-10*h) * R / W) :
    R ≤ B^2 * (exp (-10*h) * R / W)^2 := by
  have wp : 0 < W := (exp_pos _).trans_le lo
  calc
    _ = (exp (10*h) * W) * (exp (-10*h) * R / W) := by
      rw [neg_mul,exp_neg]
      field_simp
    _ ≤ _ := mul_le_mul
      (by rw [sq]; exact mul_le_mul (lo.trans hi) hi wp.le (wp.le.trans hi))
      (le_self_pow₀ k (by decide)) (by linarith) (sq_nonneg _)

theorem depth {L u : ℝ} {l : ℚ} (hu : 0 < u) (hl : 1000*u ≤ L)
    (a : L / 2 ≤ l) (b : (l : ℝ) ≤ 2*L)
    (q : ℚ) (eq : (q : ℝ) = l / (128*u)) :
    L/u/512 ≤ bin q ∧ (bin q : ℝ) ≤ L/u/64 := by
  apply bin_range
  · field_simp; linarith
  · rw [eq]; field_simp; linarith
  · rw [eq]; field_simp; linarith

theorem charge {M u : ℕ} {L d : ℝ} (hu : (0:ℝ) < u) (hl : 0 < L) (hd : L/u/512 ≤ d) :
    Lens.bulk M * L ≤ d * scale M u := by
  grw [← hd]
  unfold scale Lens.bulk
  push_cast
  field_simp
  linarith

theorem tall (detectors : Lens.Detectors) : TallBoxes := by
  obtain ⟨f, ff, ok⟩ := detectors
  refine ⟨_, fast.decode ff (d := fun i => i.2.2.2.2.2) (by fun_prop), ?_⟩
  intro M g P u Y L R W c hu hl hL hR hW small y l r B co lower upper budget
  let s : Scene := ⟨M, Y, L, R, L / u, c * R / W, c * R / (W * Real.sqrt W * log (2 * W))⟩
  let t := tune (M,g,P,u) y l r B
  suffices h : t.Margin s W (log W) from h.ready.reads ok (Nat.le_add_right ..)
  have u10 : (10:ℝ) ≤ u := by exact_mod_cast hu
  have up : (0:ℝ) < u := by linarith
  have lateCore : (t.core : ℝ)^(t.offset + 4*t.g) ≤ W := by
    rw [start,Nat.cast_pow] at hW; exact hW
  have hh := duration (M := M) hu
  have lo := (late_pow P _ g hh).trans lateCore
  have w1 : 1 ≤ W := (one_le_exp_iff.mpr (by positivity)).trans lo
  have wp : 0 < W := by linarith
  have et := exp_log wp
  have k : 1 ≤ c * R / W := (one_le_div wp).mpr small
  have k' : 1 ≤ s.k := k

  have m : 1000 ≤ L / u := (le_div_iff₀ up).mpr hl
  obtain ⟨a,b⟩ : R / 32 ≤ (t.b:ℝ) ∧ (t.b:ℝ) ≤ R/4 := by
    apply bin_range
    · linarith
    · push_cast; linarith
    · push_cast; linarith
  obtain ⟨a',b'⟩ : L/u/512 ≤ (t.d:ℝ) ∧ (t.d:ℝ) ≤ L/u/64 :=
    depth up hl co.2.1 co.2.2 _ (by push_cast; rfl)
  have rb : (t.b:ℝ) ≤ R := by linarith
  have rp : 0 ≤ R := by linarith

  refine ⟨hh,k',?_,?_,?_,co.1,?_,?_,rb.trans hR,
    charge up (by linarith) a',Or.inr (late P _),lateCore.trans et.ge,et.ge,
    (sparse rp wp hh).trans a,(error rp w1 hh).trans a⟩
  · have logp : 0 < log (2*W) := log_pos (by linarith)
    dsimp only [s,c,rate]
    positivity
  · change _ ≤ ((B^2 : ℕ):ℝ) * _
    rw [Nat.cast_pow]
    exact rb.trans (fuel lo budget k)
  · exact_mod_cast (show (t.d:ℝ) ≤ t.b by linarith)
  · change _ ≤ R; linarith
  · change _ ≤ L / u; linarith

end Tall

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
