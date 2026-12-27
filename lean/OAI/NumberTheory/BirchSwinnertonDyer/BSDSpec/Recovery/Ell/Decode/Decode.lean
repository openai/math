module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Detector.Detector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime

/-!
Certification and decoding. Exact rational decisions, given a function
`e` returning approximate readings. Caps on all unary parameters.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Complex
open scoped Real Topology

namespace BSDSpec.Recovery.Ell
open Kernel

namespace Decode
open Detector

def digits (b : ℕ) (x : ℚ) := 1 + min b ⌊4*x+1⌋₊
def limit (d : ℕ) := 10^9 * d^2

def vector (d : ℕ) (e : ℕ → ℚ) : List ℤ :=
  (List.range (limit d + 1)).map fun i => round (e i)

def packet (b : ℕ) (v : ℚ) (e : ℕ → ℚ) : Packet :=
  let d := digits b (e 1)
  if 10^45 * v * limit d ≤ b then (2^d, vector d e) else (0, [])

/-- Isogeny input, instantiated separately. -/
structure Registry : Prop where
  prime : PrimeTest
  bound {T N} : Curve T N → T.Bound N
  level {T U N M} : Curve T N → Curve U M → T.A.Isogenous U.A → N = M

/-! ## Identification width -/

variable {T : Target} {N : ℕ}

private theorem size {d : ℕ} (hd : 0 < d) : d ≤ limit d := by
  unfold limit
  nlinarith

private theorem digits_pos (b x) : 0 < digits b x := by
  unfold digits
  omega

private theorem covers {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    (h : K ≤ 2^d * 2^d) :
    width 1 K ≤ limit d := by
  have lo : 0 ≤ Real.log (2^9 * K) := by
    refine Real.log_nonneg ?_
    norm_cast; omega
  have hi : Real.log (2^9 * K) ≤ 11*d := by
    calc
      _ ≤ Real.log (2^(9+(d+d))) := by
        refine Real.log_le_log (by positivity) ?_
        rw [pow_add, pow_add]
        gcongr
        exact_mod_cast h
      _ ≤ _ := by
        rw [Real.log_pow]
        refine (mul_le_of_le_one_right (by positivity)
          (by linarith [Real.log_two_lt_d9])).trans ?_
        norm_cast
        omega
  unfold limit
  push_cast
  change (2^9 * (Real.log (2^9 * K) + 2))^2 ≤ _
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  calc
    _ ≤ (2^9 * (13*(d:ℝ)))^2 := by gcongr 2; linarith
    _ ≤ _ := by linarith [sq_nonneg (d:ℝ)]

private theorem larger {K : ℕ} (h : T.Bound N) (hK : 0 < K) (dvd : N ∣ K) : T.Bound K :=
  ⟨hK, fun p hp np => h.2 p hp (fun d => np (d.trans dvd))⟩

private theorem identifies (r : Registry) (c : Curve T N)
    {d : ℕ} (hd : 0 < d) (hn : N ≤ 2^d)
    (e : ℕ → ℚ)
    (read : ∀ p, Nat.Prime p → p ≤ limit d → round (e p) = T.t p 1) :
    Identifies T N (2^d, vector d e) := by
  have traces (p) (hp : p.Prime) (h : p < (vector d e).length) :
      (vector d e)[p] = T.t p 1 := by
    have he : p ≤ limit d := by simpa [vector, Nat.lt_succ_iff] using h
    simp [vector, read p hp he]
  refine ⟨(by exact_mod_cast hn : (N:ℤ) ≤ 2^d), traces, ?_⟩
  intro U M cu m test
  change (M:ℤ) ≤ 2^d at m
  have hm : M ≤ 2^d := by exact_mod_cast m
  have hk : 0 < N*M := mul_pos c.level_pos cu.level_pos
  suffices h : T.A.Isogenous U.A from ⟨h,r.level c cu h⟩
  refine (r.prime T U 1 (N*M) c.1.le cu.1.le
    (larger (r.bound c) hk (dvd_mul_right ..))
    (larger (r.bound cu) hk (dvd_mul_left ..))).mpr ?_
  intro p hp np _ hw
  have hb : p ≤ limit d := by
    exact_mod_cast hw.trans (covers hd hk (Nat.mul_le_mul hn hm))
  have h : p < (vector d e).length := by simpa [vector, Nat.lt_succ_iff] using hb
  exact (traces p hp h).symm.trans (test p hp (fun f => np (f.trans (dvd_mul_left ..))) h)

/-! ## Reading with slack -/

variable {b : ℕ} {v : ℚ} {e : ℕ → ℚ}

structure Signal (T : Target) (N b : ℕ) (v : ℚ) (e : ℕ → ℚ) : Prop where
  curve : Curve T N
  base : 1 ≤ (v:ℝ)
  accuracy {n : ℕ} (hn : 0 < n) (h : 10^45 * (v:ℝ) * n ≤ b) :
    |e n - factor n * goal N T.flux n| ≤ (1 + Real.log N / b) / 16

def Accurate (Y : ℝ) (b : ℕ) (obs : List (ℝ × ℝ)) (e : ℕ → ℚ) : Prop :=
  ∀ n, |e n - reading Y b obs n| ≤ 1/64

theorem Accurate.signal [Contour.Reporter] {Y : ℝ} {obs : List (ℝ × ℝ)} (a : Accurate Y b obs e)
    (c : Curve T N) (hv : 1 ≤ (v:ℝ)) (f : 0 < b → Compatible T Y b v v obs) :
    Signal T N b v e where
  curve := c
  base := hv
  accuracy hn h := by
    have := zero_lt_one.trans_le hv
    have hb : (0:ℝ) < b := lt_of_lt_of_le (by positivity) h
    exact estimate c (f (by exact_mod_cast hb)) hn hv h _ (a _)

namespace Signal

local notation "d" => digits b (e 1)
variable (s : Signal T N b v e)
include s

/-- Size of the requested bit budget; only the upper bound need hold
when the cap is hit. -/
theorem request (hb : 10^45 * (v:ℝ) ≤ b) :
    d ≤ 10 * Real.log (2*N) ∧ (d ≤ b → 2 * Real.log N ≤ d) := by
  have h := s.accuracy (n := 1) Nat.one_pos (by simpa using hb)
  rw [factor_one, abs_le] at h
  have hb' : (1:ℝ) ≤ b := by linarith [s.base]
  have hlog := Sweep.logNat_nonneg N
  have hdiv : Real.log N / b ≤ Real.log N := div_le_self hlog hb'
  constructor
  · rw [digits, floor_rat]
    push_cast
    have hx : (0:ℝ) ≤ 4*e 1 + 1 := by linarith
    have hu := (min_le_right (b:ℝ) _).trans (Nat.floor_le hx)
    linarith [s.curve.log_split]
  · rw [digits, floor_rat]
    push_cast
    intro small
    have : ⌊4*(e 1:ℝ) + 1⌋₊ ≤ b := by omega
    rw [min_eq_right (Nat.cast_le.mpr this)]
    linarith [Nat.lt_floor_add_one (4*(e 1:ℝ) + 1)]

private theorem trace (hb : (1:ℝ) ≤ b) (hl : Real.log N ≤ b)
    {p : ℕ} (hp : p.Prime) (h : 10^45 * (v:ℝ) * p ≤ b) :
    round (e p) = T.t p 1 := by
  have he := s.accuracy hp.pos h
  rw [factor_prime _ _ hp, abs_le] at he
  have := (div_le_one (zero_lt_one.trans_le hb)).mpr hl
  rw [round_eq_iff]
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    linarith
  · apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    linarith

theorem success (r : Registry) (ok : 0 < (packet b v e).1) :
    Identifies T N (packet b v e) := by
  by_cases raw : 10^45 * v * limit d ≤ b
  swap
  · simp [packet, raw] at ok
  have h : 10^45 * (v:ℝ) * limit d ≤ b := by exact_mod_cast raw
  have hd := digits_pos b (e 1)
  have one : (1:ℝ) ≤ limit d := by exact_mod_cast Nat.le_trans hd (size hd)
  have large : 1 ≤ 10^45 * (v:ℝ) := by linarith [s.base]
  have hb := (le_mul_of_one_le_right (zero_le_one.trans large) one).trans h
  have small : limit d ≤ b := by
    exact_mod_cast (le_mul_of_one_le_left (zero_le_one.trans one) large).trans h
  have db := (size hd).trans small
  have ndi := (s.request hb).2 db
  rw [packet, _root_.ite_eq_left raw]
  refine identifies r s.curve hd ?_ e ?_
  · have hn := s.curve.level_pos
    have : (N:ℝ) ≤ 2^d := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_lower le_rfl) (by positivity))
      linarith
    exact_mod_cast this
  · intro p hp ph
    have hl : Real.log N ≤ b := by
      linarith [(Nat.cast_le (α := ℝ)).mpr db]
    exact s.trace (large.trans hb) hl hp
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ph) (zero_le_one.trans large)).trans h)

theorem forced (room : Room b v N) :
    0 < (packet b v e).1 := by
  have v0 := zero_lt_one.trans_le s.base
  have hb : 10^45 * (v:ℝ) ≤ b := by
    calc
      _ ≤ 10^60 * (v:ℝ) * (1/2)^2 := by linarith
      _ ≤ _ := le_trans (by gcongr; exact s.curve.log_level) room
  have h : 10^45 * (v:ℝ) * limit d ≤ b := by
    unfold limit
    push_cast
    calc
      _ ≤ 10^45 * (v:ℝ) * (10^9 * (10*Real.log (2*N))^2) := by
        gcongr
        · norm_num
        · exact (s.request hb).1
      _ = 10^56 * (v:ℝ) * (Real.log (2*N))^2 := by ring
      _ ≤ _ := le_trans (by gcongr <;> norm_num) room
  rw [packet, _root_.ite_eq_left (by exact_mod_cast h : 10^45 * v * limit d ≤ b)]
  exact pow_pos (by norm_num) _

end Signal

/-! ## Guarantee; uniqueness for real data -/

theorem guarantee [Contour.Reporter] (r : Registry) {Y B k β : ℝ} {y w s : ℚ}
    {obs : List (ℝ × ℝ)}
    (hk : 0 ≤ k) (hb : 0 ≤ β)
    (hy : |Y-y| ≤ 1) (hw : |B-w| ≤ 1) (hs : |k+β-s| ≤ 1)
    (a : Accurate (center y) (period w obs.length) obs e)
    (c : Curve T N) (f : Compatible T Y B k β obs) :
    let q := packet (period w obs.length) (allowance s) e
    (0 < q.1 → Identifies T N q) ∧ (Promise B k β N → 0 < q.1) := by
  obtain ⟨hv,hf,room⟩ := prepare hk hb hy hw hs c f
  have signal := a.signal c hv hf
  exact ⟨signal.success r, fun p => signal.forced (room p)⟩

private theorem close (x : ℝ) : ∃ q : ℚ, |x-q| ≤ 1 := by
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (show x < x+1 by linarith)
  exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem exists_accurate (Y : ℝ) (b : ℕ) (obs : List (ℝ × ℝ)) :
    ∃ e, Accurate Y b obs e := by
  choose e lo hi using fun i =>
    exists_rat_btwn (show reading Y b obs i < reading Y b obs i + 1/64 by linarith)
  refine ⟨e, fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [lo i]
  · linarith [hi i]

theorem unique [Contour.Reporter] (r : Registry)
    {Y B k β : ℝ} {obs : List (ℝ × ℝ)} {U : Target} {M : ℕ}
    (hk : 0 ≤ k) (hb : 0 ≤ β)
    (c : Curve T N) (cu : Curve U M) (p : Promise B k β N)
    (f : Compatible T Y B k β obs) (fu : Compatible U Y B k β obs) :
    T.A.Isogenous U.A ∧ N = M := by
  obtain ⟨y,hy⟩ := close Y
  obtain ⟨w,hw⟩ := close B
  obtain ⟨s,hs⟩ := close (k+β)
  obtain ⟨e,a⟩ := exists_accurate (center y) (period w obs.length) obs
  obtain ⟨t,h⟩ := guarantee r hk hb hy hw hs a c f
  have u := (guarantee r hk hb hy hw hs a cu fu).1 (h p)
  exact (t (h p)).verify U M cu u.level fun l hl _ => u.traces l hl

end Decode
end BSDSpec.Recovery.Ell

end OAI.NumberTheory.BirchSwinnertonDyer
