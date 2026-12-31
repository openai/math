module

public import OAI.ArithmeticGeometry.Langlands.Pack.Peak
public import OAI.ArithmeticGeometry.Langlands.Pack.Sweep
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Cutoff clocks for sweeps

A bell describes the timing data for a sweep, including the station
primes and a single allowed failure set.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Pack
open scoped _root_.OAI.Analysis.Langlands

open Filter Finset

abbrev Ports := Finset Nat.Primes
abbrev Mask := Set Nat.Primes

def window (T : ℝ) := band (T-10) (T+10)

open Classical in
def masked (S : Mask) (Y : Ports) := Y.filter (· ∈ S)

theorem mem_masked {S Y p} : p ∈ masked S Y ↔ p ∈ Y ∧ p ∈ S := by
  classical
  exact mem_filter

@[simp] theorem masked_univ (Y) : masked Set.univ Y = Y := by
  ext
  simp [mem_masked]

@[simp] theorem masked_empty (Y) : masked ∅ Y = ∅ := by
  ext
  simp [mem_masked]

def violations (Y : Ports) (ℓ : Nat.Primes → ℕ) (E : Ports) :=
  Y.filter fun p => E.sup ℓ < ℓ p

theorem mem_violations {Y ℓ E p} : p ∈ violations Y ℓ E ↔ p ∈ Y ∧ E.sup ℓ < ℓ p := mem_filter

/-- Each coordinate has a fixed cap (given by some initial set), with
exponentially rare exceptions. -/
def Caps {Λ : Type} (S : Mask) (level : Λ → Nat.Primes → ℕ) :=
  ∃ (E : Ports) (ε : ℝ), 0 < ε ∧ ∀ᶠ T in atTop, ∀ x,
    mass (violations (masked S (window T)) (level x) E) ≤ Real.exp (-ε*T)

structure Bell where
  w : ℝ
  station : Ports
  bad : Ports

namespace Bell

open Analysis.Langlands NumberTheory.Langlands

def around (c : Bell) (N : ℕ) (T : ℝ) :=
  band (T-10*N*c.w) (T+10*N*c.w) \ c.bad

structure Valid (c : Bell) (T : ℝ) : Prop where
  pos : 0 < c.w
  le : c.w ≤ 1/100
  time : c.station ⊆ band T (T+c.w)
  filled : c.station.Nonempty

/-- Station has high level e; off-pair levels ≤e, with earlier
off-pairs strictly below. All belong to Y. -/
structure Strike (c : Bell) (N : ℕ) (T : ℝ) (Y : Ports) (ℓ : Nat.Primes → ℕ)
    (e : ℕ) : Prop where
  high : 0 < e
  here : ∀ p ∈ c.station, p ∈ Y ∧ ℓ p = e
  there : ∀ p ∈ c.around N T, p ∈ Y ∧ ℓ p ≤ e ∧ (stamp p ≤ T-2*c.w → ℓ p < e)

variable {I : Type}

structure Run (U : UFrame I) (T : I → ℝ) (c : I → Bell) : Prop where
  huge : Huge (U.cls T)
  valid : ∀ᶠ i in U.f, (c i).Valid (T i)
  speed : Moderate (U.cls T) (U.cls (fun i => (c i).w⁻¹))
  bad : U.cls (fun i => mass (c i).bad) ≺ₙ U.cls (fun i => (c i).w)

def Dense (U : UFrame I) (T : I → ℝ) (c : I → Bell) :=
  Subpower (U.cls T).exp (U.cls (fun i => (mass (c i).station)⁻¹))

variable {K : Type} [NormedField K]

def Plays (c : Bell) (N : ℕ) (T : ℝ) (b : PhaseBase K) (s : Seq K) (a : Pad K) :=
  ∀ k : Fin a.layers, ∃ t, a.permits t ∧
    (∀ p ∈ c.station, a.reads b (s p 1) t k) ∧
    ∀ p ∈ c.around N T,
      a.stops b (s p 1) t (k.val+1) ∧
      (stamp p ≤ T-2*c.w → a.stops b (s p 1) t k.val)

theorem Run.sweep {U : UFrame I} {T : I → ℝ} {c : I → Bell} (h : Run U T c)
    {N : ℕ} {a : I → Pad K} {b : PhaseBase K} {s : Seq K} {single : Prop}
    (play : ∀ᶠ n in U.f, (c n).Plays N (T n) b s (a n))
    (reach : Reach single U T (fun i => (c i).w) a (fun i => (c i).station)) :
    Sweep single U T b s N a := by
  refine ⟨fun i => 6 * (c i).w, _, fun i => mass (c i).bad / (c i).w,
    _, h.speed, reach, by growth [h.bad], ?_⟩
  filter_upwards [play, h.valid,
    show ∀ᶠ n in U.f, (N:ℝ)*24 ≤ T n from by growth [h.huge]]
    with n hn hv hl
  have wp := hv.pos
  have wl := hv.le
  refine ⟨wp, wl, rfl, ?_, hv.time, mass_pos.mpr hv.filled, fun k => ?_⟩
  · nlinarith [show (0:ℝ) ≤ N by positivity]
  obtain ⟨t, ht, hr, hd⟩ := hn k
  refine ⟨t, ht, hr, fun i j _ => ⟨_, (div_mul_cancel₀ _ wp.ne').ge, fun p hp hg => ?_⟩⟩
  obtain ⟨lp,up⟩ := band_bounds hp
  have lower (k : Fin N) : (0:ℝ) ≤ k.val * (c n).w := by positivity
  have upper (k : Fin N) : ((k.val:ℝ) + 1) * (c n).w ≤ N * (c n).w :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt) wp.le
  have ha : p ∈ (c n).around N (T n) := by
    refine mem_sdiff.mpr ⟨mem_band.mpr ?_, hg⟩
    constructor <;> linarith [lower i, lower j, upper i, upper j]
  split_ifs with hij
  · apply (hd p ha).2
    have hlt : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast show i.val+1 ≤ j.val from hij
    linarith [mul_le_mul_of_nonneg_right hlt wp.le]
  · exact (hd p ha).1

end Bell
end OAI.ArithmeticGeometry.Langlands.Pack
