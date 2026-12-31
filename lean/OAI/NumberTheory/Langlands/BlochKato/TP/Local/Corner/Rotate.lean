module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Chart.Triangle
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import Mathlib.Tactic.Linarith
import Mathlib.Basic.ENNReal.Real

/-!
# Corner: rotated rectangle

The strip (bound on vertical frequency after a shear) is defined
using diagonal readouts and total frequency bounds. By
subdivision it can be tested with a single center.
So it is preserved by the splitting and by the diagonal readouts.

Intersect with an x-prefix. Measure the incremental lengths as the x-width
grows: sandwich a small increment (on the H sweep)
by intersections with total frequency bounds. For those, switching sweeps
preserves length since both sweeps preserve upper total frequency
bounds and have the same prefix spaces. Thus bound above and below
using ordinary two-marker rectangles; take limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

variable {A : Type} [CommRing A] {ℓ : Lens A} {W : Window ℓ}

namespace Chart
open Sweep
variable (C : Chart W)
local notation "X" => W.P.cut C.x
local notation "Y" => W.P.cut C.y
local notation "Rx" => W.P.read C.x
local notation "Ry" => W.P.read C.y

/-- Vertical strip after diagonal shear. -/
def strip (v : ℝ) : W.Space :=
  ⨅ b, ⨅ t, (C.B (v+t)).comap (C.H b t)

variable {l u v s t : ℝ} {z : W.V}

theorem mem_strip : z ∈ C.strip v ↔ ∀ b t, C.H b t z ∈ C.B (v+t) := by
  simp [strip,Submodule.mem_iInf]

theorem strip_of (b) (h : ∀ t, C.H b t z ∈ C.B (v+t)) : z ∈ C.strip v := by
  refine C.mem_strip.mpr fun c t => C.smooth.below C.sy ?_
  intro d lt
  refine (C.line.sweep b).clip_steps (P:=fun z => C.H c t z ∈ C.B d)
    (aperture_pos _).le (sub_pos.mpr lt) ?_ (fun hx hy => by rw [map_add]; exact (C.B d).add_mem hx hy)
  intro l u _ le _ gap
  have k : (C.H b).clip l u z ∈ C.B (v+u) :=
    (C.B _).sub_mem (h u) (C.mono (by gcongr) (h l))
  exact C.mono (by linarith only [gap]) (C.line.drop c t k ((C.line.sweep b).band le z).1)

theorem to_strip (h : z ∈ C.B (v+l)) (k : z ∈ (C.H 0).high l) : z ∈ C.strip v :=
  C.mem_strip.mpr fun c t => C.mono (by linarith only) (C.line.drop c t h (mem_high.mp k))

theorem strip_B (v) : C.B v ≤ C.strip v := fun _ h =>
  C.to_strip (by rwa [add_zero]) (mem_high.mpr ((C.line.sweep 0).bot_apply le_rfl _))

theorem H_strip (b s) (h : z ∈ C.strip v) : C.H b s z ∈ C.strip v := by
  apply C.strip_of b
  intro t
  rw [(C.line.sweep b).nest_apply]
  exact C.mono (by gcongr; exact min_le_left ..) (C.mem_strip.mp h b (min t s))

theorem H_fix (b) (h : z ∈ (X).low s) : C.H b s z = z := by
  rwa [← mem_low,C.line.low]

theorem H_low (b s z) : C.H b s z ∈ (X).low s :=
  C.line.low b s ▸ (C.line.sweep b).low s z

theorem strip_low (h : z ∈ C.strip v) (k : z ∈ (X).low s) : z ∈ C.B (v+s) :=
  C.H_fix 0 k ▸ C.mem_strip.mp h 0 s

theorem strip_map {f : W.End} (b : ∀ c, C.B c ≤ (C.B c).comap f)
    (r : (C.H 0).Respects f) (h : z ∈ C.strip v) : f z ∈ C.strip v := by
  apply C.strip_of 0
  intro t
  rw [← r.comm]
  exact b _ (C.mem_strip.mp h 0 t)

def ρ := W.L / (aperture C.x * aperture C.y)

end Chart

theorem Window.len_mono (W : Window ℓ) : Monotone W.len := fun _ _ h =>
  ENNReal.toReal_mono (W.finite _) (W.E.length_mono h)

theorem Window.len_difference (W : Window ℓ) {a l u : ℝ} {S : Sweep W.E.R W.V}
    (sw : Sweeping S a) (le : l ≤ u) (M : W.Space) (m : M ≤ M.comap (S l)) :
    W.len (M ⊓ S.band l u) = W.len (M ⊓ S.low u) - W.len (M ⊓ S.low l) := by
  obtain ⟨h,k⟩ := sw.split le (M:=M) (fun hz => m hz)
  have e := W.E.length_sup_add_length_inf (M ⊓ S.low l) (M ⊓ S.band l u)
  rw [k.eq_bot,h,Point.length_bot,add_zero] at e
  rw [Window.len,Window.len,Window.len,e,ENNReal.toReal_add (W.finite _) (W.finite _),
    add_sub_cancel_left]


namespace Chart
open Sweep
variable (C : Chart W)
local notation "X" => W.P.cut C.x
local notation "Y" => W.P.cut C.y
local notation "Rx" => W.P.read C.x
local notation "Ry" => W.P.read C.y
variable {l u v s t : ℝ}

theorem len_rect (s0 : 0 ≤ s) (s1 : s ≤ aperture C.x)
    (t0 : 0 ≤ t) (t1 : t ≤ aperture C.y) :
    W.len ((X).low s ⊓ (Y).low t) = C.ρ * s * t := by
  rw [Window.len,W.j.len_pair C.ne s0 s1 t0 t1, ρ, Window.L]
  ring

private theorem len_band (l0 : 0 ≤ l) (le : l ≤ u) (u1 : u ≤ aperture C.x)
    (t0 : 0 ≤ t) (t1 : t ≤ aperture C.y) :
    W.len ((Y).low t ⊓ (X).band l u) = C.ρ * (u-l) * t := by
  rw [W.len_difference C.sx le _ (fun _ h => (C.cc.atCut l).low h),
    inf_comm, C.len_rect (l0.trans le) u1 t0 t1, inf_comm,
    C.len_rect l0 (le.trans u1) t0 t1]
  ring

private theorem len_switch (le : l ≤ u) (d) :
    W.len (C.B d ⊓ (C.H 0).band l u) = W.len (C.B d ⊓ (X).band l u) := by
  rw [W.len_difference (C.line.sweep 0) le _ (fun _ h => C.line.below 0 l h),
    W.len_difference C.sx le _ (fun _ h =>
      (C.sx.compatible.atCut l).below (C.cc.atCut l) h), C.line.low,C.line.low]

private theorem sandwich (s0 : 0 ≤ s) (s1 : s ≤ aperture C.x) {ε : ℝ}
    (pos : 0 < ε) (small : 0 ≤ v-ε) (small' : v+ε ≤ aperture C.y) :
    C.ρ * s * (v-ε) ≤ W.len (C.strip v ⊓ (X).low s) ∧
    W.len (C.strip v ⊓ (X).low s) ≤ C.ρ * s * (v+ε) := by
  let f := fun t => W.len (C.strip v ⊓ (X).low t)
  let P := fun l u => C.ρ * (u-l) * (v-ε) ≤ f u - f l ∧ f u - f l ≤ C.ρ * (u-l) * (v+ε)
  have zero : f 0 = 0 := by
    have e : (X).low 0 = ⊥ := bot_unique fun _ h =>
      (X).kill h (mem_high.mpr (C.sx.bot_apply le_rfl _))
    unfold f Window.len
    rw [e,inf_bot_eq,Point.length_bot,ENNReal.toReal_zero]
  suffices P 0 s by simpa only [P,zero,sub_zero] using this
  refine splitSteps s0 pos ?_ ?_
  · intro l u l0 le us gap
    have u1 := us.trans s1
    have e := W.len_difference (C.line.sweep 0) le (C.strip v) (fun _ h => C.H_strip 0 l h)
    rw [C.line.low,C.line.low] at e
    have t : v-ε ≤ v+ε := by linarith only [pos]
    unfold P f
    rw [← e, ← C.len_band l0 le u1 small (t.trans small'), ← C.len_band l0 le u1 (small.trans t) small']
    constructor
    · refine le_trans (b:=W.len (C.B (v+l) ⊓ (C.H 0).band l u)) ?_
        (W.len_mono fun _ h => ⟨C.to_strip h.1 h.2.1,h.2⟩)
      rw [C.len_switch le]
      exact W.len_mono fun _ h => ⟨C.rect h.2.2 h.1 (by linarith only [gap]),h.2⟩
    · apply le_trans _ (show W.len (C.B (v+u) ⊓ (C.H 0).band l u) ≤ _ from ?_)
      · exact W.len_mono fun _ h =>
          ⟨C.strip_low h.1 (C.line.low 0 u ▸ h.2.2),h.2⟩
      · rw [C.len_switch le]
        exact W.len_mono fun _ h =>
          ⟨low_of_below h.1 h.2.1 (by linarith only [gap]),h.2⟩
  · intro l m u _ _ _ _ h k
    unfold P at h k ⊢
    constructor <;> linarith only [h,k]

/-- Length in rotated rectangles. -/
theorem len_strip (s0 : 0 ≤ s) (s1 : s ≤ aperture C.x) (v0 : 0 < v) (v1 : v < aperture C.y) :
    W.len (C.strip v ⊓ (X).low s) = C.ρ * s * v := by
  by_contra h
  let D := W.len (C.strip v ⊓ (X).low s) - C.ρ * s * v
  have p : 0 < |D| := abs_pos.mpr (sub_ne_zero.mpr h)
  have r : 0 ≤ C.ρ := div_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (aperture_pos _).le (aperture_pos _).le)
  have u := add_pos_of_nonneg_of_pos (mul_nonneg r s0) zero_lt_one
  obtain ⟨e,a,b⟩ := exists_between (lt_min (lt_min v0 (sub_pos.mpr v1)) (div_pos p u))
  rw [lt_min_iff,lt_min_iff,lt_div_iff₀ u] at b
  have m := C.sandwich s0 s1 a (sub_nonneg.mpr b.1.1.le) (by linarith only [b.1.2])
  have : |D| ≤ e * (C.ρ * s + 1) := by
    unfold D
    rw [abs_le]
    constructor <;> linarith only [m,a]
  exact b.2.not_ge this

end Chart

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
