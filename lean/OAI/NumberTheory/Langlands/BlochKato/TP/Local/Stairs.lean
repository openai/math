module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Sweep
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Triangle supports for compatible sweeps

Basic algebra with the two triangular supports `Sweep.below`, `Sweep.above`.
No lengths or continuity needed here. Includes covering a triangle
by rectangle steps, and a general subdivision principle.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local


/-- Subdivision principle. -/
theorem splitSteps {a b ε : ℝ} (hab : a ≤ b) (he : 0 < ε)
    {P : ℝ → ℝ → Prop} (step : ∀ {l u}, a ≤ l → l ≤ u → u ≤ b → u-l < ε → P l u)
    (trans : ∀ {l m u}, a ≤ l → l ≤ m → m ≤ u → u ≤ b → P l m → P m u → P l u) :
    P a b := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a) / (ε/2))
  apply (show ∀ (k : ℕ) (x : ℝ), a ≤ x → x ≤ b → b-x < k * (ε/2) → P x b
      from ?_) n a le_rfl hab ((div_lt_iff₀ (half_pos he)).mp hn)
  intro k
  induction k with
  | zero =>
    intro x hx hxb hw
    rw [Nat.cast_zero, zero_mul, sub_neg] at hw
    exact (hw.not_ge hxb).elim
  | succ k ih =>
    intro x hx hxb hw
    rw [Nat.cast_succ, add_mul, one_mul] at hw
    by_cases h : b-x < ε
    · exact step hx hxb le_rfl h
    let y := x + ε/2
    have hxy : x ≤ y := le_add_of_nonneg_right (half_pos he).le
    have hyb : y ≤ b := by dsimp [y]; linarith only [h, he]
    exact trans hx hxy hyb le_rfl (step hx hxy hyb (by dsimp [y]; linarith only [he]))
      (ih y (hx.trans hxy) hyb (by dsimp [y]; linarith only [hw]))

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

namespace Sweep
variable (X Y : Sweep R V)

/-- Triangle low in two frequencies (use on commuting axes). -/
def below (d : ℝ) : Submodule R V :=
  ⨅ s : ℝ, ⨅ t : ℝ, ⨅ (_ : d ≤ s + t), (Y.low t).comap (X.rest s)

/-- Triangle high in two frequencies (use on commuting axes). -/
def above (d : ℝ) : Submodule R V :=
  ⨅ s : ℝ, ⨅ t : ℝ, ⨅ (_ : s + t ≤ d), (Y.high t).comap (X s)

theorem clip_add (l m u : ℝ) (v : V) :
    X.clip l m v + X.clip m u v = X.clip l u v := by
  rw [clip_apply, clip_apply, clip_apply, add_comm, sub_add_sub_cancel]

variable {X Y} {v : V} {a b d s t : ℝ}

theorem mem_below : v ∈ X.below Y d ↔
    ∀ s t, d ≤ s+t → X.rest s v ∈ Y.low t := by
  simp only [below, Submodule.mem_iInf, Submodule.mem_comap]

theorem mem_above : v ∈ X.above Y d ↔
    ∀ s t, s+t ≤ d → X s v ∈ Y.high t := by
  simp only [above, Submodule.mem_iInf, Submodule.mem_comap]

theorem below_mono (X Y : Sweep R V) : Monotone (X.below Y) :=
  fun _ _ h _ hv => mem_below.mpr fun s t h' => mem_below.mp hv s t (h.trans h')

theorem above_anti (X Y : Sweep R V) : Antitone (X.above Y) :=
  fun _ _ h _ hv => mem_above.mpr fun s t h' => mem_above.mp hv s t (h'.trans h)

/-- If concentrated above s horizontally, the triangle gives a low
vertical bound. -/
theorem low_of_below (hv : v ∈ X.below Y d)
    (hs : v ∈ X.high s) (hd : d ≤ s+t) : v ∈ Y.low t :=
  (X.rest_fix.mpr hs) ▸ mem_below.mp hv s t hd

theorem high_of_above (hv : v ∈ X.above Y d)
    (hs : v ∈ X.low s) (hd : s+t ≤ d) : v ∈ Y.high t :=
  (mem_low.mp hs) ▸ mem_above.mp hv s t hd

theorem Respects.below {f} (hx : X.Respects f) (hy : Y.Respects f)
    (hv : v ∈ X.below Y d) : f v ∈ X.below Y d :=
  mem_below.mpr fun s t hd => by
    rw [← Module.End.mul_apply, ← (hx.rest s).eq, Module.End.mul_apply]
    exact hy.low (mem_below.mp hv s t hd)

theorem Respects.above {f} (hx : X.Respects f) (hy : Y.Respects f)
    (hv : v ∈ X.above Y d) : f v ∈ X.above Y d :=
  mem_above.mpr fun s t hd => by
    rw [← hx.comm]
    exact hy.high (mem_above.mp hv s t hd)

namespace Compatible
variable (h : X.Compatible Y)
include h

theorem below_symm (hv : v ∈ X.below Y d) : v ∈ Y.below X d :=
  mem_below.mpr fun s t hd => by
    rw [← rest_zero, ← Module.End.mul_apply, ((h.rest t).rest s).eq,
      Module.End.mul_apply, rest_zero]
    exact mem_below.mp hv t s (hd.trans_eq (add_comm ..))

theorem above_symm (hv : v ∈ X.above Y d) : v ∈ Y.above X d :=
  mem_above.mpr fun s t hd => by
    rw [mem_high, (h.atCut t).comm]
    exact mem_above.mp hv t s ((add_comm t s).trans_le hd)

theorem below_rect (hx : Sweeping X a) (hy : Sweeping Y b)
    (hs : v ∈ X.low s) (ht : v ∈ Y.low t) (hd : s+t ≤ d) : v ∈ X.below Y d :=
  mem_below.mpr fun x y h' => by
    rcases le_total s x with hsx | hxs
    · rw [X.rest_zero.mpr (hx.low_mono hsx hs)]
      exact Submodule.zero_mem _
    · exact (h.rest x).low (hy.low_mono (show t ≤ y by linarith only [hd,h',hxs]) ht)

theorem above_rect (hx : Sweeping X a) (hy : Sweeping Y b)
    (hs : v ∈ X.high s) (ht : v ∈ Y.high t) (hd : d ≤ s+t) : v ∈ X.above Y d :=
  mem_above.mpr fun x y h' => by
    rcases le_total x s with hxs | hsx
    · rw [mem_high.mp (hx.high_anti hxs hs)]
      exact Submodule.zero_mem _
    · exact (h.atCut x).high (hy.high_anti (show y ≤ t by linarith only [hd,h',hsx]) ht)

end Compatible
end Sweep

namespace Sweeping
open Sweep

variable {X Y : Sweep R V} {a ε d : ℝ} {v : V}
    (hx : Sweeping X a)
include hx

theorem clip_whole (v : V) : X.clip 0 a v = v := by
  rw [clip_apply, hx.top_apply le_rfl, hx.bot_apply le_rfl, sub_zero]

/-- Subdivision of v into small horizontal bands. -/
theorem clip_steps (ha : 0 ≤ a) (he : 0 < ε) {P : V → Prop}
    (step : ∀ {l u}, 0 ≤ l → l ≤ u → u ≤ a → u-l < ε → P (X.clip l u v))
    (add : ∀ {x y}, P x → P y → P (x+y)) : P v := by
  rw [← hx.clip_whole v]
  exact splitSteps (P := fun l u => P (X.clip l u v)) ha he step
    (fun _ _ _ _ hl hu => (X.clip_add ..) ▸ add hl hu)

/-- To see that every vector low in total degree d lies in a submodule,
it suffices to check rectangles strictly below slightly larger total degree. -/
theorem below_le (ha : 0 ≤ a) (h : X.Compatible Y) {M : Submodule R V}
    {d' : ℝ} (hd : d < d')
    (rect : ∀ s t, s+t < d' → X.low s ⊓ Y.low t ≤ M) : X.below Y d ≤ M := by
  intro v hv
  apply hx.clip_steps ha (sub_pos.mpr hd) _ M.add_mem
  intro l u _ hlu _ hsmall
  have hw := (hx.compatible.clip l u).below (h.clip l u) hv
  have hb := hx.band hlu v
  exact rect u (d-l) (by linarith only [hsmall])
    ⟨hb.2, low_of_below hw hb.1 (by rw [add_sub_cancel])⟩

theorem above_le (ha : 0 ≤ a) (h : X.Compatible Y) {M : Submodule R V}
    {d' : ℝ} (hd : d' < d)
    (rect : ∀ s t, d' < s+t → X.high s ⊓ Y.high t ≤ M) : X.above Y d ≤ M := by
  intro v hv
  apply hx.clip_steps ha (sub_pos.mpr hd) _ M.add_mem
  intro l u _ hlu _ hsmall
  have hw := (hx.compatible.clip l u).above (h.clip l u) hv
  have hb := hx.band hlu v
  exact rect l (d-u) (by linarith only [hsmall])
    ⟨hb.1, high_of_above hw hb.2 (by rw [add_sub_cancel])⟩

theorem low_of_below (hv : v ∈ X.below Y d) : v ∈ Y.low d :=
  Sweep.low_of_below hv (mem_high.mpr (hx.bot_apply le_rfl v)) (by rw [zero_add])

theorem high_of_above (hv : v ∈ X.above Y d) : v ∈ Y.high (d-a) :=
  Sweep.high_of_above hv (mem_low.mpr (hx.top_apply le_rfl v)) (by rw [add_sub_cancel])

end Sweeping

namespace Sweep

/-- No frequency atoms. -/
def Smooth (X : Sweep R V) : Prop :=
  ∀ t v, (∀ s, t < s → v ∈ X.low s) → (∀ s, s < t → v ∈ X.high s) → v = 0

namespace Smooth
variable {X Y : Sweep R V} {s a d : ℝ} {v : V}
  (h : Y.Smooth) (hy : Sweeping Y a)
include h hy

theorem low (hv : ∀ t, s < t → v ∈ Y.low t) : v ∈ Y.low s := by
  rw [← rest_zero]
  exact h s _ (fun t ht => (hy.compatible.rest s).low (hv t ht))
    (fun _ ht => hy.high_anti ht.le (hy.high s v))

theorem high (hv : ∀ t, t < s → v ∈ Y.high t) : v ∈ Y.high s :=
  h s _ (fun _ ht => hy.low_mono ht.le (hy.low s v))
    (fun t ht => (hy.compatible.atCut s).high (hv t ht))

theorem below (hv : ∀ d', d < d' → v ∈ X.below Y d') : v ∈ X.below Y d :=
  mem_below.mpr fun s t hd => h.low hy fun u hu =>
    mem_below.mp (hv (s+u) (hd.trans_lt (by gcongr))) s u le_rfl

theorem above (hv : ∀ d', d' < d → v ∈ X.above Y d') : v ∈ X.above Y d :=
  mem_above.mpr fun s t hd => h.high hy fun u hu =>
    mem_above.mp (hv (s+u) (lt_of_lt_of_le (by gcongr) hd)) s u le_rfl

/-- If an operator acts on rectangles with a total-degree estimate, it acts
on triangles with the same estimate. -/
theorem below_of_rect {aX : ℝ} (hx : Sweeping X aX) (ha : 0 ≤ aX)
    (hxy : X.Compatible Y) (f : Module.End R V) (r : ℝ)
    (act : ∀ s t v, v ∈ X.low s → v ∈ Y.low t → f v ∈ X.below Y (s+t+r))
    (hv : v ∈ X.below Y d) : f v ∈ X.below Y (d+r) := by
  apply h.below hy
  intro d' hd
  exact hx.below_le ha hxy (M := (X.below Y d').comap f) (lt_sub_iff_add_lt.mpr hd)
    (fun s t hst w hw => X.below_mono Y (lt_sub_iff_add_lt.mp hst).le (act s t w hw.1 hw.2)) hv

theorem above_of_rect {aX : ℝ} (hx : Sweeping X aX) (ha : 0 ≤ aX)
    (hxy : X.Compatible Y) (f : Module.End R V) (r : ℝ)
    (act : ∀ s t v, v ∈ X.high s → v ∈ Y.high t → f v ∈ X.above Y (s+t+r))
    (hv : v ∈ X.above Y d) : f v ∈ X.above Y (d+r) := by
  apply h.above hy
  intro d' hd
  exact hx.above_le ha hxy (M := (X.above Y d').comap f) (sub_lt_iff_lt_add.mpr hd)
    (fun s t hst w hw => X.above_anti Y (sub_lt_iff_lt_add.mp hst).le (act s t w hw.1 hw.2)) hv

end Smooth

end Sweep

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
