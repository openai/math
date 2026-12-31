module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyConvex

/-!
Convexity of reading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

variable [Process] [Helpers]
variable {A : Apt N} {v₁ v₂ : Plane} {r : ℝ}

theorem Has.step_interpolate (h : w.Has (D.step (A.site v₁) Z b q))
    (h' : w.Has (D.step (A.site v₂) Z d q)) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    w.Has (D.step (A.site ((1-r) • v₁ + r • v₂)) Z ((1-r)*b+r*d) q) := by
  apply has_step
  filter_upwards [h.market_step,h'.market_step] with _ h h'
  rw [Offer.step, show (q:ℝ)*((1-r)*b+r*d)=(1-r)*(q*b)+r*(q*d) by ring]
  exact .interpolate A h h' hr

theorem Has.full_interpolate (h : w.Has (D.full (A.site v₁) Z b))
    (h' : w.Has (D.full (A.site v₂) Z d)) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    w.Has (D.full (A.site ((1-r) • v₁ + r • v₂)) Z ((1-r)*b+r*d)) := by
  apply has_full
  filter_upwards [h.market_full,h'.market_full] with _ h h'
  exact .interpolate A h h' hr

theorem Firm.interpolate (h : w.Firm (A.site v₁) Z b)
    (h' : w.Firm (A.site v₂) Z d) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    w.Firm (A.site ((1-r) • v₁ + r • v₂)) Z ((1-r)*b+r*d) :=
  fun q => (h q).step_interpolate (h' q) hr

omit [Process] [Helpers] in
private theorem interp_lt (ha : a < (1-r)*b+r*d) :
    ∃ b', b' < b ∧ ∃ d', d' < d ∧ a = (1-r)*b'+r*d' := by
  let e := (1-r)*b+r*d-a
  have he : 0 < e := sub_pos.mpr ha
  exact ⟨b-e,sub_lt_self _ he,d-e,sub_lt_self _ he,by unfold e; ring⟩

theorem Read.interpolate (h : w.Read (A.site v₁) Z b)
    (h' : w.Read (A.site v₂) Z d) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    w.Read (A.site ((1-r) • v₁ + r • v₂)) Z ((1-r)*b+r*d) := by
  intro a ha
  obtain ⟨_,hb,_,hd,rfl⟩ := interp_lt ha
  exact (h.firm hb).interpolate (h'.firm hd) hr

theorem Full.interpolate (h : w.Full (A.site v₁) Z b)
    (h' : w.Full (A.site v₂) Z d) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    w.Full (A.site ((1-r) • v₁ + r • v₂)) Z ((1-r)*b+r*d) := by
  intro a ha
  obtain ⟨_,hb,_,hd,rfl⟩ := interp_lt ha
  exact (h _ hb).full_interpolate (h' _ hd) hr

theorem convex_read (w : World D) (A : Apt N) (Z : Raw p Ls) :
    Convex ℝ {f : Plane × ℝ | w.Read (A.site f.1) Z f.2} := by
  intro f hf g hg s r hs hr hsr
  obtain rfl : s = 1-r := by linarith
  exact Read.interpolate hf hg ⟨hr,by linarith⟩

variable [Nontrivial N] {s : ℝ}

theorem Read.vertical_interp (h : w.Read (0,s) Z b)
    (h' : w.Read (0,t) Z d) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    w.Read (0,(1-r)*s+r*t) Z ((1-r)*b+r*d) := by
  obtain ⟨A⟩ : Nonempty (Apt N) := inferInstance
  simpa [Apt.site] using interpolate (w := w) (A := A) (v₁ := ⟨0,s⟩) (v₂ := ⟨0,t⟩)
    (Z := Z) (b := b) (d := d) (by simpa [Apt.site]) (by simpa [Apt.site]) hr

theorem Firm.vertical_interp (h : w.Firm (0,s) Z b)
    (h' : w.Firm (0,t) Z d) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    w.Firm (0,(1-r)*s+r*t) Z ((1-r)*b+r*d) := by
  obtain ⟨A⟩ : Nonempty (Apt N) := inferInstance
  simpa [Apt.site] using interpolate (w := w) (A := A) (v₁ := ⟨0,s⟩) (v₂ := ⟨0,t⟩)
    (Z := Z) (b := b) (d := d) (by simpa [Apt.site]) (by simpa [Apt.site]) hr

theorem Full.vertical_interp (h : w.Full (0,s) Z b)
    (h' : w.Full (0,t) Z d) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    w.Full (0,(1-r)*s+r*t) Z ((1-r)*b+r*d) := by
  obtain ⟨A⟩ : Nonempty (Apt N) := inferInstance
  simpa [Apt.site] using interpolate (w := w) (A := A) (v₁ := ⟨0,s⟩) (v₂ := ⟨0,t⟩)
    (Z := Z) (b := b) (d := d) (by simpa [Apt.site]) (by simpa [Apt.site]) hr

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
