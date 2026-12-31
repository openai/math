module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.Model
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Robust

/-!
Views on a route with arbitrary additional background
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable (A : Family p N κ)

/-- A section with background. -/
structure View where
  route : A.Route
  bg : ∀ n, Probe ((A.stage route).c n).D.data (Ls n)

variable {A}

/-- Neutral additional background. -/
abbrev plain (r : A.Route) : A.View := ⟨r, 1⟩

/-- Stage in a view. -/
abbrev View.stage (s : A.View) : Stage p N κ := { A.stage s.route with bg := s.bg }

/-- World associated to a view. -/
abbrev World.seat (w : A.World) (s : A.View) : Vertical.World s.stage :=
  ⟨w.k, w.good⟩

namespace View

variable (s : A.View) {w : A.World} {X : Raw p Ls} {x : Book N} {t b c : ℝ}

lemma afford {S} (h : (w.via s.route).Afford S b) : (w.seat s).Afford S b := by
  intro z hz
  filter_upwards [h z hz] with n h
  have g := h.mul_bg (s.bg n)
  rw [show (A.stage s.route).bg n = 1 from rfl] at g
  rwa [mul_one] at g

lemma holds {e} (h : (w.via s.route).Holds x e) : (w.seat s).Holds x e :=
  s.afford h

lemma read (h : (w.via s.route).Read x X b) : (w.seat s).Read x X b :=
  fun _ g q => s.afford (h _ g q)

lemma live (h : (w.via s.route).Live t X) : (w.seat s).Live t X :=
  ⟨h.liveAt, h.bounded.imp fun _ h _ g => s.afford (h _ g)⟩

lemma val (h : (w.via s.route).Val t X b) : (w.seat s).Val t X b :=
  ⟨s.live h.1, s.read h.2⟩

lemma right (h : (w.via s.route).Right t X b c) : (w.seat s).Right t X b c :=
  fun _ g => s.val (h _ g)

lemma left (h : (w.via s.route).Left t X b c) : (w.seat s).Left t X b c :=
  fun _ g => s.val (h _ g)

lemma compact (h : (w.via s.route).Compact X) : (w.seat s).Compact X :=
  let ⟨_, _, _, _, l, r⟩ := h
  ⟨_, _, _, _, s.left l, s.right r⟩

end View

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
