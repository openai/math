module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ExactAddAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldConvex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect

/-!
Basic assembly laws.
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
variable [Nontrivial N] [ExactAddAPI]

lemma has_full_add (h : w.Has (D.full (0,t) Y b)) (h' : w.Has (D.full (0,t) Z b))
    (ly : w.LiveAt t Y) (lz : w.LiveAt t Z) :
    w.Has (D.full (0,t) (Y+Z) b) := by
  apply has_full
  filter_upwards [h.market_full, h'.market_full, ly.market, lz.market] with i
  exact ExactAddAPI.add

variable [Process] [Helpers]

private lemma val_add (h : w.Val t Y b) (h' : w.Val t Z b) : w.Val t (Y+Z) b := by
  obtain ⟨ly,hy⟩ := val_iff.mp h
  obtain ⟨lz,hz⟩ := val_iff.mp h'
  exact val_iff.mpr ⟨ly.add lz, fun d hd => has_full_add (hy d hd) (hz d hd) ly lz⟩

private lemma live_add (h : w.Live t Y) (h' : w.Live t Z) : w.Live t (Y+Z) := by
  obtain ⟨b,hb⟩ := h.exists_read
  obtain ⟨d,hd⟩ := h'.exists_read
  exact (val_add ⟨h,hb.mono (min_le_left b d)⟩ ⟨h',hd.mono (min_le_right b d)⟩).live

theorem base
    (hc : ∀ (w : World D) (A : Apt N) (Z : Raw p Ls),
      IsClosed {f | w.Secured A Z f}) :
    Assembly.BaseLaw D.rawData where
  cost_le := Cost.le
  cost_mono := Cost.mono
  cost_refl := Cost.refl
  cost_trans := Cost.trans
  live_ext h k := Live.extend k h
  read_ext _ h k := Read.extend k h
  read_reflect h := Read.reflect (Live.isOpen h)
  live_has := Live.exists_read
  live_neg := Live.neg
  live_add := live_add
  live_mul := Live.mul
  read_neg _ := Read.neg
  read_mul _ _ := Read.mul
  read_mono _ := Read.mono
  val_add := val_add
  val_pow h hk g :=
    ⟨h,Read.of_pow (Live.isOpen h) (Nat.pos_of_ne_zero hk) g.2⟩
  live_sc := live_sc
  read_sc := read_sc
  sc_zero := Raw.sc_zero _
  sc_one := Raw.sc_one _
  sc_add := null_sc_add
  sc_mul := null_sc_mul
  isClosed_secured _ _ := hc _ _ _
  convex_secured _ _ := convex_read _ _ _

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
