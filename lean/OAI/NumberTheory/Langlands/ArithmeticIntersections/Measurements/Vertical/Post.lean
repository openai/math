module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Clean
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawModel

/-!
# Postal data

Same observations and algebra, restrict to clean worlds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

open Assembly

variable [Finite L] [∀ n, Finite (Ls n)] (D : Stage p N κ)

lemma World.Clean.rename {D : Stage p N κ} {w : World D}
    (h : w.Clean) (e : Perms Ω) : (w.rename e).Clean :=
  (h.and w.good).mono fun _ g => g.1.rename g.2 _

/-- Restricted assembly input. -/
abbrev Stage.post : Data p N L where
  W := {w : World D // w.Clean}
  Cost w v := w.val.Cost v.val
  Z := Raw p Ls
  Live w := w.val.Live
  Read w := w.val.Read
  Holds w := w.val.Holds
  bit := Raw.bit κ
  sc := Raw.sc D.rank
  Rename := Perms Ω
  renameW e w := ⟨w.val.rename e,w.property.rename e⟩
  renameZ := Raw.rename
  Fixes e w := w.val.Fixes e

lemma post_base [BaseLaw D.rawData] : BaseLaw D.post where
  cost_le {u v} := BaseLaw.cost_le (d := D.rawData) (u := u.val) (v := v.val)
  cost_mono {u v} := BaseLaw.cost_mono (d := D.rawData) (u := u.val) (v := v.val)
  cost_refl {u} := BaseLaw.cost_refl (d := D.rawData) (u := u.val)
  cost_trans {u v w} := BaseLaw.cost_trans (d := D.rawData) (u := u.val) (v := v.val) (w := w.val)
  live_ext {u v} := BaseLaw.live_ext (d := D.rawData) (u := u.val) (v := v.val)
  read_ext {u v} := BaseLaw.read_ext (d := D.rawData) (u := u.val) (v := v.val)
  live_has {w} := BaseLaw.live_has (d := D.rawData) (w := w.val)
  live_neg {w} := BaseLaw.live_neg (d := D.rawData) (w := w.val)
  live_add {w} := BaseLaw.live_add (d := D.rawData) (w := w.val)
  live_mul {w} := BaseLaw.live_mul (d := D.rawData) (w := w.val)
  read_neg {w} := BaseLaw.read_neg (d := D.rawData) (w := w.val)
  read_mul {w} := BaseLaw.read_mul (d := D.rawData) (w := w.val)
  read_mono {w} := BaseLaw.read_mono (d := D.rawData) (w := w.val)
  val_add {w} := BaseLaw.val_add (d := D.rawData) (w := w.val)
  val_pow {w} := BaseLaw.val_pow (d := D.rawData) (w := w.val)
  live_sc {w} := BaseLaw.live_sc (d := D.rawData) (w := w.val)
  read_sc {w} := BaseLaw.read_sc (d := D.rawData) (w := w.val)
  sc_zero := BaseLaw.sc_zero (d := D.rawData)
  sc_one := BaseLaw.sc_one (d := D.rawData)
  isClosed_secured {w} := BaseLaw.isClosed_secured (d := D.rawData) (w := w.val)
  convex_secured {w} := BaseLaw.convex_secured (d := D.rawData) (w := w.val)
  sc_add w := BaseLaw.sc_add (d := D.rawData) w.val
  sc_mul w := BaseLaw.sc_mul (d := D.rawData) w.val
  read_reflect {u} _ _ _ _ h k := BaseLaw.read_reflect (d := D.rawData)
    (u := u.val) h fun ε he => by
      obtain ⟨v,hv,g⟩ := k ε he
      exact ⟨v.val,hv,g⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
