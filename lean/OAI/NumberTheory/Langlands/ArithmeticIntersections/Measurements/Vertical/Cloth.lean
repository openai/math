module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Loom.Frame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadBasic

/-!
Fresh strip pad over a world.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Filter
open MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable {J : Type} [Finite L] [∀ n, Finite (Ls n)] [Fintype J]
variable {D : Stage p N κ} {w v : World D} {f : Loom J}

/-- Instances of a loom with growing span and fresh oscillator names. -/
structure Cloth (w : World D) (f : Loom J) where
  span : Ω → ℝ
  name : Ω → J ↪ Var
  good : f.Good
  grows : Tendsto span D.U atTop
  fresh : ∀ᶠ n in D.U, ∀ j, name n j ∉ (w.k n).osc.dom

namespace Cloth

lemma nonempty (w : World D) (h : f.Good) : Nonempty (Cloth w f) := by
  choose e he using fun n => Pad.exists_names J (w.k n).osc.dom
  exact ⟨fun n => D.rank n,e,h,tendsto_natCast_atTop_atTop.comp D.tail,.of_forall he⟩

variable (C : Cloth w f)

def pad (n) := f.frame (C.span n) (C.name n)
def tax (b : ℝ) (n) := (C.pad n).tax b
def upgrade (b : ℝ) (d : J → ℝ) (n) := f.frameAt (C.span n) (C.name n) b d

/-- Fresh strip oscillator open everywhere (eventually for each bounded time range). -/
def x (j : J) : Raw p Ls := fun n _ => .X (C.name n j)

/-- Center upgrade stock. -/
def center (d : J → ℝ) : D.Basket :=
  fun n => ⋃ j, D.full (0,0) (C.x j) (d j) n

omit [Fintype J] in
lemma center_eq (d : J → ℝ) : C.center d = ⨆ j, D.full (0,0) (C.x j) (d j) := by
  funext n
  rw [iSup_apply]
  rfl

omit [Fintype J] in
lemma span_pos : ∀ᶠ n in D.U, 0 < C.span n := C.grows.eventually (eventually_gt_atTop _)

omit [Fintype J] in
lemma pad_good : ∀ᶠ n in D.U, (C.pad n).Good :=
  C.span_pos.mono fun _ => C.good.frame _

lemma pad_fresh : ∀ᶠ n in D.U, (C.pad n).Fresh (w.k n) :=
  C.fresh.mono fun n h => (Pad.fresh_iff (c := D.c n)).mpr h

omit [Fintype J] in
lemma tax_good (b) : ∀ᶠ n in D.U, (C.tax b n).Good :=
  C.pad_good.mono fun _ h => h.tax b

lemma upgrade_good (b d) : ∀ᶠ n in D.U, (C.upgrade b d n).Good := by
  have ev : ∀ᶠ n in D.U, ∀ j, d j < f.d j + C.span n * f.near j + b := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [C.grows.eventually (eventually_gt_atTop ((d j-f.d j-b)/f.near j))]
      with n hn
    rw [div_lt_iff₀ (C.good.near_pos j)] at hn
    linarith
  filter_upwards [ev,C.tax_good b] with n he hg
  exact ⟨hg.portGood,hg.active,hg.row,he⟩

/-- The extension by the pad, with tax `b` (added to intercepts). -/
def over (b : ℝ) : World D where
  k n := (C.tax b n).over (D.c n) (w.k n)
  good := by
    filter_upwards [C.tax_good b,C.pad_fresh,w.good] with n hg hf hk
    exact hg.over hk hf

lemma le_over (b) : w ≤ C.over b :=
  .of_forall fun _ => Pad.sub_over ..

omit [Fintype J] in
lemma tax_zero (n) : C.tax 0 n = C.pad n := Pad.tax_zero _

lemma over_k_zero (n) : (C.over 0).k n = (C.pad n).over (D.c n) (w.k n) := by
  rw [← C.tax_zero]; rfl

end Cloth

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
