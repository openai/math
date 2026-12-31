module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Wide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Copy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Increment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Diag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Unit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldRecord
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
Narrow assembly input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

open Assembly

namespace Family.World

variable [Engine] [Nontrivial N]

variable {A : Family p N κ}

attribute [local instance] baseLaw

lemma active_iff (w : A.World) : w.Active ↔ A.data.Proper w := by
  constructor
  · intro h t k
    have g : w.Read (0, t) 1 3 := (k 3).2
    exact h.limit _ g
  · contrapose
    intro h k
    unfold Active at h
    rw [← Ultrafilter.eventually_not] at h
    refine k 0 fun _ => ⟨Data.live_one, fun _ _ _ _ hz => ?_⟩
    filter_upwards [w.good, h] with _ hg h i
    refine Buy.mono (buy_step_unit hg _ _ _ (fun d hd => ?_)) hz.le
    exact or_iff_not_imp_left.mpr fun lo => not_not.mp fun hi => h ⟨i, d, hd, lo, hi⟩

variable [WideAPI A]

lemma law : Law A.data where
  toCoreLaw := coreLaw
  rename_le := rename_mono
  rename_cost e _ _ _ h := Cost.rename h e
  rename_live e _ _ _ h := Live.rename h e
  rename_read e _ _ _ _ _ _ h := Read.rename h e
  rename_bit e := Raw.rename_bit e.val
  fixes_le := Fixes.le
  fixes_mono h k := Fixes.mono k h
  fixes_old := Fixes.old
  replay := Cost.replay
  chain_free := chain_free
  diagonal := diagonal
  read_add := compact_add
  split hx a _ hd hb := split hx a hd hb
  holds_ext h k := Holds.extend k h
  bit_empty := Raw.bit_empty
  bit_univ := Raw.bit_univ
  bit_compl := Raw.bit_compl
  bit_inter := Raw.bit_inter
  bit_realize := Holds.realize
  read_bit := Holds.read
  holds_empty := holds_empty
  holds_univ := holds_univ
  holds_compl := Holds.compl
  holds_inter := Holds.inter
  convex_holds := convex_holds
  conditional he _ _ hx hz _ hr hs := conditional he hx hz hr hs
  copy := copy

end Family.World

open Family.World in
theorem sound_of_wide [Engine] [Nontrivial N] (A : Family p N κ) [WideAPI A] : Sound A where
  law := law
  val_iff hx _ := val_iff.trans (and_iff_right hx)
  active_iff := active_iff
  normalized := Cost.normalized

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
