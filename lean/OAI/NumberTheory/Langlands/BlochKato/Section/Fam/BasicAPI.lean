module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ModelTwist
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Generic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Generic and boundary interface

Paper 9 S4. `Fam.Sound F` is a typeclass tag for `F.Valid`. All theory
assumptions (e.g. `Fam.BasicAPI`) are global propositions, providing
facts about every sound family system. Access via `F.basic` etc.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

namespace Fam

variable {D : DivSys} (F : Fam D)

/-- Input tag. -/
class Sound : Prop where
  ok : F.Valid

theorem valid [F.Sound] : F.Valid := Sound.ok

/-- Generic and boundary gap results. -/
structure BasicFacts : Prop where
  rk_top : rk (⊤ : F.Generic) = 1
  gen_bot_iff {x} : F.gen x = ⊥ ↔ x = ⊥
  rep_bot : F.rep ⊥ = ⊥
  gen_scalar (d) : F.gen (F.scalar d) = ⊤
  gen_model (M : F.Model) : F.gen M.val = ⊤
  gen_cut (p x) : F.gen (F.cut p x) = F.gen x
  cut_rep (p x) : F.cut p (F.rep x) = F.rep x
  cut_bd (p x) : F.cut p (F.bd x) = F.bd (F.cut p x)
  le_bd_iff {x y} :
    x ≤ F.bd y ↔ F.gen x ≤ F.gen y ∧ ∀ i, F.beta i x y = 0
  band_finite (i a) {x} (hx : F.Small x) (y) : F.band i a x y < ⊤
  band_scalar (i a d) :
    F.band i a (F.scalar d) ⊥ = ENNReal.ofReal (a - D.deg d i)
  band_cut (i a p x y) :
    F.band i a (F.cut p x) (F.cut p y) = F.band i (a - D.deg p i) x y
  tendsto_band (i a) {x} (hx : F.Small x) (y) :
    Tendsto (fun b => (F.ell (wp i a b) x y).toReal / b)
      atTop (𝓝 (F.band i a x y).toReal)
  tendsto_gen (i) {x} (hx : F.Small x) (y) :
    Tendsto (fun a => (F.band i a x y).toReal / a)
      atTop (𝓝 (gap (F.gen x) (F.gen y)))
  tendsto_gen_width {x} (hx : F.Small x) (y) :
    Tendsto (fun w => (F.ell w x y).toReal / vol w)
      atTop (𝓝 (gap (F.gen x) (F.gen y)))
  ell_le_band (i w) {x} (hx : x ≤ F.scalar 0) :
    (F.ell w x ⊥).toReal ≤ max (w (!i)) 0 * (F.band i (w i) x ⊥).toReal
  band_le_rk (i a) {x} (hx : x ≤ F.scalar 0) :
    (F.band i a x ⊥).toReal ≤ max a 0 * rk (F.gen x)
  ell_le_rk (w) {x} (hx : x ≤ F.scalar 0) :
    (F.ell w x ⊥).toReal ≤ vol w * rk (F.gen x)
  beta_finite (i) {x y} (hx : F.Small x) (hy : F.Large y) : F.beta i x y < ⊤
  tendsto_beta (i) {x y} (hx : F.Small x) (hy : F.Large y) :
    Tendsto (fun a => (F.band i a x y).toReal) atTop (𝓝 (F.beta i x y).toReal)
  beta_cut (i p x y) : F.beta i (F.cut p x) (F.cut p y) = F.beta i x y
  turn_zero (x) : F.turn 0 x = F.bd x
  turn_add (d e x) : F.turn (d + e) x = F.turn d (F.turn e x)
  turn_mono {d e x y} (hd : d ≤ e) (hx : x ≤ F.bd y) : F.turn d x ≤ F.turn e y
  turn_inf (d x y) : F.turn d (x ⊓ y) = F.turn d x ⊓ F.turn d y
  turn_sup (d x y) : F.turn d (x ⊔ y) = F.bd (F.turn d x ⊔ F.turn d y)
  turn_rep (d x) : F.turn d (F.rep x) = F.rep x
  beta_turn (i d x y) : F.beta i (F.turn d x) (F.turn d y) = F.beta i x y
  turn_pr (p : D.pr) (x) : F.turn p x = F.cut (-p) (F.bd x)
  turn_model (d) (M : F.Model) : F.turn d M.val = (twist d M).val
  twist_pr (p : D.pr) (M : F.Model) :
    (twist (p : D) M).val = F.cut (-p) M.val
  twist_line (d e) : twist d (F.line e) = F.line (d + e)
  beta_twist (i d) (M N : F.Model) :
    F.beta i (twist d M).val (twist d N).val = F.beta i M.val N.val
  beta_twist_self (i) {d} (hd : 0 ≤ d) (M : F.Model) :
    F.beta i (twist d M).val M.val = ENNReal.ofReal (D.deg d i)
  beta_spec (i) {d} (hd : 0 ≤ d) (M : F.Model) {x} (hx : F.Actual x) :
    F.beta i ((twist d M).val ⊓ F.rep x) M.val =
      ENNReal.ofReal (D.deg d i * rk x)

/-- Global boundary theory. -/
class BasicAPI : Prop where
  basic {D : DivSys} (F : Fam D) [F.Sound] : F.BasicFacts

export BasicAPI (basic)

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
