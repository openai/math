module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCoat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkSnap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Widget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Checkpoint coat: sparsity, periods and width

We need to retain annual ordinary program data across the change of
scale. Compare the preceding rescue programs in ADS and the renewal. One level in a year buys pulses in the
L-layer pens for the following year. Those are the data to carry. We may
specialize away the auxiliary spectator reserved during the purchase.

* `Satin`: allowances as produced.
* `Silk`: allowances when opening a year.
* `Later`: opening this coat from the checkpoint state.

We encode at the stronger allowance and open at the weaker one,
so as to have room for filtering; see `Coat.Codec`. We still have
price 15.9 times the transaction price.

Both imply eligibility in `Silo.Coat`. In particular the carried programs
will not depend on offset and will be sparse (no solo, only a specific
batch and layer). These restrictions leave some pulses blank for use
within the new year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pen.Print Rotate Stage Silo

variable [Request] [Design] [Forecast]

/-- Allowed cells and lanes for carryover. -/
def Used (m : Menu) (a : Year.Cell) (l : ℕ) : Prop :=
  a.rank = 0 ∧ Geo.isLip a = false ∧ ∃ k : (staff m).Lane,
    k.val = l ∧ (staff m).solo k = false ∧ ((staff m).batch k).2.val = 0

section
variable [Zoom]

/-- Only use transactions on non-lip L, and there only the first batch. -/
def Sparse (y : Year) (f : Silo.Coat K KC) : Prop :=
  ∀ a l, ¬ Used y.menu a l → f a l = 0

namespace Sparse
variable {y : Year} {f : Silo.Coat K KC} (h : Sparse y f) {a : Year.Cell} {l : (staff y.menu).Lane}
include h

theorem cell (ha : a.rank ≠ 0 ∨ Geo.isLip a) : f a = 0 := by
  funext k
  refine h a k ?_
  rintro ⟨rnk, lip, _⟩
  have hl := ha.resolve_left (not_not_intro rnk)
  rw [lip] at hl
  contradiction

theorem solo (hs : (staff y.menu).solo l = true) : f a l = 0 := by
  refine h a l ?_
  rintro ⟨_, _, k, kl, hk, _⟩
  rw [Fin.ext kl, hs] at hk
  contradiction

theorem batch (hb : ((staff y.menu).batch l).2.val ≠ 0) : f a l = 0 := by
  refine h a l ?_
  rintro ⟨_, _, k, kl, _, hk⟩
  rw [Fin.ext kl] at hk
  exact hb hk

end Sparse

/-! ## Allowances -/

/-- The first argument (offset) set to zero. -/
abbrev sample (f : Silo.Coat K KC) (a : Year.Cell) (l : ℕ) (e σ : Bool) (x : K4) : KC :=
  f a l e σ (0, x)

structure Rating (s : Slip) (mz : K) (w p : ℝ) (f : Silo.Coat K KC) : Prop where
  sparse : Sparse s.year f
  flat (a l e σ u x) : f a l e σ (u, x) = sample f a l e σ x
  uniform (a l e σ) : UniformZ w (sample f a l e σ)
  price (a l e σ x) : Price p (sample f a l e σ x)
  conj (a l e σ x) : star (sample f a l e σ x) = sample f a l e (!σ) x
  periodic (a l e σ t z) (ht : IntK (s.time.inherited * t / (2*K.pi)))
    (hz : IntK (mz * z / (2*K.pi))) (x) :
    sample f a l e σ ((Iso.az t z).pos x) = sample f a l e σ x

abbrev Silk (s : Slip) (mz : K) :=
  Rating s mz (s.x * c 90) (15.9 * s.year.p 0)

abbrev Satin (s : Slip) (mz : K) :=
  Rating s mz (s.x * c 75) (16 * s.year.p 0)

variable {s : Slip} {mz : K} {f : Silo.Coat K KC}

namespace Rating
variable {w p : ℝ} (h : Rating s mz w p f)
include h

theorem mono {w' p' : ℝ} (hw : w ≤ w') (hp : p' ≤ p) :
    Rating s mz w' p' f :=
  { h with
    price := fun a l e σ x => (h.price a l e σ x).mono hp
    uniform := fun a l e σ =>
      ⟨(h.uniform a l e σ).lifts, fun x => ((h.uniform a l e σ).hol x).mono (disc_anti hw)⟩ }

theorem price_all (a l e σ q) : Price p (f a l e σ q) := by
  rw [h.flat a l e σ q.1 q.2]
  exact h.price ..

theorem uniform_all (a l e σ) : UniformZ w (f a l e σ) := by
  have he : f a l e σ = fun q => sample f a l e σ q.2 :=
    funext fun q => h.flat a l e σ q.1 q.2
  rw [he]
  have hu := h.uniform a l e σ
  exact ⟨hu.lifts.comp (.snd .id) (Set.mapsTo_univ ..),
    fun q => (hu.hol q.2).comp (.snd .id) (fun _ hx => hx.snd)⟩

theorem moves (a : Year.Cell) (t z : K) (ht : IntK (s.time.inherited * t / (2*K.pi)))
    (hz : IntK (mz * z / (2*K.pi))) :
    Silo.Coat.Moves (staff s.page) (f a) (f a) (Iso.az t z).pos := by
  intro l e σ u x
  rw [h.flat, h.flat a l e σ u x]
  exact h.periodic a l e σ t z ht hz x

end Rating

omit [Forecast] [Zoom] in
theorem width_lt {r : ℝ} (pos : 0 < r) {p q : ℚ} (hp : Slot.Coarse p) (hq : Slot.Coarse q)
    (hlt : p < q) : r * c p < r * c q :=
  mul_lt_mul_of_pos_left (Nat.cast_lt.mpr <|
    (Slot.lt_step _).trans_le (c_step hp hq hlt)) pos

omit [Zoom] in
theorem value_lt (y : Year) {p q : ℚ} (hp : Menu.Valid p) (hq : Menu.Valid q) (hlt : p < q) :
    y.f * y.menu.v p < y.f * y.menu.v q :=
  mul_lt_mul_of_pos_left (Nat.cast_lt.mpr <|
    (Slot.lt_step _).trans_le (y.menu.step hp hq hlt)) y.f_pos

omit [Zoom] in
theorem value_p (y : Year) : y.p 0 = y.f * y.menu.v 234.5 := by
  simp only [Year.p, Fin.val_zero, pow_zero, mul_one]

omit [Zoom] in
private theorem base_margin (y : Year) : Silo.Coat.fee y < y.p 0 := by
  rw [value_p]
  exact value_lt y (by decide) (by norm_num [Menu.Valid, Slot.Valid]) (by norm_num)

omit [Zoom] in
theorem p_pos (y : Year) : 0 < y.p 0 :=
  lt_of_le_of_lt (mul_nonneg y.f_pos.le (Nat.cast_nonneg _)) (base_margin y)

theorem width_margin (s : Slip) : s.x * c 75 < s.x * c 90 :=
  width_lt s.pos (by decide) (by decide) (by decide)

theorem price_margin (s : Slip) : 15.9 * s.year.p 0 < 16 * s.year.p 0 :=
  mul_lt_mul_of_pos_right (by norm_num) (p_pos _)

theorem Satin.toSilk (h : Satin s mz f) : Silk s mz f :=
  h.mono (width_margin _).le (price_margin _).le

theorem Silk.ready (h : Silk s mz f) (a : Year.Cell) (tiled : Bool) :
    Silo.Coat.Ready (staff s.page) s.year tiled (fun _ => f a) where
  price _ l e σ q := (h.price_all a l e σ q).mono <|
    (base_margin s.year).le.trans (le_mul_of_one_le_left (p_pos _).le (by norm_num))
  conj _ l e σ := by
    rintro ⟨u, x⟩
    rw [h.flat, h.flat a l e (!σ)]
    exact h.conj ..
  periodic _ l e σ u u' x _ :=
    (h.flat a l e σ u' x).trans (h.flat a l e σ u x).symm
  flat _ _ l e σ u u' x :=
    (h.flat a l e σ u' x).trans (h.flat a l e σ u x).symm
  lifts l e σ :=
    (h.uniform_all a l e σ).lifts.comp (.pair (.fst .id) (.snd (.snd .id)))
      (Set.mapsTo_univ ..)
  hol l e σ q := by
    have hw : s.x * c 90 ≤ Silo.Coat.width s.year :=
      (width_lt s.pos (by decide) (by norm_num [Slot.Coarse, Slot.Valid]; decide)
        (by norm_num)).le
    have he : (fun z : K × K × K4 => f a l e σ (z.1, z.2.2)) =
        fun z => sample f a l e σ z.2.2 := funext fun z => h.flat ..
    rw [he]
    exact ((h.uniform a l e σ).hol q.2.2).comp (.snd (.snd .id))
      (fun _ hz => disc_anti hw hz.2.snd)

end

/-! ## Opening and closing a year -/

attribute [local instance] Scenario.calendar

variable [Block] [Aperture] [Vista] [Bell] [AlmanacTables] [Script] [Cast] [CoatStore]

/-- Reading from a checkpoint. In fact not predicated on the checkpoint
test; available even at the startup year (where it need not be used). -/
class Later where
  f [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Silo.Coat K KC
  silk [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Silk (Calendar.slip 0) Scenario.hall.mz f
  renders [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (a : Year.Cell) :
    Pen.Ink.Renders (f a) (CoatStore.coat Scenario.point Hand.old a)

/-- The outgoing coat is at the stronger allowances. -/
class Scarf [OutCoat] : Prop where
  satin [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Satin (Calendar.slip 1) Scenario.hall.mz OutCoat.f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat
