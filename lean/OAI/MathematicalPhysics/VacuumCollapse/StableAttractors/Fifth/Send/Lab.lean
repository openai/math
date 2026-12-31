module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendAfterglowCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendBench
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendLamps

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPolarSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic

/-!
# Laboratory

On our print `Bench`, study signed mixed coefficients on
spot inputs (with a sign per slot). A slot carrying a fast glyph
forces narrow tube support.

* `Lab`: a job (valid spot and Low input) on the bench.
* `panel`: the cut on signed inputs (`paints`), still at our
  computing scale (not yet boosted by K^2100 per slot). Charge
  selection: sum of signed tone words must be output
  key (`panel_degree`).
* We also vary the fast slots, e.g., to use `Slide` when the glyphs
  spin (`moving`). For monochromatic panels this means we can make
  panels plot on the move if we insert rotors (`panel_moving`).
* `trail` varies one fast slot; `ray` is the cut on this input.
  When this slot is actually used, ray is semilinear (`test`),
  leading also to a superposition law (`panel_superpose`).
* We can quench it if it still plots on spins. This works off the
  narrow tube: movement with velocity zero permissible. Thus
  `footprint`: support inside. And for a panel with only one fast
  slot used, after elliptic removal (`Afterglow`) even within the
  tube: thus zero low remainder (`quiet`). This also implies zero
  low remainder on all nonempty proper lists (`panel_proper`).
* `portrait` is the top mixed on real (not signed) slots. On legs
  it vanishes (`portrait_leg`); on interaction, it's a sum of two
  panels and their conjugates (`portrait_balanced`). This connects
  actual spot computations back to ideal shots.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send

set_option autoImplicit false

open scoped Accelerate FastAdditive Like

open scoped Dominance EvRW Price Sat.Tactic
open Ep ER
open Far (Charge Word)

variable [Epoch]

/-! ## Signed coefficients at a job -/

abbrev Signs := BrushSlot → Bool

abbrev Palette := Bool → Glyph

section
variable [Cur]

/-- Illuminate the fast slots with the pair of glyphs `I` (so on `s.glyph` this is
`wick s`). -/
def put (s : Spot) (I : Palette) (i : BrushSlot) : Glyph :=
  if i.2 then I i.1 else bias s i.1

def feed (s : Spot) (v : Low) (n : ℤ) (D : Signs) (I : Palette) : Slots :=
  fun i => side s v n i (D i) (put s I i)

/-- `feed` on the actual spot palette (`s.glyph`). -/
def paints (s : Spot) (v : Low) (n : ℤ) (D : Signs) : Slots :=
  fun i => lampSide s v n i (D i)

/-- The mixed coefficient attached to a signed selection at the spot. -/
def panel (C : Cell) (s : Spot) (v : Low)
    (D : Signs) (R : Finset BrushSlot) (tag : FieldTag) (q : Charge) : CTenF :=
  cut C v.lf tag q R (paints s v C.ep D)

end

structure Lab (c : Tint) (s : ℋ Spot) (v : ℋ Low) (C : ℋ Cell) : Prop
    extends Job c s v C.ep, OverPrint C c.sender

abbrev FastFuel (c : Tint) (J : ℋ Glyph) : Prop := Glyph.Good c.x (-2000) J

def Stocked (c : Tint) (I : ℋ Palette) : Prop := ∀ b, FastFuel c (I b)

structure Spins (c : Tint) (s : ℋ Spot) (d : Bool → ℋ ℝ) (I : ℋ (ℝ → Palette)) : Prop where
  spin (b : Bool) : Spin c s b (d b) (fun t => I t b)
  fine (b : Bool) : K.Fine c.joint (d b)

variable {c : Tint} {s : ℋ Spot} {v : ℋ Low} {n : ℋ ℤ} {C : ℋ Cell}
  {d : Bool → ℋ ℝ} {I : ℋ Palette} {J : ℋ Glyph} {b : Bool}
  {q : ℋ Charge} {y : ℋ (X 4)}

namespace Job
variable [Ladder] (h : Job c s v n)
include h

theorem lf_good {x : ℝ} (hx : c.shoulder ≤ x) : LFGood x 1.001 v.lf :=
  h.lf.mono le_rfl hx (by norm_num)

theorem lf_beam : BeamLF 0.051 v.lf :=
  ⟨⟨by price, le_rfl⟩, h.lf_good (by price only [c.margin])⟩

theorem stocked : Stocked c s.glyph :=
  fun b => (h.ready.lit b).good

theorem put_fuel (hI : Stocked c I) (i : BrushSlot) :
    Fuel c i (put s I i) := by
  rcases i with ⟨b, _|_⟩
  · exact h.wick_fuel (b, false)
  · exact hI b

variable [FlashKit] (D : Signs)

theorem feed_stock (hI : Stocked c I) (i : BrushSlot) :
    Fed C.root.inputs c.x 30 (feed s v n D I i) :=
  (h.side_stock (h.put_fuel hI i) (D i)).mono le_rfl (by norm_num)

theorem pack (hI : Stocked c I) : Pack C (feed s v n D I) :=
  fun i => (h.feed_stock D (C := C) hI i).mono (by price only [c.margin]) le_rfl

theorem pack_paints : Pack C (paints s v n D) :=
  h.pack D h.stocked

end Job

namespace Spins
variable {I : ℋ (ℝ → Palette)}

theorem stocked (h : Spins c s d I) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    Stocked c (I t) :=
  fun b => ((h.spin b).at_t _ ht).good

theorem freeze (h : Spins c s d I) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    Spins c s (fun _ => 0) (fun _ => I t) where
  spin b := ((h.spin b).at_t _ ht).spin
  fine _ := by dominance

end Spins

namespace Lab
variable (h : Lab c s v C)
include h

theorem place : Ev (C.vertex = .print s.loom.sender) := by
  evt [h.vertex, h.ready.sender] with h₁ h₂; rw [h₁, h₂]

variable [Ladder]

theorem bench : Bench C v.lf :=
  ⟨⟨_, h.toOverPrint⟩, h.lf_beam⟩

theorem eye (hq : Ev (q ∈ carrier.charges)) (hy : (Cell.view C).has y) :
    Eye C v.lf q y :=
  h.bench.eye hq hy

section
variable [FlashKit] (D : Signs) (R : Finset BrushSlot) {I : ℋ (ℝ → Palette)}

private theorem slide (fast : Bool → Prop) (hf : ∀ b, (b, true) ∈ R → fast b)
    (hI : Spins c s d I) {w : ℋ (BrushSlot → ℝ)} (hw : K.Bd 0 w) :
    Slide C s c.x c.joint (1.5*r) (fun _ => True) fast d v.lf
      (fun t => blend R (feed s v C.ep D (I t)) w) := by
  have hl : c.shoulder ≤ c.joint := by price only [c.margin]
  refine Floats.slide ?_ ⟨hl, by price⟩ (by price) (fun _ => by price)
    (fun _ _ => trivial) (fun _ _ => hI.fine _) h.ok h.place h.ready (h.lf_good hl)
    (fun _ ht => .blend R (h.feed_stock D (C := C) (hI.stocked ht)) hw)
  refine Floats.sum R fun i hi => Floats.smul ?_ (component hw i)
  rcases i with ⟨b, _|_⟩
  · exact h.bias_float b (D _)
  · exact h.fast_float (hf b hi) (hI.spin b) (D _)

/-- When both fast slots spin (whether used or not), the slide theorem
gives plots along permitted paths. Paths observe speed constraints
only in the narrow tube; see `Job.fast_move` and `Slide`. -/
theorem moving [SlideKit] (tag : FieldTag) (hq : Ev (q ∈ carrier.charges))
    (hI : Spins c s d I)
    {V : ℋ (X 4)} {G : ℋ (ℝ → X 4)}
    (hp : GlidePath C s c.x c.joint (1.5*r) (fun _ => True) d y V G) :
    K.Plot .arc (fun t => cut C v.lf tag q R (feed s v C.ep D (I t)) (y + t • V + G t)) := by
  simp only [cut_apply]
  exact Scale.Plot.mix_right (fun _ hw =>
    SlideKit.moving (h.slide D R _ (fun _ _ => trivial) hI hw) hp tag q hq) R

/-- If using at most one fast slot, on low remainder we don't need
a path: plot at the fixed point, by the after-removal gain. -/
theorem solo [Afterglow] (hI : Spins c s d I) (hf : ∀ a, (a, true) ∈ R → a = b)
    (hy : (Cell.view C).has y) :
    K.Plot .arc (fun t => cut C v.lf .rem .lf R (feed s v C.ep D (I t)) y) := by
  simp only [cut_apply]
  refine Scale.Plot.mix_right (fun _ hw => ?_) R
  exact Afterglow.print_plot (h.slide D R (· = b) hf hI hw)
    (fun _ ht => Afterglow.print_one (h.slide D R (· = b) hf (hI.freeze ht) hw)) y hy

/-- When the stationary path is permitted. -/
theorem fixed [SlideKit] (tag : FieldTag) (hq : Ev (q ∈ carrier.charges))
    (hI : Spins c s d I) (hy : (Cell.view C).has y)
    (hz : ∀ b, Ev (C.Has (s.loom.beam b).port) →
      InDab (1.5*r) C s b y → Ev (d b = 0)) :
    K.Plot .arc (fun t => cut C v.lf tag q R (feed s v C.ep D (I t)) y) := by
  have hp : GlidePath C s c.x c.joint (1.5*r) (fun _ => True) d y 0 (fun _ => 0) := {
    start := hy
    fine := by dominance only
    path := .zero
    error := fun _ _ => by dominance only
    respect := by
      intro b _ hp hd
      simp only [dotProduct, Mat.mv, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub]
      dominance only [hz b hp hd]
  }
  simpa using h.moving D R tag hq hI hp

end
end Lab

/-! ## Testing one fast slot -/

section
variable [Cur]

abbrev trail (s : Spot) (v : Low) (n : ℤ) (D : Signs) (b : Bool) (J : Glyph) : Slots :=
  feed s v n D (Function.update s.glyph b J)

theorem trail_self (s : Spot) (v : Low) (n : ℤ) (D : Signs) (b : Bool) (J : Glyph) :
    trail s v n D b J (b, true) = side s v n (b, true) (D (b, true)) J := by
  simp [trail, feed, put]

theorem trail_other (s : Spot) (v : Low) (n : ℤ) (D : Signs) (b : Bool) (J : Glyph)
    {i : BrushSlot} (hi : i ≠ (b, true)) :
    trail s v n D b J i = paints s v n D i := by
  rcases i with ⟨a, _|_⟩
  · rfl
  have ha : a ≠ b := by rintro rfl; contradiction
  simp only [trail, feed, put, ↓reduceIte, Function.update_of_ne ha]
  rfl

theorem trail_base (s : Spot) (v : Low) (n : ℤ) (D : Signs) (b : Bool) :
    trail s v n D b (s.glyph b) = paints s v n D := by
  rw [trail, Function.update_eq_self]; rfl

end

namespace Job
variable [Ladder] (h : Job c s v n)
include h

theorem pack_trail [FlashKit] (D : Signs) (b : Bool) (hJ : FastFuel c J) :
    Pack C (trail s v n D b J) :=
  h.pack D (fun a => by
    by_cases ha : a = b
    · simpa [ha] using hJ
    · simpa [ha] using (h.ready.lit a).good)

theorem spins {δ : ℋ ℝ} (hd : K.Bd (-c.x) δ) {J : ℋ (ℝ → Glyph)}
    (hJ : Spin c s b δ J) :
    Spins c s (fun a => if a = b then δ else 0) (fun t => Function.update s.glyph b (J t)) where
  spin a := by
    by_cases ha : a = b
    · subst a; simpa only [Function.update_self, ↓reduceIte] using hJ
    · simpa [ha] using (h.ready.lit a).spin
  fine a := by
    by_cases ha : a = b
    · simp only [ha, ↓reduceIte]
      dominance only [hd]
    · simp only [ha, ↓reduceIte]
      dominance only

end Job

/-- Cut as a function of one varying fast glyph. -/
def ray [Cur] (C : Cell) (s : Spot) (v : Low)
    (D : Signs) (R : Finset BrushSlot) (tag : FieldTag) (q : Charge)
    (y : X 4) (b : Bool) (J : Glyph) : Ten ℂ :=
  cut C v.lf tag q R (trail s v C.ep D b J) y

theorem ray_base [Cur] (C : Cell) (s : Spot) (v : Low)
    (D : Signs) (R : Finset BrushSlot) (tag : FieldTag) (q : Charge)
    (y : X 4) (b : Bool) :
    ray C s v D R tag q y b (s.glyph b) = panel C s v D R tag q y := by
  rw [ray, trail_base, panel]

/-- Linearity properties of a fast-slot observation. -/
structure LineTest (c : Tint) (p : Bool) (F : ℋ (Glyph → Ten ℂ)) : Prop where
  add {J J' : ℋ Glyph} : FastFuel c J → FastFuel c J' →
    F (J+J') ≈ₖ F J + F J'
  smul {J : ℋ Glyph} : FastFuel c J → ∀ {z : ℋ ℂ}, K.Bd 0 z →
    F (z • J) ≈ₖ hue p z • F J
  cong {J J' : ℋ Glyph} : FastFuel c J → FastFuel c J' → K.Similar J J' →
    F J ≈ₖ F J'

namespace Lab

private theorem overlap (D : Signs) (J J' : ℋ Glyph) :
    ∀ i ≠ (b, true), FedEq C.root.inputs (trail s v C.ep D b J i) (trail s v C.ep D b J' i) :=
  fun _ hi => .of_eq (Ev.all ((trail_other _ _ _ _ _ _ hi).trans
    (trail_other _ _ _ _ _ _ hi).symm))

variable [BeamOK] [FlashKit] (h : Lab c s v C)
    (D : Signs) {R : Finset BrushSlot}
include h

theorem test (tag : FieldTag) (hq : Ev (q ∈ carrier.charges)) (hy : (Cell.view C).has y)
    (hi : (b, true) ∈ R) :
    LineTest c (D (b, true)) (ray C s v D R tag q y b) where
  add h₁ h₂ := by
    refine (h.eye hq hy).cut_add' tag hi (h.pack_trail D b h₁) (h.pack_trail D b h₂)
      (h.pack_trail D b (h₁.add h₂)) ?_ (overlap D _ _) (overlap D _ _)
    simp only [trail_self]
    exact h.side_add (i := (b, true)) h₁ h₂ _
  smul h₁ _ hz := by
    refine (h.eye hq hy).cut_smul tag hi (bd_hue (D _) hz).modt (h.pack_trail D b h₁)
      (h.pack_trail D b (h₁.smul_zero hz)) ?_ (overlap D _ _)
    simp only [trail_self]
    exact h.side_smul (i := (b, true)) h₁ hz.modt _
  cong h₁ h₂ he := by
    refine (h.eye hq hy).cut_cong tag R (h.pack_trail D b h₁) (h.pack_trail D b h₂) ?_
    intro i _
    rcases eq_or_ne i (b, true) with rfl|hne
    · simp only [trail_self, side]
      exact .dab (h.similar (i := (b, true)) h₁ h₂ he)
    exact overlap D _ _ i hne

private theorem null (tag : FieldTag) (hq : Ev (q ∈ carrier.charges))
    (hy : (Cell.view C).has y) (hi : (b, true) ∈ R)
    (ht : ∀ {δ : ℋ ℝ}, K.Bd (-c.x) δ → ∀ {J : ℋ (ℝ → Glyph)}, Spin c s b δ J →
      K.Plot .arc (fun t => ray C s v D R tag q y b (J t))) :
    K.Negl (panel C s v D R tag q y) := by
  let F := h.test D tag hq hy hi
  have hn := h.ready.quench (b := b) (fun _ _ h₁ h₂ => F.add h₁.good h₂.good)
    (fun _ hd _ hJ => ht hd hJ)
  simpa only [ray_base] using hn

/-- Support inside narrow tube on each included fast slot, even
when both included. Off the tube one can spin that glyph and still
plot at the fixed point; thus vanishing by `quench`. -/
theorem footprint [SlideKit] (tag : FieldTag) (hq : Ev (q ∈ carrier.charges))
    (hy : (Cell.view C).has y) (hi : (b, true) ∈ R)
    (hn : ¬ K.Negl (panel C s v D R tag q y)) :
    Ev (C.Has (s.loom.beam b).port) ∧ InDab (1.5*r) C s b y := by
  by_contra hb
  refine hn (h.null D tag hq hy hi (fun hd _ hJ => ?_))
  refine h.fixed D R tag hq (h.spins hd hJ) hy ?_
  intro a hp ha
  rcases eq_or_ne a b with rfl|hne
  · exact (hb ⟨hp, ha⟩).elim
  simp only [hne, ↓reduceIte]
  exact Ev.all trivial

theorem quiet [Afterglow] (hy : (Cell.view C).has y)
    (hi : (b, true) ∈ R) (hf : ∀ a, (a, true) ∈ R → a = b) :
    K.Negl (panel C s v D R .rem .lf y) :=
  h.null D .rem lf_mem hy hi
    (fun hd _ hJ => h.solo D R (h.spins hd hJ) hf hy)

end Lab

/-! ## Superposition -/

/-- Superposition, even for a moderately large representation.
Scale down enough to absorb both coefficients and count, so every
partial sum is allowed. -/
theorem LineTest.superpose {p : Bool} {F : ℋ (Glyph → Ten ℂ)}
    (h : LineTest c p F) {ι : Type} {T : ℋ (Finset ι)}
    (ht : K.Modt (Nat.cast (R := ℝ) T.card))
    {z : ℋ (ι → ℂ)} (hz : ∀ i : ℋ ι, Ev (i ∈ T) → K.Modt (z i))
    {g : ℋ (ι → Glyph)} (hg : ∀ i : ℋ ι, Ev (i ∈ T) → FastFuel c (g i))
    (hJ : FastFuel c J) (he : K.Similar J (∑ i ∈ T, z i • g i)) :
    F J ≈ₖ ∑ i ∈ T, hue p (z i) • F (g i) := by
  obtain ⟨k, hk⟩ := Scale.Modt.uniform (P := fun i => Ev (i ∈ T)) (by sati) hz
  obtain ⟨l, hl⟩ := ht
  let d : ℋ ℂ := fun [Cur] => (K.val ^ (-max k 0 - max l 0) : ℝ)
  have hd : K.Mag (-max k 0 - max l 0) d := by dominance +zeta only
  have hd₁ : K.Bd 0 d := by dominance only [hd]
  have hz' (i : ℋ ι) (hi : Ev (i ∈ T)) : K.Bd (-max l 0) (d * z i) := by
    have hi' : K.Bd k (z i) := .of_le (hk i hi)
    dominance only [hi', hd]
  have hall (U : ℋ (Finset ι)) (hu : Ev (U ⊆ T)) :
      FastFuel c (∑ i ∈ U, (d * z i) • g i) := by
    have ht' : K.Bd l (Nat.cast (R := ℝ) U.card) :=
      hl.mono_left (by
        evt [hu]
        simpa only [Real.norm_natCast, Nat.cast_le] using Finset.card_le_card hu)
    refine (Token.Target.hsum (c := -2000 - -max l 0) ht' ?_).mono
      le_rfl (by price)
    intro i hi
    have hi' : Ev (i ∈ T) := by evt [hu, hi]; exact hu hi
    exact (hg _ hi').smul (hz' i hi')
  have r : hue p d • F J ≈ₖ hue p d • ∑ i ∈ T, hue p (z i) • F (g i) := by
    refine (h.smul hJ hd₁).symm.trans ?_
    refine (h.cong (hJ.smul_zero hd₁) (hall T (Ev.all fun h => h)) ?_).trans ?_
    · simpa only [mul_smul, ← Finset.smul_sum] using he.smul hd₁.modt
    have hs := Scale.map_hsum_of_add (D := FastFuel c) (u := fun i => (d * z i) • g i)
      (f := F) (fun _ _ ha hb => h.add ha hb) hl.modt hall
    simp only [Finset.smul_sum, ← mul_smul, ← hue_mul]
    exact Like.trans hs (Like.hsum hl.modt fun i hi =>
      h.smul (hg i hi) ((hz' i hi).mono (by price)))
  have he' : Ev (hue p d = d) := Ev.all (hue_real ..)
  simp only [Like, ← smul_sub] at r
  unfold Like
  dominance only [r, he', hd]

/-! ## Panel algebra -/

namespace Lab
variable [BeamOK] [FlashKit] (h : Lab c s v C)
  (D : Signs) (R : Finset BrushSlot) (tag : FieldTag)
  (hq : Ev (q ∈ carrier.charges)) (hy : (Cell.view C).has y)

theorem panel_plot {m : PlotKind} {v : ℋ (ℝ → Low)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → Lab c s (v t) C)
    (hp : Low.Plots m v) (hq : Ev (q ∈ carrier.charges)) (hy : (Cell.view C).has y) :
    K.Plot m (fun t => panel C s (v t) D R tag q y) :=
  cut_plot tag (fun t ht => (h t ht).eye hq hy) hp.lf R
    (fun t ht => (h t ht).pack_paints D) (fun i =>
      .dab (Job.plots i (fun t ht => (h t ht).toJob) hp))

include h hq

theorem panel_band [SlideKit] :
    (Cell.view C).Band 0 c.x (-15) (panel C s v D R tag q) := by
  let : Ladder := inferInstance
  exact h.bench.cut_sharp tag hq R (by price only [c.margin])
    (h.lf_good (by price only [c.margin])) (h.feed_stock D (C := C) h.stocked)

theorem panel_support :
    ((Cell.view C).restrict fun y => ¬ K.Allowed carrier q y).Null
      (panel C s v D R tag q) :=
  h.bench.cut_support tag hq R (h.pack_paints D)

include hy

theorem panel_sync {v' : ℋ Low} (hv' : Low.Good v') {τ : RefTime}
    (hy' : τ.has (y 0)) (hn : τ.has (mark C.ep))
    (lf : τ.Agrees lfView v.lf v'.lf)
    (drive : c = .act → LowDrive.Sync τ v.drive v'.drive) :
    panel C s v D R tag q y ≈ₖ
      panel (C.shift τ.epochs) s v' D R tag q (y + τ.offset) :=
  let j : Job c s v' (C.ep + τ.epochs) := ⟨h.ready, hv'⟩
  (h.eye hq hy).cut_sync tag R hy' j.lf_beam lf (h.pack_paints D)
    (j.pack_paints D) (fun i _ => .dab (h.sync i hv' hn lf drive))

omit [BeamOK] [FlashKit] hq hy in
private theorem paint_idle {v' : ℋ Low} (he : Ev (v.lf = v'.lf))
    (i : BrushSlot) (hi : i ≠ (true, false)) :
    FedEq C.root.inputs (paints s v C.ep D i) (paints s v' C.ep D i) :=
  .of_eq ((h.idle hi he).mono fun hi => congrArg (dab s _ _) hi)

variable {v' : ℋ Low}

omit [BeamOK] [FlashKit] hq hy in
theorem with_low (hv' : Low.Good v') : Lab c s v' C :=
  ⟨⟨h.ready, hv'⟩, h.toOverPrint⟩

local notation "port" => (true, false)

theorem panel_drive_add (hi : port ∈ R) (hc : c = .act)
    {w : ℋ Low} (hv' : Low.Good v') (hw : Low.Good w)
    (he : Ev (w.lf = v.lf)) (he' : Ev (w.lf = v'.lf))
    (hd : K.Similar (w.drive (s.loom.beam true).spout C.ep)
      (v.drive (s.loom.beam true).spout C.ep + v'.drive (s.loom.beam true).spout C.ep)) :
    panel C s w D R tag q y ≈ₖ panel C s v D R tag q y + panel C s v' D R tag q y := by
  unfold panel
  evrw [← he, ← he']
  let g := h.with_low hw
  refine (g.eye hq hy).cut_add' tag hi (h.pack_paints D)
    ((h.with_low hv').pack_paints D) (g.pack_paints D)
    ?_ (g.paint_idle D he) (g.paint_idle D he')
  simp only [paints, lampSide, side, ← dab_add]
  exact .dab (h.drive_add hc hv' hw he he' hd)

theorem panel_drive_smul (hi : port ∈ R) (hc : c = .act)
    (hv' : Low.Good v') (he : Ev (v'.lf = v.lf))
    {z : ℋ ℂ} (hz : K.Modt z)
    (hd : K.Similar (v'.drive (s.loom.beam true).spout C.ep)
      (z • v.drive (s.loom.beam true).spout C.ep)) :
    panel C s v' D R tag q y ≈ₖ hue (D port) z • panel C s v D R tag q y := by
  obtain ⟨_, hz⟩ := hz
  unfold panel; evrw [he]
  let g := h.with_low hv'
  refine (h.eye hq hy).cut_smul tag hi (bd_hue _ hz).modt (h.pack_paints D)
    (g.pack_paints D) ?_ (g.paint_idle D he)
  simp only [paints, lampSide, side, ← dab_smul]
  exact .dab (h.drive_smul hc hv' he hz.modt hd)

/-- Replacing one fast glyph versus replacing whole spot. -/
private theorem ray_cong {s' : ℋ Spot} (hs' : Spot.Ready c s')
    (he : Ev (s'.loom = s.loom ∧ s'.center = s.center))
    (hg : K.Similar (s.glyph (!b)) (s'.glyph (!b))) :
    ray C s v D R tag q y b (s'.glyph b) ≈ₖ panel C s' v D R tag q y := by
  let j : Job c s' v C.ep := ⟨hs', h.good⟩
  refine (h.eye hq hy).cut_cong tag R (h.pack_trail D b (hs'.lit b).good)
    (j.pack_paints D) ?_
  rintro ⟨a, f⟩ _
  simp only [trail, feed, paints, lampSide]
  refine FedEq.trans (v := side s v C.ep (a, f) (D (a, f)) (wick s' (a, f))) ?_ ?_
  · cases f
    · exact .of_eq (by
        evt [he]
        have hb : bias s' a = bias s a := by
          funext Y; simp only [bias, spotY, he.1, he.2]
        simp [put, wick, illuminate, hb])
    · by_cases ha : a = b
      · subst a; simp only [put, ↓reduceIte, Function.update_self]; exact .refl
      · have ha' := Bool.eq_not_of_ne ha
        subst a
        simp only [put, ↓reduceIte, Function.update_of_ne ha, side]
        exact .dab (h.similar (h.wick_fuel _) (j.wick_fuel _) hg)
  · exact .of_eq (by
      evt [he]; simp only [side, bulb, dab, strand, he.1])

theorem panel_superpose (hi : (b, true) ∈ R) {ι : Type} {T : ℋ (Finset ι)}
    (ht : K.Modt (Nat.cast (R := ℝ) T.card))
    {z : ℋ (ι → ℂ)} {S : ℋ (ι → Spot)}
    (hz : ∀ j : ℋ ι, Ev (j ∈ T) → K.Modt (z j))
    (hs : ∀ j : ℋ ι, Ev (j ∈ T) → Spot.Ready c (S j))
    (hfix : Ev (∀ j ∈ T, (S j).loom = s.loom ∧ (S j).center = s.center))
    (hg : K.Similar (s.glyph b) (∑ j ∈ T, z j • (S j).glyph b))
    (hg' : ∀ j : ℋ ι, Ev (j ∈ T) → K.Similar (s.glyph (!b)) ((S j).glyph (!b))) :
    panel C s v D R tag q y ≈ₖ
      ∑ j ∈ T, hue (D (b, true)) (z j) • panel C (S j) v D R tag q y := by
  have h₀ := (h.test D tag hq hy hi).superpose (g := fun j => (S j).glyph b) ht hz
    (fun j hj => ((hs j hj).lit b).good) (h.ready.lit b).good hg
  simp only [ray_base] at h₀
  refine h₀.trans (.hsum ht fun j hj => ?_)
  have hfix' : Ev ((S j).loom = s.loom ∧ (S j).center = s.center) := by
    evt [hfix, hj]; exact hfix j hj
  obtain ⟨_, hm⟩ := hz j hj
  exact (h.ray_cong D R tag hq hy (hs j hj) hfix' (hg' j hj)).smul (bd_hue _ hm).modt

end Lab

/-! ## Moving monochromatic panels -/

abbrev Spectrum := Bool → FlashAtom

def Mono (s : ℋ Spot) (A : ℋ Spectrum) : Prop :=
  Ev (∀ b, s.atoms b = {A b})

variable {A : ℋ Spectrum}

omit [Epoch] in
theorem Mono.glyph (ha : Mono s A) (b : Bool) :
    Ev (s.glyph b = (A b).p) := by
  unfold Mono at ha
  evt [ha]
  simp [Spot.glyph, ha]

theorem Mono.valid (ha : Mono s A) (hs : Spot.Ready c s) (b : Bool) :
    FlashAtom.Valid c (s.fastDir b) (spotY s b) (A b) := by
  refine hs.atom b _ ?_
  unfold Mono at ha
  evt [ha]; simp [ha]

/-- Factor for passing a spin through the cut. -/
def rotor [Cur] (c : Tint) (A : Spectrum) (D : Signs) (d : Bool → ℝ)
    (t : ℝ) (i : BrushSlot) : ℂ :=
  if i.2 then hue (D i) ((A i.1).spin c (d i.1) t) else 1

namespace Lab

/-- For one atom per beam, plot coefficients on the move.
Instead of varying glyphs as in `moving`, rotate the output here.
Used to prove a demodulated cap in Watermark. -/
theorem panel_moving [BeamOK] [SlideKit] [FlashKit]
    (h : Lab c s v C) (ha : Mono s A)
    {d : ℋ (Bool → ℝ)} (hd : ∀ b, K.Fine c.joint (d b))
    {V : ℋ (X 4)} {G : ℋ (ℝ → X 4)}
    (hp : GlidePath C s c.x c.joint (1.5*r) (fun _ => True) (fun b => d b) y V G)
    (hv : ∀ t : ℋ ℝ, K.Bd 0 t → (Cell.view C).has (y + t • V + G t))
    (D : Signs) (R : Finset BrushSlot) (tag : FieldTag) (hq : Ev (q ∈ carrier.charges)) :
    K.Plot .arc (fun t => (∏ i ∈ R, rotor c A D d t i) •
      panel C s v D R tag q (y + t • V + G t)) := by
  let I : ℋ (ℝ → Palette) := fun t b => (A b).spin c (d b) t • (A b).p
  have hI : Spins c s (fun b => d b) I :=
    ⟨fun b => FlashAtom.Valid.spins h.ready (ha.valid h.ready b) _, hd⟩
  refine (h.moving D R tag hq hI hp).congr_negl (fun t ht => ?_)
  have hz (b : Bool) : K.Bd 0 ((A b).spin c (d b) t) := bd_cis _
  have hw (i : BrushSlot) : K.Bd 0 (rotor c A D d t i) := by
    rcases i with ⟨b, _|_⟩
    · simp only [rotor, Bool.false_eq_true, ↓reduceIte]; dominance only
    · exact bd_hue _ (hz b)
  let e := h.eye hq (hv t ht)
  refine Like.trans ?_ (e.cut_scale tag R (h.pack_paints D) hw)
  exact e.cut_cong tag R (h.pack D (hI.stocked ht))
    (fun i => (h.pack_paints D i).smul_zero (hw i)) (by
      rintro ⟨b, _|_⟩ _
      · simp only [rotor, Bool.false_eq_true, ↓reduceIte, one_smul]
        exact .refl
      · simp only [feed, put, I, ↓reduceIte]
        evrw [← ha.glyph b]
        exact h.side_smul (h.wick_fuel (b, true)) (hz b).modt _)

end Lab

/-! ## Signed selection rules -/

section
variable [Cur] {C : Cell} {k : Bool}

theorem print_proj (he : C.vertex = .print k) (w : Word) :
    (book.recipe C.vertex).proj w = w := by
  rw [he, Far.Book.recipe, Far.Recipe.empty_proj]

theorem print_key (he : C.vertex = .print k) (q : Charge) :
    C.key q = q.word board C.vertex :=
  print_proj he _

theorem print_note (he : C.vertex = .print k) (i : Addr) (n : ℤ) :
    C.note i n = Far.single i n :=
  print_proj he _

theorem key_lf (C : Cell) : C.key .lf = 0 :=
  Far.Recipe.proj_zero _

theorem print_key_ne (he : C.vertex = .print k) {q : Charge}
    (hq : q ∈ carrier.charges) (hne : q ≠ .lf) : C.key q ≠ 0 := by
  rw [print_key he]
  have hv := (mem_charges.mp hq).1
  cases q with
  | lf => contradiction
  | harm p n =>
    simpa only [Far.Charge.word, ne_eq, Finsupp.single_eq_zero] using hv.2
  | mixed v w =>
    change w ≠ 0
    rintro rfl
    exact hv.2.2.2 default 0 (by rw [Finsupp.single_zero])

end

/-- Contribution of an individual slot. -/
def stroke (s : Spot) (D : Signs) (i : BrushSlot) : Word :=
  Far.single (s.loom.beam i.1).gate (tone (D i))

/-- Total word required of output key by charge selection. -/
def tally (s : Spot) (D : Signs) (R : Finset BrushSlot) : Word :=
  ∑ i ∈ R, stroke s D i

/-- Opposite signs per beam. -/
def Balanced (D : Signs) : Prop := ∀ b, D (b, false) ≠ D (b, true)

/-- Slot set using whole pairs. -/
def Whole (R : Finset BrushSlot) : Prop :=
  ∀ b, (b, false) ∈ R ↔ (b, true) ∈ R

section
omit [Epoch]
variable (s : Spot) (D : Signs) (R : Finset BrushSlot)

private def vote (D : Signs) (R : Finset BrushSlot) (b : Bool) : ℤ :=
  ∑ f, if (b, f) ∈ R then tone (D (b, f)) else 0

private theorem tally_pair :
    tally s D R = ∑ b, Far.single (s.loom.beam b).gate (vote D R b) := by
  have he : tally s D R = ∑ i, if i ∈ R then stroke s D i else 0 := by
    simp [tally]
  rw [he, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [vote, stroke, Fintype.sum_bool, Finsupp.single_add]
  split_ifs <;> simp

private theorem tally_apply (b : Bool) :
    tally s D R (s.loom.beam b).gate = vote D R b := by
  rw [tally_pair, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _),
    Finsupp.single_eq_same]
  intro a _ hne
  exact Finsupp.single_eq_of_ne (Fibre.gate_injective.ne (s.loom.beam_injective.ne hne.symm))

variable {s D R}

theorem whole_of_zero (ht : tally s D R = 0) : Whole R := by
  intro b
  have hb := (tally_apply s D R b).symm
  rw [ht, Finsupp.zero_apply] at hb
  simp only [vote, Fintype.sum_bool, tone] at hb
  constructor <;> intro hx <;> by_contra hn <;>
    simp only [hx, hn, ↓reduceIte] at hb <;> split at hb <;> contradiction

theorem tally_top (s : Spot) (D : Signs) :
    tally s D Finset.univ = 0 ↔ Balanced D := by
  have he (b : Bool) : vote D Finset.univ b = 0 ↔ D (b, false) ≠ D (b, true) := by
    simp only [vote, Fintype.sum_bool, Finset.mem_univ, ↓reduceIte]
    cases D (b, false) <;> cases D (b, true) <;> decide
  constructor
  · intro ht b
    rw [← he, ← tally_apply s, ht, Finsupp.zero_apply]
  · intro h
    rw [tally_pair]
    exact Finset.sum_eq_zero fun b _ => by rw [(he b).mpr (h b), Finsupp.single_zero]

theorem balanced (p : Bool) : Balanced (brushPos p) := by
  intro b; cases p <;> cases b <;> decide

theorem Whole.only (h : Whole R) (hne : R ≠ ∅) (hproper : R ≠ Finset.univ) :
    ∃ b, (b, true) ∈ R ∧ ∀ a, (a, true) ∈ R → a = b := by
  have he (b f : Bool) : (b, f) ∈ R ↔ (b, true) ∈ R := by
    cases f; exact h b; rfl
  obtain ⟨⟨b, f⟩, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hb := (he b f).mp hi
  refine ⟨b, hb, fun a ha => ?_⟩
  by_contra hn
  apply hproper
  rw [Finset.eq_univ_iff_forall]
  rintro ⟨d, g⟩
  rw [he]
  have hd : d = a ∨ d = b := by
    revert hn; cases d <;> cases a <;> cases b <;> decide
  rcases hd with rfl|rfl <;> assumption

end

namespace Lab
variable (h : Lab c s v C) (D : Signs)
include h

theorem pure (i : BrushSlot) :
    Cell.PureFeed C C.root.inputs (stroke s D i) (paints s v C.ep D i) := by
  intro j _ k he Y
  refine Scale.Negl.zero.congr ?_
  evt [he, h.vertex] with he hv
  simp only [paints, lampSide, side, dab, strand]
  by_cases hj : j = (s.loom.beam i.1).gate
  · have hk : k ≠ tone (D i) := by
      intro hk
      exact he (by rw [hj, hk, print_note hv, stroke])
    rw [hj, Pi.single_eq_same, pulse_expr, ite_eq_right hk]; rfl
  · rw [Pi.single_eq_of_ne hj]; rfl

variable [BeamOK] [FlashKit] {D} {R : Finset BrushSlot}

theorem panel_degree (tag : FieldTag)
    (hq : Ev (q ∈ carrier.charges)) (hy : (Cell.view C).has y)
    (he : Ev (C.key q ≠ tally s D R)) :
    K.Negl (panel C s v D R tag q y) :=
  (h.eye hq hy).cut_degree tag R (h.pack_paints D) (h.pure D) he

theorem panel_off (hu : ¬ Balanced D)
    (tag : FieldTag) (hy : (Cell.view C).has y) :
    K.Negl (panel C s v D Finset.univ tag .lf y) :=
  h.panel_degree tag lf_mem hy (by
    evt []
    rw [key_lf]
    exact Ne.symm ((tally_top ..).not.mpr hu))

variable [SlideKit]

theorem panel_neutral (hu : Balanced D) (tag : FieldTag)
    (hq : Ev (q ∈ carrier.charges)) (hne : Ev (q ≠ .lf)) :
    (Cell.view C).Null (panel C s v D Finset.univ tag q) :=
  cell_null (h.panel_band D _ tag hq).cap fun _ hy => h.panel_degree tag hq hy (by
    evt [h.vertex, hq, hne] with hv hq hne
    rw [(tally_top ..).mpr hu]; exact print_key_ne hv hq hne)

/-- Proper nonempty lists give zero low remainder.
Whole pairs: then there's just one fast slot; quiet.
Otherwise tally cannot be zero. -/
theorem panel_proper [Afterglow] (D : Signs) (hne : R ≠ ∅) (hproper : R ≠ Finset.univ) :
    (Cell.view C).Null (panel C s v D R .rem .lf) := by
  refine cell_null (h.panel_band D R _ lf_mem).cap fun y hy => ?_
  by_cases hw : Whole R
  · obtain ⟨_, hb, hf⟩ := hw.only hne hproper
    exact h.quiet D hy hb hf
  exact h.panel_degree _ lf_mem hy (by
    evt []; rw [key_lf]; exact Ne.symm (fun he => hw (whole_of_zero he)))

theorem panel_top (tag : FieldTag)
    (hq : Ev (q ∈ carrier.charges)) (hy : (Cell.view C).has y)
    (hn : ¬ K.Negl (panel C s v D Finset.univ tag q y)) (b : Bool) :
    Ev (C.Has (s.loom.beam b).port) ∧ InDab (1.5*r) C s b y :=
  h.footprint _ _ hq hy (Finset.mem_univ _) hn

end Lab

/-! ## Return to real inputs -/

def other (D : Signs) : Signs := fun i => !(D i)

def flip (u : Feed) : Feed := fun i => (u i).flip

omit [Epoch] in
theorem flip_zero : flip 0 = 0 := by
  funext i; exact HTrace.flip_zero

theorem flip_blend [Cur] (s : Spot) (v : Low) (n : ℤ) (D : Signs)
    (R : Finset BrushSlot) (w : BrushSlot → ℝ) :
    flip (blend R (paints s v n D) w) = blend R (paints s v n (other D)) w := by
  funext i
  simp only [flip, blend, paints, lampSide, side, Finset.sum_apply, Pi.smul_apply,
    HTrace.flip_sum, HTrace.flip_smul, dab_flip, other]

theorem run_print [Cur] {k : Bool} {C : Cell} (hv : C.vertex = .print k) (hl : C.leg = none)
    (f : LF) (u : Feed) :
    C.run f u = C.solve f u 0 := by
  have he : C.pumps u = 0 := by
    funext i; simp [Cell.pumps, Cell.strong, hv]
  rw [Cell.run, Cell.useAct, Cell.useCmp, ite_eq_left hl, ite_eq_left hl, he]

private theorem Bench.tap_flip [BeamOK] {f : ℋ LF} (h : Bench C f)
    (hl : Ev (C.leg = none)) (tag : FieldTag) (hy : (Cell.view C).has y)
    {u : ℋ Feed} (hu : Disk C u) :
    tap C f tag .lf y (flip u) ≈ₖ star (tap C f tag .lf y u) := by
  have hd {v : ℋ Feed} (hv : Disk C v) : Cell.disk C 0.051 v := by
    rw [Cell.disk, h.duration, add_zero]
    evrw [← hl.mono Cell.root_eq]
    exact hv.mono le_rfl (by norm_num)
  have r := cell_negl
    (Cell.solve_flip h.ok h.lf (hd hu) (hd .zero) tag .lf lf_mem) hy
  change C.solve f (flip u) (flip 0) tag .lf y ≈ₖ star (C.solve f u 0 tag .lf y) at r
  simp only [flip_zero] at r
  refine r.cong ?_ ?_ <;>
    (evt [h.pr.choose_spec.vertex, hl] with hv hl; rw [tap, run_print hv hl])

omit [Epoch] in
private theorem star_mix [Cur] (f : (BrushSlot → ℝ) → Ten ℂ) (R : Finset BrushSlot) :
    star (K.mix f R) = K.mix (fun w => star (f w)) R := by
  let L : Ten ℂ →ₗ[ℝ] Ten ℂ := (starLinearEquiv ℝ).toLinearMap
  exact (K.mix_map f R L).symm

namespace Lab
variable [BeamOK] [FlashKit] (h : Lab c s v C) (D : Signs)
include h

/-- On interaction, reversing signs conjugates low panels. -/
private theorem panel_flip (hl : Ev (C.leg = none)) (R : Finset BrushSlot)
    (tag : FieldTag) (hy : (Cell.view C).has y) :
    panel C s v (other D) R tag .lf y ≈ₖ star (panel C s v D R tag .lf y) := by
  simp only [panel, cut_apply, star_mix, ← flip_blend]
  unfold Like
  refine Scale.mix_congr_negl (fun _ hw => ?_) R
  exact h.bench.tap_flip hl tag hy ((h.pack_paints D).blend R hw)

variable [SlideKit]

/-- On legs, no top coefficient, since both beams cannot be present. -/
theorem leg (hl : Ev (C.leg ≠ none)) (tag : FieldTag)
    (hy : (Cell.view C).has y) :
    K.Negl (panel C s v D Finset.univ tag .lf y) := by
  by_contra hn
  have hp := h.panel_top tag lf_mem hy hn
  have hz : Ev False := by
    evt [hl, (hp false).1, (hp true).1] with hl ha hb
    have he := (ha.2.resolve_left hl).symm.trans (hb.2.resolve_left hl)
    cases s.loom.beam_injective (Fibre.port_injective (Option.some.inj he))
  exact Ev.const_iff.mp hz

end Lab

section
variable [Cur]

/-- Real versions of the four inputs. -/
def full (s : Spot) (v : Low) (n : ℤ) : Slots :=
  fun i => strand s i.1 (fundamental (lamp s v n i))

theorem full_sum (s : Spot) (v : Low) (n : ℤ) :
    full s v n = fun i => ∑ p, lampSide s v n i p := by
  funext i; rw [Fintype.sum_bool]
  exact strand_fundamental ..

/-- Top mixed coefficient on the real slots; low part in the
indicated channel. -/
def portrait (C : Cell) (s : Spot) (v : Low) (tag : FieldTag) : CTenF :=
  cut C v.lf tag .lf Finset.univ (full s v C.ep)

end

namespace Lab
variable [BeamOK] [FlashKit] (h : Lab c s v C)
    (tag : FieldTag) (hy : (Cell.view C).has y)
include h hy

theorem portrait_sum :
    portrait C s v tag y ≈ₖ ∑ D : Signs, panel C s v D Finset.univ tag .lf y := by
  have r := ((h.eye lf_mem hy).arc tag).polar_hsum
    (t := fun _ => Finset.univ) (u := lampSide s v C.ep) Fed.isDisk
    (fun _ => (K.const_bd _).modt)
    (fun i r _ => by
      obtain ⟨r', hr⟩ := Ev.exists_const r
      unfold Disk; evrw [hr]
      exact Fed.sum _ fun p _ => h.pack_paints (fun _ => p) i)
  simp only [Fintype.piFinset_univ, ← full_sum] at r
  exact r

theorem portrait_leg [SlideKit] (hl : Ev (C.leg ≠ none)) :
    K.Negl (portrait C s v tag y) :=
  (h.portrait_sum tag hy).vanish fun _ => .sum _ fun D _ => h.leg D hl tag hy _

end Lab

section
omit [Epoch]

private def duo (p : Bool × Bool) : Signs :=
  if p.2 then brushPos p.1 else other (brushPos p.1)

private def code (D : Signs) : Bool × Bool :=
  (D (false, true) == D (true, true), D (true, true))

private theorem duo_injective : Function.Injective duo := by
  have he (p : Bool × Bool) : code (duo p) = p := by
    rcases p with ⟨_|_, _|_⟩ <;> rfl
  exact Function.LeftInverse.injective he

private theorem Balanced.duo {D : Signs} (h : Balanced D) : duo (code D) = D := by
  have hb (b : Bool) : D (b, false) = !(D (b, true)) := Bool.eq_not_of_ne (h b)
  funext ⟨b, f⟩; cases b <;> cases f <;>
    simp only [code, hb] <;>
    cases D (false, true) <;> cases D (true, true) <;> rfl

end

/-- Portrait expansion on interaction: keep only balanced signs. -/
theorem Lab.portrait_balanced [BeamOK] [FlashKit] (h : Lab c s v C)
    (hl : Ev (C.leg = none)) (tag : FieldTag) (hy : (Cell.view C).has y) :
    portrait C s v tag y ≈ₖ
      ∑ p : Bool,
        (panel C s v (brushPos p) Finset.univ tag .lf y +
         star (panel C s v (brushPos p) Finset.univ tag .lf y)) := by
  classical
  refine (h.portrait_sum tag hy).trans ?_
  refine (Like.sum_univ (Finset.univ.image duo) ?_).trans ?_
  · intro D hn
    refine h.panel_off (fun hu => hn ?_) tag hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hu.duo⟩
  · simp only [Finset.sum_image duo_injective.injOn, Fintype.sum_prod_type]
    refine Like.sum _ fun p _ => ?_
    simp only [Fintype.sum_bool]
    exact Like.refl.add (h.panel_flip (brushPos p) hl _ tag hy)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send
