module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamMixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitPageCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Like
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendBrush
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendSlide

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPolarSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular

/-!
# Print bench

A test bench for the printing interaction (and any of its exit legs).
Basic estimates and algebra, in powers, including for mixed coefficients
on a subset of the four brush inputs (`(beam, fast)` determines a slot).
For now we abstract away the particular flashes. See `Lab` for signed
coefficients on the actual spot inputs, `Currency` for prices and
`PrintSep` for separating spots.

* `tap` at one point, `cut` = mixed coefficient of the tapped output.
* `Bench`: hypotheses on cell and LF background.
* `Eye`: also a charge and point of study.
* `pool`: low remainder.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive Fifth.Like

namespace Fifth.Send
open Ep ER
open Far (Charge Word)

variable [Epoch]

/-! ## Definitions -/

abbrev Slots := BrushSlot → Feed

section
variable [Cur]

def tap (C : Cell) (f : LF) (tag : FieldTag) (q : Charge)
    (y : X 4) (u : Feed) : Ten ℂ :=
  C.run f u tag q y

/-- Mixed coefficient in the slots in R. Defined via polarization
for direct use of multilinearity facts. Also expressed below as a
`mix` using those slots (`cut_apply`, `cut_eq`) or indeed blending
**all** the slots (`cut_entry`, for use with solver `Mixes` rules). -/
def cut (C : Cell) (f : LF) (tag : FieldTag) (q : Charge)
    (R : Finset BrushSlot) (U : Slots) : CTenF :=
  fun y => K.polarAt (tap C f tag q y) U R 0

end

def blend (R : Finset BrushSlot) (U : Slots) (w : BrushSlot → ℝ) : Feed :=
  ∑ i ∈ R, w i • U i

section
variable [Cur] (C : Cell) (f : LF) (tag : FieldTag) (q : Charge) (R : Finset BrushSlot)
    (U : Slots) (y : X 4)

theorem cut_apply :
    cut C f tag q R U y =
      K.mix (fun w => tap C f tag q y (blend R U w)) R := by
  simpa only [zero_add, cut, blend] using
    (K.mix_comp_finset (tap C f tag q y) 0 U (Finset.Subset.refl R)).symm

theorem cut_eq :
    cut C f tag q R U =
      K.mix (fun w => C.run f (blend R U w) tag q) R := by
  funext y; rw [cut_apply, Scale.mix_apply]; rfl

theorem cut_entry :
    cut C f tag q R U =
      K.mix (fun w => C.run f (blend Finset.univ U w) tag) R q := by
  funext y
  rw [Scale.mix_apply, Scale.mix_apply]
  exact (K.mix_comp_zero R (tap C f tag q y) U).symm

end

structure Bench (C : ℋ Cell) (f : ℋ LF) : Prop where
  pr : ∃ k : Bool, OverPrint C k
  lf : BeamLF 0.051 f

structure Eye (C : ℋ Cell) (f : ℋ LF) (q : ℋ Charge) (y : ℋ (X 4)) : Prop extends Bench C f where
  mem : Ev (q ∈ carrier.charges)
  has : (Cell.view C).has y

abbrev Disk (C : ℋ Cell) (u : ℋ Feed) : Prop := Fed C.root.inputs 0.051 30 u

def Pack (C : ℋ Cell) (U : ℋ Slots) : Prop := ∀ i, Disk C (U i)

section
variable {C : ℋ Cell} {f : ℋ LF} {q : ℋ Charge} {y : ℋ (X 4)}
  {u v : ℋ Feed} {U V : ℋ Slots} {w : ℋ (BrushSlot → ℝ)}

omit [Epoch] in
theorem component (hw : K.Bd 0 w) (i : BrushSlot) : K.Bd 0 (w i) :=
  hw.mono_left (Ev.all (norm_le_pi_norm ..))

variable {S : ℋ (Finset Addr)}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fed.blend (R : Finset BrushSlot) {x k : ℝ} (h : ∀ i, Fed S x k (U i))
    (hw : K.Bd 0 w) : Fed S x k (blend R U w) :=
  Fed.sum R fun i _ => (h i).smul_zero (component hw i)

theorem Pack.blend (R : Finset BrushSlot) (h : Pack C U) (hw : K.Bd 0 w) :
    Disk C (blend R U w) := Fed.blend R h hw

omit [Epoch] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FedPlots.blend (R : Finset BrushSlot) {m : PlotKind} {U : ℋ (ℝ → Slots)}
    (h : ∀ i, FedPlots S m (fun t => U t i)) (hw : K.Bd 0 w) :
    FedPlots S m (fun t => blend R (U t) w) :=
  FedPlots.sum R fun i _ => (h i).smul (.const_bd (component hw i))

omit [Epoch] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FedEq.blend (R : Finset BrushSlot) (h : ∀ i ∈ R, FedEq S (U i) (V i))
    (hw : K.Bd 0 w) : FedEq S (blend R U w) (blend R V w) :=
  FedEq.sum R fun i hi => (h i hi).smul (component hw i).modt

/-! ## Running on the bench -/

theorem lf_mem : Ev (.lf ∈ carrier.charges) :=
  Ev.all (mem_charges.mpr ⟨trivial, Nat.zero_le _⟩)

section
variable {E : Type} [NormedAddCommGroup E] {g : ℋ (X 4 → E)} {x : ℝ}

theorem cell_bd :
    (Cell.view C).Bd x g ↔ ∀ y : ℋ (X 4), (Cell.view C).has y → K.Bd x (g y) :=
  View.bd_bare (d := Cell.view C)

variable [NormedSpace ℝ E]

theorem cell_negl (h : (Cell.view C).Null g) (hy : (Cell.view C).has y) :
    K.Negl (g y) :=
  fun b => cell_bd.mp (h.bd b) _ hy

theorem cell_null [BeamOK] (h : (Cell.view C).Cap x g)
    (hz : ∀ y : ℋ (X 4), (Cell.view C).has y → K.Negl (g y)) :
    (Cell.view C).Null g :=
  ((Cell.view_reg C).mono (le_max_left _ _)).null (h.mono (le_max_right _ _)) fun _ =>
    cell_bd.mpr fun _ hy => hz _ hy _

end

namespace Bench
open scoped Price
variable (h : Bench C f)
include h

theorem eye (hq : Ev (q ∈ carrier.charges)) (hy : (Cell.view C).has y) : Eye C f q y :=
  ⟨h, hq, hy⟩

theorem ok : Ev C.Ok := h.pr.choose_spec.ok

variable [BeamOK]

theorem duration : Cell.duration C = 0 := h.pr.choose_spec.duration

theorem run (hu : Disk C u) : Cell.Running C 0.051 f u :=
  (Cell.rich_short h.ok h.lf h.duration le_rfl (hu.mono le_rfl (by norm_num))).running

theorem mixes (tag : FieldTag) :
    Cell.Mixes C C.root.inputs 0.051 30 (fun u _ => C.run f u tag) := by
  simpa only [h.duration, add_zero] using Cell.run_mixes h.ok h.lf tag

theorem band (tag : FieldTag) (hq : Ev (q ∈ carrier.charges)) (hu : Disk C u) :
    (Cell.view C).Band 0 0.051 (-15) (C.run f u tag q) := by
  rw [show (-15 : ℝ) = 5 - 20 by norm_num]
  exact ((h.run hu).solution.bounds.at_field tag).env.band q hq

omit [BeamOK] in
theorem ruled [SlideKit] (hu : Disk C u) : PrintRuled C f u :=
  let k := h.pr.choose
  SlideKit.ruled C h.ok (h.pr.choose_spec.vertex.mono fun hv => ⟨k, hv⟩)
    f h.lf.good u hu

theorem sharp [SlideKit] (tag : FieldTag) (hq : Ev (q ∈ carrier.charges))
    {x : ℝ} (hx : e ≤ x ∧ x ≤ 0.051) (hf : LFGood x 1.001 f) (hu : Fed C.root.inputs x 30 u) :
    (Cell.view C).Band 0 x (-15) (C.run f u tag q) :=
  let hd := hu.mono hx.2 le_rfl
  ((Cell.view_reg C).mono (show a ≤ x by let : Ladder := inferInstance; price only [hx])).renew_bd
    ((h.ruled hd).cap tag x hx hf hu q hq) (h.band tag hq hd).bd

theorem cut_sharp [SlideKit] (tag : FieldTag) (hq : Ev (q ∈ carrier.charges))
    (R : Finset BrushSlot) {x : ℝ} (hx : e ≤ x ∧ x ≤ 0.051) (hf : LFGood x 1.001 f)
    (hu : ∀ i, Fed C.root.inputs x 30 (U i)) :
    (Cell.view C).Band 0 x (-15) (cut C f tag q R U) := by
  simp only [cut_eq]
  exact View.Band.mix (fun _ hw => h.sharp tag hq hx hf (Fed.blend _ hu hw)) R

theorem cut_support (tag : FieldTag)
    (hq : Ev (q ∈ carrier.charges)) (R : Finset BrushSlot) (hu : Pack C U) :
    ((Cell.view C).restrict fun y => ¬ K.Allowed carrier q y).Null (cut C f tag q R U) := by
  simp only [cut_eq]
  refine View.Null.mix (fun _ hw => ?_) R
  exact ((h.run (hu.blend R hw)).solution.bounds.at_field tag).env.support q hq

end Bench

section
variable {m : PlotKind} {F : ℋ (ℝ → LF)} (tag : FieldTag)

theorem tap_plot [BeamOK]
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → Eye C (F t) q y)
    (hf : lfView.Plot m F) {u : ℋ (ℝ → Feed)}
    (hu : ∀ t : ℋ ℝ, K.PlotDom m t → Disk C (u t))
    (hp : FedPlots C.root.inputs m u) :
    K.Plot m (fun t => tap C (F t) tag q y (u t)) :=
  let h₀ := h _ .one
  Cell.run_plots h₀.ok (fun _ ht => (h _ ht).run (hu _ ht)) hf hp
    tag q h₀.mem y h₀.has

theorem cut_plot [BeamOK]
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → Eye C (F t) q y)
    (hf : lfView.Plot m F)
    (R : Finset BrushSlot) {U : ℋ (ℝ → Slots)}
    (hu : ∀ t : ℋ ℝ, K.PlotDom m t → Pack C (U t))
    (hp : ∀ i, FedPlots C.root.inputs m (fun t => U t i)) :
    K.Plot m (fun t => cut C (F t) tag q R (U t) y) := by
  simp only [cut_apply]
  exact Scale.Plot.mix_right (fun _ hw =>
    tap_plot tag h hf (fun _ ht => (hu _ ht).blend R hw) (FedPlots.blend R hp hw)) R

end

namespace Eye
variable [BeamOK] (h : Eye C f q y) (tag : FieldTag)
include h

theorem arc : K.ArcMap (Disk C) (tap C f tag q y) :=
  fun _ _ hu hv => tap_plot tag (fun _ _ => h)
    (fun z hz => .const_bd (View.Bd.of_val h.lf.good.bd z hz))
    (fun _ ht => hu.add (hv.smul_zero ht))
    ((FedPlots.const hu).add ((FedPlots.const hv).smul (K.plot_id _)))

variable {τ : RefTime} {g : ℋ LF}

theorem sync (hy : τ.has (y 0)) (hg : BeamLF 0.051 g) (hf : τ.Agrees lfView f g)
    (hu : Disk C u) (hv : Disk C v) (he : FedEq C.root.inputs u v) :
    K.Negl (tap C f tag q y u - tap (C.shift τ.epochs) g tag q (y + τ.offset) v) :=
  let h' : Bench (C.shift τ.epochs) g := ⟨⟨_, h.pr.choose_spec.shift _⟩, hg⟩
  let hf' : τ.Agrees (rootView C.vertex C.ep) f g :=
    hf.mono fun _ ⟨_, _, hz⟩ => (Cell.view_sub _ _ hz).1
  (h.run hu).sync hf' (fun _ => he) (h'.run hv) tag q h.mem y h.has hy

variable (R : Finset BrushSlot)

theorem cut_sync (hy : τ.has (y 0)) (hg : BeamLF 0.051 g) (hf : τ.Agrees lfView f g)
    (hu : Pack C U) (hv : Pack C V) (he : ∀ i ∈ R, FedEq C.root.inputs (U i) (V i)) :
    cut C f tag q R U y ≈ₖ cut (C.shift τ.epochs) g tag q R V (y + τ.offset) := by
  simp only [Like, cut_apply]
  refine Scale.mix_congr_negl (fun _ hw => ?_) R
  exact h.sync tag hy hg hf (hu.blend R hw) (hv.blend R hw) (FedEq.blend R he hw)

theorem cut_cong (hu : Pack C U) (hv : Pack C V) (he : ∀ i ∈ R, FedEq C.root.inputs (U i) (V i)) :
    cut C f tag q R U y ≈ₖ cut C f tag q R V y := by
  have hf : RefTime.here.Agrees lfView f f := by
    intro z _ _
    simp only [RefTime.here_offset, add_zero, sub_self]
    exact .zero
  have hh := h.cut_sync tag R (RefTime.here_has _) h.lf hf hu hv he
  simp only [RefTime.here_offset, add_zero] at hh
  simpa only [RefTime.here, Cell.shift_zero] using hh

theorem cut_degree {z : ℋ (BrushSlot → Word)} (hu : Pack C U)
    (hp : ∀ i, Cell.PureFeed C C.root.inputs (z i) (U i))
    (he : Ev (C.key q ≠ ∑ i ∈ R, z i)) :
    K.Negl (cut C f tag q R U y) := by
  simp only [cut_entry]
  have hd := (h.mixes tag).degree hu hu hp hp R
  exact cell_negl (hd q h.mem he) h.has

theorem cut_scale (hu : Pack C U) {z : ℋ (BrushSlot → ℂ)} (hz : ∀ i, K.Bd 0 (z i)) :
    cut C f tag q R (fun i => z i • U i) y ≈ₖ
      (∏ i ∈ R, z i) • cut C f tag q R U y := by
  simp only [cut_entry]
  have hd := (h.mixes tag).scale hu hu hz R
  have r := cell_negl (hd q h.mem) h.has
  exact r

end Eye

/-! ## Algebra of slots -/

theorem Pack.update (h : Pack C U) (i : BrushSlot) (hu : Disk C u) :
    Pack C (Function.update U i u) := by
  intro j
  by_cases he : j = i
  · subst j; simpa only [Function.update_self] using hu
  · simpa only [Function.update_of_ne he] using h j

namespace Eye
open scoped Dominance
open Function

variable [BeamOK] (h : Eye C f q y) (tag : FieldTag) {R : Finset BrushSlot} {i : BrushSlot}
include h

theorem cut_add (hi : i ∈ R) (hp : Pack C U) (hu : Disk C u) (hv : Disk C v) :
    cut C f tag q R (update U i (u + v)) y ≈ₖ
      cut C f tag q R (update U i u) y + cut C f tag q R (update U i v) y :=
  (h.arc tag).polarAt_update_add Fed.isDisk hi (fun j _ => hp j) hu hv .zero

theorem cut_same (R : Finset BrushSlot) (i : BrushSlot)
    (hu : Pack C U) (hv : Pack C V) (he : ∀ j ≠ i, FedEq C.root.inputs (U j) (V j)) :
    cut C f tag q R (update U i (V i)) y ≈ₖ cut C f tag q R V y :=
  h.cut_cong tag R (hu.update i (hv i)) hv (by
    intro j _
    rcases eq_or_ne j i with rfl|hne
    · simp only [update_self]; exact .refl
    · simpa only [update_of_ne hne] using he j hne)

/-- One-slot addition with hypotheses on all three inputs, in powers. -/
theorem cut_add' (hi : i ∈ R) {W : ℋ Slots}
    (hu : Pack C U) (hv : Pack C V) (hw : Pack C W)
    (he : FedEq C.root.inputs (W i) (U i + V i))
    (he₁ : ∀ j ≠ i, FedEq C.root.inputs (W j) (U j))
    (he₂ : ∀ j ≠ i, FedEq C.root.inputs (W j) (V j)) :
    cut C f tag q R W y ≈ₖ cut C f tag q R U y + cut C f tag q R V y := by
  refine (h.cut_cong tag R hw (hw.update i ((hu i).add (hv i))) ?_).trans ?_
  · intro j _
    rcases eq_or_ne j i with rfl|hne
    · simpa only [update_self] using he
    · simp only [update_of_ne hne]; exact .refl
  refine (h.cut_add tag hi hw (hu _) (hv _)).trans (.add ?_ ?_)
  · exact h.cut_same tag R i hw hu he₁
  · exact h.cut_same tag R i hw hv he₂

theorem cut_smul_small (hi : i ∈ R) {z : ℋ ℂ} (hz : K.Bd 0 z) (hu : Pack C U) :
    cut C f tag q R (update U i (z • U i)) y ≈ₖ z • cut C f tag q R U y := by
  let Z : ℋ (BrushSlot → ℂ) := fun j => if j = i then z else 1
  have hb (j : BrushSlot) : K.Bd 0 (Z j) := by
    by_cases hj : j = i
    · simpa [Z, hj] using hz
    · simp only [Z, hj, ↓reduceIte]; dominance
  refine (h.cut_scale tag R hu hb).cong ?_ ?_
  · evt []; congr 2
    funext j
    by_cases hj : j = i <;> simp [Z, hj]
  · evt []
    simp [Z, hi]

/-- One-slot scaling in powers. Moderate factor allowed: use an
auxiliary scaling so both scalings involved preserve disk. -/
theorem cut_smul (hi : i ∈ R) {z : ℋ ℂ} (hz : K.Modt z)
    (hu : Pack C U) (hv : Pack C V)
    (he : FedEq C.root.inputs (V i) (z • U i))
    (he' : ∀ j ≠ i, FedEq C.root.inputs (V j) (U j)) :
    cut C f tag q R V y ≈ₖ z • cut C f tag q R U y := by
  obtain ⟨k, hk⟩ := hz
  let d : ℋ ℂ := fun [Cur] => (K.val ^ (-(max k 0)) : ℝ)
  have hd : K.Mag (-(max k 0)) d := by dominance +zeta
  have hd₁ : K.Bd 0 d := by dominance only [hd]
  have hd₂ : K.Bd 0 (d*z) := by dominance only [hd, hk]
  have h₁ : d • cut C f tag q R V y ≈ₖ (d*z) • cut C f tag q R U y := by
    refine (h.cut_smul_small tag hi hd₁ hv).symm.trans
      (.trans ?_ (h.cut_smul_small tag hi hd₂ hu))
    refine h.cut_cong tag R (hv.update i ((hv i).smul_zero hd₁))
      (hu.update i ((hu i).smul_zero hd₂)) ?_
    intro j _
    rcases eq_or_ne j i with rfl|hne
    · simp only [update_self, mul_smul]
      exact he.smul hd₁.modt
    · simpa only [update_of_ne hne] using he' j hne
  simp only [Like, mul_smul, ← smul_sub] at h₁
  unfold Like; dominance only [hd, h₁]

end Eye

end

/-! ## Low output and patch helpers -/

variable {C : ℋ Cell} {k : Bool} {u : ℋ Feed}

/-- A print or print-leg response, on root traces. -/
def pool [Cur] (C : Cell) (f : LF) (u : Feed) : CTenF :=
  (C.run f u .rem).low

theorem bench {f : ℋ LF} (hc : OverPrint C k) (hf : BeamLF 0.051 f) :
    Bench C f :=
  ⟨⟨_, hc⟩, hf⟩

variable {f : ℋ LF} {x : ℝ}

section
variable [BeamOK] (hc : OverPrint C k) (hf : BeamLF 0.051 f)
include hc hf

theorem pool_band (hu : Disk C u) :
    (Cell.view C).Band 0 0.051 (-15) (pool C f u) :=
  (bench hc hf).band .rem lf_mem hu

theorem pool_zero : (Cell.view C).Null (pool C f 0) := by
  have he : FedEq C.root.inputs 0 (C.pumps 0) := by
    intro i _ j Y
    refine Scale.Negl.zero.congr ?_
    evt []
    simp [Cell.pumps]
  exact (((bench hc hf).run .zero).diagonal he).2 .rem trivial _ lf_mem

end

/-- Printing at a cell costs at least zero. -/
theorem pool_bd [BeamOK] (hc : OverPrint C k) (hf : BeamLF 0.051 f)
    (hu : Disk C u) :
    (Cell.view C).Bd (-0) (pool C f u) :=
  (pool_band hc hf hu).bd.mono (by norm_num)

/-- Printing at any smaller cap. -/
theorem pool_cap [BeamOK] [SlideKit] (hc : OverPrint C k) (hx : e ≤ x ∧ x ≤ 0.051)
    (hf : LFGood x 1.001 f) (hu : Fed C.root.inputs x 30 u) :
    (Cell.view C).Cap x (pool C f u) :=
  ((bench hc ⟨BeamCap.max, hf.mono le_rfl hx.2 le_rfl⟩).sharp .rem
    lf_mem hx hf hu).cap

theorem pool_plot [BeamOK] (hc : OverPrint C k)
    {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → BeamLF 0.051 (f t)) (pf : lfView.Plot .arc f)
    (hu : ∀ t : ℋ ℝ, K.Bd 0 t → Disk C (u t))
    (pu : FedPlots C.root.inputs .arc u) :
    (Cell.view C).Plot .arc (fun t => pool C (f t) (u t)) :=
  fun _ hy => tap_plot (m := .arc) .rem
    (fun t ht => (bench hc (hf t ht)).eye lf_mem hy) pf hu pu

theorem patch [PatchKit] {c : Tint} {s : ℋ Spot} (hs : Spot.Ready c s) (n : ℋ ℤ) (b : Bool) :
    PatchLaw (s.loom.beam b) n (brushCell s n) := by
  simpa only [Loom.sender_beam, brushCell] using PatchKit.law
    (f := s.loom.beam b) (hs.loom.mono fun h => beam_mem_fibres.mpr h) n

end Fifth.Send

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
