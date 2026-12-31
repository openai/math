module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Volume
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Sync

/-!
# Vertical operations depend only on data on the fiber

These lemmas compare vertical operators even across different cell caps.
This is useful e.g. for playing packets and synchronizing values.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] {X X' : Type} {X₀ X₀' : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X' X₀'] [NormedAddCommGroup X'] [NormedSpace 𝓡 X']
  {a : Tile X} {a' : Tile X'} {x : X} {x' : X'}

namespace OverCell

variable (x x')

def Base (f : Packet a) (g : Packet a') : Prop :=
  ∀ i, f i x = g i x'

def Cell (f : a.Ypk) (g : a'.Ypk) : Prop :=
  ∀ y ∈ yBand.dom, Base (x, y) (x', y) f g

def Lane [CellCap a] [CellCap a'] (f : a.Qpkt) (g : a'.Qpkt) : Prop :=
  ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom, Base ((x, y), q) ((x', y), q) f g

variable {x x'}

theorem Base.add {f f' : Packet a} {g g' : Packet a'} (h : Base x x' f g) (k : Base x x' f' g') :
    Base x x' (f + f') (g + g') :=
  fun i => congrArg₂ (· + ·) (h i) (k i)

theorem Base.sum {ι} (s : Finset ι) {f : ι → Packet a} {g : ι → Packet a'}
    (h : ∀ i, Base x x' (f i) (g i)) :
    Base x x' (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using show Base x x' (0 : Packet a) (0 : Packet a') from
      fun _ => rfl
  | @insert i _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

variable (hx : x ∈ a.dom) (hx' : x' ∈ a'.dom)
include hx hx'

theorem Base.liftY {f : Packet a} {g : Packet a'} (h : Base x x' f g) :
    Cell x x' (liftY f) (liftY g) := by
  intro y hy i
  rw [liftY_apply f i (x := (x, y)) ⟨hx, hy⟩, liftY_apply g i (x := (x', y)) ⟨hx', hy⟩]
  exact h i

section

variable {f : a.Ypk} {g : a'.Ypk}

theorem Cell.intY (h : Cell x x' f g) (b : Block) :
    Base x x' (intY b f) (intY b g) := by
  intro i
  rw [intY_apply _ _ i hx, intY_apply _ _ i hx']
  exact yBand.intervalIntegral_agree (fun _ hy => h _ hy i) zero_mem_yBand b.len_mem

theorem Cell.priY (h : Cell x x' f g) :
    Cell x x' (priY f) (priY g) := by
  intro y hy i
  rw [priY_apply _ i hx hy, priY_apply _ i hx' hy]
  exact yBand.intervalIntegral_agree (fun _ hz => h _ hz i) zero_mem_yBand hy

theorem Cell.lowY (h : Cell x x' f g) (b : Block) :
    Cell x x' (lowY b f) (lowY b g) := by
  rw [lowY_apply, lowY_apply]
  split
  · exact fun _ _ _ => rfl
  · exact h.priY hx hx'

theorem Cell.emY (h : Cell x x' f g) :
    Cell x x' (emY f) (emY g) :=
  fun y hy i => yBand.em_congr eta_short hx hx' (fun z hz => h z hz i) y hy

end

section
variable {f : Block → a.Ypk} {g : Block → a'.Ypk}
  (h : ∀ b, Cell x x' (f b) (g b))
include h

theorem totalY : Base x x' (totalY f) (totalY g) := by
  rw [totalY_apply, totalY_apply]
  exact Base.sum _ fun b => (h b).intY hx hx' b

theorem startY (c : Block) : Cell x x' (startY c f) (startY c g) := by
  rw [startY_apply, startY_apply]
  intro y hy
  exact Base.add
    (Base.liftY hx hx' (Base.sum _ fun b => (h b).intY hx hx' b) y hy)
    ((h c).lowY hx hx' c y hy)

end

variable [CellCap a] [CellCap a']

theorem Cell.liftQ {f : a.Ypk} {g : a'.Ypk} (h : Cell x x' f g) :
    Lane x x' (liftQ f) (liftQ g) := by
  intro y hy q hq i
  have e : ((x, y), q) ∈ a.qSlab.dom := ⟨⟨hx, hy⟩, hq⟩
  have e' : ((x', y), q) ∈ a'.qSlab.dom := ⟨⟨hx', hy⟩, hq⟩
  rw [liftQ_apply _ i e, liftQ_apply _ i e']
  exact h y hy i

section

variable {f : a.Qpkt} {g : a'.Qpkt}

theorem Lane.intQ (h : Lane x x' f g) : Cell x x' (intQ f) (intQ g) := by
  intro y hy i
  have e : (x, y) ∈ a.ySlab.dom := ⟨hx, hy⟩
  have e' : (x', y) ∈ a'.ySlab.dom := ⟨hx', hy⟩
  rw [intQ_apply _ i e, intQ_apply _ i e']
  exact qBand.intervalIntegral_agree (fun _ hq => h y hy _ hq i) qBand.lo_mem qBand.hi_mem

theorem Lane.priQ (h : Lane x x' f g) (s : Strip) : Lane x x' (priQ s f) (priQ s g) := by
  intro y hy q hq i
  have e : (x, y) ∈ a.ySlab.dom := ⟨hx, hy⟩
  have e' : (x', y) ∈ a'.ySlab.dom := ⟨hx', hy⟩
  unfold HarmonicTransfer.priQ
  split
  · rw [hiQ_apply _ i e hq, hiQ_apply _ i e' hq]
    exact qBand.intervalIntegral_agree (fun _ hr => h y hy _ hr i) hq qBand.hi_mem
  · rw [loQ_apply _ i e hq, loQ_apply _ i e' hq]
    exact qBand.intervalIntegral_agree (fun _ hr => h y hy _ hr i) qBand.lo_mem hq

end

section

variable {f : Strip → a.Qpkt} {g : Strip → a'.Qpkt}
  (h : ∀ s, Lane x x' (f s) (g s))
include h

theorem totalQ : Cell x x' (totalQ f) (totalQ g) := by
  rw [totalQ_apply, totalQ_apply]
  intro y hy
  exact Base.sum _ fun s => (h s).intQ hx hx' y hy

theorem startQ (s : Strip) : Lane x x' (startQ s f) (startQ s g) := by
  rw [startQ_apply, startQ_apply]
  intro y hy q hq
  exact Base.add
    (Cell.liftQ hx hx' (fun z hz => Base.sum _ fun s => (h s).intQ hx hx' z hz) y hy q hq)
    ((h s).priQ hx hx' s y hy q hq)

end

section

variable {f : a.Vol} {g : a'.Vol}
  (h : ∀ b s, Lane x x' (f b s) (g b s))
include h

theorem effV (b : Block) : Cell x x' (effV f b) (effV g b) := by
  rw [effV_apply, effV_apply, effY_apply, effY_apply]
  exact (totalQ hx hx' (h b)).emY hx hx'

theorem totalV : Base x x' (totalV f) (totalV g) := by
  rw [totalV_apply, totalV_apply]
  exact totalY hx hx' (effV hx hx' h)

theorem mount (b : Block) (s : Strip) : Lane x x' (mount f b s) (mount g b s) := by
  rw [mount_apply, mount_apply]
  intro y hy q hq
  exact Base.add
    ((startY hx hx' (effV hx hx' h) b).liftQ hx hx' y hy q hq)
    (fun i => congrArg (eta • ·) (startQ hx hx' (h b) s y hy q hq i))

end

def EqF (x : X) (x' : X') (f : a.FVol) (g : a'.FVol) : Prop :=
  ∀ b s, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    f b s ((x, y), q) = g b s ((x', y), q)

variable {f : a.FVol} {g : a'.FVol}

omit hx hx' in
private theorem EqF.single (h : EqF x x' f g) (i : Label) (b) (s) :
    Lane x x' (singleV i f b s) (singleV i g b s) := by
  rw [singleV_apply, singleV_apply]
  intro y hy q hq j
  by_cases hj : j = i
  · rw [hj, Pack.single_self, Pack.single_self]
    exact h b s y hy q hq
  · rw [Pack.single_of_ne hj, Pack.single_of_ne hj]
    rfl

theorem EqF.totalF (h : EqF x x' f g) : totalF f x = totalF g x' := by
  rw [totalF_eq, totalF_eq]
  exact totalV hx hx' (h.single 0) 0

theorem EqF.mountF (h : EqF x x' f g) : EqF x x' (mountF f) (mountF g) := by
  intro b s y hy q hq
  rw [mountF_eq, mountF_eq, coeffV_apply, coeffV_apply]
  exact mount hx hx' (h.single 0) b s y hy q hq 0

end OverCell

/-! ## Consequences for Sync -/

variable [Frame X] {a₂ : Tile X} {s : Set 𝓡}

namespace Packet.Sync

private theorem base_iff {f : Packet a} {g : Packet a₂} :
    Sync s f g ↔ ∀ x ∈ a.dom, x ∈ a₂.dom → Frame.t x ∈ s → OverCell.Base x x f g :=
  ⟨fun h x hx h₂ hs i => h i x hx h₂ hs,
    fun h i x hx h₂ hs => h x hx h₂ hs i⟩

private theorem cell_iff {f : a.Ypk} {g : a₂.Ypk} :
    Sync s f g ↔ ∀ x ∈ a.dom, x ∈ a₂.dom → Frame.t x ∈ s → OverCell.Cell x x f g :=
  base_iff.trans ⟨fun h x hx h₂ hs y hy => h (x, y) ⟨hx, hy⟩ ⟨h₂, hy⟩ hs,
    fun h x hx h₂ hs => h x.1 hx.1 h₂.1 hs x.2 hx.2⟩

theorem liftY {f : Packet a} {g : Packet a₂} (h : Sync s f g) :
    Sync s (liftY f) (liftY g) :=
  cell_iff.mpr fun x hx h₂ hs => (base_iff.mp h x hx h₂ hs).liftY hx h₂

variable {f : a.Ypk} {g : a₂.Ypk}

theorem intY (h : Sync s f g) (b : Block) : Sync s (intY b f) (intY b g) :=
  base_iff.mpr fun x hx h₂ hs => (cell_iff.mp h x hx h₂ hs).intY hx h₂ b

theorem priY (h : Sync s f g) : Sync s (priY f) (priY g) :=
  cell_iff.mpr fun x hx h₂ hs => (cell_iff.mp h x hx h₂ hs).priY hx h₂

theorem totalY {f : Block → a.Ypk} {g : Block → a₂.Ypk} (h : ∀ b, Sync s (f b) (g b)) :
    Sync s (totalY f) (totalY g) :=
  base_iff.mpr fun x hx h₂ hs => OverCell.totalY hx h₂ fun b => cell_iff.mp (h b) x hx h₂ hs

theorem startY {f : Block → a.Ypk} {g : Block → a₂.Ypk}
    (h : ∀ b, Sync s (f b) (g b)) (c : Block) :
    Sync s (startY c f) (startY c g) :=
  cell_iff.mpr fun x hx h₂ hs => OverCell.startY hx h₂ (fun b => cell_iff.mp (h b) x hx h₂ hs) c

variable [CellCap a] [CellCap a₂]

private theorem lane_iff {f : a.Qpkt} {g : a₂.Qpkt} :
    Sync s f g ↔ ∀ x ∈ a.dom, x ∈ a₂.dom → Frame.t x ∈ s → OverCell.Lane x x f g :=
  base_iff.trans ⟨fun h x hx h₂ hs y hy q hq =>
      h ((x, y), q) ⟨⟨hx, hy⟩, hq⟩ ⟨⟨h₂, hy⟩, hq⟩ hs,
    fun h x hx h₂ hs => h x.1.1 hx.1.1 h₂.1.1 hs x.1.2 hx.1.2 x.2 hx.2⟩

theorem liftQ (h : Sync s f g) : Sync s (liftQ f) (liftQ g) :=
  lane_iff.mpr fun x hx h₂ hs => (cell_iff.mp h x hx h₂ hs).liftQ hx h₂

theorem totalQ {f : Strip → a.Qpkt} {g : Strip → a₂.Qpkt}
    (h : ∀ i, Sync s (f i) (g i)) :
    Sync s (totalQ f) (totalQ g) :=
  cell_iff.mpr fun x hx h₂ hs => OverCell.totalQ hx h₂ fun i => lane_iff.mp (h i) x hx h₂ hs

theorem startQ {f : Strip → a.Qpkt} {g : Strip → a₂.Qpkt}
    (h : ∀ i, Sync s (f i) (g i)) (j : Strip) :
    Sync s (startQ j f) (startQ j g) :=
  lane_iff.mpr fun x hx h₂ hs => OverCell.startQ hx h₂ (fun i => lane_iff.mp (h i) x hx h₂ hs) j

theorem totalV {f : a.Vol} {g : a₂.Vol} (h : ∀ b i, Sync s (f b i) (g b i)) :
    Sync s (totalV f) (totalV g) :=
  base_iff.mpr fun x hx h₂ hs =>
    OverCell.totalV hx h₂ fun b i => lane_iff.mp (h b i) x hx h₂ hs

theorem mount {f : a.Vol} {g : a₂.Vol} (h : ∀ b i, Sync s (f b i) (g b i)) (b : Block) (i) :
    Sync s (mount f b i) (mount g b i) :=
  lane_iff.mpr fun x hx h₂ hs =>
    OverCell.mount hx h₂ (fun c j => lane_iff.mp (h c j) x hx h₂ hs) b i

end Packet.Sync

namespace TrigonometricField.Sync

variable [CellCap a] [CellCap a₂] {f : a.FVol} {g : a₂.FVol}

private theorem vol_iff :
    (∀ b i, Sync s (f b i) (g b i)) ↔
      ∀ x ∈ a.dom, x ∈ a₂.dom → Frame.t x ∈ s → OverCell.EqF x x f g :=
  ⟨fun h x hx h₂ hs b i y hy q hq => h b i ((x, y), q) ⟨⟨hx, hy⟩, hq⟩ ⟨⟨h₂, hy⟩, hq⟩ hs,
   fun h b i x hx h₂ hs => h x.1.1 hx.1.1 h₂.1.1 hs b i x.1.2 hx.1.2 x.2 hx.2⟩

theorem totalF (h : ∀ b i, Sync s (f b i) (g b i)) : Sync s (totalF f) (totalF g) :=
  fun x hx h₂ hs => (vol_iff.mp h x hx h₂ hs).totalF hx h₂

theorem mountF (h : ∀ b i, Sync s (f b i) (g b i)) :
    ∀ b i, Sync s (mountF f b i) (mountF g b i) :=
  vol_iff.mpr fun x hx h₂ hs => (vol_iff.mp h x hx h₂ hs).mountF hx h₂

end TrigonometricField.Sync

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
