module
import Mathlib.MeasureTheory.Order.Group.Lattice
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Vertical
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Pattern
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Hull
import OAI.NumberTheory.BSD.RADCOM.C07.A.RectBasic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic

/-!
# Vertical packets via PEC with empty horizontal block

A vertical packet is itself a rectangle; in this situation
the joint pen (slotwise) agrees on-domain with the vertical pen.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.VMark
open HMat Pen Cones Sheet

section
variable {Λ : Type*} {B : Box} {y : Finset ℕ} {i : ℕ} {b : ℝ}

private def single (B : Box) (i : ℕ) (g : Λ) (b : ℝ) : Rect Λ :=
  ⟨B, {.inl i}, fun _ => g, fun _ => max b 0⟩

private theorem valid {g : Λ} (hi : i ∈ y) :
    (single B i g b).Valid B (y.disjSum ∅) :=
  ⟨le_rfl, Finset.singleton_subset_iff.mpr (by simpa using hi), fun _ _ => le_max_right ..⟩

private theorem tail {g : Λ} (hi : i ∈ y) :
    (single B i g b).tail (y ∪ ∅) = packetTail y i b := by
  rw [Finset.union_empty]
  have eq {A : HMat ℕ} (ha : A.DP y) :
      (single B i g b).Legal A ↔ b < A.diagonal i := by
    simp [single, Rect.Legal, sumAxis, ha.pos hi]
  exact Set.Subset.antisymm (dpHull_mono fun _ h => (eq h).mp)
    (dpHull_mono fun _ h => (eq h).mpr)

private theorem packet {L : Type*} [Lattice L] {n : Net Λ L} {sh}
    (h : n.Basic B sh) (hi : Sum.inl i ∈ sh.axes) (g : Λ) :
    n.anyRect (single B i g b) = n.packet (.inl i) g b := by
  dsimp only [Net.anyRect, single]
  rw [packetRect_singleton, h.grid.root, (h.fan hi).posPart]
  exact sup_eq_left.mpr ((h.fan hi).mem ..).1

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {h : Color} {v : VMark T h W P}
  {c K w : ℝ} {g : (h.curve T.E).dyadic}

variable [Coh.MarkerAPI]

omit [T.Laws] [T.Levels] in
private theorem dp (hp : v.PECLaw y ∅ c) (hi : i ∈ y) :
    (dpDom y).EqOn (v.rectKer ∅ B w (single B i g b)) (v.yKer B w i g b) := by
  intro A ha
  let m : Pairing (h.curve T.E).dyadic := ⟨∅, id, fun _ => id⟩
  have law := hp.loom (m := m) ha DP.zero (by constructor <;> simp [m]) (by simp [Pairing.Signed,m])
  have rect := hp.rect_dp (valid (B := B) (b := b) (g := g) hi) ha DP.zero w
  rw [add_zero, packet (law.generic B w).toBasic (by simpa [Shape.axes, Shape.diag])] at rect
  rw [rect]
  change v.yKer B w i g b A * (W.η.ob (W.horiz T.E 0)).full = _
  rw [W.horiz_zero, W.η.ob_one, Rectangle.full_one, mul_one]

private theorem agree (hj : v.JointLaw y ∅) :
    (v.slot ∅ B w).EqOn (v.vertical B w) (v.vertical B w).dom := by
  have one := W.marker_isOne T
  have hz : 0 ∈ (W.marker T ∅).dom := by rw [one.dom]; rfl
  have prod := hj.slot_product B w
  constructor
  · intro A ha
    simpa only [add_zero, one.obj, mul_one] using prod.obj ha hz
  · intro A C s ha hc hs
    have e := prod.map ha hc hz hz hs (T.one_at 0)
    rwa [add_zero, add_zero, mul_one, one.map_one hz, one.obj, Tensor.id_one, mul_one] at e

omit [Coh.MarkerAPI] in
private theorem room : Room h y ∅ := by constructor <;> simp

private theorem transfer [Steps] [JointTheory] (hv : v.Valid y c K)
    (hp : v.PECLaw y ∅ c) (hi : i ∈ y) (B w g b) :
    let F := v.vertical B w
    let X := v.packetKer B w i g b
    F.PEC (packetTail y i b) X ∧
    (dpDom y).EqOn X (v.yKer B w i g b) ∧
    ∀ p d, v.SpecPECLaw y ∅ p d → F.SpecPEC (packetTail y i b) X (W.place p) d := by
  obtain rfl := hv.y_eq
  have hr := valid (B := B) (b := b) (g := g) hi
  have hj := hv.jointLaw (room (h := h)).disjoint
  obtain ⟨a,e,l⟩ := Paint.reclosing (hp.rect hr w) (by simpa using hj.slot_pd B w)
    (hv.vertical_pd ..) (v.vertical_bun ..) (agree hj) (dp hp hi)
  rw [← tail (B := B) (g := g) hi]
  exact ⟨a,e,fun _ _ hs => l _ _ (hs.rect hr w)⟩

end

public theorem verticalTheory [Coh.MarkerAPI] [Steps] [JointTheory] [PECTheory] :
    VerticalTheory where
  packet hv good :=
    ⟨fun hi B w g b => (transfer hv (hv.pec good room) hi B w g b).1,
     fun hi ha B w g b => (transfer hv (hv.pec good room) hi B w g b).2.1 ha⟩
  packet_spec hv good _ _ hp hd _ hi B w g b :=
    (transfer hv.toValid (hv.pec good room) hi B w g b).2.2 _ _
      (hv.spec_pec good room hp hd)

end OAI.NumberTheory.BSD.RADCOM.VMark
