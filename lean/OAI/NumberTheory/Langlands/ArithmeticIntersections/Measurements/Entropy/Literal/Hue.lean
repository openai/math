module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Swatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Color conditions on regions

We pass from saturated colors on individual vertically bounded cells
to those on a whole open set off zero. This lets us identify
the wall condition at a fixed sector with copies normal to that wall.
For Witt projection criteria see `Glass`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


open scoped ENNReal RealInnerProductSpace

variable {L M X : Type} [Finite L] [Finite M] [Finite X] {p : Nat.Primes}

section
variable (s : Raster V L) (A : Set (V.B.sample p)) (a : Apt V.N) (x : L → X)

/-- Positive datum on an open set, via saturating each
vertically bounded noncentral cell there. -/
def Bright (r : Reading p X) (W : Set Plane) :=
  ∀ c : Cell Plane, (¬c.IsCentral) → c.CompactVert → (c : Set Plane) ⊆ W →
    Saturated s A a x r c

/-- Type, single edge. Normal points to the excluded side. -/
def Wall (d : Plane) :=
  ∀ y, Bright s A a x (Reading.digit 1 y) {q | 0 < ⟪d,q⟫}

end

variable {s : Raster V L} {t : Raster V M} {f : M → L} {c : Code L}
variable {A : Set (V.B.sample p)} {a : Apt V.N} {x : L → X} {d : Plane}
variable {r : Reading p X} {W : Set Plane}

lemma Retains.bright (h : Retains s t f c) (hr : r.Valid) (hx : info x ≤ c)
    (b : Bright s A a x r W) :
    Bright t A a (x ∘ f) r W :=
  fun _ nc cv hs => h hx hr nc cv (b _ nc cv hs)


lemma Retains.wall (h : Retains s t f c) (hx : info x ≤ c) (w : Wall s A a x d) :
    Wall t A a (x ∘ f) d :=
  fun y => h.bright (Reading.valid_digit _ y) hx (w y)

/-- Gluing cell criteria on any system of algebras. -/
lemma bright_iff {P : Plane → Prop}
    (h : ∀ c : Cell Plane, (¬c.IsCentral) → (Saturated s A a x r c ↔ ∀ q ∈ c, P q))
    (op : IsOpen W) (off : 0 ∉ W) :
    Bright s A a x r W ↔ ∀ q ∈ W, P q := by
  refine ⟨fun b q hq => ?_, fun b c nc _ sub => (h c nc).mpr fun z hz => b z (sub hz)⟩
  obtain ⟨B,hB⟩ := exists_gt |q.im|
  have op' : IsOpen (W ∩ {q | |q.im| < B}) :=
    op.inter (isOpen_lt Complex.continuous_im.abs continuous_const)
  obtain ⟨c,hc,sub⟩ := Cell.exists_mem_subset (op'.mem_nhds (x := q) ⟨hq,hB⟩)
  have nc : ¬c.IsCentral := fun g => off (sub g).1
  exact (h c nc).mp (b c nc ⟨B,fun _ g => (sub g).2.le⟩ (fun _ g => (sub g).1)) q hc

section Spectrum
omit [VerticalSystem] [Finite L]

/-- Infinite tests on a violated wall piece: iff copies normal to that wall. -/
lemma wall_copies [ProfileAPI] {N : Type} {holds : Book N → Set L → Prop}
    (S : Spectrum p holds) (hx : Bits holds (0,0) x) (a : Apt N) (d : Plane) :
    (∀ y q, 0 < ⟪d,q⟫ → S.profile a 0 x (Reading.digit 1 y) q = ∞) ↔
      (∀ r : ℝ, 0 ≤ r → Bits holds (a.atTime 0 (r • d)) x) := by
  simp_rw [S.bits_iff hx, real_inner_smul_left]
  constructor
  · intro h r hr y q
    rcases le_or_gt ⟪d,q⟫ 0 with neg | pos
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr neg)]
      exact zero_le
    · rw [h y q pos]; exact le_top
  · intro h y q pos
    refine ENNReal.eq_top_of_forall_nnreal_le fun b => ?_
    have k := h (b / ⟪d,q⟫) (div_nonneg b.coe_nonneg pos.le) y q
    rwa [div_mul_cancel₀ _ pos.ne',ENNReal.ofReal_coe_nnreal] at k

end Spectrum

omit [VerticalSystem] in
lemma wall_open (d : Plane) : IsOpen {q | 0 < ⟪d,q⟫} :=
  isOpen_lt continuous_const (continuous_const.inner continuous_id')

omit [VerticalSystem] in
lemma wall_off (d : Plane) : 0 ∉ {q | 0 < ⟪d,q⟫} := by simp

variable [Nonempty L] [TestAPI]

lemma bright_iff_sight (hr : r.Valid) (op : IsOpen W) (off : 0 ∉ W)
    (hx : ∀ i : Sight V p, i.Through A → i.view.Home s (info x)) :
    Bright s A a x r W ↔
      ∀ i : Sight V p, i.Through A → ∀ q ∈ W,
        (i.view.spectrum s).profile a 0 x r q = ∞ := by
  let P q := ∀ i : Sight V p, i.Through A → (i.view.spectrum s).profile a 0 x r q = ∞
  rw [bright_iff (P := P) ?_ op off]
  · exact ⟨fun h i hi q g => h q g i hi, fun h q g i hi => h i hi q g⟩
  · intro c nc
    rw [saturated_iff_sight hr nc hx]
    exact ⟨fun h q g i hi => h i hi q g, fun h i hi q g => h q g i hi⟩

lemma wall_iff_sight
    (hx : ∀ i : Sight V p, i.Through A → i.view.Home s (info x)) :
    Wall s A a x d ↔ ∀ i : Sight V p, i.Through A → i.view.Face s a d (info x) := by
  unfold Wall
  simp only [bright_iff_sight (Reading.valid_digit 1 _) (wall_open d) (wall_off d) hx]
  rw [forall_comm]
  refine forall_congr' fun i => ?_
  rw [forall_comm]
  refine forall_congr' fun hi => ?_
  refine (wall_copies _ (hx i hi).held a d).trans ?_
  refine forall₂_congr fun r _ => ?_
  rw [atZero]
  exact (i.view.sees_iff ..).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
