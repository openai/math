module
public import OAI.NumberTheory.BSD.C11.H.Dimension.Consistent
import OAI.NumberTheory.BSD.C08.Slot.Canonical
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.C08.Slot.Label
import OAI.NumberTheory.BSD.C06.Split.LabelAction
import OAI.NumberTheory.BSD.Prob.Label.Stage

/-!
# Wiring up to triple tensors and calibration

Extract from a consistent label system the concrete geometric configurations
(a unary block, a pair and a triple) needed for charts and cocycles.
On a chart event restrict the three labels at once, preserving the
Gram identities. This gives the cocycle on restriction, completing
the calibration.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
namespace OAI.NumberTheory.BSD.C11
open scoped TapeLabels.Fast

variable {C : Stage} [C.Full] [C.Tensor] {X : C.Obj}
variable {ι : Type}

namespace Triad
section
abbrev Pair (ι : Type) := ι ⊕ ι
abbrev Triple (ι : Type) := (ι ⊕ ι) ⊕ ι
def first (i : ι) : Triple ι := .inl (.inl i)
def second (i : ι) : Triple ι := .inl (.inr i)
def third (i : ι) : Triple ι := .inr i

abbrev g [Fintype ι] (x : Label X.Cut (Tape ι)) := x.map Tape.gram

def Nice (a : ℕ) [Fintype ι] (x : Label X.Cut (Tape ι)) :=
  ∀ᵐ w ∂x.mass, IsScore w.1 ∧ w.1.BoundedRank a
end
end Triad
open Triad

variable [Fintype ι] [DecidableEq ι]

structure Triad (a : ℕ) (x : Label X.Cut (Tape ι))
    (y : Label (X ⊗ₒ X).Cut (Tape (Pair ι))) where
  z : Label ((X ⊗ₒ X) ⊗ₒ X).Cut (Tape (Triple ι))
  nx : Nice a x
  ny : Nice a y
  nz : Nice a z
  left : y.Has ((g x).left X) (fun w => w.gram.left)
  right : y.Has ((g x).right X) (fun w => w.gram.right)
  e12 : z.Has ((g y).edge12 X) (fun w => w.gram.minor (Sum.elim first second))
  e23 : z.Has ((g y).edge23 X) (fun w => w.gram.minor (Sum.elim second third))
  e13 : z.Has ((g y).edge13 X) (fun w => w.gram.minor (Sum.elim first third))
  last : z.Has ((g x).right (X ⊗ₒ X)) (fun w => w.gram.minor third)

namespace Triad
open Slot

section Wires
variable (A : C.Obj)

private abbrev W := (A ⊗ₒ A) ⊗ₒ A

private def p₁ : Slot (A ⊗ₒ A) (W A) :=
  Slot.left ..

private def p₂ : Slot (A ⊗ₒ A) (W A) :=
  (iso (A.assoc A A).symm).comp (Slot.right ..)

private def p₃ : Slot (A ⊗ₒ A) (W A) :=
  (iso ((A.braid A).tens (.refl _))).comp (p₂ A)

end Wires

variable [Nonempty ι]

private abbrev B (X : C.Obj) (ι : Type) [Fintype ι] := tapeObj X ι
local notation "A" => B X ι
private abbrev dbl (X : C.Obj) (ι : Type) [Fintype ι] :=
  tensorSum (fun _ : Pair ι => X)
private abbrev triple (X : C.Obj) (ι : Type) [Fintype ι] :
    B X (Triple ι) ≅ₒ W (B X ι) :=
  (tensorSum (fun _ : Triple ι => X)).trans ((dbl X ι).tens (.refl _))

variable [C.TensorVol] {x : TapeLabels X}

private theorem edge (hc : x.Consistent) (p : Slot (A ⊗ₒ A) (W A))
    (f : Pair ι → Triple ι) (hf : Function.Injective f)
    (hp : ∀ i, (p.comp (iso (dbl X ι))).comp (single _ i)
      = (iso (triple X ι)).comp (single _ (f i))) :
    ((x (Triple ι)).iso (triple X ι)).Has (p.label (g (x.add ι ι)))
      (fun w => w.gram.minor f) := by
  have h := hc.minor _ _ _ hf hp
  rw [iso_label, comp_label, ← map_label _ _ Tape.continuous_gram.measurable, iso_label] at h
  exact h

theorem obtain_data (hc : x.Consistent) {a} (hq : x.Quality a) :
    Nonempty (Triad a (x ι) (x.add ι ι)) := by
  refine ⟨{
    z := (x (Triple ι)).iso (triple X ι)
    nx := (hq ι).score.and (hq ι).rank
    ny := by
      rw [TapeLabels.add,Nice,Label.mass_iso]
      exact (hq _).score.and (hq _).rank
    nz := by
      rw [Nice,Label.mass_iso]
      exact (hq _).score.and (hq _).rank
    left := hc.add_left
    right := hc.add_right
    e12 := ?_
    e23 := ?_
    e13 := ?_
    last := ?_
  }⟩
  · have h := edge hc (p₁ A) (Sum.elim first second)
      (by rintro (_|_) (_|_) <;> simp [first,second])
      (by rintro (_|_) <;> simp [p₁,dbl,triple,first,second])
    simp only [p₁,left_label] at h
    exact h
  · have h := edge hc (p₂ A) (Sum.elim second third)
      (by rintro (_|_) (_|_) <;> simp [second,third])
      (by rintro (_|_) <;> simp [p₂,dbl,triple,second,third])
    simp only [p₂,comp_label,iso_label,right_label] at h
    exact h
  · have h := edge hc (p₃ A) (Sum.elim first third)
      (by rintro (_|_) (_|_) <;> simp [first,third])
      (by rintro (_|_) <;> simp [p₃,dbl,triple,p₂,first,third])
    simp only [p₃,p₂,comp_label,iso_label,right_label] at h
    exact h
  · have h := hc.minor (Slot.right ..) (iso (triple X ι))
      (third : ι → Triple ι) Sum.inr_injective (by intro; simp [third,triple])
    rw [right_label,iso_label] at h
    exact h
end Triad

namespace Triad
variable {a : ℕ}

/-! ### Restrict a triad to all vertices in a given event -/

variable {x : Label X.Cut (Tape ι)} {y : Label (X ⊗ₒ X).Cut (Tape (Pair ι))}
  (d : Triad a x y)

omit [DecidableEq ι] in
private theorem mg : Measurable (Tape.gram (ι := ι)) := Tape.continuous_gram.measurable

private def two (U : Set (Gram ι)) : Set (Gram (Pair ι)) :=
  Gram.left ⁻¹' U ∩ Gram.right ⁻¹' U

private abbrev m12 (t : Tape (Triple ι)) :=
  t.gram.minor (Sum.elim first second)

private abbrev m3 (t : Tape (Triple ι)) :=
  t.gram.minor third

private def three (U : Set (Gram ι)) : Set (Tape (Triple ι)) :=
  m12 ⁻¹' two U ∩ m3 ⁻¹' U

omit [DecidableEq ι] in
private theorem mright : Measurable (fun t : Tape (Pair ι) => t.gram.right) :=
  Gram.continuous_right.measurable.comp mg

private theorem mm12 : Measurable (m12 (ι := ι)) :=
  (Gram.continuous_minor _).measurable.comp mg

private theorem mm3 : Measurable (m3 (ι := ι)) :=
  (Gram.continuous_minor _).measurable.comp mg

variable {U : Set (Gram ι)} (h : MeasurableSet U)
include h

omit [DecidableEq ι] in
private theorem two_meas : MeasurableSet (two U) :=
  (Gram.continuous_left.measurable h).inter (Gram.continuous_right.measurable h)

private theorem three_meas : MeasurableSet (three U) :=
  (mm12 (two_meas h)).inter (mm3 h)

variable [C.TensorVol]
include d

private theorem two_cell :
    y.cell (Tape.gram ⁻¹' two U) =
      ((x.cell (Tape.gram ⁻¹' U)).left X).meet ((x.cell (Tape.gram ⁻¹' U)).right X) := by
  change y.cell ((fun t => t.gram.left) ⁻¹' U ∩ (fun t => t.gram.right) ⁻¹' U) = _
  rw [Label.cell_inter _ (mright h), ← d.left.cell h, ← d.right.cell h,
    Label.cell_left, Label.cell_right, g, Label.cell_map _ mg h]

private theorem two_ev :
    y.ev (Tape.gram ⁻¹' two U) =
      x.ev (Tape.gram ⁻¹' U) ⊗ₛ x.ev (Tape.gram ⁻¹' U) := by
  change y.ev ((fun t => t.gram.left) ⁻¹' U ∩ (fun t => t.gram.right) ⁻¹' U) = _
  rw [Label.ev_inter _ (mright h), ← d.left.ev h, ← d.right.ev h,
    Label.ev_left_inf_ev_right, g, Label.ev_map _ mg h]

private theorem three_ev :
    d.z.ev (three U) =
      y.ev (Tape.gram ⁻¹' two U) ⊗ₛ x.ev (Tape.gram ⁻¹' U) := by
  rw [three, Label.ev_inter _ (mm3 h), ← d.e12.ev (two_meas h), ← d.last.ev h,
    Label.edge12, Label.ev_left_inf_ev_right, g, g, Label.ev_map _ mg (two_meas h),
    Label.ev_map _ mg h]

/-- Tensoring intertwiners on edge 23 and 13. Kept abstract here;
supplied by label tensor calculus. -/
@[expose] public def EdgeRestriction (C : Stage) [C.Full] [C.Tensor] : Prop :=
  ∀ {α : Type} [MeasurableSpace α] {X Z : C.Obj} {i : Z ⟶ₒ X}
    {a : Label (Z ⊗ₒ Z).Cut α} {b : Label (X ⊗ₒ X).Cut α}, a.Intertwines (i ⊗ₕ i) b →
    (a.edge23 Z).Intertwines ((i ⊗ₕ i) ⊗ₕ i) (b.edge23 X) ∧
    (a.edge13 Z).Intertwines ((i ⊗ₕ i) ⊗ₕ i) (b.edge13 X)


omit d h [C.TensorVol] [C.Tensor] [DecidableEq ι] in
private theorem via {s : Set (Tape ι)} (hs : MeasurableSet s) (hn : Nice a x)
    {Z : C.Obj} {i : Z ⟶ₒ X} (hi : Function.Injective i) (r : i.range = x.ev s) :
    (x.viaMono i hi).Intertwines i x ∧ Nice a (x.viaMono i hi) ∧
      (∀ᵐ t ∂(x.viaMono i hi).mass, t ∈ s) := by
  have e := (show x.Preserves i.range from r.symm ▸ x.preserves_ev s).viaMono hi
  refine ⟨e, ?_⟩
  rw [Nice,e.mass_mono hi,r,x.massOn_ev]
  exact ⟨ae_restrict_of_ae hn,ae_restrict_mem hs⟩

private theorem restrict [C.TensorFlat] (laws : EdgeRestriction C)
    {Z : C.Obj} (i : Z ⟶ₒ X) (hi : Function.Injective i)
    (hj : Function.Injective (i ⊗ₕ i)) (r : i.range = x.ev (Tape.gram ⁻¹' U)) :
    (∀ᵐ t ∂(x.viaMono i hi).mass, t.gram ∈ U) ∧
    ∃ e : Triad a (x.viaMono i hi) (y.viaMono _ hj), ∀ᵐ t ∂e.z.mass, t ∈ three U := by
  have hk := Hom.tens_injective hj hi
  have s : _ = y.ev _ := (Hom.range_tens i i).trans
    (by rw [r]; exact (d.two_ev h).symm)
  obtain ⟨ex,nx,u⟩ := via (mg h) d.nx hi r
  obtain ⟨ey,ny,_⟩ := via (mg (two_meas h)) d.ny hj s
  obtain ⟨ez,nz,v⟩ := via (three_meas h) d.nz hk (by rw [d.three_ev h,Hom.range_tens,s,r])
  have ⟨e₂,e₃⟩ := laws (ey.map mg)
  exact ⟨u, {
    z := d.z.viaMono _ hk
    nx := nx
    ny := ny
    nz := nz
    left := d.left.push (ey.push_mono hj) (((ex.map mg).left _).push_mono hj)
    right := d.right.push (ey.push_mono hj) (((ex.map mg).right _).push_mono hj)
    last := d.last.push (ez.push_mono hk) (((ex.map mg).right _).push_mono hk)
    e12 := d.e12.push (ez.push_mono hk) (((ey.map mg).left _).push_mono hk)
    e23 := d.e23.push (ez.push_mono hk) (e₂.push_mono hk)
    e13 := d.e13.push (ez.push_mono hk) (e₃.push_mono hk)
  }, v⟩

/-! ### Cocycle in a triad concentrated on a chart -/

omit h

section
omit d
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {f : α → β}

private theorem map_left (y : Label X.Cut α) (T : C.Obj) (hf : Measurable f) :
    (y.map f).left T = (y.left T).map f :=
  (Label.push_left _ _).unique ((y.push_left T).map hf)

private theorem map_right (y : Label X.Cut α) (T : C.Obj) (hf : Measurable f) :
    (y.map f).right T = (y.right T).map f :=
  (Label.push_right _ _).unique ((y.push_right T).map hf)

omit [C.Tensor] [C.TensorVol] in
private theorem map_iso (y : Label X.Cut α) {T : C.Obj} (e : X ≅ₒ T) (hf : Measurable f) :
    (y.map f).iso e = (y.iso e).map f :=
  (Label.push_iso _ _).unique ((y.push_iso e).map hf)
end

private theorem cycle (c : Gram.Chart ι a) (ht : ∀ᵐ t ∂d.z.mass, t ∈ three c.U) :
    ((g y).map c.R).IsCocycle := by
  unfold Label.IsCocycle Label.Triangle Label.edge12 Label.edge13 Label.edge23
  simp only [map_left _ _ c.mR,map_right _ _ c.mR,map_iso _ _ c.mR]
  have h₁ := d.e12.map c.mR
  have h₂ := d.e23.map c.mR
  refine ⟨h₁.comm h₂, (((h₁.pair h₂).map measurable_mul).eq_of_ae (d.e13.map c.mR) ?_).symm⟩
  filter_upwards [d.nz,ht] with t nt ut
  obtain ⟨⟨l,r⟩,k⟩ := ut
  rw [Set.mem_preimage,m12,← Gram.minor_inl,Gram.minor_minor] at l
  rw [Set.mem_preimage,m12,← Gram.minor_inr,Gram.minor_minor] at r
  exact c.triangle nt.1 nt.2 (by simp [first,second]) l r k

end Triad

/-! ### Calibration of a triad with positive chart -/

namespace Triad
open scoped Quaternion

variable {a : ℕ}
local notation "I" => BasisRow a
variable (c : Gram.Chart (BasisRow a) a)

private def unary (t : Tape I) : Roster a := c.Y t.gram
private def binary (t : Tape (Pair I)) : Photo a :=
  (c.Y t.gram.left,c.Y t.gram.right,c.R t.gram)

private theorem mu : Measurable (unary c) := c.mY.comp mg
private theorem mb : Measurable (binary c) :=
  ((c.mY.comp Gram.continuous_left.measurable).comp mg).prodMk
    ((c.mY.comp mright).prodMk (c.mR.comp mg))

private theorem eval (y : Roster a) (z : ℍ) (s : I → ℤ) :
    Roster.eval z s y = ∑ i, s i • (y i ⬝ᵣ z) := by
  change Multi.action.flip z _ = _
  simp

private theorem unary_score (t : Tape I) (ht : IsScore t.1) (hu : t.gram ∈ c.U)
    (z : ℍ) (s : I → ℤ) :
    ‖Roster.eval z s (unary c t)‖^2 = t.1 (fun _ => z) (fun i => ↑(s i)) := by
  rw [eval]
  simpa [Int.cast_smul_eq_zsmul,unary,Tape.gram] using (ht.score (c.unary hu) (fun _ => z) (fun i => ↑(s i))).symm

private theorem binary_score (t : Tape (Pair I)) (ht : IsScore t.1) (hk : t.1.BoundedRank a)
    (hu : t.gram ∈ two c.U) (z z' : ℍ) (s s' : I → ℤ) :
    ‖Photo.eval z z' s s' (binary c t)‖^2 =
      t.1 (Sum.elim (fun _ => z) (fun _ => z')) (fun i => ↑(Sum.elim s s' i)) := by
  have h := c.binary_of_score ht hk hu.1 hu.2
  rw [Photo.eval,eval,eval]
  simpa [Int.cast_smul_eq_zsmul,binary,Tape.gram,Fintype.sum_sum_type] using
    (ht.score h (Sum.elim (fun _ => z) (fun _ => z')) (fun i => ↑(Sum.elim s s' i))).symm

variable [C.TensorVol] {x : Label X.Cut (Tape (BasisRow a))}
  {y : Label (X ⊗ₒ X).Cut (Tape (Pair (BasisRow a)))}
  (d : Triad a x y)

private theorem frame (hx : ∀ᵐ t ∂x.mass, t.gram ∈ c.U)
    (ht : ∀ᵐ t ∂d.z.mass, t ∈ three c.U) :
    ∃ f : RotFrame a X, f.R.IsCocycle ∧
      f.Y = x.map (unary c) ∧ f.obs = y.map (binary c) := by
  have hy := y.has_map (mb c)
  have eqx : (g x).map c.Y = x.map (unary c) := x.map_map c.mY mg
  have s : (x.map (unary c)).mass.support ⊆ c.K := by
    apply Measure.support_subset_of_isClosed c.compact.isClosed
    change ∀ᵐ y ∂(x.map (unary c)).mass, y ∈ c.K
    exact ((x.has_map (mu c)).ae_iff (P := (· ∈ c.K)) c.compact.measurableSet).mpr (hx.mono fun _ hu => c.mem hu)
  refine ⟨{
    Y := x.map (unary c)
    obs := y.map (binary c)
    compact := c.compact.of_isClosed_subset Measure.isClosed_support s
    indep := fun h => c.indep (s h)
    fst := ?_
    snd := ?_
  }, ?_, rfl, rfl⟩
  · rw [← eqx,map_left _ _ c.mY]
    exact (hy.map measurable_fst).unique (d.left.map c.mY)
  · rw [← eqx,map_right _ _ c.mY]
    exact (hy.map (measurable_fst.comp measurable_snd)).unique (d.right.map c.mY)
  · have h := (hy.map (measurable_snd.comp measurable_snd)).unique ((y.has_map mg).map c.mR)
    change ((y.map (binary c)).map (Prod.snd ∘ Prod.snd)).IsCocycle
    rw [h]
    exact d.cycle c ht

include d in
private theorem calibration [C.TensorFlat] (laws : EdgeRestriction C)
    (hp : 0 < x.mass (Tape.gram ⁻¹' c.U)) : Nonempty (Calibration a X x y) := by
  refine ⟨{
    U := Tape.gram ⁻¹' c.U
    V := Tape.gram ⁻¹' two c.U
    y := unary c
    o := binary c
    meas_U := mg c.mU
    meas_V := mg (two_meas c.mU)
    meas_y := mu c
    meas_o := mb c
    pos := by
      rw [Label.len_ev]
      exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
    square := d.two_cell c.mU
    unary := d.nx.mono fun t h => unary_score c t h.1
    binary := d.ny.mono fun t h => binary_score c t h.1 h.2
    fr := ?_
  }⟩
  intro Z i hi hj r
  obtain ⟨hx,e,ht⟩ := d.restrict c.mU laws i hi hj r
  exact e.frame c hx ht

public theorem calibrate [C.TensorFlat] [Nonempty (BasisRow a)]
    (laws : EdgeRestriction C) (prod : TapeLabels.ProductLaw C)
    (hx : X.vol = 1) (xs : TapeLabels X) (hq : xs.Quality a)
    {t : Label X.Cut Tag} (ht : xs.HasTags t) (hc : xs.Consistent) :
    Nonempty (Calibration a (tapeObj X I) (xs _) (xs.add _ _)) := by
  obtain ⟨c,hp⟩ := hc.chart prod hx ht hq
  exact (obtain_data hc hq).some.calibration c laws hp

end Triad
end OAI.NumberTheory.BSD.C11
