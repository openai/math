module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Plot
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Cell
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support
import OAI.NumberTheory.BSD.RADCOM.HMat.Support
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {T : Tower} {C : Sheet} {R : ℕ}

def atom (e : ℕ) : HMat ℕ := HMat.diagId {e}

def axisCell (w : ℝ) (e : ℕ) : Cell := ⟨{e}, ∅, w • atom e⟩

structure AxisPair where
  x : ℕ
  y : ℕ

namespace AxisPair

variable (a : AxisPair)

def axes : Finset ℕ := {a.x, a.y}

def wall : Wall ℤ := ⟨QMat.unitRow a.x + QMat.unitRow a.y, 0, 1⟩

def I : HMat ℕ := HMat.diagId a.axes

def offset : Bool → HMat ℕ
  | false => 0
  | true => -a.wall.wt

def face : Bool → Face
  | false => ∅
  | true => {a.wall}

def width (w : ℝ) : Bool → HMat ℕ
  | false => w • a.I
  | true => w • a.I - a.wall.wt

theorem width_eq (w : ℝ) (minus) :
    a.width w minus = a.offset minus + w • a.I := by
  cases minus
  · exact (zero_add _).symm
  · exact (sub_eq_neg_add ..)

def cell (w : ℝ) (minus plus : Bool) : Cell :=
  ⟨a.axes, a.face plus, a.width w minus⟩

/-- Unshifted pair product. -/
abbrev base (w : ℝ) : Cell := a.cell w false false

variable (W : World T C)

/-- Diagonal-wall image. -/
def cut (w : ℝ) : C.Cut :=
  ((W.grid a.axes).wall ∅).im a.wall (w • a.I)

/-- As a cut on a binary product. -/
def back (w : ℝ) : C.Cut :=
  (Cell.mul W (axisCell w a.x) (axisCell w a.y)).comap (a.cut W w)

/-- The left arrow of a slice on this pair. -/
def includeArr (w : ℝ) : Bool → C.Arr
  | false => (Cell.obj W (a.base w)).id
  | true => Cell.wall W (a.cell w true false) a.wall

/-- Slice for one of the pair choices (use with exactly one of minus, plus true). -/
def slice (w : ℝ) (minus plus : Bool) : C.Slice where
  host := Cell.obj W (a.base w)
  mid := Cell.obj W (a.cell w minus false)
  obj := Cell.obj W (a.cell w minus plus)
  i := a.includeArr W w minus
  p := Cell.res W (a.cell w minus false) (a.cell w minus plus)

structure Good : Prop where
  ne : a.x ≠ a.y
  kind : W.k a.x = W.k a.y
  has : W.Has a.axes

end AxisPair

abbrev Site (R : ℕ) := Pos R × Bool

def minus (r : Record (Pos R)) (i : Pos R) : Bool :=
  r.l i == 1

def plus (r : Record (Pos R)) (i : Pos R) : Bool :=
  !(minus r i)

def epsSite (r : Record (Pos R)) : Site R → ℝ
  | (i, false) => sign (r.l i)
  | (i, true) => sign (r.r i)

def flipSite (r : Record (Pos R)) : Site R → ℝ
  | (i, false) => sign (r.l i)
  | (_, true) => 1

structure Layout (R : ℕ) where
  work : Set ℕ
  coords : ProbeCoords (launchDims R)

namespace Layout

variable (L : Layout R)

abbrev axes : Finset ℕ := L.coords.axes

def axis : Site R → ℕ
  | ((b, i), false) => L.coords.axis b (.inl i)
  | ((b, i), true) => L.coords.axis b (.inr i)

def pair (i j : Pos R) : AxisPair := ⟨L.axis (i, false), L.axis (j, true)⟩

def sites (w : ℝ) (e : Site R) : Cell := axisCell w (L.axis e)

section
variable (σ : Equiv.Perm (Fin R))

def matched (i : Pos R) : AxisPair := L.pair i (matchOf σ i)

/-- Cells for intermediate evaluations: offset on at most some pairs; face on others. -/
def cells (w : ℝ) (m p : Pos R → Bool) (i : Pos R) : Cell :=
  (L.matched σ i).cell w (m i) (p i)

def offset (m : Pos R → Bool) : HMat ℕ :=
  ∑ i, (L.matched σ i).offset (m i)

def face (p : Pos R → Bool) : Face :=
  Finset.univ.biUnion fun i => (L.matched σ i).face (p i)

def lane (m p : Pos R → Bool) (A : C.Ob) : Lane C :=
  ⟨A, L.face σ p, L.offset σ m⟩

end

/-- Diagonal by site coefficients. -/
def diag (d : Site R → ℝ) : HMat ℕ :=
  ∑ e, d e • atom (L.axis e)

def cross (r : Record (Pos R)) : QMat ℕ ℕ :=
  (2 * Real.sqrt (scale R)) • (L.diag (flipSite r)).mat

def corner (r : Record (Pos R)) : HMat ℕ :=
  L.diag (fun e => scale R - scale R / 2 * epsSite r e)

structure Ready (W : World T C) : Prop where
  lower : 2 ≤ R
  sub : L.work ⊆ W.pool
  infinite (b : Bool) : {i ∈ L.work | W.k i = b}.Infinite
  fits : L.coords.Fits W.k
  within : ↑L.axes ⊆ L.work

section
variable [C.Tensor] (W : World T C)

def test (w : ℝ) : Test C (Pos R) where
  V := Cell.weave W (L.sites w)
  K _ _ := ⊥
  T i j := if i.1 = j.1 then (L.pair i j).back W w
    else (Cell.weave W (L.sites w)).pack.full i j

/-- The concrete plot associated to a layout. -/
def plot : Plot C R where
  work := L.work
  coords := L.coords
  test := L.test W
  midst r σ := L.lane σ (minus r) (fun _ => false)
  lane r σ := L.lane σ (minus r) (plus r)
  cross := L.cross
  corner := L.corner

end

/-! ## Axes -/

theorem exists_ready (W : World T C) (hR : 2 ≤ R)
    {work} (hsub : work ⊆ W.pool) (hinf : ∀ b, {i ∈ work | W.k i = b}.Infinite) :
    ∃ L : Layout R, L.work = work ∧ L.Ready W := by
  obtain ⟨coords, fits, within⟩ := ProbeCoords.exists_fits (launchDims R) work hinf
  exact ⟨⟨work, coords⟩, rfl, hR, hsub, hinf, fits, within⟩

def equivSite : Site R ≃ Σ b : kindBlocks, (launchDims R).dim b where
  toFun
    | ((b, i), false) => ⟨b, .inl i⟩
    | ((b, i), true) => ⟨b, .inr i⟩
  invFun
    | ⟨b, .inl i⟩ => ((b, i), false)
    | ⟨b, .inr i⟩ => ((b, i), true)
  left_inv := by rintro ⟨⟨b, i⟩, _ | _⟩ <;> rfl
  right_inv := by rintro ⟨b, i | i⟩ <;> rfl

theorem axis_eq (e) : L.axis e = L.coords.axis (equivSite e).1 (equivSite e).2 := by
  rcases e with ⟨⟨b, i⟩, _ | _⟩ <;> rfl

theorem inj : Function.Injective L.axis := by
  intro x y h
  rw [axis_eq, axis_eq] at h
  exact equivSite.injective (L.coords.inj h)

open Finset

theorem axis_mem (e) : L.axis e ∈ L.axes := by
  rw [axis_eq]
  exact L.coords.axis_mem_axes ..

theorem axes_eq : L.axes = univ.image L.axis := by
  ext a
  simp only [mem_image, mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨b, i, rfl⟩ := (L.coords.mem_axes a).mp h
    exact ⟨equivSite.symm ⟨b, i⟩, by rw [axis_eq, Equiv.apply_symm_apply]⟩
  · rintro ⟨e, rfl⟩
    exact L.axis_mem e

theorem axes_card : L.axes.card = count R := by
  rw [axes_eq, card_image_of_injective _ L.inj]
  simp [Site, Pos, count]
  omega

theorem pair_ne (i j) : (L.pair i j).x ≠ (L.pair i j).y :=
  L.inj.ne (show (i, false) ≠ (j, true) by simp)

theorem pair_sub (i j) : (L.pair i j).axes ⊆ L.axes := by
  simp [pair, AxisPair.axes, insert_subset_iff, axis_mem]

variable {L} {W : World T C}

theorem Ready.space [C.Tensor] (h : L.Ready W) : (L.plot W).Space W :=
  ⟨h.lower, h.sub, h.infinite, h.fits, h.within⟩

theorem Ready.has (h : L.Ready W) : W.Has L.axes := h.within.trans h.sub

theorem Ready.mem (h : L.Ready W) (e) : L.axis e ∈ W.pool := h.has (L.axis_mem e)

theorem Ready.kind (h : L.Ready W) (e) : W.k (L.axis e) = e.1.1 := by
  rcases e with ⟨⟨b, i⟩, _ | _⟩ <;> simp [axis, h.fits _ _]

theorem Ready.pair (h : L.Ready W) {i j : Pos R} (hk : i.1 = j.1) :
    (L.pair i j).Good W :=
  ⟨L.pair_ne i j, by simpa only [Layout.pair, h.kind] using hk,
    h.has.subset (L.pair_sub ..)⟩

theorem Ready.matched (h : L.Ready W) (σ i) : (L.matched σ i).Good W :=
  h.pair (i := i) (j := matchOf σ i) rfl

end Layout

theorem atom_cov (e : ℕ) : atom e = (QMat.unitCol e).cov := by
  simp [atom, HMat.diagId_eq_sum]

theorem AxisPair.I_eq_add {a : AxisPair} (h : a.x ≠ a.y) :
    a.I = atom a.x + atom a.y := by
  simp [I, axes, atom, HMat.diagId_eq_sum, h]

theorem AxisPair.base_eq_add {a : AxisPair} (h : a.x ≠ a.y) (w) :
    a.base w = axisCell w a.x + axisCell w a.y := by
  apply Cell.ext <;> simp [base, cell, axisCell, axes, face, width, I_eq_add h, smul_add]

namespace Layout

open Finset

variable (L : Layout R)

theorem sum_atom : ∑ e, atom (L.axis e) = HMat.diagId L.axes := by
  simp_rw [atom_cov]
  rw [L.axes_eq, HMat.diagId_eq_sum, sum_image L.inj.injOn]

theorem total_sites (w) :
    ∑ e, L.sites w e = (⟨L.axes, ∅, w • HMat.diagId L.axes⟩ : Cell) := by
  apply Cell.ext
  · rw [Cell.sum_axes]
    ext i
    simp [sites, axisCell, axes_eq, eq_comm]
  · ext; simp [Cell.sum_face, sites, axisCell]
  · simp [Cell.sum_width, sites, axisCell, ← smul_sum, sum_atom]

theorem base_pair (i j w) :
    (L.pair i j).base w = L.sites w (i, false) + L.sites w (j, true) :=
  AxisPair.base_eq_add (L.pair_ne i j) w

theorem sum_pairSites (i j w) :
    ∑ e ∈ Weave.pairSites i j, L.sites w e = (L.pair i j).base w := by
  rw [base_pair]
  simp [Weave.pairSites]

variable (σ : Equiv.Perm (Fin R))

private theorem disjoint_pairSites :
    Pairwise (fun i j => Disjoint
      (Weave.pairSites i (matchOf σ i)) (Weave.pairSites j (matchOf σ j))) := by
  intro i j h
  simp [Weave.pairSites, Ne.symm h]

theorem sum_match {M : Type*} [AddCommMonoid M] (f : Site R → M) :
    ∑ i : Pos R, (f (i, false) + f (matchOf σ i, true)) = ∑ e, f e := by
  rw [sum_add_distrib, Equiv.sum_comp (matchOf σ) (fun i => f (i, true))]
  conv => rhs; rw [Fintype.sum_prod_type]
  simp [sum_add_distrib, add_comm]

theorem total_base (w) :
    ∑ i, (L.matched σ i).base w = ∑ e, L.sites w e := by
  simp only [matched, base_pair]
  exact sum_match σ (L.sites w)

theorem axes_matched :
    univ.biUnion (fun i => (L.matched σ i).axes) = L.axes := by
  have h := congrArg Cell.axes ((L.total_base σ 0).trans (L.total_sites 0))
  rw [Cell.sum_axes] at h
  exact h

theorem sum_I :
    ∑ i, (L.matched σ i).I = HMat.diagId L.axes := by
  have h := congrArg Cell.width ((L.total_base σ 1).trans (L.total_sites 1))
  simpa only [Cell.sum_width, AxisPair.base, AxisPair.cell, AxisPair.width, one_smul] using h

theorem matched_sep {i j} (h : i ≠ j) :
    Disjoint (L.matched σ i).axes (L.matched σ j).axes := by
  simp [matched, pair, AxisPair.axes, L.inj.eq_iff, Ne.symm h]

theorem total_cells (w m p) :
    ∑ i, L.cells σ w m p i =
      ⟨L.axes, L.face σ p, L.offset σ m + w • HMat.diagId L.axes⟩ := by
  apply Cell.ext
  · rw [Cell.sum_axes]
    exact L.axes_matched σ
  · rw [Cell.sum_face]; rfl
  · simp only [Cell.sum_width, cells, AxisPair.cell, AxisPair.width_eq, sum_add_distrib,
      ← smul_sum, sum_I, offset]

theorem offset_zero : L.offset σ (fun _ => false) = 0 := by
  simp [offset, AxisPair.offset]

theorem face_empty : L.face σ (fun _ => false) = ∅ := by
  ext; simp [face, AxisPair.face]

theorem lane_plain (A : C.Ob) :
    L.lane σ (fun _ => false) (fun _ => false) A = plain A := by
  simp [lane, offset_zero, face_empty, plain]

/-- Grouping gives the same raw weave, not just an isomorphic one. -/
theorem paired [C.Tensor] (W : World T C) (w) :
    (L.test W w).V.paired (matchOf σ) =
      Cell.weave W (fun i => (L.matched σ i).base w) := by
  unfold test Weave.paired
  refine (Cell.weave_group W _ _ (disjoint_pairSites σ)).trans ?_
  exact congrArg _ (funext fun i => L.sum_pairSites i _ _)

theorem host [C.Tensor] (W : World T C) (w) :
    (L.test W w).Z = (L.plot W).sample w W.X := by
  change Cell.obj W (∑ e, L.sites w e) = _
  rw [total_sites]
  rfl

variable [C.Tensor] (W : World T C)

theorem site_obj (w e) :
    (L.test W w).V.obj {e} = Cell.obj W (L.sites w e) := by
  change Cell.obj W (∑ d ∈ ({e} : Finset _), L.sites w d) = _
  rw [sum_singleton]

theorem pair_obj (w i j) :
    (L.test W w).V.obj (Weave.pairSites i j) = Cell.obj W ((L.pair i j).base w) :=
  congrArg (Cell.obj W) (L.sum_pairSites i j w)

theorem sample_lane (w m p) (A : C.Ob) :
    (L.plot W).sample w ((L.lane σ m p A).X W) =
      A * Cell.obj W (∑ i, L.cells σ w m p i) := by
  rw [total_cells, Plot.sample, Lane.X_eq, union_empty]
  rfl

end Layout

theorem axisCell_ok {W : World T C} {e} (h : e ∈ W.pool) (w) : Cell.OK W (axisCell w e) :=
  World.On.empty (show W.Has {e} by simpa [World.Has])
    (Kinds.Valid.diagId.real_smul _)

namespace Layout.Ready

variable {L : Layout R} {W : World T C} (h : L.Ready W)
include h

theorem sites (w) : Cell.Frame W (L.sites w) where
  ok e := axisCell_ok (h.mem e) w
  apart := by
    intro e d hd
    simp [Cell.Apart, Layout.sites, axisCell, L.inj.eq_iff, hd]

theorem pairMul [C.Tensor] (w i j) :
    (L.test W w).V.pairMul i j =
      Cell.mul W (axisCell w (L.pair i j).x) (axisCell w (L.pair i j).y) := by
  have hm := (h.sites w).weave_mul
    (show Disjoint ({(i, false)} : Finset (Site R)) {(j, true)} by simp)
  rw [Finset.sum_singleton, Finset.sum_singleton] at hm
  exact hm

theorem test [C.Tensor] [C.Length] [C.Linear KB] [W.Good] (w) :
    (L.test W w).Valid where
  good := (h.sites w).good
  K_le _ _ := bot_le
  T_le i j := by
    change (if i.1 = j.1 then _ else _) ≤
      ((L.test W w).V.obj {(i, false)} * (L.test W w).V.obj {(j, true)}).full
    split
    · unfold AxisPair.back
      rw [← h.pairMul]
      exact (Arr.comap_le_full _ _).trans
        (le_of_eq (congrArg Ob.full (((h.sites w).good.mul_on _ _).src)))
    · exact le_rfl

end Layout.Ready
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
