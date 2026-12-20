module

public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.C14.Second.Transfer
import OAI.NumberTheory.BSD.Central.Point.Basic
import OAI.NumberTheory.BSD.C04.Panel.Stable
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

@[expose] public section
namespace OAI.NumberTheory.BSD.C14.Second
variable {A : AC} [A.Tensor]

/-- Space of local cuts, in dual orientation and normalized units. -/
abbrev Space (P : A.Point) (Y : A.Bundle) := (P.obj Y).DCut

variable {P : A.Point}

/-- Inserting an extra factor Z into Y⊗X to form Y⊗S; here f,g are the two
cylinders extending X,Z to the product S (in either order). -/
structure Insert (Y : A.Bundle) {X Z S : A.Bundle}
    (f : BoundedLatticeHom (Space P X) (Space P S))
    (g : BoundedLatticeHom (Space P Z) (Space P S)) where
  lift : BoundedLatticeHom (Space P (Y ⊗ᵦ X)) (Space P (Y ⊗ᵦ S))
  box (y : Space P Y) (x : Space P X) :
    lift (P.dbox Y X y x) = P.dbox Y S y (f x)
  scale (U) : len (lift U) = len U * Z.rank
  slice (U z) :
    len (lift U ⊓ P.dbox Y S ⊤ (g (P.dspec Z z))) = len U * len z

structure Layout (P : A.Point) where
  left (X Y : A.Bundle) : BoundedLatticeHom (Space P X) (Space P (X ⊗ᵦ Y))
  right (X Y : A.Bundle) : BoundedLatticeHom (Space P Y) (Space P (X ⊗ᵦ Y))
  box (X Y x y) : P.dbox X Y x y = left X Y x ⊓ right X Y y
  len_left_spec (X Y x y) : len (P.dbox X Y (P.dspec X x) y) = len x * len y
  len_right_spec (X Y x y) : len (P.dbox X Y x (P.dspec Y y)) = len x * len y
  spec (X Y x y) :
    P.dspec (X ⊗ᵦ Y) (x ⊗ᵈ y) = P.dbox X Y (P.dspec X x) (P.dspec Y y)
  tail (Y X Z) : Insert Y (left X Z) (right X Z)
  mid (Y Z X) : Insert Y (right Z X) (left Z X)

namespace Layout

variable (R : Layout P)

lemma dspec_mono (P : A.Point) (X : A.Bundle) : Monotone (P.dspec X) :=
  fun _ _ h => P.spec_mono X h

lemma dspec_top (P : A.Point) (X : A.Bundle) : P.dspec X ⊤ = ⊤ :=
  congrArg OrderDual.toDual (P.spec_bot X)

lemma total_space (P : A.Point) (X : A.Bundle) :
    total (Space P X) = X.rank :=
  (DCut.total_dcut _).trans (P.vol_obj X)

lemma left_eq (X Y x) : R.left X Y x = P.dbox X Y x ⊤ := by
  rw [R.box, map_top, inf_top_eq]

lemma right_eq (X Y y) : R.right X Y y = P.dbox X Y ⊤ y := by
  rw [R.box, map_top, top_inf_eq]

lemma len_left (X Y x) : len (R.left X Y x) = len x * Y.rank := by
  rw [R.left_eq, ← dspec_top P Y, R.len_right_spec, DCut.len_top]
  rfl

lemma len_right (X Y y) : len (R.right X Y y) = X.rank * len y := by
  rw [R.right_eq, ← dspec_top P X, R.len_left_spec, DCut.len_top]
  rfl

include R

lemma box_mono {X Y x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    P.dbox X Y x y ≤ P.dbox X Y x' y' := by
  rw [R.box, R.box]
  exact inf_le_inf (OrderHomClass.mono (R.left X Y) hx) (OrderHomClass.mono (R.right X Y) hy)

lemma box_inf_right (X Y x y y') :
    P.dbox X Y x y ⊓ R.right X Y y' = P.dbox X Y x (y ⊓ y') := by
  rw [R.box, R.box, map_inf, inf_assoc]

lemma len_tens (X Y : A.Bundle) (x : X.DCut) (y : Y.DCut) :
    len (x ⊗ᵈ y) = len x * len y := by
  rw [← P.len_dspec (X ⊗ᵦ Y), R.spec, R.len_left_spec, P.len_dspec]

end Layout

end OAI.NumberTheory.BSD.C14.Second
end

/-!
# Transfer using an auxiliary marker

In a two-factor product at a point, consider grids of rectangles with vertical
packets on the first factor, and arbitrary local cuts on the second (“spectator”).
We deduce the desired relation on a pair of grids from that on the horizontal
analogs, replacing the first factor by a fresh horizontal factor. Apply
`Transfer.bound` on a triple product.
-/

namespace OAI.NumberTheory.BSD.C14.Second
namespace Layout

variable {A : AC} [A.Tensor] {P : A.Point} (R : Layout P)
  {Y F S : A.Bundle} {G : Type*}

/-! ### Panels in a product -/

@[expose] public section

def leftPanel (V : Panel (Space P Y) G) (F : A.Bundle) :
    Panel (Space P (Y ⊗ᵦ F)) G where
  width := V.width
  pos := V.pos
  pkt g t := R.left Y F (V.pkt g t)
  mono g := (OrderHomClass.mono (R.left Y F)).comp (V.mono g)
  law s d := by
    have e := map_finset_sup (R.left Y F) s (fun g => V.pkt g (d g))
    simp only [Function.comp_def] at e
    rw [← e, R.len_left, V.law, DCut.len_top, DCut.len_top, P.vol_obj, P.vol_obj,
      AC.Bundle.rank_tens, mul_right_comm]

def rightPanel (Y : A.Bundle) (H : Panel (Space P F) G) :
    Panel (Space P (Y ⊗ᵦ F)) G where
  width := H.width
  pos := H.pos
  pkt g t := R.right Y F (H.pkt g t)
  mono g := (OrderHomClass.mono (R.right Y F)).comp (H.mono g)
  law s d := by
    have e := map_finset_sup (R.right Y F) s (fun g => H.pkt g (d g))
    simp only [Function.comp_def] at e
    rw [← e, R.len_right, H.law, DCut.len_top, DCut.len_top, P.vol_obj, P.vol_obj,
      AC.Bundle.rank_tens, mul_assoc]

/-- All packets are specializations of generic cuts. -/
def FromBundle (V : Panel (Space P Y) G) : Prop :=
  ∀ g t, ∃ x, P.dspec Y x = V.pkt g t

end

variable {V : Panel (Space P Y) G} {H : Panel (Space P F) G}

lemma stable_right (hv : FromBundle V) (z : Space P S) :
    (R.leftPanel V S).Stable (R.right Y S z) := by
  refine Panel.stable_of_le fun g t => le_of_eq ?_
  change _ = len (_ ⊓ R.left Y S (V.pkt g t))
  obtain ⟨x, hx⟩ := hv g t
  rw [inf_comm (R.right Y S z), ← R.box, R.len_right, ← hx, R.len_left_spec, ← P.len_dspec Y x,
    hx, V.len_pkt, DCut.len_top, P.vol_obj, mul_right_comm]
  rfl

lemma right_stable {x : Space P F} (hx : H.Stable x) (Y : A.Bundle) :
    (R.rightPanel Y H).Stable (R.right Y F x) := by
  intro s d h
  simpa only [map_finset_sup, Function.comp_def, map_inf, rightPanel] using
    congrArg (R.right Y F) (hx s d h)

open Transfer

variable {D : Space P (Y ⊗ᵦ F)}

private lemma extend (h : Bridge (R.leftPanel V F) (R.rightPanel Y H) D)
    (S : A.Bundle) :
    Bridge (R.leftPanel V (F ⊗ᵦ S)) (R.rightPanel Y (R.leftPanel H S))
      ((R.tail Y F S).lift D) := by
  let I := R.tail Y F S
  have scale : total (Space P (Y ⊗ᵦ F ⊗ᵦ S)) =
      total (Space P (Y ⊗ᵦ F)) * S.rank := by
    simp only [total_space, AC.Bundle.rank_tens, mul_assoc]
  have comm (g : G) (a b : ℝ) :
      I.lift ((R.leftPanel V F).pkt g a ⊓ (R.rightPanel Y H).pkt g b) =
        (R.leftPanel V (F ⊗ᵦ S)).pkt g a ⊓
        (R.rightPanel Y (R.leftPanel H S)).pkt g b := by
    change I.lift (R.left Y F (V.pkt g a) ⊓ R.right Y F (H.pkt g b)) = _
    rw [← R.box, I.box, R.box]
    rfl
  refine ⟨?_, fun g => ?_, fun g => ?_, fun g => ?_⟩
  · rw [I.scale, scale, mul_right_comm _ S.rank]
    exact mul_le_mul_of_nonneg_right h.length S.rank_nonneg
  · rw [← comm]
    exact OrderHomClass.mono I.lift (h.toH g)
  · rw [inf_comm, ← comm, inf_comm]
    exact OrderHomClass.mono I.lift (h.toV g)
  · rw [scale, ← comm, ← map_inf, I.scale, mul_right_comm _ S.rank]
    exact mul_le_mul_of_nonneg_right (h.touch g) S.rank_nonneg

end Layout

variable {A : AC} [A.Tensor] {P : A.Point}
  {Y F S : A.Bundle} {G ι ι' : Type*}

/-- Rectangle grid, packet on left. -/
@[expose] public def Grid (V : Panel (Space P Y) G) (a : ℝ)
    (g : ι → G) (leaf : ι → Space P S) : Space P (Y ⊗ᵦ S) :=
  ⨆ i, P.dbox Y S (V.pkt (g i) (a * V.width)) (leaf i)

variable [Finite ι] [Finite ι']

lemma finite_sup {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    (h : BoundedLatticeHom L M) (u : ι → L) :
    h (⨆ i, u i) = ⨆ i, h (u i) := by
  let := Fintype.ofFinite ι
  simpa [Finset.sup_eq_iSup] using map_finset_sup h Finset.univ u

public lemma Insert.grid {X Z : A.Bundle}
    {f : BoundedLatticeHom (Space P X) (Space P S)}
    {h : BoundedLatticeHom (Space P Z) (Space P S)}
    (I : Insert Y f h) (V : Panel (Space P Y) G)
    (a : ℝ) (g : ι → G) (leaf : ι → Space P X) :
    I.lift (Grid V a g leaf) = Grid V a g (f ∘ leaf) := by
  simp only [Grid, finite_sup, I.box, Function.comp_apply]

open Transfer

namespace Layout

variable (R : Layout P) {V : Panel (Space P Y) G} {H : Panel (Space P F) G}

lemma horizontal (H : Panel (Space P F) G) (a : ℝ) (g : ι → G)
    (leaf : ι → Space P S) (Y : A.Bundle) :
    R.right Y _ (Grid H a g leaf) =
      grid (R.rightPanel Y (R.leftPanel H S)) a g
        (fun i => R.right Y _ (R.right F S (leaf i))) := by
  simp only [Grid, finite_sup, R.box, map_inf]
  rfl

lemma vertical (V : Panel (Space P Y) G) (a : ℝ) (g : ι → G)
    (leaf : ι → Space P S) (F : A.Bundle) :
    (R.mid Y F S).lift (Grid V a g leaf) =
      grid (R.leftPanel V (F ⊗ᵦ S)) a g
        (fun i => R.right Y _ (R.right F S (leaf i))) := by
  rw [Insert.grid]
  simp only [Grid, R.box]
  rfl

/-- Horizontal transfer. -/
public theorem replace [Infinite G] (pos : 0 < F.rank)
    (hv : FromBundle V) (hh : FromBundle H) {D : Space P (Y ⊗ᵦ F)}
    (hd : Bridge (R.leftPanel V F) (R.rightPanel Y H) D)
    (g : ι → G) (g' : ι' → G) (leaf : ι → Space P S) (leaf' : ι' → Space P S)
    (K : Space P S) (hor : Grid H r g leaf ⊓ Grid H r g' leaf' ≤ R.right F S K) :
    gap (Grid V d g leaf ⊓ Grid V d g' leaf') (R.right Y S K) ≤
      (Y ⊗ᵦ S).rank * 1e-110 := by
  let I := R.mid Y F S
  have gap_mul (x y : Space P (Y ⊗ᵦ S)) :
      gap x y * F.rank = gap (I.lift x) (I.lift y) := by
    rw [gap_eq, gap_eq, ← map_inf, I.scale, I.scale, sub_mul]
  have k : I.lift (R.right Y S K) = R.right Y _ (R.right F S K) := by
    rw [R.right_eq Y S, I.box, ← R.right_eq]
  have len_total :
      (Y ⊗ᵦ S).rank * F.rank = total (Space P (Y ⊗ᵦ F ⊗ᵦ S)) := by
    rw [total_space, AC.Bundle.rank_tens, AC.Bundle.rank_tens, AC.Bundle.rank_tens,
      mul_right_comm, mul_assoc]
  apply le_of_mul_le_mul_right _ pos
  rw [gap_mul, map_inf, R.vertical, R.vertical, k, mul_right_comm _ (1e-110 : ℝ), len_total]
  apply Transfer.bound (R.extend hd S) (fun _ _ => R.stable_right hv _) _ _
    (fun _ => R.stable_right hv _) (fun _ => R.right_stable (R.stable_right hh _) _)
    (fun _ => R.stable_right hv _) (fun _ => R.right_stable (R.stable_right hh _) _)
    (R.stable_right hv _) (R.right_stable (R.stable_right hh _) _)
  rw [← R.horizontal, ← R.horizontal, ← map_inf]
  exact OrderHomClass.mono _ hor

end Layout
end OAI.NumberTheory.BSD.C14.Second

/-!
# Joining two large intersections via the common tape

At q, two grids (one after crossing) have large intersections in products
with a common test J. The grids are in separate spaces Y⊗X and Y⊗X',
so first extend each to the comparison space Y⊗(X⊗X').
The test has two versions: generic J specialized, and actual local
preimage (potentially larger). We have a size cap even on the latter.
The lower bounds for the two intersections, and an error bound for
the grids, yield the desired comparison for the product.
-/

namespace OAI.NumberTheory.BSD.C14.Second

variable {A : AC} [A.Tensor] {P : A.Point} {Y X X' S : A.Bundle}

@[expose] public def Hits (E : Space P (Y ⊗ᵦ X)) (J : Space P Y) (T : X.DCut) : Prop :=
  0.000998 * Y.rank * len T ≤ len (E ⊓ P.dbox Y X J (P.dspec X T))

namespace Layout

variable (R : Layout P)

include R

lemma insert_hit {f : BoundedLatticeHom (Space P X) (Space P S)}
    {g : BoundedLatticeHom (Space P X') (Space P S)}
    (I : Insert Y f g)
    {E : Space P (Y ⊗ᵦ X)} {J : Space P Y} {T : X.DCut} (h : Hits E J T)
    (T' : X'.DCut) {W : S.DCut} (l : len W = len T * len T')
    (w : P.dspec S W = f (P.dspec X T) ⊓ g (P.dspec X' T')) :
    Hits (I.lift E) J W := by
  unfold Hits
  rw [w, ← R.box_inf_right, ← I.box, ← inf_assoc, ← map_inf, R.right_eq, I.slice, l, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (DCut.len_nonneg T')

public lemma tail_hit {E : Space P (Y ⊗ᵦ X)} {J : Space P Y} {T : X.DCut}
    (h : Hits E J T) (T' : X'.DCut) :
    Hits ((R.tail Y X X').lift E) J (T ⊗ᵈ T') :=
  R.insert_hit _ h T' (R.len_tens ..) (by rw [R.spec, R.box])

public lemma mid_hit {E : Space P (Y ⊗ᵦ X')} {J : Space P Y} {T' : X'.DCut}
    (h : Hits E J T') (T : X.DCut) :
    Hits ((R.mid Y X X').lift E) J (T ⊗ᵈ T') :=
  R.insert_hit _ h T ((R.len_tens ..).trans (mul_comm ..)) (by rw [R.spec, R.box, inf_comm])

end Layout

lemma intersection_count {L : Type*} [RankLat L] {Z Z' : L} (h : Z ≤ Z') (E E' K : L) :
    len (E ⊓ Z) + len (E' ⊓ Z') ≤ len (Z ⊓ K) + gap (E ⊓ E') K + len Z' := by
  rw [← len_val]
  refine add_le_add ?_ (len_mono (sup_le (inf_le_right.trans h) inf_le_right))
  rw [inf_inf_inf_comm, inf_eq_left.mpr h]
  rw [← sub_le_iff_le_add']
  exact (sub_le_sub_left (len_mono (inf_le_inf inf_le_right le_rfl)) _).trans
    (gap_mono_left inf_le_left K)

/-- Counting and exact cancellation, given the two hits and a small error. -/
public theorem Layout.joint (R : Layout P)
    (pos : 0 < Y.rank)
    {J : Y.DCut} {J' : Space P Y} (hj : P.dspec Y J ≤ J') (cap : len J' ≤ 0.001002 * Y.rank)
    {W : S.DCut} (size : 1e-82 * S.rank ≤ len W)
    {E E' : Space P (Y ⊗ᵦ S)}
    (lo : Hits E (P.dspec Y J) W) (hi : Hits E' J' W)
    (K : Space P S)
    (err : gap (E ⊓ E') (R.right Y S K) ≤ (Y ⊗ᵦ S).rank * 1e-110) :
    0.98 * len W ≤ len (P.dspec S W ⊓ K) := by
  have h := (add_le_add lo hi).trans (intersection_count (R.box_mono hj le_rfl) E E'
    (R.right Y S K))
  rw [R.box_inf_right, R.len_left_spec, R.len_right_spec] at h
  rw [AC.Bundle.rank_tens] at err
  have lenJ : len J ≤ len J' := (P.len_dspec ..).symm.trans_le (len_mono hj)
  cash only [h, lenJ, err, size, pos, cap, DCut.len_nonneg W,
    DCut.len_nonneg (P.dspec S W ⊓ K)]

open Transfer
namespace Layout

/-- If two grids hit the same test at q, transfer gives the comparison. -/
public theorem compare (R : Layout P) {F : A.Bundle}
    (vpos : 0 < Y.rank) (hpos : 0 < F.rank)
    {J : Y.DCut} {J' : Space P Y}
    (hj : P.dspec Y J ≤ J') (cap : len J' ≤ 0.001002 * Y.rank)
    {T : X.DCut} {T' : X'.DCut}
    (size : 1e-41 * X.rank ≤ len T) (size' : 1e-41 * X'.rank ≤ len T')
    {G ι ι' : Type*} [Infinite G] [Finite ι] [Finite ι']
    {V : Panel (Space P Y) G} {H : Panel (Space P F) G}
    (hv : FromBundle V) (hh : FromBundle H)
    {D : Space P (Y ⊗ᵦ F)}
    (hd : Bridge (R.leftPanel V F) (R.rightPanel Y H) D)
    {g : ι → G} {g' : ι' → G} {leaf : ι → Space P X} {leaf' : ι' → Space P X'}
    (lo : Hits (Grid V d g leaf) (P.dspec Y J) T)
    (hi : Hits (Grid V d g' leaf') J' T')
    (K : Space P (X ⊗ᵦ X'))
    (hor : Grid H r g (R.left X X' ∘ leaf) ⊓ Grid H r g' (R.right X X' ∘ leaf') ≤
      R.right F (X ⊗ᵦ X') K) :
    0.98 * len (T ⊗ᵈ T') ≤ len (P.dspec (X ⊗ᵦ X') (T ⊗ᵈ T') ⊓ K) := by
  apply R.joint vpos hj cap _ (R.tail_hit lo T') (R.mid_hit hi T)
  · rw [Insert.grid, Insert.grid]
    exact R.replace hpos hv hh hd _ _ _ _ _ hor
  rw [R.len_tens, AC.Bundle.rank_tens]
  cash only [size, size', X.rank_nonneg, X'.rank_nonneg]

end Layout
end OAI.NumberTheory.BSD.C14.Second
