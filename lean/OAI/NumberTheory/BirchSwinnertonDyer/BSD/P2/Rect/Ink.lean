module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Aperture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ErrorRate

/-!
More controlled windows. Like `Aperture`, but we implement offsets
pointwise, so that canonical slot representatives compute definitionally
on evaluation, reparameterizing, etc. Used in the reconstruction operators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc SharedCat
attribute [local instance 2000] Preorder.smallCategory

open Stage _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d e : Stage}


abbrev Pv (b : Budget ι) := Ctrl b.u Pole
abbrev Wv (b : Budget ι) := Ctrl b.u ℝ
abbrev Sv (I : Type) (b : Budget ι) := SeamTuple I (Ctrl b.u Seam)

/-- Offset, pointwise. -/
def rent (s : Sv I b) (i : I) : Wv b :=
  ⟨fun j => (atSeam j s).offset i, by
    simp only [← offset_at]; exact (s.offset i).controlled⟩

theorem rent_eq (s : Sv I b) : rent s = s.offset :=
  funext fun i => Ctrl.ext (funext fun j => (offset_at s j i).symm)

theorem rent_at (s : Sv I b) (j) (i) : rent s i j = (atSeam j s).offset i := rfl

theorem rent_sub (s t : Sv I b) : rent (s-t) = rent s - rent t := by simp [rent_eq]

/-- Widths, pointwise. -/
def widths (s : Sv I b) (B : I → Pv b) (i : I) : Wv b :=
  mass (B i) + rent s i

theorem widths_at (s : Sv I b) (B : I → Pv b) (j i) :
    widths s B i j = mass (atPole j B i) + (atSeam j s).offset i := rfl

theorem widths_sub (s t : Sv I b) (B : I → Pv b) :
    widths s B - rent (s - t) = widths t B := by
  funext i; simp only [rent_sub,widths,Pi.sub_apply]; abel

def atArc (j : ι) : (I → Arc (Pv b)) →o (I → Arc Pole) :=
  axisMap (fun _ => arcs (look j).toOrderHom)

theorem atPole_mono {I ι : Type} [Finite I] {b : Budget ι} (j : ι) :
    Monotone (atPole (I := I) (P := Pole) (u := b.u) j) :=
  fun _ _ h i => h i j

abbrev pane (X : ScalarCore (d.page A r) L M) (k : ι → I ↪ A) (s : d.RowV I b) :=
  (vpWin d X b k).obj s

abbrev point (X : ScalarCore (d.page A r) L M) (k : ι → I ↪ A) (s : d.RowV I b) (j : ι) :=
  (rawWin d X (k j)).obj (rowAt j s)

namespace WindowLaw

variable {X : ScalarCore (d.page A r) L M}
variable (H : WindowLaw d X) (k : ι → I ↪ A)

include H in theorem pane_box (s : d.RowV I b) :
    BoxLaw (rent s.val) (pane X k s) := by
  rw [rent_eq]; exact H.vp b k s

@[instance_reducible] def pen (b : Budget ι) (k : ι → I ↪ A) :
    d.RowV I b ⥤ Net (I → Arc (Pv b)) (VP L b (fun j => M (Set.range (k j)))) :=
  prolongFamily (vpWin d X b k) (H.pane_box k) (fun _ _ => coptic.zoom _)

theorem pen_bay {s t : d.RowV I b} (h : s ≤ t) :
    Bay (fun i => coptic.zoom (rent s.val i)) (fun i => coptic.zoom (rent t.val i))
      ((H.pen b k).go h) ((vpWin d X b k).go h) :=
  (H.pane_box k s).bay (H.pane_box k t) _ _ _

abbrev ink (s : d.RowV I b) := (H.pen b k).obj s
abbrev dot (s : d.RowV I b) (j : ι) := (H.arc (k j)).obj (rowAt j s)

variable (s : d.RowV I b)
theorem ink_arc : ArcLaw (rent s.val) (H.ink k s) := (H.pen_bay k (le_refl s)).left
theorem ink_secs : secsNet (H.ink k s) = pane X k s := (H.pen_bay k (le_refl s)).secs.src

theorem ink_go {B D : I → Pv b} (h : B ≤ D) :
    (H.ink k s).go (sections_mono h) = (pane X k s).go h :=
  (Same.of_functor_eq (H.ink_secs k s) h).eq

theorem dot_arc (j) : ArcLaw (atSeam j s.val).offset (H.dot k s j) :=
  (H.bay _ (le_refl (rowAt j s))).left
theorem dot_secs (j) : secsNet (H.dot k s j) = point X k s j :=
  (H.bay _ (le_refl (rowAt j s))).secs.src

theorem eval_ink (j) :
    H.ink k s ⋙ VP.eval j = (atArc j).monotone.functor ⋙ H.dot k s j :=
  (((H.pen_bay k (le_refl s)).post (VP.eval j)).unique
    ((H.bay (k j) (le_refl (rowAt j s))).pull
      (fun _ => look_align rfl) (fun _ => look_align rfl)
      (fun _ => look_follows rfl) (fun _ => look_follows rfl))).src

theorem eval_same {x y} (h : x ≤ y) (j) :
    Same (((H.ink k s).go h).raw j) ((H.dot k s j).go ((atArc j).monotone h)) :=
  Same.of_functor_eq (H.eval_ink k s j) h

end WindowLaw

/-- Change budget while retaining hard controls. -/
structure LensChange {κ : Type} (b : Budget ι) (c : Budget κ) where
  index : κ → ι
  le : (b.comp index).Le c
  lin : Lin c.u (b.u ∘ index)

namespace LensChange

variable {κ : Type} {c : Budget κ}

def reindex (b : Budget ι) (f : κ → ι) : LensChange b (b.comp f) :=
  ⟨f,.refl _,Lin.refl _⟩

def bump (b : Budget ι) : LensChange b b.bump :=
  ⟨Prod.fst,b.le_bump,(Lin.refl _).of_le' (by
    rintro ⟨i,n⟩
    change |b.u i| ≤ b.bump.u (i,n)
    rw [abs_of_nonneg (b.u_pos i).le,b.bump_u]
    exact le_add_of_nonneg_right (mul_nonneg (scale_pos _).le (Nat.cast_nonneg _)))⟩

variable (g : LensChange b c)

abbrev vp {S : ι → Subring R} := VP.reparam (L := L) (S := S) _ g.le
abbrev key (k : ι → I ↪ A) := fun j => k (g.index j)

def pole : Pv b →o Pv c := ⟨Ctrl.reindex _ g.lin,fun _ _ h j => h (g.index j)⟩
def wid : Wv b →+o Wv c := ⟨Ctrl.reindex _ g.lin,fun _ _ h j => h (g.index j)⟩

def box : (I → Pv b) →o (I → Pv c) := axisMap (fun _ => g.pole)
def arc : (I → Arc (Pv b)) →o (I → Arc (Pv c)) := axisMap (fun _ => arcs g.pole)
def seam : Sv I b →o Sv I c := ⟨fun s => s.reindex _ g.lin,fun _ _ h i j l => h i j (g.index l)⟩

def row : d.RowV I b →o d.RowV I c :=
  ⟨fun s => ⟨g.seam s.val, Stage.ok_ctrl.mpr fun j =>
    Stage.ok_ctrl.mp s.property (g.index j)⟩, fun _ _ h => g.seam.monotone h⟩

theorem box_nonneg {I ι : Type} [Finite I] {b : Budget ι} {κ : Type} {c : Budget κ}
    (g : LensChange b c) {a : I → Pv b} (ha : 0 ≤ a) : 0 ≤ g.box a :=
  g.box.monotone ha

theorem tile {x y z w : Pv b} (t : Tile x y z w) :
    Tile (g.pole x) (g.pole y) (g.pole z) (g.pole w) :=
  ⟨congrArg g.pole t.inf_eq,congrArg g.pole t.sup_eq⟩

theorem align (w : Wv b) : Align w (g.wid w) g.pole g.wid :=
  ⟨g.tile,fun _ => rfl,fun _ => rfl⟩

theorem follows (w : Wv b) :
    (coptic.zoom w).Follows (coptic.zoom (g.wid w)) g.pole := by
  constructor <;> intros <;> rfl

theorem rent_eq (s : Sv I b) (i) : g.wid (rent s i) = rent (g.seam s) i := rfl

theorem map_pen {X : ScalarCore (d.page A r) L M} (H : WindowLaw d X) (k : ι → I ↪ A)
    {s t : d.RowV I b} (h : s ≤ t) :
    Same (Functor.whiskerRight ((H.pen b k).go h) g.vp)
      (pullNat ((H.pen c (g.key k)).go (g.row.monotone h)) fun _ => arcs g.pole) := by
  apply ((H.pen_bay k h).post g.vp).unique
  exact (H.pen_bay (g.key k) (g.row.monotone h)).pull
    (fun _ => g.align _) (fun _ => g.align _) (fun _ => g.follows _) (fun _ => g.follows _)

end LensChange

namespace WindowLaw

variable {X : ScalarCore (d.page A r) L M} (H : WindowLaw d X) (k : ι → I ↪ A)

/-- Elementary length tool: properties on the point diagram
also hold on the point arc diagram restricted to sections. -/
theorem dot_restrict (s : d.RowV I b) (j)
    {T : Type*} [Category* T] (L' : Raw R ⥤ T) :
    secsNet (H.dot k s j ⋙ L') = point X k s j ⋙ L' :=
  congrArg (· ⋙ L') (H.dot_secs k s j)

theorem obs_change {κ : Type} {c : Budget κ} (g : LensChange b c)
    {s t : d.RowV I b} (h : s ≤ t) (B) :
    g.vp.map (((H.pen b k).go h).app (obsAll B)) =
      ((H.pen c (g.key k)).go (g.row.monotone h)).app (obsAll (g.box B)) :=
  ((g.map_pen H k h).component (obsAll B)).eq

end WindowLaw

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
