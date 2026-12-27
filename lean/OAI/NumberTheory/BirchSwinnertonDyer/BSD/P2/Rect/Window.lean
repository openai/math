module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Multi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Here
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Window

/-!
# Looking in a finite window of axes

Box diagrams for fixed seam tuple, also functorial in seam increases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log

attribute [local instance 2000] Preorder.smallCategory


/-- A two-parameter restriction of a preorder diagram. -/
@[instance_reducible] def grid {S X T C : Type*}
    [Preorder S] [Preorder X] [Preorder T] [Category* C]
    (V : Net T C) (key : S → X → T)
    (h : ∀ {s s' x x'}, s ≤ s' → x ≤ x' → key s x ≤ key s' x') :
    S ⥤ Net X C where
  obj s :=
    (show Monotone (key s) from fun _ _ => h le_rfl).functor ⋙ V
  map f := {
    app _ := V.go (h f.le le_rfl)
    naturality _ _ g := (V.go_go (h le_rfl g.le) _).trans
      (V.go_go (h f.le le_rfl) (h le_rfl g.le)).symm }
  map_id _ := NatTrans.ext <| funext fun _ => V.go_refl _
  map_comp f g := NatTrans.ext <| funext fun _ => (V.go_go (h f.le le_rfl) (h g.le le_rfl)).symm

variable {A P S R : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S]
  [Controls P] [Controls S] [ControlsFlip S]
  [Ring R] {r : P} {L : Plot R} {M : Support A R}
variable {d : Stage} {I : Type} [Finite I]

abbrev winKey (r : P) (k : I ↪ A) (s : SeamTuple I S) (x : I → P) : Twist A P S :=
  Twist.inflate r k ⟨x,s⟩

theorem winKey_mono {A P S : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S]
    [Controls P] [Controls S] [ControlsFlip S] {r : P} {I : Type} [Finite I]
    (k : I ↪ A) {s t : SeamTuple I S} {x y : I → P}
    (u : s ≤ t) (v : x ≤ y) : winKey r k s x ≤ winKey r k t y := by
  exact Twist.inflate_mono _ _ ⟨v,u⟩

theorem winKey_on {A P S : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S]
    [Controls P] [Controls S] [ControlsFlip S] {r : P} {d : Stage} {I : Type} [Finite I]
    (k : I ↪ A) {s : SeamTuple I S} (hs : d.Ok s) (x : I → P) :
    (d.layout A S r).On (Set.range k) (winKey r k s x) := by
  have h := Twist.live_inflate_subset r k (⟨x,s⟩ : Twist I P S)
  refine ⟨Stage.good_iff.mpr ⟨(Set.finite_range k).subset h,?_⟩,h⟩
  rw [winKey,Twist.seam_inflate]
  exact hs.extend k

/-- The RAW diagram in a finite window. -/
@[instance_reducible]
def rawWin (d : Stage) (W : ScalarCore (d.layout A S r) L M) (k : I ↪ A) :
    d.Rows I S ⥤ Net (I → P) (Raw R) :=
  grid W.rawDiagram (fun s x => ⟨_,(winKey_on k s.2 x).good⟩)
    (fun u v => show winKey _ _ _ _ ≤ _ from winKey_mono k u v)

/-- Supported version. -/
@[instance_reducible]
def hereWin (d : Stage) (W : ScalarCore (d.layout A S r) L M) (k : I ↪ A) :
    d.Rows I S ⥤ Net (I → P) (RawOver (M (Set.range k))) :=
  grid (W.localDiagram _) (fun s x => ⟨_,winKey_on k s.2 x⟩)
    (fun u v => show winKey _ _ _ _ ≤ _ from winKey_mono k u v)

variable {ι : Type} {u : ι → ℝ}

/-- Pointwise evaluation on axes. -/
def atPole (j : ι) (x : I → Ctrl u P) : I → P := fun i => x i j

def atSeam (j : ι) (s : SeamTuple I (Ctrl u S)) : SeamTuple I S where
  atPair i k := s i k j
  diagonal i := congrArg (fun p => p.val j) (s.diagonal i)
  symm i k := congrArg (fun p => p.val j) (s.symm i k)

theorem Stage.ok_ctrl {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [Nulls S] [Controls S] [ControlsFlip S] {d : Stage} {I : Type} [Finite I]
    {ι : Type} {u : ι → ℝ}
    {s : SeamTuple I (Ctrl u S)} : d.Ok s ↔ ∀ j, d.Ok (atSeam j s) := by
  simp only [ok_iff,allows_ctrl]
  exact ⟨fun h j i k => h i k j, fun h i k j => h j i k⟩

variable {b : Budget ι}

theorem winKey_fits {A P S : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S]
    [Controls P] [Controls S] [ControlsFlip S] {r : P} {d : Stage} {I : Type} [Finite I]
    {ι : Type} {b : Budget ι}
    (k : ι → (I ↪ A)) {s : SeamTuple I (Ctrl b.u S)} (hs : d.Ok s)
    (x : I → Ctrl b.u P) :
    (d.layout A S r).Fits b (fun j => Set.range (k j))
      (fun j => winKey r (k j) (atSeam j s) (atPole j x)) := by
  have h := Twist.fits_local (b := b) k r (⟨x,s⟩ : Twist I _ _)
  refine ⟨Stage.fam_iff.mpr ⟨h.fam,fun j => ?_⟩,h.span⟩
  rw [winKey,Twist.seam_inflate]
  exact (Stage.ok_ctrl.mp hs j).extend _

/-- VP version for controlled twists. -/
@[instance_reducible]
def vpWin (d : Stage) (W : ScalarCore (d.layout A S r) L M) (b : Budget ι) (k : ι → I ↪ A) :
    d.Rows I (Ctrl b.u S) ⥤ Net (I → Ctrl b.u P) (VP L b (fun j => M (Set.range (k j)))) :=
  grid (W.diagram b _) (fun s x => ⟨_,winKey_fits k s.2 x⟩)
    (fun u v j => winKey_mono _ (fun i k => u i k j) (fun i => v i j))

/-- Rectangle window. -/
abbrev rawRect (W : ScalarCore (RectLayout A S r) L M) (k : I ↪ A) :=
  (rawWin .rect W k).obj ⟨0,rfl⟩

abbrev vpRect (W : ScalarCore (RectLayout A S r) L M) (b : Budget ι) (k : ι → I ↪ A) :=
  (vpWin .rect W b k).obj ⟨0,rfl⟩

variable [ControlsLattice P] [Mass P ℝ] [ControlsMass P]
variable [Mass S ℝ] [ControlsMass S]

/-- Binary splitting condition, also on families. The family version
entails the pointwise one (at a singleton index type). -/
structure WindowLaw (d : Stage) (W : ScalarCore (d.layout A S r) L M) : Prop where
  vp {I : Type} [Finite I] {ι : Type} (b : Budget ι) (k : ι → I ↪ A)
    (s : d.Rows I (Ctrl b.u S)) : BoxLaw s.val.offset ((vpWin d W b k).obj s)

/-- Input binary splitting condition, rectangle case only. -/
def RectLaw (W : ScalarCore (RectLayout A S r) L M) : Prop :=
  ∀ {I : Type} [Finite I] {ι : Type} (b : Budget ι) (k : ι → I ↪ A),
    BoxLaw 0 (vpRect W b k)

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
