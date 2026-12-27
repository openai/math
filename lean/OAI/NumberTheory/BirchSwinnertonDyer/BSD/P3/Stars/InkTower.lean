module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Decor.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mix.Transfer

/-!
# The inked tower argument (stationary or moving)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

variable [LinearOrder ι] [Preadditive C] [FDel C] [HasFiniteBiproducts C]
variable {X : Subtype p ⥤ C} {A B : Sample p} {r k : ℤ}

structure Mission (X : Subtype p ⥤ C) (A B : Sample p) (r k : ℤ) where
  hab : ∃ b, Habitat b p
  x : FastPlacid X
  ℓ : ℝ
  bw : ι → ℝ
  d : Decor X
  hd : d.Detects
  insert : d.Insert ℓ bw
  weight : Weight
  size : k - r + 2 ≤ A.block.card

namespace Mission
variable (M : Mission X A B r k)

/-- One inked tower stage. -/
structure Stop where
  j : Join A B
  R : j.View X
  large : j.Large M.ℓ M.bw
  fits : M.weight.Fits j

variable {M}
namespace Stop
variable (S T U : M.Stop)

def tint : Tint (Decor.TestsObj X) S.R.diagram where
  app y := M.d.readInk (S.R.read y) (M.weight.val y)
  map f := M.d.good_res _ M.hab.choose_spec M.hd M.x _ (S.j.mono (leOfHom f)) (S.fits (leOfHom f))

/-- Restriction on join diagrams. -/
def step (h : S.j.Step T.j) : S.R.diagram ⟶ T.R.diagram :=
  S.R.compare T.R h.arrow

lemma step_app (h : S.j.Step T.j) (y) :
    (S.step T h).app y = (S.R.read y).res (T.R.read y) (h y) := rfl


lemma step_id : S.step S (fun _ => le_rfl) = 𝟙 _ :=
  NatTrans.ext (funext (fun y => (S.R.read y).res_id))

lemma good_step (h : S.j.Step T.j) : S.tint.Good T.tint (S.step T h) := by
  intro y
  refine M.d.good_res _ M.hab.choose_spec M.hd M.x _ (h y) ?_
  intro z _
  rw [S.j.root_eq T.j y,sub_self,sub_self]

variable (a : FaceIx B.block)

def profile : Rail.Profile (S.R.legs a)
    (S.tint.pull (Mix.rowFunctor A.block a)) where
  piece i := M.d.insertTint M.x.timed ((S.j.tape a).piece i) (M.weight.target a)
  overlap i := M.d.insertTint M.x.timed ((S.j.tape a).overlap i) (M.weight.target a)
  left i s := M.d.good_map_fast M.x.timed (((S.j.tape a).rail.left i).app s) rfl
  right i s := M.d.good_map_fast M.x.timed (((S.j.tape a).rail.right i).app s) rfl
  induce s := by
    change M.d.readInk (S.R.read _) (M.weight.val (Mix.row _ a s)) =
      M.d.readInk (S.R.onRow a s) (M.weight.target a)
    rw [Weight.val_row]
    exact (M.d.readInk_adjust _ (S.j.art_row a s)).symm
  core s := S.R.core a s


omit [LinearOrder ι] [Preadditive C] [FDel C] [HasFiniteBiproducts C] in
lemma square_map {a b c d : Subtype p} (f : a ⟶ b) (g : b ⟶ d) (h : a ⟶ c) (i : c ⟶ d) :
    X.map f ≫ X.map g = X.map h ≫ X.map i := by rw [← X.map_comp, ← X.map_comp]; rfl

def link (h : S.j.Step T.j)
    (g : ∀ s, M.d.Bridge ((S.j.tape a).thread s) ((T.j.tape a).thread s)) :
    Rail.Link (S.profile a) (T.profile a)
      (Functor.whiskerLeft (Mix.rowFunctor _ a) (S.step T h)) where
  len := (g ⟨∅,Finset.empty_subset _⟩).len
  piece i := {
    app := fun s => X.map (homOfLE ((g s).piece i))
    naturality := fun _ _ _ => square_map _ _ _ _
  }
  overlap i := {
    app := fun s => X.map (homOfLE ((g s).overlap i))
    naturality := fun _ _ _ => square_map _ _ _ _
  }
  left i := NatTrans.ext (funext (fun _ => square_map _ _ _ _))
  right i := NatTrans.ext (funext (fun _ => square_map _ _ _ _))
  good i s := M.d.good_map_fast M.x.timed (homOfLE ((g s).piece i)) rfl
  solve s i := (g s).solve _ _
  square i := by
    ext s
    have l := h (Mix.row _ a s)
    have e := (S.R.onRow a s).res_piecewise (T.R.onRow a s)
      ((S.j.art_row a s).ge.trans (l.trans (T.j.art_row a s).le))
      i _ (homOfLE ((g s).piece i))
    unfold Join.View.onRow at e
    erw [Reading.adjust_res (k:=l.trans (T.j.art_row a s).le),
      Reading.res_adjust (k:=l)] at e
    exact e.symm

lemma row (h : S.j.Step T.j)
    (g : ∀ s, M.d.Bridge ((S.j.tape a).thread s) ((T.j.tape a).thread s)) :
    (cubeFr (A.block \ a.val)).Null (k+1-r-a.val.card)
      (S.tint.pull (Mix.rowFunctor _ a)) (T.tint.pull (Mix.rowFunctor _ a))
      (Functor.whiskerLeft (Mix.rowFunctor _ a) (S.step T h)) := by
  have size : k+1-r-a.val.card < (A.block \ a.val).card := by
    have := M.size
    have := Finset.card_le_card_sdiff_add_card (s:=A.block) (t:=a.val)
    omega
  exact (S.link T a h g).null _
    (fun i => M.d.insert_contraction M.insert M.x.timed _ ((S.large a).piece i) _ size)
    (fun i => M.d.insert_contraction M.insert M.x.timed _ ((S.large a).overlap i) _ size)

def gate : CochainComplex C ℤ :=
  ((simplex A.block).offset r).cochain (Mix.sourceDiag S.R.diagram)

def proj : S.R.cochain r ⟶ S.gate :=
  ((Mix.sourceMap _ _).offset r).res S.R.diagram

def iso : S.gate ≅ (A.cochain r).obj X :=
  ((simplex A.block).offset r).cochainFunctor.mapIso S.R.sourceIso

lemma source_eq : S.R.source r = S.proj ≫ S.iso.hom := rfl

lemma isIso_source
    (g : ∀ a s, M.d.Bridge ((S.j.tape a).thread s) ((S.j.tape a).thread s)) :
    IsIso ((HPartial.of k).map (S.R.source r)) := by
  rw [S.source_eq, Functor.map_comp]
  have z : IsIso ((HPartial.of k).map S.proj) := Mix.isIso_source r k S.tint (fun a => by
    have e := S.row S a (fun _ => le_rfl) (g a)
    rw [S.step_id] at e
    exact (Cell.null_id_iff _).mp e)
  infer_instance

def gatePal : SharedCat.Palette (Decor.TestsObj X) S.gate :=
  ((simplex A.block).offset r).palette (S.tint.pull (Mix.sourceMap _ _).functor)

def pal : SharedCat.Palette (Decor.TestsObj X) (S.R.cochain r) :=
  ((Mix.cell _ _).offset r).palette S.tint

lemma enter (n : ℤ) (s : FaceIx A.block) :
    Color.Good (M.d.ink (M.weight.source s) _) (S.gatePal.app n)
      (A.inject r X n s ≫ S.iso.inv.f n) := by
  change Color.Good _ _ ( ((simplex A.block).offset r).ι (A.stars ⋙ X) n s ≫
    (((simplex A.block).offset r).cochainMap S.R.sourceIso.inv).f n)
  rw [Cell.ι_cochainMap, ← M.weight.val_source B.block]
  exact (M.d.good_pure_inv (S.R.read _) (S.j.art_source s)).comp
    (((simplex A.block).offset r).good_ι (S.tint.pull (Mix.sourceMap _ _).functor) n s)

lemma leave (n : ℤ) (a : FaceIx B.block) :
    Color.Good (S.pal.app n) (M.d.ink (M.weight.target a) _)
      ((S.R.target r).f n ≫ B.π r X n a) := by
  erw [Join.View.target, Sample.π, Cell.FaceMap.resWith_π,
    ← M.weight.val_target A.block]
  exact (((Mix.cell _ _).offset r).good_π S.tint n (Mix.target _ _ a)).comp
    (M.d.good_pure (S.R.read _) (S.j.art_target a))

lemma step_comp (h : S.j.Step T.j) (l : T.j.Step U.j) :
    S.step T h ≫ T.step U l = S.step U (fun y => (h y).trans (l y)) :=
  NatTrans.ext (funext (fun y => (S.R.read y).res_comp _ _ (h y) (l y)))

def gateMove (h : S.j.Step T.j) : S.gate ⟶ T.gate :=
  ((simplex A.block).offset r).cochainMap
    (Functor.whiskerLeft (Mix.sourceMap _ _).functor (S.step T h))

lemma gateMove_hom (h : S.j.Step T.j) :
    S.gateMove T h ≫ T.iso.hom = S.iso.hom := by
  have e : Functor.whiskerLeft (Mix.sourceMap _ _).functor (S.step T h) ≫
      T.R.sourceIso.hom = S.R.sourceIso.hom :=
    NatTrans.ext (funext (fun s =>
      (S.R.read _).res_proj _ (h _) _
        ((Thread.le_const ..).mp (T.j.art_source s).le)))
  have g := congrArg ((simplex A.block).offset r).cochainFunctor.map e
  erw [Functor.map_comp] at g
  exact g

/-- An inked move. -/
structure Move : Prop where
  step : S.j.Step T.j
  bridge a s : M.d.Bridge ((S.j.tape a).thread s) ((T.j.tape a).thread s)

end Stop

abbrev steps (B : Sample p) := Nat.card (FaceIx B.block)

variable {N : ℕ} (S : ℕ → M.Stop)

lemma tower_gate (hN : N = steps B) (h : ∀ i < N, (S i).Move (S (i+1))) :
    ∃ f : PMor k (S 0).gate ((S N).R.cochain r),
      f.Good (S 0).gatePal (S N).pal ∧
      f.comp (PMor.ofHom k ((S N).R.source r)) = PMor.ofHom k (S 0).iso.hom := by
  have hs i (l : i ≤ N) : (S 0).j.Step (S i).j := by
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih => exact fun y => (ih (by omega) y).trans ((h i l).step y)
  let v i := if hi : i < N then (S i).step _ (h i hi).step else 0
  let w i := if l : i ≤ N then (S 0).step _ (hs i l) else 0
  have w0 : w 0 = 𝟙 _ := by
    unfold w
    rw [_root_.dite_eq_left (Nat.zero_le _),Stop.step_id]
  have ws i (l : i < N) : w (i+1) = w i ≫ v i := by
    unfold w v
    rw [_root_.dite_eq_left (show i+1 ≤ N from l),_root_.dite_eq_left l.le,_root_.dite_eq_left l, Stop.step_comp]
  have good i (l : i < N) : (S i).tint.Good (S (i+1)).tint (v i) := by
    unfold v
    rw [_root_.dite_eq_left l]
    exact (S i).good_step _ (h i l).step
  have z := Mix.peels_source r k hN (fun i => (S i).R.diagram)
    (fun i => (S i).tint) v w w0 ws good (fun i l a => by
      unfold v
      rw [_root_.dite_eq_left l]
      exact (S i).row _ a _ ((h i l).bridge a))
  unfold w at z
  rw [_root_.dite_eq_left (le_refl N)] at z
  obtain ⟨f,g,_,e⟩ := z
  let F : PMor k (S 0).gate ((S N).R.cochain r) := f
  change F.comp (PMor.ofHom k (S N).proj) =
    PMor.ofHom k ((S 0).gateMove _ (hs N le_rfl)) at e
  refine ⟨F,g,?_⟩
  rw [Stop.source_eq, PMor.ofHom_comp, ← PMor.comp_assoc,
    e, ← PMor.ofHom_comp, Stop.gateMove_hom]

end Mission

/-- A partial homotopy class presented as source-section followed by
target in a view. -/
def Join.View.Via {j : Join A B} (R : j.View X)
    (g : PMor k ((A.cochain r).obj X) ((B.cochain r).obj X)) : Prop :=
  ∃ f : (HPartial.of k).obj ((A.cochain r).obj X) ⟶ (HPartial.of k).obj (R.cochain r),
    f ≫ (HPartial.of k).map (R.source r) = 𝟙 _ ∧
    g.classOf = f ≫ (HPartial.of k).map (R.target r)

def EntriesDelayed (g : PMor k ((A.cochain r).obj X) ((B.cochain r).obj X))
    (D : ℝ) : Prop :=
  ∀ n s a, Del D (A.inject r X n s ≫ g.f n ≫ B.π r X n a)

namespace Mission

variable {M : Mission X A B r k} {N : ℕ} (S : ℕ → M.Stop)

/-- An inked tower of the right length gives a good representative via its
last stage, with the delay gap at entries. -/
lemma tower (hN : N = steps B) (h : ∀ i < N, (S i).Move (S (i+1)))
    {D} (gap : M.weight.Gap A.block B.block D) :
    ∃ g : PMor k ((A.cochain r).obj X) ((B.cochain r).obj X),
      (S N).R.Via g ∧ EntriesDelayed g D ∧ M.d.Marked g := by
  obtain ⟨F,good,e⟩ := tower_gate S hN h
  let f := (PMor.ofHom k (S 0).iso.inv).comp F
  let g := f.comp (PMor.ofHom k ((S N).R.target r))
  have entry (n) (s : FaceIx A.block) (a : FaceIx B.block) :
      let z := A.inject r X n s ≫ g.f n ≫ B.π r X n a
      z ∈ M.d.mark (A.stars.obj s) (B.stars.obj a) ∧
        Del (M.weight.target a - M.weight.source s) z := by
    apply M.d.good_ink.mp
    unfold g f
    rw [PMor.comp_f, PMor.comp_f, PMor.ofHom_f, PMor.ofHom_f,
      Category.assoc, Category.assoc, ← Category.assoc (A.inject r X n s)]
    exact ((S 0).enter n s).comp ((good n).comp ((S N).leave n a))
  refine ⟨g,⟨f.classOf,?_,?_⟩,
    fun n s a => (entry n s a).2.mono (gap s a),
    (M.d.marked_iff _).mpr (fun n s _ a _ => (entry n s a).1)⟩
  · have z : f.comp (PMor.ofHom k ((S N).R.source r)) = PMor.ofHom k (𝟙 _) := by
      unfold f
      rw [PMor.comp_assoc,e,← PMor.ofHom_comp, Iso.inv_hom_id]
    simpa using congrArg PMor.classOf z
  · simp [g]

end Mission

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
