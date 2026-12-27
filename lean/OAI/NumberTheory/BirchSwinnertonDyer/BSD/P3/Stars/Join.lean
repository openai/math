module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Maps


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

/-- A string of insertions at a fixed base star. -/
structure Tape (A : Subtype p) (J : Finset ι) where
  len : ℕ
  w : Fin (len+1) → ι → G → Window
  v : Fin len → ι → G → Window
  disjoint : Disjoint A.val.face J
  good_piece i s : s ⊆ J → p (A.val.put (w i) s)
  good_overlap i s : s ⊆ J → p (A.val.put (v i) s)
  left (i : Fin len) s : s ⊆ J → A.val.put (w i.castSucc) s ≤ A.val.put (v i) s
  right (i : Fin len) s : s ⊆ J → A.val.put (w i.succ) s ≤ A.val.put (v i) s
  inter (i : Fin len) s : s ⊆ J →
    (A.val.put (w i.castSucc) s).mask ∩ (A.val.put (w i.succ) s).mask ⊆
      (A.val.put (v i) s).mask
  consecutive ⦃i j k⦄ (h : i ≤ j) (l : j ≤ k) s : s ⊆ J →
    (A.val.put (w i) s).mask ∩ (A.val.put (w k) s).mask ⊆ (A.val.put (w j) s).mask

namespace Tape

variable {A : Subtype p} {J : Finset ι} (t : Tape A J)

def piece (i : Fin (t.len+1)) : Insertion p J :=
  ⟨A.val,t.w i,t.disjoint,t.good_piece i⟩

def overlap (i : Fin t.len) : Insertion p J :=
  ⟨A.val,t.v i,t.disjoint,t.good_overlap i⟩

def rail : Rail t.len (Subsets J ⥤ Subtype p) where
  piece i := (t.piece i).stars
  overlap i := (t.overlap i).stars
  left i := { app := fun s => homOfLE (t.left i _ s.property) }
  right i := { app := fun s => homOfLE (t.right i _ s.property) }

/-- The rail after applying a system. -/
def eval (X : Subtype p ⥤ C) : Rail t.len (Subsets J ⥤ C) :=
  t.rail.post ((Functor.whiskeringRight ..).obj X)

def thread (s : Subsets J) : Thread p where
  len := t.len
  rail := t.rail.app s
  weave :=
    { face := (A.val.put (t.w 0) s.val).face
      root := A.val.root
      piece_face := fun _ => rfl
      piece_root := fun _ => rfl
      overlap_face := fun _ => rfl
      overlap_root := fun _ => rfl
      inter := fun i => t.inter i _ s.property
      consecutive := fun _ _ _ h k => t.consecutive h k _ s.property }

lemma thread_face [DecidableEq ι] (s) : (t.thread s).face = A.val.face ∪ s.val :=
  A.val.put_face (t.w 0) _

@[simp] lemma thread_root (s) : (t.thread s).root = A.val.root := rfl

lemma thread_empty :
    t.thread ⟨∅,Finset.empty_subset _⟩ = Thread.const t.len A := rfl

lemma mono : Monotone t.thread :=
  fun _ _ h => Thread.le_direct fun i => ⟨i, leOfHom ((t.rail.piece i).map (homOfLE h))⟩

structure Large (ℓ : ℝ) (bw : ι → ℝ) : Prop where
  piece i : (t.piece i).Large ℓ bw
  overlap i : (t.overlap i).Large ℓ bw

def relax (h : p ≤ q) : Tape (p:=q) ⟨A.val,h _ A.property⟩ J :=
  { t with
    good_piece := fun i s l => h _ (t.good_piece i s l)
    good_overlap := fun i s l => h _ (t.good_overlap i s l) }

lemma relax_thread (h : p ≤ q) (s) :
    (t.relax h).thread s = (t.thread s).relax h := rfl

end Tape

variable [LinearOrder ι]

/-- Geometric data of a deleted join of two samples,
the rows (target part fixed) given by tapes. -/
structure Join (A B : Sample p) where
  tape (a : FaceIx B.block) : Tape (B.stars.obj a) (A.block \ a.val)
  art : Mix A.block B.block → Thread p
  art_source s : art (Mix.source _ _ s) = Thread.const 0 (A.stars.obj s)
  art_row a s : art (Mix.row _ a s) = (tape a).thread s
  mono : Monotone art

namespace Join

variable {A B A' B' : Sample p} (j : Join A B)

def Large (ℓ : ℝ) (bw : ι → ℝ) : Prop :=
  ∀ a, (j.tape a).Large ℓ bw

lemma art_target (a) :
    j.art (Mix.target _ _ a) = Thread.const (j.tape a).len (B.stars.obj a) := by
  rw [← Mix.row_empty,j.art_row]
  rfl

@[elab_as_elim]
lemma casesMix {J K : Finset ι} {P : Mix J K → Prop} (x : Mix J K)
    (source : ∀ s, P (Mix.source _ _ s))
    (row : ∀ a s, P (Mix.row _ a s)) : P x := by
  rcases x.tgt.eq_empty_or_nonempty with h|h
  · obtain ⟨s,rfl⟩ := Mix.mem_range_source.mpr h
    exact source s
  · let a : FaceIx K := ⟨x.tgt,x.tgt_sub,h⟩
    obtain ⟨s,e⟩ := (Mix.mem_range_row (x:=x) _ a).mpr rfl
    exact e ▸ row a s

lemma face (x) : (j.art x).face = x.label := by
  induction x using casesMix with
  | source s =>
    rw [j.art_source]
    exact A.test.val.face s
  | row a s =>
    have h : (B.stars.obj a).val.face = a.val := B.test.val.face a
    rw [j.art_row,Tape.thread_face,Mix.row_label,h,Finset.union_comm]

def relax (h : p ≤ q) : Join (A.relax h) (B.relax h) where
  tape a := (j.tape a).relax h
  art x := (j.art x).relax h
  art_source s := congrArg (Thread.relax · h) (j.art_source s)
  art_row a s := congrArg (Thread.relax · h) (j.art_row a s)
  mono _ _ l := (Thread.relax_le h).mpr (j.mono l)

/-- Restriction. -/
structure Arrow (j' : Join A' B') : Prop where
  source : Sample.Arrow A A'
  target : Sample.Arrow B B'
  le (x) : j.art (Mix.incl source.sub target.sub x) ≤ j'.art x

abbrev Arrow.incl {j : Join A B} {j'} (h : Arrow (A':=A') (B':=B') j j') :=
  Mix.incl h.source.sub h.target.sub

lemma refl : Arrow j j :=
  ⟨Sample.arrow le_rfl,Sample.arrow le_rfl,fun _ => le_rfl⟩

/-- A sample dominating the join via the fold. -/
structure Fold (D : Sample p) : Prop where
  source : Sample.Arrow D A
  target : Sample.Arrow D B
  le (x) : Thread.const 0 (D.stars.obj (Mix.fold source.sub target.sub x)) ≤ j.art x

variable {X Y : Subtype p ⥤ C}

/-- A reading on each mixed face. -/
structure View (X : Subtype p ⥤ C) where
  read x : Reading X (j.art x)

namespace View

variable {j} (R : j.View X)

/-- Coefficient diagram. -/
def diagram : Mix A.block B.block ⥤ C :=
  Reading.diagram j.mono R.read

section row
variable (a : FaceIx B.block)

/-- Reading on actual row thread, same object. -/
def onRow (s) : Reading X ((j.tape a).thread s) :=
  (R.read _).adjust (j.art_row a s)

/-- Projections to the pieces of a row. -/
def legs : ((j.tape a).eval X).Legs (Mix.rowDiag R.diagram a) where
  π i :=
    { app := fun s => (R.onRow a s).π i
      naturality := by
        intro s t f
        have e := (R.onRow a s).res_piecewise (R.onRow a t)
          ((j.tape a).mono f.le) i i (((j.tape a).rail.piece i).map f)
        have l := j.mono ((Mix.row A.block a).monotone f.le)
        unfold onRow at e
        erw [Reading.adjust_res (k:=l.trans (j.art_row a t).le),
          Reading.res_adjust (k:=l)] at e
        exact e }
  eq i := by ext s; exact (R.onRow a s).legs.eq i

lemma core (s) : Rail.Core ((R.legs a).app s) :=
  (R.onRow a s).core
end row

end View
end Join

namespace Reading

omit [LinearOrder ι]

variable {X : Subtype p ⥤ C} {t : Thread p}

lemma const_proj (n) (A B : Subtype p) (h : (Thread.const n A).Sends B.val) :
    (const X n A).proj B h = X.map (homOfLE ((Thread.const_sends ..).mp h)) := rfl

/-- Identification at a constant thread. -/
def pure (r : Reading X t) {n} {A : Subtype p} (e : t = Thread.const n A) :
    r.obj ≅ X.obj A where
  hom := r.proj _ ((Thread.le_const ..).mp e.le)
  inv := (const X n A).res r e.ge
  hom_inv_id := ((congrArg (· ≫ (const X n A).res r e.ge)
    (r.res_const _ _ e.le)).symm.trans (r.res_comp ..)).trans r.res_id
  inv_hom_id := ((const X n A).res_proj r _ _ _).trans (X.map_id _)

lemma pure_hom (r : Reading X t) {n} {A} (e : t = Thread.const n A) :
    (r.pure e).hom = r.proj _ ((Thread.le_const ..).mp e.le) := rfl

lemma pure_hom_π (r : Reading X t) {n} {A} (e : t = Thread.const n A) (i) :
    (r.pure e).hom = (r.adjust e).π i := by cases e; rfl

end Reading

namespace Join.View

variable {X Y : Subtype p ⥤ C} {A B A' B' : Sample p}
variable {j : Join A B} {j' : Join A' B'} (R : j.View X)

/-- Identification on the pure source. -/
def sourceIso : Mix.sourceDiag R.diagram ≅ A.stars ⋙ X :=
  NatIso.ofComponents (fun s => (R.read _).pure (j.art_source s))
    (fun {s t} f => by
      rw [Reading.pure_hom, Reading.pure_hom]
      refine ((R.read (Mix.source _ _ s)).res_proj _
        (j.mono ((Mix.source _ _).monotone f.le)) _ _).trans ?_
      exact ((R.read (Mix.source _ _ s)).proj_map (A.stars.map f)
        ((Thread.le_const ..).mp (j.art_source s).le)).symm)

lemma sourceIso_app (s) :
    R.sourceIso.hom.app s =
      (R.read _).proj _ ((Thread.le_const ..).mp (j.art_source s).le) := rfl

/-- Identification on the pure target. -/
def targetIso : Mix.targetDiag R.diagram ≅ B.stars ⋙ X :=
  NatIso.ofComponents (fun s => (R.read _).pure (j.art_target s))
    (fun {s t} f => by
      rw [Reading.pure_hom, Reading.pure_hom]
      refine ((R.read (Mix.target _ _ s)).res_proj _
        (j.mono ((Mix.target _ _).monotone f.le)) _ _).trans ?_
      exact ((R.read (Mix.target _ _ s)).proj_map (B.stars.map f)
        ((Thread.le_const ..).mp (j.art_target s).le)).symm)

lemma targetIso_app (s) :
    R.targetIso.hom.app s =
      (R.read _).proj _ ((Thread.le_const ..).mp (j.art_target s).le) := rfl

/-- Comparison on restricting joins. -/
def compare (S : j'.View X) (h : j.Arrow j') :
    (Mix.inclMap h.source.sub h.target.sub).functor ⋙ R.diagram ⟶ S.diagram where
  app x := (R.read _).res (S.read x) (h.le x)
  naturality x y f := by
    exact ((R.read (h.incl x)).res_comp (R.read (h.incl y)) (S.read y)
        (j.mono (h.incl.monotone f.le)) (h.le y)).trans
      ((R.read (h.incl x)).res_comp (S.read x) (S.read y)
        (h.le x) (j'.mono f.le)).symm

/-- Comparison on changing systems (or just changing readings). -/
def change (S : j.View Y) (η : X ⟶ Y) :
    R.diagram ⟶ S.diagram :=
  Reading.transform j.mono j.mono R.read S.read le_rfl η

variable {D : Sample p}

def fold (h : j.Fold D) :
    (Mix.foldMap h.source.sub h.target.sub).functor ⋙ D.stars ⋙ X ⟶ R.diagram where
  app x := (Reading.const X _ _).res (R.read x) (h.le x)
  naturality x y f := by
    let s := Mix.fold h.source.sub h.target.sub x
    let t := Mix.fold h.source.sub h.target.sub y
    let g : s ⟶ t := homOfLE (Mix.monotone_fold _ _ f.le)
    refine (R.read y).hom_ext fun i => ?_
    change (X.map (D.stars.map g) ≫ (Reading.const X _ _).res _ (h.le y)) ≫ _ =
      (_ ≫ (R.read x).res (R.read y) (j.mono f.le)) ≫ _
    erw [Reading.res_comp, Reading.res_π, Category.assoc, Reading.res_π]
    exact (X.map_comp (D.stars.map g) _).symm

variable [Preadditive C] [HasFiniteBiproducts C] (d : ℤ)

/-- Cochains of a join. -/
def cochain : CochainComplex C ℤ :=
  ((Mix.cell _ _).offset d).cochain R.diagram

/-- Projection to the pure source. -/
def source : R.cochain d ⟶ (A.cochain d).obj X :=
  ((Mix.sourceMap _ _).offset d).resWith (X:=R.diagram) R.sourceIso.hom

/-- Projection to the pure target. -/
def target : R.cochain d ⟶ (B.cochain d).obj X :=
  ((Mix.targetMap _ _).offset d).resWith (X:=R.diagram) R.targetIso.hom

def res (S : j'.View X) (h : j.Arrow j') : R.cochain d ⟶ S.cochain d :=
  ((Mix.inclMap _ _).offset d).resWith (X:=R.diagram) (R.compare S h)

def map (S : j.View Y) (η : X ⟶ Y) : R.cochain d ⟶ S.cochain d :=
  ((Mix.cell _ _).offset d).cochainMap (R.change S η)

def fromFold (h : j.Fold D) : (D.cochain d).obj X ⟶ R.cochain d :=
  ((Mix.foldMap h.source.sub h.target.sub).offset d).resWith (X:=D.stars ⋙ X) (R.fold h)

lemma fromFold_source (h : j.Fold D) :
    R.fromFold d h ≫ R.source d =
      (Sample.tower d X).map (homOfLE (Sample.ofArrow h.source)) :=
  ((Mix.sourceMap _ _).offset d).comp_resWith ((Mix.foldMap h.source.sub h.target.sub).offset d)
    (X:=R.diagram) (Z:=D.stars ⋙ X) R.sourceIso.hom (R.fold h) (h.source.coeff X)
    (fun s => (Reading.const X _ _).res_proj (R.read _) (h.le _)
      _ ((Thread.le_const ..).mp (j.art_source s).le))

lemma fromFold_target (h : j.Fold D) :
    R.fromFold d h ≫ R.target d =
      (Sample.tower d X).map (homOfLE (Sample.ofArrow h.target)) :=
  ((Mix.targetMap _ _).offset d).comp_resWith ((Mix.foldMap h.source.sub h.target.sub).offset d)
    (X:=R.diagram) (Z:=D.stars ⋙ X) R.targetIso.hom (R.fold h) (h.target.coeff X)
    (fun s => (Reading.const X _ _).res_proj (R.read _) (h.le _)
      _ ((Thread.le_const ..).mp (j.art_target s).le))

lemma map_source (S : j.View Y) (η : X ⟶ Y) :
    R.map d S η ≫ S.source d = R.source d ≫ (A.cochain d).map η :=
  ((Mix.sourceMap _ _).offset d).resWith_naturality (X:=R.diagram) (X':=S.diagram)
    R.sourceIso.hom S.sourceIso.hom (R.change S η) (Functor.whiskerLeft A.stars η)
    (fun s => (R.read _).send_proj (S.read _) le_rfl η _
      ((Thread.le_const ..).mp (j.art_source s).le))

lemma res_source (S : j'.View X) (h : j.Arrow j') :
    R.res d S h ≫ S.source d =
      R.source d ≫ (Sample.tower d X).map (homOfLE (Sample.ofArrow h.source)) := by
  refine ((Mix.sourceMap _ _).offset d).square_resWith
    ((Mix.inclMap h.source.sub h.target.sub).offset d)
    ((simplexFaceMap h.source.sub).offset d) ((Mix.sourceMap _ _).offset d)
    (X:=S.diagram) (Z:=R.diagram) (W:=A.stars ⋙ X)
    S.sourceIso.hom (R.compare S h) (h.source.coeff X) R.sourceIso.hom (fun _ => rfl) ?_
  intro s
  erw [R.diagram.map_id, Category.id_comp]
  let t := liftFace h.source.sub s
  exact ((R.read (Mix.source _ _ t)).res_proj (S.read _) (h.le _) _
    ((Thread.le_const ..).mp (j'.art_source s).le)).trans
      ((R.read _).proj_map (homOfLE (h.source.le s))
        ((Thread.le_const ..).mp (j.art_source t).le)).symm

lemma map_target (S : j.View Y) (η : X ⟶ Y) :
    R.map d S η ≫ S.target d = R.target d ≫ (B.cochain d).map η :=
  ((Mix.targetMap _ _).offset d).resWith_naturality (X:=R.diagram) (X':=S.diagram)
    R.targetIso.hom S.targetIso.hom (R.change S η) (Functor.whiskerLeft B.stars η)
    (fun s => (R.read _).send_proj (S.read _) le_rfl η _
      ((Thread.le_const ..).mp (j.art_target s).le))

lemma res_target (S : j'.View X) (h : j.Arrow j') :
    R.res d S h ≫ S.target d =
      R.target d ≫ (Sample.tower d X).map (homOfLE (Sample.ofArrow h.target)) := by
  refine ((Mix.targetMap _ _).offset d).square_resWith
    ((Mix.inclMap h.source.sub h.target.sub).offset d)
    ((simplexFaceMap h.target.sub).offset d) ((Mix.targetMap _ _).offset d)
    (X:=S.diagram) (Z:=R.diagram) (W:=B.stars ⋙ X)
    S.targetIso.hom (R.compare S h) (h.target.coeff X) R.targetIso.hom (fun _ => rfl) ?_
  intro s
  erw [R.diagram.map_id, Category.id_comp]
  let t := liftFace h.target.sub s
  exact ((R.read (Mix.target _ _ t)).res_proj (S.read _) (h.le _) _
    ((Thread.le_const ..).mp (j'.art_target s).le)).trans
      ((R.read _).proj_map (homOfLE (h.target.le s))
        ((Thread.le_const ..).mp (j.art_target t).le)).symm

end Join.View

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
