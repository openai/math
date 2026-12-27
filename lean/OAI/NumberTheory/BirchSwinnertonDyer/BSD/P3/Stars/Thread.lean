module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rail


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]


open SharedCat

/-- Geometric conditions on a finite zigzag of stars. -/
structure Weave {n} (r : Rail n (Subtype p)) where
  face : Finset ι
  root : ι
  piece_face i : (r.piece i).val.face = face
  piece_root i : (r.piece i).val.root = root
  overlap_face i : (r.overlap i).val.face = face
  overlap_root i : (r.overlap i).val.root = root
  inter i : (r.piece i.castSucc).val.mask ∩ (r.piece i.succ).val.mask ⊆
    (r.overlap i).val.mask
  consecutive ⦃i j k⦄ (h : i ≤ j) (l : j ≤ k) :
    (r.piece i).val.mask ∩ (r.piece k).val.mask ⊆ (r.piece j).val.mask

/-- A string, or thread, of stars. -/
structure Thread (p : Aster ι G → Prop) where
  len : ℕ
  rail : Rail len (Subtype p)
  weave : Weave rail

namespace Thread

abbrev face (t : Thread p) := t.weave.face
abbrev root (t : Thread p) := t.weave.root
abbrev piece (t : Thread p) := t.rail.piece
abbrev overlap (t : Thread p) := t.rail.overlap


/-- Union of the piece masks. -/
def mask (t : Thread p) : Set (Box ι G) :=
  {x | ∃ i, x ∈ (t.piece i).val.mask}

def const (n : ℕ) (A : Subtype p) : Thread p where
  len := n
  rail := .const n A
  weave := {
    face := A.val.face
    root := A.val.root
    piece_face := fun _ => rfl
    piece_root := fun _ => rfl
    overlap_face := fun _ => rfl
    overlap_root := fun _ => rfl
    inter := fun _ => Set.inter_subset_left
    consecutive := fun _ _ _ _ _ => Set.inter_subset_left
  }

/-- Local lifting criterion. Every time-fine subset of the mask of A lands
in a single piece. -/
def Covers (t : Thread p) (d : ℝ) (A : Aster ι G) : Prop :=
  ∀ S ⊆ A.mask, Fine d A.face S → ∃ i, S ⊆ (t.piece i).val.mask

structure Sends (t : Thread p) (A : Aster ι G) : Prop where
  face : t.face ⊆ A.face
  covers : ∃ d > (0:ℝ), t.Covers d A

/-- Receiving sieve on admissible stars. -/
def receivers (t : Thread p) (A : Subtype p) : Prop := t.Sends A.val

variable {t u : Thread p} {A B : Aster ι G}

lemma Sends.direct {i} (h : (t.piece i).val ≤ A) : t.Sends A :=
  ⟨(t.weave.piece_face i).ge.trans h.1,1,zero_lt_one,
    fun _ sub _ => ⟨i,sub.trans h.2⟩⟩

lemma sends_piece (t : Thread p) (i) : t.Sends (t.piece i).val :=
  .direct le_rfl

lemma Sends.trans (h : t.Sends A) (k : A ≤ B) : t.Sends B :=
  let ⟨d,pos,g⟩ := h.covers
  ⟨h.face.trans k.1,d,pos, fun _ sub f =>
    g _ (sub.trans k.2) (f.weaken le_rfl k.1 le_rfl)⟩

lemma sends_overlap (t : Thread p) (i) : t.Sends (t.overlap i).val :=
  (t.sends_piece i.castSucc).trans (leOfHom (t.rail.left i))

lemma Sends.mask (h : t.Sends A) : A.mask ⊆ t.mask := by
  intro x hx
  obtain ⟨d,pos,g⟩ := h.covers
  obtain ⟨i,sub⟩ := g {x} (Set.singleton_subset_iff.mpr hx) (by
    rintro _ rfl _ rfl i _ j _
    simpa)
  exact ⟨i,sub rfl⟩

lemma const_sends (n) (D : Subtype p) (A) :
    (const n D).Sends A ↔ D.val ≤ A :=
  ⟨fun h => ⟨h.face,fun _ hx => (h.mask hx).choose_spec⟩, fun h => .direct (i:=0) h⟩

/-- Order is reverse containment of receiving sieves. -/
instance : Preorder (Thread p) :=
  Preorder.lift (fun t => OrderDual.toDual t.Sends)

lemma le_piece (h : t ≤ u) (i) : t.Sends (u.piece i).val :=
  h _ (u.sends_piece i)

lemma face_mono (h : t ≤ u) : t.face ⊆ u.face :=
  (le_piece h 0).face.trans (u.weave.piece_face 0).le

lemma mask_mono (h : t ≤ u) : u.mask ⊆ t.mask :=
  fun _ ⟨i,hx⟩ => (le_piece h i).mask hx

lemma le_of_pieces (h : ∀ i, t.Sends (u.piece i).val) : t ≤ u := by
  choose d pos g using fun i => (h i).covers
  obtain ⟨i,mi⟩ := Finite.exists_min d
  intro A hA
  obtain ⟨e,p,f⟩ := hA.covers
  have l j := (u.weave.piece_face j).le.trans hA.face
  refine ⟨(h i).face.trans (l i), min e (d i), lt_min p (pos i),fun S sub a => ?_⟩
  obtain ⟨j,k⟩ := f S sub (a.weaken (min_le_left ..) le_rfl le_rfl)
  exact g j S k (a.weaken ((min_le_right ..).trans (mi j)) (l j) le_rfl)

lemma le_direct (h : ∀ j, ∃ i, t.piece i ≤ u.piece j) : t ≤ u :=
  le_of_pieces (fun j => .direct (h j).choose_spec)

lemma const_le (n) (A : Subtype p) (u) :
    const n A ≤ u ↔ ∀ i, A ≤ u.piece i :=
  ⟨fun h i => (const_sends ..).mp (le_piece h i), fun h => le_direct (fun i => ⟨0,h i⟩)⟩

lemma le_const (t) (n) (A : Subtype p) :
    t ≤ const n A ↔ t.Sends A.val :=
  ⟨fun h => le_piece h 0,fun h => le_of_pieces (fun _ => h)⟩

def relax (t : Thread p) (h : p ≤ q) : Thread q where
  len := t.len
  rail := t.rail.post (widenFunctor h)
  weave := {
    face := t.face
    root := t.root
    piece_face := t.weave.piece_face
    piece_root := t.weave.piece_root
    overlap_face := t.weave.overlap_face
    overlap_root := t.weave.overlap_root
    inter := t.weave.inter
    consecutive := t.weave.consecutive
  }

lemma relax_sends (h : p ≤ q) : (t.relax h).Sends A ↔ t.Sends A :=
  ⟨fun a => ⟨a.face,a.covers⟩,fun a => ⟨a.face,a.covers⟩⟩

lemma relax_le (h : p ≤ q) : t.relax h ≤ u.relax h ↔ t ≤ u :=
  ⟨fun l => le_of_pieces (fun i => (relax_sends h).mp (le_piece l i)),
    fun l => le_of_pieces (fun i => (relax_sends h).mpr (le_piece l i))⟩

/-- Delay of a restriction. -/
def Delay (d : ℝ) (t u : Thread p) : Prop :=
  ∀ x ∈ u.mask, d ≤ x.t t.root - x.t u.root

/-- The underlying zigzag after applying a system. -/
def eval (t : Thread p) (X : Subtype p ⥤ C) : Rail t.len C := t.rail.post X

/-- A section over receivers in particular projects to all pieces. -/
def legs {X : Subtype p ⥤ C} {K : C} (x : Section X t.receivers K) :
    (t.eval X).Legs K where
  π i := x.proj _ (t.sends_piece i)
  eq i := (x.w (t.rail.left i) _ (t.sends_overlap i)).trans (x.w (t.rail.right i) _ _).symm

end Thread

/-- A reading gives functorial restrictions to the local receiver sieve
(including all pieces and overlaps) and represents sections, equivalently
compatible data on pieces. -/
structure Reading (X : Subtype p ⥤ C) (t : Thread p) where
  obj : C
  sec : Section X t.receivers obj
  represents : sec.Represents
  core : Rail.Core (Thread.legs sec)

namespace Reading

variable {X Y Z : Subtype p ⥤ C} {t u v : Thread p} {A B : Subtype p}
variable (r : Reading X t)

abbrev proj (A : Subtype p) (a : t.Sends A.val) := r.sec.proj A a
abbrev legs := Thread.legs r.sec
abbrev π (i) : r.obj ⟶ X.obj (t.piece i) := r.legs.π i

lemma hom_ext {T : C} {f g : T ⟶ r.obj}
    (e : ∀ i, f ≫ r.π i = g ≫ r.π i) : f = g :=
  r.core.hom_ext e

@[reassoc]
lemma proj_map (f : A ⟶ B) (a : t.Sends A.val) :
    r.proj A a ≫ X.map f = r.proj B (a.trans (leOfHom f)) :=
  r.sec.w f _ _

@[reassoc]
lemma π_map (i) (f : t.piece i ⟶ B) :
    r.π i ≫ X.map f = r.proj B (.direct (leOfHom f)) :=
  r.sec.w f _ _

/-- Restriction (with change of system). -/
def send (s : Reading Y u) (h : t ≤ u) (η : X ⟶ Y) : r.obj ⟶ s.obj :=
  s.represents.lift ((r.sec.map η).shrink (fun _ k => h _ k))

@[reassoc]
lemma send_proj (s : Reading Y u) (h : t ≤ u) (η : X ⟶ Y) (A : Subtype p) (a : u.Sends A.val) :
    r.send s h η ≫ s.proj A a = r.proj A (h _ a) ≫ η.app A :=
  s.represents.lift_proj ..

@[reassoc]
lemma send_comp (s : Reading Y u) (d : Reading Z v)
    (h : t ≤ u) (k : u ≤ v) (η : X ⟶ Y) (θ : Y ⟶ Z) :
    r.send s h η ≫ s.send d k θ = r.send d (h.trans k) (η ≫ θ) := by
  refine d.hom_ext fun i => ?_
  change _ ≫ d.proj _ _ = _ ≫ d.proj _ _
  rw [Category.assoc,send_proj,send_proj_assoc,send_proj,NatTrans.comp_app]

/-- Restriction. -/
def res (s : Reading X u) (h : t ≤ u) := r.send s h (𝟙 X)

@[reassoc]
lemma res_proj (s : Reading X u) (h : t ≤ u) (A : Subtype p) (a : u.Sends A.val) :
    r.res s h ≫ s.proj A a = r.proj A (h _ a) := by simp [res,send_proj]

@[reassoc]
lemma res_π (s : Reading X u) (h : t ≤ u) (i) :
    r.res s h ≫ s.π i = r.proj _ (Thread.le_piece h i) := r.res_proj ..

lemma res_id : r.res r le_rfl = 𝟙 _ := r.hom_ext fun i =>
  (r.res_π ..).trans (Category.id_comp (r.π i)).symm

@[reassoc]
lemma res_comp (s : Reading X u) (d : Reading X v) (h : t ≤ u) (k : u ≤ v) :
    r.res s h ≫ s.res d k = r.res d (h.trans k) := by simp [res,send_comp]

@[reassoc]
lemma res_send (s : Reading X u) (d : Reading Y v)
    (h : t ≤ u) (k : u ≤ v) (η : X ⟶ Y) :
    r.res s h ≫ s.send d k η = r.send d (h.trans k) η := by simp [res,send_comp]

@[reassoc]
lemma send_res (s : Reading Y u) (d : Reading Y v)
    (h : t ≤ u) (k : u ≤ v) (η : X ⟶ Y) :
    r.send s h η ≫ s.res d k = r.send d (h.trans k) η := by simp [res,send_comp]

@[reassoc]
lemma res_piecewise (s : Reading X u) (h : t ≤ u) (i j)
    (f : t.piece i ⟶ u.piece j) :
    r.res s h ≫ s.π j = r.π i ≫ X.map f := by rw [res_π,π_map]

def constSec (X : Subtype p ⥤ C) (n : ℕ) (A : Subtype p) :
    Section X (Thread.const n A).receivers (X.obj A) where
  proj _ a := X.map (homOfLE ((Thread.const_sends ..).mp a))
  w f _ _ := (X.map_comp _ f).symm

lemma constSec_piece (X : Subtype p ⥤ C) (n : ℕ) (A : Subtype p) (i) :
    (Thread.legs (constSec X n A)).π i = 𝟙 (X.obj A) :=
  X.map_id _

/-- Canonical reading for a constant thread. -/
def const (X : Subtype p ⥤ C) (n : ℕ) (A : Subtype p) :
    Reading X (Thread.const n A) where
  obj := X.obj A
  sec := constSec X n A
  represents := by
    have a := (Thread.const n A).sends_piece 0
    have e : (constSec X n A).proj A a = 𝟙 _ := X.map_id _
    exact
      { hom_ext := fun k => by simpa [e] using k A a
        liftExists := fun x => ⟨x.proj A a, fun _ b => x.w _ a b⟩ }
  core := by
    constructor
    · intro T f g k
      have := k 0
      erw [constSec_piece, Category.comp_id, Category.comp_id] at this
      exact this
    · intro T c
      refine ⟨c.π 0, fun i => ?_⟩
      erw [constSec_piece, Category.comp_id]
      change Fin (n+1) at i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have e := c.eq i
        change _ ≫ X.map (𝟙 A) = _ ≫ X.map (𝟙 A) at e
        erw [X.map_id,Category.comp_id,Category.comp_id] at e
        exact ih.trans e

lemma const_π (n) (A) (i) : (const X n A).π i = 𝟙 (X.obj A) := constSec_piece ..

lemma res_const (n) (A : Subtype p) (h : t ≤ Thread.const n A) :
    r.res (const X n A) h = r.proj A ((Thread.le_const ..).mp h) := by
  have e := r.res_π (const X n A) h 0
  erw [const_π, Category.comp_id] at e
  exact e

/-- Change thread by equality, retaining object definitionally. -/
def adjust (h : t = u) : Reading X u where
  obj := r.obj
  sec := h ▸ r.sec -- dependent!
  represents := by cases h; exact r.represents
  core := by cases h; exact r.core

lemma adjust_proj (h : t = u) (A : Subtype p) (a : t.Sends A.val) :
    (r.adjust h).proj A (h.ge _ a) = r.proj A a := by cases h; rfl

lemma adjust_res (s : Reading X v) (h : t = u) (k : t ≤ v) :
    (r.adjust h).res s (h.ge.trans k) = r.res s k := by cases h; rfl

lemma res_adjust (s : Reading X u) (h : u = v) (k : t ≤ u) :
    r.res (s.adjust h) (k.trans h.le) = r.res s k := by cases h; rfl

/-- Diagram made out of readings. -/
def diagram {I : Type*} [Preorder I] {T : I → Thread p} (m : Monotone T)
    (R : ∀ i, Reading X (T i)) : I ⥤ C where
  obj i := (R i).obj
  map {i j} f := (R i).res (R j) (m (leOfHom f))
  map_id i := (R i).res_id
  map_comp _ _ := (res_comp ..).symm

def transform {I : Type*} [Preorder I] {T U : I → Thread p}
    (m : Monotone T) (n : Monotone U) (R : ∀ i, Reading X (T i))
    (S : ∀ i, Reading Y (U i)) (h : T ≤ U) (η : X ⟶ Y) :
    diagram m R ⟶ diagram n S where
  app i := (R i).send (S i) (h i) η
  naturality _ _ _ := by simp [diagram,res_send,send_res]

end Reading

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
