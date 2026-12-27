module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Decor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.ReadThread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RailTint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TintAbsolute

/-!
# Combined marking and delay colors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

variable [Preadditive C] {X : Subtype p ⥤ C}

namespace Decor

/-- Trivial marking. -/
def all (X : Subtype p ⥤ C) : Decor X where
  mark _ _ := ⊤
  map_mem _ := trivial
  comp_mem _ _ := trivial

lemma detects_all : (all X).Detects := fun _ _ _ _ _ _ => trivial

variable [FDel C] (d : Decor X)

/-- Combined tests. -/
abbrev TestsObj (X : Subtype p ⥤ C) :
    (Subtype p ⊕ C × ℝ) → C := Sum.elim X.obj Prod.fst

/-- Combined color, with potential `a`. -/
def ink (a : ℝ) (A : Subtype p) : Color (TestsObj X) (X.obj A) :=
  Color.both (d.tint.app A) (Color.delay _ a)

variable {a c : ℝ}

lemma good_ink {A B} {f : X.obj A ⟶ X.obj B} :
    Color.Good (d.ink a A) (d.ink c B) f ↔
      f ∈ d.mark A B ∧ Del (c-a) f := by
  rw [ink,ink,Color.good_both,d.good_iff,Color.good_delay]

lemma good_fast {A B} {f : X.obj A ⟶ X.obj B} (m : f ∈ d.mark A B) (h : Del 0 f) :
    Color.Good (d.ink a A) (d.ink a B) f :=
  d.good_ink.mpr ⟨m, by simpa⟩

lemma good_map_fast (x : Timed X) {A B} (f : A ⟶ B)
    (r : A.val.root = B.val.root) :
    Color.Good (d.ink a A) (d.ink a B) (X.map f) :=
  d.good_fast (d.map_mem f) (x.fast f r)

lemma detect_good (hd : d.Detects) (x : FastPlacid X)
    {S : C} {y : Color (TestsObj X) S}
    (k : BinaryCut ι G) (h : k.Within p)
    {f : S ⟶ X.obj ⟨_,h.parent⟩}
    (l : Color.Good y (d.ink a ⟨_,h.left⟩) (f ≫ arrow X k.toLeft h.parent h.left))
    (r : Color.Good y (d.ink a ⟨_,h.right⟩) (f ≫ arrow X k.toRight h.parent h.right)) :
    Color.Good y (d.ink a ⟨_,h.parent⟩) f := by
  intro i g hg
  have l' := l hg
  have r' := r hg
  rw [← Category.assoc] at l' r'
  cases i with
  | inl A => exact hd k h A _ l' r'
  | inr i => exact x.delay k h (d:=a - i.2) l' r'

section
variable {t u : Thread p} (r : Reading X t)

/-- Color of a reading, tested by the pieces. -/
def readInk (r : Reading X t) (a : ℝ) : Color (TestsObj X) r.obj :=
  Color.induced r.π (fun i => d.ink a (t.piece i))

lemma readInk_adjust (e : t = u) :
    d.readInk (r.adjust e) a = d.readInk r a := by cases e; rfl

lemma good_π (i) :
    Color.Good (d.readInk r a) (d.ink a _) (r.π i) :=
  Color.good_induced ..

lemma good_pure {n A} (e : t = Thread.const n A) :
    Color.Good (d.readInk r a) (d.ink a A) (r.pure e).hom := by
  cases e
  exact d.good_π r (0 : Fin (n+1))

lemma good_pure_inv {n A} (e : t = Thread.const n A) :
    Color.Good (d.ink a A) (d.readInk r a) (r.pure e).inv := by
  cases e
  refine (Color.good_induced_iff ..).mpr fun i => ?_
  exact ((r.pure rfl).inv_hom_id).symm ▸ Color.Good.id

lemma good_res (hp : Habitat b p) (hd : d.Detects) (x : FastPlacid X)
    (s : Reading X u) (h : t ≤ u) (pot : t.Delay (c-a) u) :
    Color.Good (d.readInk r a) (d.readInk s c) (r.res s h) := by
  refine (Color.good_induced_iff ..).mpr fun i => ?_
  rw [Reading.res_π]
  refine r.propagation hp _ _ (fun B => Color.Good (d.readInk r a) (d.ink c B)) ?_
    (fun k l _ _ => d.detect_good hd x k l)
  intro B tr j f
  refine (d.good_π r j).comp (d.good_ink.mpr ⟨d.map_mem f,x.timed f ?_⟩)
  intro z hz
  rw [t.weave.piece_root, ← tr.root, u.weave.piece_root]
  exact pot z ⟨i,tr.le.2 hz⟩
end

/-- Uniform-potential tint on insertion. -/
def insertTint (x : Timed X) {J} (e : Insertion p J) (a : ℝ) :
    Tint (TestsObj X) (e.diagram X) where
  app s := d.ink a (e.stars.obj s)
  map f := d.good_map_fast x (e.stars.map f) rfl

section
variable [LinearOrder ι] [HasFiniteBiproducts C] {ℓ : ℝ} {bw : ι → ℝ}

lemma insert_contraction (hd : d.Insert ℓ bw) (x : Timed X)
    {J} (e : Insertion p J) (h : e.Large ℓ bw) (a : ℝ)
    {k : ℤ} (size : k < J.card) :
    (cubeFr J).Contractible k (d.insertTint x e a) :=
  PMor.Same.weaken (hd e h (d.insertTint x e a) (fun _ _ _ => d.good_fast))
    (show k ≤ (J.card:ℤ)-1 by omega)

lemma insert_all [HasFastSums C] (x : Fast13 X ℓ bw) :
    (all X).Insert ℓ bw := by
  intro J e h I T t g
  exact (cubeFr J).contractible_of_absolute (Fast.forget C)
    (e.fixed.diagram (x.timed.fixed _)) t
    (fun i j f => g i j _ trivial f.property)
    (fun n hn => (x.fixed _).insert e.fixed h _ (by omega))
end

/-- A synchronized thread transition with overlap lifts. -/
structure Bridge (t u : Thread p) : Prop where
  len : t.len = u.len
  piece i : t.piece i ≤ u.piece (i.cast (congrArg Nat.succ len))
  overlap i : t.overlap i ≤ u.overlap (i.cast len)
  solve a i : (u.eval X).Solve (fun w => d.ink a (u.piece w))
    (d.ink a (t.overlap i)) (i.cast len) (X.map (homOfLE (overlap i)))

lemma bridge_all (x : FastPlacid X) (t : Thread p) : (all X).Bridge t t where
  len := rfl
  piece _ := le_rfl
  overlap _ := le_rfl
  solve a i := by
    have root p o := (t.weave.piece_root p).trans (t.weave.overlap_root o).symm
    have face p o := (t.weave.piece_face p).trans (t.weave.overlap_face o).symm
    refine Rail.solve_of_right _ _ _ (fun w => (all X).ink a (t.overlap w))
      (fun _ => (all X).good_map_fast x.timed _ (root ..)) ?_
      ((all X).good_map_fast x.timed _ rfl)
    intro w
    obtain ⟨s,h,e⟩ := x.section (t.rail.right w) (face ..) (root ..)
    exact ⟨s,e,(all X).good_fast trivial h⟩

end Decor

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
