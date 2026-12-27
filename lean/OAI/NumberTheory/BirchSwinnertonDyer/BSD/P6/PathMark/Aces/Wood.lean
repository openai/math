module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Triangular

/-!
# Biproduct calculus on exact cubes

When the chosen short sequences are split, `Thin.bisect` splits a pointwise
short sequence of exact cubes as a sequence of cubes.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Limits Paint

variable {C : Type 1} [Category.{0} C] [Preadditive C]
variable {A : Aces C} {k : ℕ}

/-- The case of GL. -/
class Plain (A : Aces C) : Prop where
  halves : A.Halves

instance : Preadditive (A.Tube k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.val ⟶ Y.val))
  add_comp X Y Z f g h := Preadditive.add_comp X.val Y.val Z.val f g h
  comp_add X Y Z f g h := Preadditive.comp_add X.val Y.val Z.val f g h

instance [Linear ℚ C] : Linear ℚ (A.Tube k) where
  homModule X Y := inferInstanceAs (Module ℚ (X.val ⟶ Y.val))
  smul_comp X Y Z r f g := Linear.smul_comp X.val Y.val Z.val r f g
  comp_smul X Y Z r f g := Linear.comp_smul X.val Y.val Z.val r f g

instance (v : Tri k) : (A.tubeEval v).Additive := ⟨rfl⟩
instance : A.peel.Additive := ⟨rfl⟩
instance (i : Fin (k+1)) (a) : (A.face i a).Additive := ⟨rfl⟩
instance (i : Fin (k+1)) : (A.reel i).Additive := ⟨rfl⟩


/-- Objectwise short. -/
def Thin {X Y Z : A.Tube k} (i : X ⟶ Y) (p : Y ⟶ Z) : Prop :=
  ∀ v, A.short ((A.tubeEval v).map i) ((A.tubeEval v).map p)

omit [Preadditive C] in
theorem Thin.face {X Y Z : A.Tube (k+1)} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : Thin i p) (j) (a) :
    Thin ((A.face j a).map i) ((A.face j a).map p) :=
  fun v => h ((pin j a).obj v)

omit [Preadditive C] in
theorem reel_thin (j) (X : A.Tube (k+1)) :
    Thin (((A.reel j).obj X).map Peg.lm) (((A.reel j).obj X).map Peg.mr) :=
  strand_trail j X

theorem bisect_thin [Plain A] {X Y Z : A.Tube k} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : Bisect i p) : Thin i p := by
  obtain ⟨_,_,h⟩ := h
  intro v; exact (Plain.halves _ _).mpr (h.map _).bisect

/-- Thin implies split (e.g. peel all axes). -/
theorem Thin.bisect [Plain A] {X Y Z : A.Tube k} {i : X ⟶ Y} {p : Y ⟶ Z}
    (h : Thin i p) : Bisect i p := by
  induction k with
  | zero =>
    apply bisect_reflect A.peelFF
    exact (Plain.halves (A := A) _ _).mp (h default)
  | succ k ih =>
    apply bisect_reflect (A.reelFF 0)
    exact Peg.bisect_of_pt (ih (reel_thin _ Y)) (ih (reel_thin _ Z)) (fun a => ih (h.face 0 a))

theorem reel_pair [Plain A] (j) (X : A.Tube (k+1)) : Peg.NicePair ((A.reel j).obj X) :=
  (reel_thin j X).bisect

variable [Ship C]

def chip (A : Aces C) [Plain A] : A.Null where
  obj := (parcel C).nil
  zero := (parcel C).zero
  lhs X := by
    rw [show (parcel C).zero.from_ X = 0 from (parcel C).zero.eq_of_tgt _ (0 : X ⟶ _)]
    exact (Plain.halves _ _).mpr (Pairing.trivial_right X (parcel C).zero).bisect
  rhs X := by
    rw [show (parcel C).zero.to_ X = 0 from (parcel C).zero.eq_of_src _ (0 : _ ⟶ X)]
    exact (Plain.halves _ _).mpr (Pairing.trivial_left X (parcel C).zero).bisect

theorem sharp_mate [Plain A] (x y : A.Tube k) : A.Sharp (mate x.val y.val) := by
  intro i f h
  unfold Trail
  rw [Plain.halves (A := A) _ _]
  exact (parcel C).bisect_join ((Plain.halves (A := A) _ _).mp (x.sharp h))
    ((Plain.halves (A := A) _ _).mp (y.sharp h))

open CategoryTheory.Functor

omit [Preadditive C] [Ship C] in
def tubed {I : Type*} [Category* I] {F G : I ⥤ A.Tube k}
    (α : F ⋙ A.exposeTube k ⟶ G ⋙ A.exposeTube k) : F ⟶ G where
  app := α.app
  naturality _ _ f := α.naturality f

instance [Plain A] : Ship (A.Tube k) :=
  let P := parcel (Tri k ⥤ C)
  let d := (A.exposeTube k).prod (A.exposeTube k)
  ⟨{
    nil := A.chip.tube k
    zero := (IsZero.iff_id_eq_zero _).mpr ((IsZero.iff_id_eq_zero P.nil).mp P.zero)
    join := mount A (d ⋙ P.join) (fun x => sharp_mate x.1 x.2)
    inj := tubed (whiskerLeft d P.inj)
    sec := tubed (whiskerLeft d P.sec)
    ret := tubed (whiskerLeft d P.ret)
    prj := tubed (whiskerLeft d P.prj)
    pair x := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := P.pair (d.obj x)
      exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  }⟩

variable [Plain A]

theorem squeeze_axis (i : Fin (k+1)) :
    ∃ l r : A.Tube k ⥤ A.Tube (k+1),
      Squeezed (A.face i L ⋙ l) (𝟭 _) (A.face i R ⋙ r) := by
  obtain ⟨l,hl⟩ := rewind i (Peg.lseq (A.Tube k))
    (fun X => bisect_thin (Peg.lseq_pair X))
  obtain ⟨r,hr⟩ := rewind i (Peg.rseq (A.Tube k))
    (fun X => bisect_thin (Peg.rseq_pair X))
  refine ⟨l, r, squeezed_reflect (A.reelFF i) ?_⟩
  rw [Functor.assoc,Functor.assoc,hl,hr,Functor.id_comp]
  exact squeezed_seq (A.reel i) (reel_pair i)

omit [Ship C] in
theorem squeeze_face (i : Fin (k+1)) :
    Squeezed (A.face i L) (A.face i M) (A.face i R) :=
  ⟨(A.strand i).map Peg.lm, (A.strand i).map Peg.mr, reel_pair i⟩

end BSD.P6.PathMark.Aces

namespace BSD.P6.PathMark.Aces

open Limits Paint

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
variable {A : Aces C} {B : Aces D} {k : ℕ}

/-- Shorts simultaneously. -/
def double (A : Aces C) : Aces (C × C) where
  short i p := A.short i.1 p.1 ∧ A.short i.2 p.2

theorem double_fst (A : Aces C) : A.double.OK A (CategoryTheory.Prod.fst _ _) :=
  fun _ _ _ _ _ h => h.1

theorem double_snd (A : Aces C) : A.double.OK A (CategoryTheory.Prod.snd _ _) :=
  fun _ _ _ _ _ h => h.2

theorem OK.double {F G} (h : A.OK B F) (g : A.OK B G) : A.OK B.double (F.prod' G) :=
  fun _ _ _ _ _ x => ⟨h x,g x⟩

def bind (A : Aces C) (k) : A.Tube k × A.Tube k ⥤ A.double.Tube k :=
  mount _ (((A.exposeTube k).prod (A.exposeTube k)) ⋙ combine)
    (fun x _ _ h => ⟨x.1.sharp h,x.2.sharp h⟩)

theorem bind_face (A : Aces C) (i : Fin (k+1)) (a) :
    A.bind _ ⋙ A.double.face i a =
    (A.face i a).prod (A.face i a) ⋙ A.bind k := rfl

variable [Preadditive C] [Ship C]

theorem joinOK (A : Aces C) [Plain A] : A.double.OK A (parcel C).join := by
  rintro x y z i p ⟨h₁,h₂⟩
  exact (Plain.halves _ _).mpr ((parcel C).bisect_join
    ((Plain.halves (A := A) _ _).mp h₁) ((Plain.halves (A := A) _ _).mp h₂))

def splitBraid (A : Aces C) [Plain A] : Braid A.double A :=
  Braid.walk A.double_fst A.joinOK A.double_snd (parcel C).inj (parcel C).prj
    (fun x => (Plain.halves _ _).mpr ((parcel C).pair x).bisect)

theorem OK.mate [Plain A] {F G} (h : B.OK A F) (g : B.OK A G) :
    B.OK A (mate F G) :=
  (h.double g).comp A.joinOK

theorem OK.bud_mate [Plain A] {F G} (h : B.OK A F) (g : B.OK A G) (k) :
    bud ((h.mate g).on k) = bud (h.on k) + bud (g.on k) := rfl

end BSD.P6.PathMark.Aces

end
end OAI.NumberTheory.BirchSwinnertonDyer
