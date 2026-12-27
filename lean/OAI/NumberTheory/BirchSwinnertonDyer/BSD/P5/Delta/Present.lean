module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sys.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Covariance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.FaceLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Ses


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex P4 Rope P3.Paired SharedCat

variable {P : Config} {C : Type*} [Category* C]

section
variable [Preadditive C]

structure Present (X : Sys P C) (A : Pair C ℤ) where
  laws : X.Laws
  split : X.Split
  lines : Lines X A.R
  realizes : (program P).Realizes A lines

namespace Present

variable {X Y : Sys P C} {A B : Pair C ℤ}

abbrev Pairing (x : Present X A) (y : Present Y B) (f : X ⟶ Y) (g : A ⟶ B) : Prop :=
  x.lines.Inter y.lines f g.f

variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

@[instance_reducible]
def map (x : Present X A) : Present (X.map F) (A.map F) where
  laws := x.laws.map F
  split := x.split.map F
  lines := x.lines.map F
  realizes := x.realizes.map F

lemma Pairing.map {x : Present X A} {y : Present Y B} {f : X ⟶ Y} {g}
    (h : x.Pairing y f g) :
    (x.map F).Pairing (y.map F) (f.map F) (Pair.mapHom F g) :=
  ⟨fun i j => by simpa only [F.map_comp] using! congrArg F.map (h.give i j),
   fun i j => by simpa only [F.map_comp] using! congrArg F.map (h.take i j)⟩

end Present
end

namespace Present
variable [Abelian C] [HasLimitsOfSize.{0,0} C]
variable {X Y Z : Sys P C} {A B D : Pair C ℤ}
variable (x : Present X A) (y : Present Y B) (z : Present Z D)

@[instance_reducible]
def face : Expansion x.laws := .chosen _

abbrev cubeMap (f : X ⟶ Y) : x.face.complex ⟶ y.face.complex :=
  (cube ℕ).cochainMap (x.face.morph y.face f.slice)

lemma cubeMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    x.cubeMap z (f ≫ g) = x.cubeMap y f ≫ y.cubeMap z g := by
  unfold cubeMap
  change (cube ℕ).cochainMap (x.face.morph z.face (f.slice ≫ g.slice)) = _
  rw [x.face.morph_comp y.face]
  exact (cube ℕ).cochainFunctor.map_comp _ _

lemma prediction : (program P).Prediction x.face A x.lines (std _) :=
  (program_correct x.face (x.face.epic_of_split x.split)).prediction x.realizes _

def read : x.face.complex ⟶ A.complex := x.prediction.projection

instance : QuasiIso x.read :=
  inferInstanceAs (QuasiIso x.prediction.projection)

def iso (n) : x.face.complex.homology n ≅ A.complex.homology n :=
  isoOfQuasiIsoAt x.read n

def recorded (f : X ⟶ Y) (n) : A.complex.homology n ⟶ B.complex.homology n :=
  (x.iso n).inv ≫ homologyMap (x.cubeMap y f) n ≫ (y.iso n).hom

@[reassoc]
lemma across (f : X ⟶ Y) (n) :
    (x.iso n).hom ≫ x.recorded y f n =
    homologyMap (x.cubeMap y f) n ≫ (y.iso n).hom :=
  Iso.hom_inv_id_assoc ..

lemma comp (f : X ⟶ Y) (g : Y ⟶ Z) (n) :
    x.recorded y f n ≫ y.recorded z g n = x.recorded z (f ≫ g) n := by
  rw [← cancel_epi (x.iso n).hom,across_assoc,across,across,cubeMap_comp x y,
    homologyMap_comp,Category.assoc]

lemma Pairing.recorded {x : Present X A} {y : Present Y B} {f g}
    (h : x.Pairing y f g) (n) :
    x.recorded y f n = homologyMap ((Pair.complexFunctor C ℤ).map g) n := by
  rw [← cancel_epi (x.iso n).hom, across]
  exact homologyMap_square (x.prediction.naturality y.prediction _ h).symm _

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {ι : Type} [Fintype ι] {Xs : ι → Sys P C} {As : ι → Pair C ℤ}
    (xs : ∀ i, Present (Xs i) (As i))

theorem cube_ses {f : ∀ i, Xs i ⟶ Y} {g : Y ⟶ Z}
    (h : ∀ a, FamilySplit (fun i => (f i).app a) (g.app a)) :
    IsSES (biproduct.desc (fun i => (xs i).cubeMap y (f i))) (y.cubeMap z g) :=
  cellSes (cube ℕ) (FamilySplit.face (f := fun i => (f i).slice) (g := g.slice)
    (fun i => (xs i).face) y.face z.face h (fun i => (xs i).split))

theorem recorded_ses {f : ∀ i, Xs i ⟶ Y} {g : Y ⟶ Z}
    (h : ∀ a, FamilySplit (fun i => (f i).app a) (g.app a))
    (localZero : ∀ i j, j ≠ 2 → IsZero ((As i).complex.homology j))
    (closedZero : IsZero (D.complex.homology 1)) (n) :
    IsSES (biproduct.desc (fun i => (xs i).recorded y (f i) n)) (y.recorded z g n) :=
  rebaseSes (readSes (cube_ses y z xs h)
    (fun i j e => (localZero i j e).of_iso ((xs i).iso j))
    (closedZero.of_iso (z.iso _)) n)
    (fun i => (xs i).iso n) (y.iso n) (z.iso n)
    (fun i => (xs i).across ..) (y.across ..)

end Present

namespace Present
variable [Preadditive C]
variable {X X' Y Y' : Sys P C} {A A' B B' : Pair C ℤ}
variable {x : Present X A} {x' : Present X' A'} {y : Present Y B} {y' : Present Y' B'}
variable {D : Type*} [Category* D] [Abelian D] [HasLimitsOfSize.{0,0} D]
    (F : C ⥤ D) [F.Additive]

abbrev act (a : A ⟶ A') (n : ℤ) :=
  homologyMap ((Pair.complexFunctor D ℤ).map (Pair.mapHom F a)) n

variable (x y) in
abbrev recMap (f : X ⟶ Y) (n) :=
  (x.map F).recorded (y.map F) (f.map F) n

private lemma square {a b f f' j k}
    (p : x.Pairing x' j a) (q : y.Pairing y' k b)
    (w : j ≫ f' = f ≫ k) (n) :
    act F a n ≫ recMap x' y' F f' n = recMap x y F f n ≫ act F b n := by
  unfold recMap act
  rw [← (p.map F).recorded, ← (q.map F).recorded,comp,comp]
  congr 1
  exact Sys.hom_ext (fun t =>
    (F.map_comp ..).symm.trans
      ((congrArg (fun m => F.map (Sys.Hom.app m t)) w).trans (F.map_comp ..)))


variable (x y) in
lemma recMap_center (f : X ⟶ Y) (z : 𝟭 C ⟶ 𝟭 C) {a : A ⟶ A} {b : B ⟶ B}
    (ha : ∀ i, a.f i = z.app _) (hb : ∀ i, b.f i = z.app _) (n) :
    act F a n ≫ recMap x y F f n = recMap x y F f n ≫ act F b n := by
  let j (X : Sys P C) : X ⟶ X :=
    ⟨fun _ => z.app _,fun _ => z.naturality _⟩
  refine square F (j := j X) (k := j Y) ?_ ?_
    (Sys.hom_ext (fun _ => (z.naturality _).symm)) n
  · exact ⟨fun i _ => by rw [ha]; exact z.naturality _,
      fun i _ => by rw [ha]; exact z.naturality _⟩
  · exact ⟨fun i _ => by rw [hb]; exact z.naturality _,
      fun i _ => by rw [hb]; exact z.naturality _⟩

lemma recMap_scale {a b f f' j k}
    (p : x.Pairing x' j a) (q : y.Pairing y' k b)
    (w : j ≫ f' = f ≫ k)
    {R : Type*} [Semiring R] [Linear R C] (z : R) (n) :
    act F (z • a) n ≫ recMap x' y' F f' n =
    recMap x y F f n ≫ act F (z • b) n := by
  let u {X X' : Sys P C} (j : X ⟶ X') : X ⟶ X' :=
    ⟨fun t => z • j.app t,fun _ => by rw [Linear.comp_smul,Linear.smul_comp,j.naturality]⟩
  refine square F (j := u j) (k := u k) ?_ ?_ ?_ n
  · constructor <;> intro i l <;>
      dsimp [u] <;> rw [Linear.comp_smul,Linear.smul_comp]
    · rw [p.give]
    · rw [p.take]
  · constructor <;> intro i l <;>
      dsimp [u] <;> rw [Linear.comp_smul,Linear.smul_comp]
    · rw [q.give]
    · rw [q.take]
  · apply Sys.hom_ext
    intro i
    dsimp [u]
    rw [Linear.comp_smul,Linear.smul_comp]
    exact congrArg (fun m => z • Sys.Hom.app m i) w

end Present
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
