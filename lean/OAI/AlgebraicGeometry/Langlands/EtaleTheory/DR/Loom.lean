module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech

/-!
# Čech complexes with external augmentation

Given a family on B, usual nonempty intersections. At the empty intersection
take a space Y receiving B, rather than B itself.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory

variable {ι : Type 1} {S : Spc} {B E X Y : Over S} {m n : ℕ}

def shift (C : Coeff S) (f : X ⟶ Y) : (C.val Y.hom).Hom (C.val X.hom) :=
  C.res f.left (Over.w f)

lemma shift_shift (C : Coeff S) (f : X ⟶ Y) (g : Y ⟶ B) (i x) :
    (shift C f).f i ((shift C g).f i x) = (shift C (f ≫ g)).f i x :=
  C.res_res ..

/-- Family with given index type. -/
structure Skin (ι : Type 1) (B : Over S) where
  U : ι → Spc
  u (i) : U i ⟶ B.left

namespace Skin
variable (P : Skin ι B) (π : B ⟶ Y)

abbrev fam : Family B.left := ⟨ι,P.U,P.u⟩

def pull (j : E ⟶ B) : Skin ι E :=
  ⟨(P.fam.pull j.left).U,(P.fam.pull j.left).u⟩

/-- Intersection for a word, except replace empty intersection by Y. -/
def cloth (_π : B ⟶ Y) : {n : ℕ} → (Fin n → ι) → Over S
  | 0, _ => Y
  | _+1, w => Over.mk (P.fam.base w ≫ B.hom)

-- retain parameter π

def down (w : Fin (n+1) → ι) : P.cloth π w ⟶ B := Over.homMk (P.fam.base w) rfl

def land : {n : ℕ} → (w : Fin n → ι) → P.cloth π w ⟶ Y
  | 0, _ => 𝟙 _
  | _+1, w => P.down π w ≫ π

def face : {m n : ℕ} → (α : Δ m n) → (w : Fin n → ι) →
    (P.cloth π w ⟶ P.cloth π (w ∘ α))
  | 0, _, _, w => P.land π w
  | _+1, 0, α, _ => (α 0).elim0
  | _+1, _+1, α, w => Over.homMk (P.fam.face w α) rfl

lemma face_land (α : Δ m n) (w) :
    P.face π α w ≫ P.land π (w ∘ α) = P.land π w := by
  cases m <;> cases n <;> first | rfl | exact (α 0).elim0

lemma face_id (w) : P.face π (.id n) w = 𝟙 (P.cloth π w) := by cases n <;> rfl

lemma face_face {l} (β : Δ m n) (α : Δ l m) (w) :
    P.face π β w ≫ P.face π α (w ∘ β) = P.face π (β.comp α) w := by
  cases l; exact P.face_land ..
  cases m; exact (α 0).elim0
  cases n; exact (β 0).elim0
  rfl

def loom (C : Coeff S) : CoCx where
  c n := Cx.pi (fun w : Fin n → ι => C.val (P.cloth π w).hom)
  map α := Cx.Pi.lift (fun w => (shift C (P.face π α w)).comp
    (Cx.Pi.eval (A := fun w => C.val (P.cloth π w).hom) (w ∘ α)))
  map_id n i x := funext fun w => by
    change (shift C (P.face π (.id n) w)).f i (x w) = x w
    rw [face_id]; exact C.res_id ..
  map_comp β α i x := funext fun w =>
    (congrArg (fun g => (shift C g).f i (x ((w ∘ β) ∘ α))) (P.face_face π β α w)).symm.trans
      (shift_shift ..).symm

def splice {C D : Coeff S} (c : C.Hom D) : (P.loom π C).Hom (P.loom π D) where
  hom _ := Cx.Pi.map (fun w => c.app (P.cloth π w).hom)
  comm α i x := funext fun w => c.res (P.face π α w).left (Over.w _) i (x (w ∘ α))

variable (C : Coeff S)

/-- Insert Y. -/
def atZero : (C.val Y.hom).Hom ((P.loom π C).c 0) :=
  Cx.Pi.lift (fun _ => Cx.id _)

lemma zero_bij (i) : Function.Bijective ((P.atZero π C).f i) :=
  ⟨fun _ _ h => congrFun h Fin.elim0, fun x =>
    ⟨x Fin.elim0,funext fun w => by rw [Subsingleton.elim w Fin.elim0]; rfl⟩⟩

/-- Insert B. -/
def enter : (C.val B.hom).Hom (P.loom π C).total :=
  (C.pull B.hom).aug P.fam

lemma qi_enter (h : (C.pull B.hom).Desc P.fam) : (P.enter π C).QI := h

lemma enter_f (i x) : (P.enter π C).f i x =
    (P.loom π C).bix.single (Nat.zero_add i)
      (fun w => (shift C (P.down π w)).f i x) :=
  (C.pull B.hom).aug_f ..

lemma enter_shift (i x) :
    (P.enter π C).f i ((shift C π).f i x) =
      (P.loom π C).aug.f i ((P.atZero π C).f i x) := by
  rw [enter_f,Bix.Augment.total_f]
  exact congrArg _ (funext fun w => shift_shift C (P.down π w) π i x)

/-- Map of diagrams along a square. -/
structure Arrow (Q : Skin ι E) (p : E ⟶ X)
    (P : Skin ι B) (π : B ⟶ Y) where
  j : E ⟶ B
  i : X ⟶ Y
  comm : j ≫ π = p ≫ i
  app (a) : Q.U a ⟶ P.U a
  sq (a) : app a ≫ P.u a = Q.u a ≫ j.left

def lift (p : E ⟶ X) (j : E ⟶ B) (i : X ⟶ Y) (h : j ≫ π = p ≫ i) :
    (P.pull j).Arrow p P π := by
  let m := P.fam.pullHom j.left
  exact ⟨j,i,h,m.app,m.over⟩

namespace Arrow
variable {P π} {Q : Skin ι E} {p : E ⟶ X} (h : Q.Arrow p P π)

abbrev hom : Q.fam.Hom P.fam h.j.left := ⟨id,h.app,h.sq⟩

def obj : {n : ℕ} → (w : Fin n → ι) → (Q.cloth p w ⟶ P.cloth π w)
  | 0, _ => h.i
  | _+1, w => Over.homMk (h.hom.meet w)
    (congrArg (Q.fam.base w ≫ ·) (Over.w h.j))

lemma obj_down (w : Fin (n+1) → ι) :
    h.obj w ≫ P.down π w = Q.down p w ≫ h.j := rfl

lemma obj_land (w : Fin n → ι) :
    h.obj w ≫ P.land π w = Q.land p w ≫ h.i := by
  cases n; rfl
  exact congrArg (Q.down p w ≫ ·) h.comm

lemma obj_face (α : Δ m n) (w) :
    h.obj w ≫ P.face π α w = Q.face p α w ≫ h.obj (w ∘ α) := by
  cases m; exact h.obj_land w
  cases n; exact (α 0).elim0
  rfl

def weave (C : Coeff S) : (P.loom π C).Hom (Q.loom p C) where
  hom _ := Cx.Pi.map (fun w => shift C (h.obj w))
  comm α i x := funext fun w => by
    change (shift C (Q.face p α w)).f i ((shift C (h.obj (w ∘ α))).f i (x _)) =
      (shift C (h.obj w)).f i ((shift C (P.face π α w)).f i (x _))
    rw [shift_shift,shift_shift,obj_face]

lemma weave_zero (i x) :
    ((h.weave C).hom 0).f i ((P.atZero π C).f i x) =
      (Q.atZero p C).f i ((shift C h.i).f i x) := rfl

lemma weave_enter (i x) :
    (h.weave C).total.f i ((P.enter π C).f i x) =
      (Q.enter p C).f i ((shift C h.j).f i x) := by
  erw [enter_f,Bix.Hom.total_single,enter_f]
  exact congrArg _ (funext fun w =>
    (shift_shift C (h.obj w) (P.down π w) i x).trans
      (shift_shift C (Q.down p w) h.j i x).symm)

lemma weave_splice {C D : Coeff S} (c : C.Hom D) (n i x) :
    ((h.weave D).hom n).f i (((P.splice π c).hom n).f i x) =
      ((Q.splice p c).hom n).f i (((h.weave C).hom n).f i x) :=
  funext fun w => c.res (h.obj w).left (Over.w _) i (x w)

end Arrow
end Skin
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
