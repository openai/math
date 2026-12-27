module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleMap

/-!
# Tuple filtrations

Naturality and use of the prefix filtration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {K L M : Finset ι} {i j k : ι} {F G : List (Edge ι)}

/-- Predecessor sum D_j^K. -/
def Scene.prev (S : Scene ι T) (K : Finset ι) (j : ι) : Cut T :=
  S.div (K.filter (· < j)) j

lemma Snoc.prev_last (w : Snoc L K j) (S : Scene ι T) :
    S.prev K j = S.div L j := by
  have eq : K.filter (· < j) = L := by
    ext x
    rw [Finset.mem_filter]
    exact ⟨fun h => (w.cases h.1).resolve_right h.2.ne, fun h => ⟨w.sub h, w.lt h⟩⟩
  rw [Scene.prev, eq]

lemma Snoc.prev (w : Snoc L K j) (hi : i ∈ L) (S : Scene ι T) :
    S.prev K i = S.prev L i := by
  have eq : K.filter (· < i) = L.filter (· < i) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun h => ⟨(w.cases h.1).resolve_right (h.2.trans (w.lt hi)).ne, h.2⟩,
      fun h => ⟨w.sub h.1, h.2⟩⟩
  rw [Scene.prev, Scene.prev, eq]

section
variable {X Y : T ⥤ C}
omit [Abelian C]

@[reassoc]
lemma inMul_nat (p : Cut T) (f : X ⟶ Y) :
    inMul X p ≫ f = twMap f (-(p : T)) ≫ inMul Y p := by
  ext; exact f.naturality _

@[reassoc]
lemma outMul_nat (p : Cut T) (f : X ⟶ Y) :
    f ≫ outMul Y p = outMul X p ≫ twMap f p := by
  ext; exact (f.naturality _).symm

end

namespace PosSys

variable (X : PosSys S C K)

@[reassoc]
lemma step_old (w : Snoc L K j) (hi : i ∈ L) :
    (X.step w).gr ≫ (X.leg (w.sub hi)).hom = 0 := by
  rw [← X.res_leg_hom w.sub hi, ← Category.assoc, (X.step w).ses.zero]
  simp

@[reassoc]
lemma Hom.gr {X Y : PosSys S C K} (a : Hom [] X Y) (w : Snoc L K j) :
    (X.step w).gr ≫ (a.map .nil).hom =
      twMap (a.v w.mem).hom _ ≫ (Y.step w).gr := by
  suffices h : ∀ ⦃i⦄ (hi : i ∈ K),
      (X.step w).gr ≫ (a.map .nil).hom ≫ (Y.leg hi).hom =
        twMap (a.v w.mem).hom _ ≫ (Y.step w).gr ≫ (Y.leg hi).hom by
    apply Y.hom_ext (Y := (X.v w.mem).twist _)
    intro i hi
    erw [Category.assoc, Category.assoc]
    exact h hi
  intro i hi
  rw [a.map_leg_hom]
  rcases w.cases hi with hi' | rfl
  · rw [X.step_old_assoc w hi', Y.step_old w hi', comp_zero, zero_comp]
  · rw [(X.step w).comm_assoc, (Y.step w).comm, inMul_nat]

/-- Induction on filtration for extension-closed properties at a fixed twist. -/
lemma filtered (P : C → Prop) (d : T)
    (z : ∀ W, IsZero W → P W)
    (ext : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}, IsSES f g → P X → P Z → P Y)
    (h : ∀ ⦃i⦄ (hi : i ∈ K), P ((X.v hi).obj.obj (d + -(S.prev K i : T)))) :
    P (X.tuple.obj.obj d) := by
  induction K using Snoc.induction with
  | empty =>
    exact z _ (((evaluation T C).obj d).map_isZero X.isZero)
  | step L K j w ih =>
    have hs := ih (X.sub w.sub) fun i hi => by
      rw [← w.prev hi]
      exact h (w.sub hi)
    have ht := h w.mem
    rw [w.prev_last] at ht
    exact ext ((X.step w).ses.app d) ht hs

end PosSys

namespace NegSys

variable (X : NegSys S C K)

@[reassoc]
lemma step_old (w : Snoc L K j) (hi : i ∈ L) :
    (X.leg (w.sub hi)).hom ≫ (X.step w).gr = 0 := by
  rw [← X.res_leg_hom w.sub hi, Category.assoc, (X.step w).ses.zero]
  simp

@[reassoc]
lemma Hom.gr {X Y : NegSys S C K} (a : Hom [] X Y) (w : Snoc L K j) :
    (a.map .nil).hom ≫ (Y.step w).gr =
      (X.step w).gr ≫ twMap (a.v w.mem).hom _ := by
  suffices h : ∀ ⦃i⦄ (hi : i ∈ K),
      (X.leg hi).hom ≫ (a.map .nil).hom ≫ (Y.step w).gr =
        (X.leg hi).hom ≫ (X.step w).gr ≫ twMap (a.v w.mem).hom _ by
    apply X.hom_ext (Y := (Y.v w.mem).twist _)
    intro i hi
    exact h hi
  intro i hi
  rw [a.map_leg_hom_assoc, ← Category.assoc (f := (X.leg hi).hom)]
  rcases w.cases hi with hi' | rfl
  · rw [Y.step_old w hi', X.step_old w hi', comp_zero, zero_comp]
  · rw [(Y.step w).comm, (X.step w).comm, outMul_nat]

/-- Induction on filtration for extension-closed properties at a fixed twist. -/
lemma filtered (P : C → Prop) (d : T)
    (z : ∀ W, IsZero W → P W)
    (ext : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}, IsSES f g → P X → P Z → P Y)
    (h : ∀ ⦃i⦄ (hi : i ∈ K), P ((X.v hi).obj.obj (d + (S.prev K i : T)))) :
    P (X.tuple.obj.obj d) := by
  induction K using Snoc.induction with
  | empty =>
    exact z _ (((evaluation T C).obj d).map_isZero X.isZero)
  | step L K j w ih =>
    have hs := ih (X.sub w.sub) fun i hi => by
      rw [← w.prev hi]
      exact h (w.sub hi)
    have ht := h w.mem
    rw [w.prev_last] at ht
    exact ext ((X.step w).ses.app d) hs ht

end NegSys

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
