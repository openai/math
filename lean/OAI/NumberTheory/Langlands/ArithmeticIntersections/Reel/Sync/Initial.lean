module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Install
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.SimultaneousCore
import OAI.NumberTheory.Langlands.OC.RealizationRank
import OAI.NumberTheory.Langlands.OC.MatBasic

/-!
# Synchronization starts from an installation
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith OC
open scoped Ac

variable {s : OC.Scale} {B : Base} (d : Realization s B)

/-- Integral identification of a leaf with its wire. The inverse direction
of `Data.Good.compareLeaf`, defined here to also see its formula. -/
private def compare (A : Wire s) : IsoA (d.atom A.space).obj (d.obj A).obj where
  hom := (d.good ⊥).lift (.leaf _) A (Mat.budget_id _ _)
  inv := (d.good ⊥).lift A (.leaf _) (Mat.budget_id _ _)
  hom_inv := by
    rw [Data.Good.lift_seq]
    exact ((d.good ⊥).lift_eq (.leaf _) (.leaf _) (Mat.id_seq _)).trans
      ((d.good ⊥).lift_id (.leaf _))
  inv_hom := by
    rw [Data.Good.lift_seq]
    exact ((d.good ⊥).lift_eq A A (Mat.id_seq _)).trans ((d.good ⊥).lift_id A)

section

variable [LocalAPI] {F : LField} (v : Place F) [(B.place F v).Central]

private theorem compare_loc (A : Wire s) :
    (B.place F v).ambToL (A := d.atom A.space) (B := d.obj A) (compare d A).hom =
      d.loc v (.leaf _) A (.id _) := by
  have h := d.full.incl (F := ⊥) (E := F) bot_le (A := .leaf A.space) (B := A)
    (Mat.budget_id _ _).admissible
  rw [Mat.map_id] at h
  have w := LocalAPI.loc_global d v (.leaf A.space) A (Mat.budget_id _ _).admissible
  rw [Mat.atPlace, Mat.map_id, h, ← (d.good ⊥).map_lift (.leaf A.space) A (Mat.budget_id _ _),
    Rendering.showArrow_integral] at w
  exact w.symm

variable [SlopeTensor B.R]

private theorem wire_compare (X Y : Wire s)
    {M : Mat X.space Y.space v.Comp} (hm : M.Tame) :
    d.loc v (.leaf _) (.leaf _) M ≫ₐ
        (B.place F v).ambToL (A := d.atom _) (B := d.obj Y) (compare d Y).hom =
      (B.place F v).ambToL (A := d.atom _) (B := d.obj X) (compare d X).hom ≫ₐ
        d.loc v X Y M := by
  have id (Z) : (Mat.id Z : Mat (s := s) _ _ v.Comp).Tame := Mat.tame_admission.id _
  have h := LocalAPI.loc_law d v
  rw [compare_loc, compare_loc]
  have h₁ := h.seq (A := .leaf X.space) (B := .leaf Y.space) (D := Y) hm (id _)
  have h₂ := h.seq (A := .leaf X.space) (B := X) (D := Y) (id _) hm
  rw [Mat.seq_id] at h₁
  rw [Mat.id_seq] at h₂
  exact h₁.symm.trans h₂

end

private abbrev block (s : OC.Scale) (a : PosReal) (X : Block) :=
  Wire.leaf ((Lens.floor s).space a X)

private abbrev dummy (s : OC.Scale) (a : PosReal) :=
  block s a⁻¹ Block.short

private abbrev inflate (s : OC.Scale) (a : PosReal) (X : Block) :=
  Wire.pair (block s a X) (dummy s a)

private theorem copy (a : PosReal)
    {X Y : Block} {K L : Type} [Semiring K] [Semiring L] (σ : K →+* L) (M : Ink X Y K) :
    (embed σ M).stretch s a =
      (((Lens.floor s).sample a M).tensor (.id (dummy s a).space)).map σ := by
  classical
  funext i
  refine Matrix.ext fun y x => ?_
  rw [Ink.stretch_apply]
  change (if _ then σ _ else _) = σ (_ * Mat.id (dummy s a).space i y.2 x.2)
  have key {Z : Space s} (j k : Z.basis i) :
      (j = k → Mat.id Z i j k = (1 : K)) ∧ (j ≠ k → Mat.id Z i j k = (0 : K)) := by
    rw [Mat.id_apply, Matrix.one_apply]
    exact ⟨fun e => ite_eq_left e, fun e => ite_eq_right e⟩
  have z := key (Z := (dummy s a).space) y.2 x.2
  split
  next h => rw [z.1 h, mul_one]; rfl
  next h => rw [z.2 h, mul_zero, map_zero]

variable [SlopeTensor B.R] {C : Centers B} [∀ p, (B.prime p).Central] (I : ∀ p, PrimeAct d p)

private def initial : Seating (Lens.floor s) d (fun p => install (I p)) where
  pad a := d.obj (dummy s a)
  neutral _ := (d.good ⊥).neutral _
  rank a := by
    change (d.atom ((Lens.floor s).space _ _)).rank = _
    rw [(d.good ⊥).atom_rank, Lens.rank_space]
    exact one_mul _
  iso a _ X := compare d (inflate s a X)

theorem initial_sync [LocalAPI] {T : PlaceTower} :
    letI : ∀ p n v, (PrimeAct.sector B T p n v).Central := fun _ _ _ => C _ _
    (∀ p, (I p).SectorMatch T) →
    Synced C (Lens.floor s) d T (fun p => install (I p)) := by
  let : ∀ p n v, (PrimeAct.sector B T p n v).Central := fun _ _ _ => C _ _
  intro sector
  refine ⟨initial d I, ?_⟩
  intro a p n v X Y M hm
  let w := Place.finite v.val
  let := C _ w
  let N := (Lens.floor s).sample a M
  have ns : N.Tame := Lens.sample_tame _ _ hm
  have ids : (Mat.id (R := w.Comp) (dummy s a).space).Tame :=
    Mat.tame_admission.id _
  have hs := Mat.tame_admission.tensor ns ids
  have key := ((sector p).localExact n v
    (.leaf (inflate s a X).space) (.leaf (inflate s a Y).space) _ hs).2
  change (B.prime p).resL _ ((I p).map (.leaf (inflate s a X).space)
    (.leaf (inflate s a Y).space) ((embed (T.castComp _ v) M).stretch s a)) ≫ₐ _ = _
  rw [copy, key]
  refine (wire_compare d w (inflate s a X) (inflate s a Y) hs).trans ?_
  apply congrArg (_ ≫ₐ ·)
  have h := LocalAPI.loc_law d w
  have e := h.tensor (A := block s a X) (B := block s a Y)
    (A' := dummy s a) (B' := dummy s a) ns ids
  rw [h.id] at e
  exact e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
