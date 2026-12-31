module

public import OAI.NumberTheory.Langlands.ArithRows
public import OAI.NumberTheory.Langlands.LMSRegular
public import OAI.NumberTheory.Langlands.LMSStable
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! # Decoration by points in arithmetic

As in `OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Decor`, rebasing at a chosen point.
Here all bundles including zero
are needed literally as the underlying objects.
-/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local.Seat

open CategoryTheory.Langlands NumberTheory.Langlands

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} (S : LMS R.B)

@[local instance] lemma regular : Rows.Regular R.B where
  subsingleton := inferInstanceAs (Subsingleton Unit)
  active h := R.rank_pos fun hz => h (R.faithful_gen (by rw [AF.map_aid, AF.map_zero]; exact hz))

structure Obj where
  a : R.B
  x (h : ¬ IsZeroA a) : S (Row.of h)

def plain (A : R.B) : Obj S := ⟨A, fun _ => 0⟩

variable {S} {X Y Z W : Obj S}

def H (X Y : Obj S) : AddSubgroup (Mor X.a Y.a) where
  carrier := { f | ∀ hx hy, S.Stable (Row.same _ (Row.of hy)) (X.x hx) f (Y.x hy) }
  zero_mem' _ _ := S.stable_zero ..
  add_mem' hf hg hx hy := (hf hx hy).add (hg hx hy)
  neg_mem' hf hx hy := (hf hx hy).neg

theorem seq {f} (hf : f ∈ H X Y) {g} (hg : g ∈ H Y Z) : f ≫ₐ g ∈ H X Z := by
  intro hx hz
  by_cases hy : IsZeroA Y.a
  · rw [hy.eq_to f, Mor.zero_seq]
    exact S.stable_zero ..
  · exact (hf hx hy).seq (hg hy hz)

structure SumGood (X Y : Obj S) (x : ∀ h : ¬ IsZeroA (bip X.a Y.a), S (Row.of h)) : Prop where
  mark (hx hy) : x ((Row.of hx + Row.of hy).not_isZero) =
    S.sum (Row.same _ _) (X.x hx) (Y.x hy)
  inl : bip.inl ∈ H X ⟨_, x⟩
  inr : bip.inr ∈ H Y ⟨_, x⟩
  fst : bip.fst ∈ H ⟨_, x⟩ X
  snd : bip.snd ∈ H ⟨_, x⟩ Y

theorem sumExists (X Y : Obj S) : ∃ x, SumGood X Y x := by
  have t := bip.total X.a Y.a
  by_cases hx : IsZeroA X.a
  · rw [hx.eq_to bip.fst, Mor.zero_seq, zero_add] at t
    let e : IsoA Y.a (bip X.a Y.a) := ⟨bip.inr, bip.snd, bip.inr_snd .., t⟩
    let i (h : ¬ IsZeroA (bip X.a Y.a)) :
        Row.Iso (Row.of (fun hy => h (hy.of_iso e.symm))) (Row.of h) := ⟨e, Row.same _ _⟩
    refine ⟨fun h => S.act (i h) (Y.x _),
      fun k => (k hx).elim, fun k => (k hx).elim, ?_, fun _ k => (k hx).elim, ?_⟩
    · exact fun hy h => S.stable_act (Y.x hy) (i h)
    · exact fun h hy => S.stable_act_inv (Y.x hy) (i h)
  by_cases hy : IsZeroA Y.a
  · rw [hy.eq_to bip.snd, Mor.zero_seq, add_zero] at t
    let e : IsoA X.a (bip X.a Y.a) := ⟨bip.inl, bip.fst, bip.inl_fst .., t⟩
    let i : Row.Iso (Row.of hx) (Row.of (fun h => hx (h.of_iso e))) := ⟨e, Row.same _ _⟩
    exact ⟨fun _ => S.act i (X.x hx), fun _ k => (k hy).elim,
      fun _ _ => S.stable_act (X.x hx) i, fun k => (k hy).elim,
      fun _ _ => S.stable_act_inv (X.x hx) i, fun _ k => (k hy).elim⟩
  exact ⟨fun _ => S.sum (Row.same _ _) (X.x hx) (Y.x hy), fun _ _ => rfl,
    fun _ _ => S.stable_inl (Row.same _ _) (X.x hx) (Y.x hy), fun _ _ => S.stable_inr (Row.same _ _) (X.x hx) (Y.x hy),
    fun _ _ => S.stable_fst (Row.same _ _) (X.x hx) (Y.x hy), fun _ _ => S.stable_snd (Row.same _ _) (X.x hx) (Y.x hy)⟩

def plus (X Y : Obj S) : Obj S := ⟨_, (sumExists X Y).choose⟩

theorem sumGood (X Y : Obj S) : SumGood X Y (plus X Y).x := (sumExists X Y).choose_spec

variable (S)

@[instance_reducible] def cat : Ac where
  Carrier := Obj S
  Hom X Y := H X Y
  id X := ⟨aid X.a, fun h _ => S.stable_aid_refl (X.x h)⟩
  seq f g := ⟨_, seq f.2 g.2⟩
  id_seq f := Subtype.ext (Mor.aid_seq f.1)
  seq_id f := Subtype.ext (Mor.seq_aid f.1)
  seq_assoc f g h := Subtype.ext (Mor.seq_assoc f.1 g.1 h.1)
  add_seq f g h := Subtype.ext (Mor.add_seq f.1 g.1 h.1)
  seq_add f g h := Subtype.ext (Mor.seq_add f.1 g.1 h.1)
  zero := plain S 0
  plus := plus
  id_zero := Subtype.ext (Mor.aid_zero R.B)
  inl := ⟨_, (sumGood ..).inl⟩
  inr := ⟨_, (sumGood ..).inr⟩
  fst := ⟨_, (sumGood ..).fst⟩
  snd := ⟨_, (sumGood ..).snd⟩
  inl_fst X Y := Subtype.ext (bip.inl_fst X.a Y.a)
  inl_snd X Y := Subtype.ext (bip.inl_snd X.a Y.a)
  inr_fst X Y := Subtype.ext (bip.inr_fst X.a Y.a)
  inr_snd X Y := Subtype.ext (bip.inr_snd X.a Y.a)
  total X Y := Subtype.ext (bip.total X.a Y.a)

@[instance_reducible] def drop : AF (cat S) R.B where
  obj X := X.a
  map f := f.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

variable {S}

theorem faithful : (drop S).Faithful := fun _ _ _ _ h => Subtype.ext h

def test (X Y : cat S) (e : IsoA X.a Y.a) : Prop :=
  ∀ hx hy, S.act (B := Row.of hy) (A := Row.of hx) ⟨e, Row.same _ _⟩ (X.x hx) = Y.x hy

def iso (X Y : cat S) (e : IsoA X.a Y.a) (h : test X Y e) : IsoA X Y :=
  ⟨⟨e.hom, fun hx hy => (h hx hy) ▸ (S.stable_act (B := Row.of hy) (X.x hx) ⟨e, Row.same _ _⟩)⟩,
   ⟨e.inv, fun hy hx => (h hx hy) ▸ (S.stable_act_inv (B := Row.of hy) (X.x hx) ⟨e, Row.same _ _⟩)⟩,
   faithful e.hom_inv, faithful e.inv_hom⟩

theorem fst {A B : R.B} (h : ¬ IsZeroA (A ⊗ₒ B)) : ¬ IsZeroA A :=
  fun ha => h (by rw [IsZeroA, ← tMap_aid, ha, zero_tMap])

theorem snd {A B : R.B} (h : ¬ IsZeroA (A ⊗ₒ B)) : ¬ IsZeroA B :=
  fun hb => h (by rw [IsZeroA, ← tMap_aid, hb, tMap_zero])

def mul (X Y : Obj S) : Obj S :=
  ⟨X.a ⊗ₒ Y.a, fun h => S.mul (X.x (fst h)) (Y.x (snd h))⟩

instance : Tensor (cat S) where
  tUnit := plain S (tUnit R.B)
  tObj := mul
  tMap f g := ⟨f.1 ⊗ₐ g.1, fun h k => (f.2 (fst h) (fst k)).tensor (g.2 (snd h) (snd k))⟩
  tMap_aid X Y := faithful (tMap_aid X.a Y.a)
  tMap_seq f g i j := faithful (tMap_seq f.1 g.1 i.1 j.1)
  add_tMap f g h := faithful (add_tMap f.1 g.1 h.1)
  tMap_add f g h := faithful (tMap_add f.1 g.1 h.1)
  tAssoc X Y Z := iso _ _ (tAssoc X.a Y.a Z.a)
    fun h _ => S.act_mulAssoc (X.x (fst (fst h))) (Y.x (snd (fst h))) (Z.x (snd h))
  tAssoc_nat f g h := faithful (tAssoc_nat f.1 g.1 h.1)
  tPentagon X Y Z W := faithful (tPentagon X.a Y.a Z.a W.a)
  tBraid X Y := iso _ _ (tBraid X.a Y.a)
    fun h _ => S.act_mulComm (X.x (fst h)) (Y.x (snd h))
  tBraid_nat f g := faithful (tBraid_nat f.1 g.1)
  tSymmetry X Y := faithful (tSymmetry X.a Y.a)
  tHexagon X Y Z := faithful (tHexagon X.a Y.a Z.a)
  tLUnit X := iso _ _ (tLUnit X.a) fun _ h => S.act_oneMul (X.x h)
  tRUnit X := iso _ _ (tRUnit X.a) fun _ h => S.act_mulOne (X.x h)
  tLUnit_nat f := faithful (tLUnit_nat f.1)
  tRUnit_nat f := faithful (tRUnit_nat f.1)
  tTriangle X Y := faithful (tTriangle X.a Y.a)

end OAI.ArithmeticGeometry.Langlands.LAND.Local.Seat
