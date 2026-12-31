module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Strict

/-!
# Rectification by gauge

Given tensor and biproduct comparisons on the images of atoms, recursively
define the gauge on the strict evaluation rows. Pulling back arrows along
this gauge should rectify their compatibilities. Here are the generic parts
(beta construction and coherence calculations).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open Filter LabelCat
open scoped Ac

section Gauge
variable {I : Type} {C : Ac.{0}} [Tensor C] {G : SG.{0,0}}
variable (L : LabelCat C G)
variable (D : I → Ac.{0}) [∀ i, Tensor (D i)]

namespace Assignment
variable {L D}

/-- The would-be lower object *before* rectification. Atomic image on the
base and label. -/
abbrev pc (k : Assignment L D) (X : L.cat) (i) : D i := k i (L.base X) (L.lab X)
end Assignment

structure Gauge where
  k : Assignment L D
  unit (i) : IsoA (tUnit _) (k.pc (tUnit _) i)
  mul (X Y i) : IsoA (k.pc X i ⊗ₒ k.pc Y i) (k.pc (X ⊗ₒ Y) i)
  sum (X Y i) : Mor (bip (k.pc X i) (k.pc Y i)) (k.pc (bip X Y) i)

namespace Gauge
variable {L D} (g : Gauge L D)

def beta (X : L.cat) (i) : Mor (g.k.eval X i) (g.k.pc X i) :=
  Expr.rec (motive := fun _ _ a =>
    Mor (g.k.eval ⟨_,_,a⟩ i) (g.k.pc ⟨_,_,a⟩ i))
    0 (g.unit i).hom (fun _ _ => aid _)
    (fun a b x y => bip.map x y ≫ₐ g.sum ⟨_,_,a⟩ ⟨_,_,b⟩ i)
    (fun a b x y => x ⊗ₐ y ≫ₐ (g.mul ⟨_,_,a⟩ ⟨_,_,b⟩ i).hom)
    (Obj.expr X)

theorem beta_atom (A s i) : g.beta (L.atom A s) i = aid _ := rfl

theorem beta_unit (i) : g.beta (tUnit _) i = (g.unit i).hom := rfl

theorem beta_sum (X Y i) :
    g.beta (bip X Y) i = bip.map (g.beta X i) (g.beta Y i) ≫ₐ g.sum X Y i := rfl

theorem beta_mul (X Y i) :
    g.beta (X ⊗ₒ Y) i = g.beta X i ⊗ₐ g.beta Y i ≫ₐ (g.mul X Y i).hom := rfl

lemma beta_iso {u : Filter I} (h : ∀ X Y, L.Pure (bip X Y) →
      ∀ᶠ i in u, (g.sum X Y i).IsIso)
    (X : L.cat) : L.Pure X → ∀ᶠ i in u, (g.beta X i).IsIso := by
  cases X with
  | mk _ _ a =>
    induction a with
    | zero => exact fun h => h.elim
    | one => exact fun _ => .of_forall fun i => (g.unit i).hom_isIso
    | atom => exact fun _ => .of_forall fun _ => .aid _
    | sum a b ha hb =>
      intro p
      filter_upwards [ha p.1, hb p.2.1, h ⟨_,_,a⟩ ⟨_,_,b⟩ p] with i s t k
      exact (bip.iso s.iso t.iso).hom_isIso.seq k
    | mul a b ha hb =>
      intro p
      filter_upwards [ha p.1, hb p.2] with i s t
      exact (s.iso.tensor t.iso).hom_isIso.seq (g.mul ⟨_,_,a⟩ ⟨_,_,b⟩ i).hom_isIso

variable (X Y Z : L.cat) (i : I)

open Classical in
def pull : Mor (g.k.pc X i) (g.k.pc Y i) →+ Mor (g.k.eval X i) (g.k.eval Y i) where
  toFun f := g.beta X i ≫ₐ f ≫ₐ if h : (g.beta Y i).IsIso then h.iso.inv else 0
  map_add' := by simp [Mor.add_seq, Mor.seq_add]
  map_zero' := by simp

lemma pull_comm (h : (g.beta Y i).IsIso) (f) :
    g.pull X Y i f ≫ₐ g.beta Y i = g.beta X i ≫ₐ f := by
  unfold pull
  dsimp
  rw [dite_eq_left h, Mor.seq_assoc, Mor.seq_assoc]
  erw [h.iso.inv_hom, Mor.seq_aid]

lemma pull_eq (h : (g.beta Y i).IsIso) {f r}
    (hr : r ≫ₐ g.beta Y i = g.beta X i ≫ₐ f) : g.pull X Y i f = r :=
  h.cancel_right.mp ((g.pull_comm _ _ i h f).trans hr.symm)

lemma pull_id (h : (g.beta X i).IsIso) :
    g.pull X X i (aid _) = aid _ :=
  g.pull_eq _ _ _ h (by simp)

lemma pull_seq (h : (g.beta Y i).IsIso) (k : (g.beta Z i).IsIso) (f f') :
    g.pull X Z i (f ≫ₐ f') = g.pull X Y i f ≫ₐ g.pull Y Z i f' :=
  g.pull_eq _ _ _ k (by rw [Mor.seq_assoc, g.pull_comm _ _ _ k, raₐ% g.pull_comm X Y i h])

variable (W : L.cat)
lemma pull_tensor
    (h : (g.beta Z i).IsIso) (k : (g.beta W i).IsIso)
    (l : (g.beta (Z ⊗ₒ W) i).IsIso)
    {f f' m} (p : f ⊗ₐ f' ≫ₐ (g.mul Z W i).hom = (g.mul X Y i).hom ≫ₐ m) :
    g.pull (X ⊗ₒ Y) (Z ⊗ₒ W) i m = g.pull X Z i f ⊗ₐ g.pull Y W i f' := by
  apply g.pull_eq _ _ _ l
  erw [g.beta_mul, g.beta_mul, raₐ% tMap_seq_tMap,
    g.pull_comm _ _ _ h, g.pull_comm _ _ _ k, tMap_seq,
    Mor.seq_assoc, p, Mor.seq_assoc]
  rfl

lemma pull_inl (h : (g.beta (bip X Y) i).IsIso) :
    g.pull X (bip X Y) i (bip.inl ≫ₐ g.sum X Y i) = bip.inl := by
  apply g.pull_eq _ _ _ h
  erw [g.beta_sum, raₐ% bip.inl_map]

lemma pull_inr (h : (g.beta (bip X Y) i).IsIso) :
    g.pull Y (bip X Y) i (bip.inr ≫ₐ g.sum X Y i) = bip.inr := by
  apply g.pull_eq _ _ _ h
  erw [g.beta_sum, raₐ% bip.inr_map]

private theorem expand_left {A : Ac} [Tensor A] {X X' Y Y' Z : A} (f : Mor X X')
    (g : Mor Y Y') (m : Mor X' Z) :
    (f ≫ₐ m) ⊗ₐ g = f ⊗ₐ g ≫ₐ m ⊗ₐ aid _ := by
  rw [tMap_seq_tMap, Mor.seq_aid]

private theorem expand_right {A : Ac} [Tensor A] {X X' Y Y' Z : A} (f : Mor X X')
    (g : Mor Y Y') (m : Mor Y' Z) :
    f ⊗ₐ (g ≫ₐ m) = f ⊗ₐ g ≫ₐ aid _ ⊗ₐ m := by
  rw [tMap_seq_tMap, Mor.seq_aid]

lemma pull_assoc (h : (g.beta (X ⊗ₒ (Y ⊗ₒ Z)) i).IsIso) {m}
    (p : (g.mul X Y i).hom ⊗ₐ aid (g.k.pc Z i) ≫ₐ (g.mul (X ⊗ₒ Y) Z i).hom ≫ₐ m =
      (tAssoc _ _ _).hom ≫ₐ aid _ ⊗ₐ (g.mul Y Z i).hom ≫ₐ (g.mul X (Y ⊗ₒ Z) i).hom) :
    g.pull ((X ⊗ₒ Y) ⊗ₒ Z) (X ⊗ₒ (Y ⊗ₒ Z)) i m =
      (tAssoc (g.k.eval X i) (g.k.eval Y i) (g.k.eval Z i)).hom := by
  apply g.pull_eq _ _ _ h
  erw [g.beta_mul, g.beta_mul, g.beta_mul, g.beta_mul, expand_left, expand_right]
  simp only [Mor.seq_assoc]
  erw [Mor.seq_assoc, Mor.seq_assoc, p, raₐ% tAssoc_nat]
  rfl

lemma pull_braid (h : (g.beta (Y ⊗ₒ X) i).IsIso) {m}
    (p : (g.mul X Y i).hom ≫ₐ m = (tBraid _ _).hom ≫ₐ (g.mul Y X i).hom) :
    g.pull (X ⊗ₒ Y) (Y ⊗ₒ X) i m = (tBraid (g.k.eval X i) (g.k.eval Y i)).hom := by
  apply g.pull_eq _ _ _ h
  erw [g.beta_mul, g.beta_mul, Mor.seq_assoc, p, raₐ% tBraid_nat]
  rfl

lemma pull_lunit (h : (g.beta X i).IsIso) {m}
    (p : (g.unit i).hom ⊗ₐ aid _ ≫ₐ (g.mul (tUnit _) X i).hom ≫ₐ m = (tLUnit _).hom) :
    g.pull (tUnit _ ⊗ₒ X) X i m = (tLUnit (g.k.eval X i)).hom := by
  apply g.pull_eq _ _ _ h
  have r := expand_left (aid _) (g.beta X i) (g.unit i).hom
  rw [Mor.aid_seq] at r
  erw [g.beta_mul, g.beta_unit, r, Mor.seq_assoc, Mor.seq_assoc, p]
  exact (tLUnit_nat _).symm

lemma pull_runit (h : (g.beta X i).IsIso) {m}
    (p : aid _ ⊗ₐ (g.unit i).hom ≫ₐ (g.mul X (tUnit _) i).hom ≫ₐ m = (tRUnit _).hom) :
    g.pull (X ⊗ₒ tUnit _) X i m = (tRUnit (g.k.eval X i)).hom := by
  apply g.pull_eq _ _ _ h
  have r := expand_right (g.beta X i) (aid _) (g.unit i).hom
  rw [Mor.aid_seq] at r
  erw [g.beta_mul, g.beta_unit, r, Mor.seq_assoc, Mor.seq_assoc, p]
  exact (tRUnit_nat _).symm

end Gauge
end Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
