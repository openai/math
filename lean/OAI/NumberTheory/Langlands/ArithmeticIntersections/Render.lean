module

public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.CategoryTheory.Langlands.SwapRight
public import OAI.NumberTheory.Langlands.WireSys.WireBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Denominator-category wire extension: the additive interface

To price denominator objects, first equip them with a ranked predicate
system. We only need a small API of the denominator category for this,
and formulate this step generally.

`num X` is the wire representing X tensored up to width `den X`.
On its own `num X` needn't characterize X. Rather, X comes with
a replica involution on `num X ⊗ den X`. It appears here as
`cross (aid X)`: crossing hidden denominator with a fresh one.

Crossings are also the native representation of arbitrary arrows.
Their composition law `triangle` will transfer directly to cuts with
the use of the cylinder lemma in the starting arithmetic. We also need
the description of arrows between two objects with the *same*
denominator. They can be rendered in the numerators alone, and this is
functorial and additive.
-/

open OAI.CategoryTheory.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

variable {C D : Ac.{0}}

/-- Present the object with the indicated common denominator up to iso. -/
structure Render.Easel (d : D → C) (t : C) (X : D) where
  obj : D
  link : IsoA X obj
  denom : IsoA (d obj) t

open Render in
structure Render [Tensor C] (S : WireSys C) (D : Ac.{0}) where
  num : D → C
  den : D → C
  mass (X) : S.mass (den X) = 1
  descend (X) {A : C} (p : S.pred (A ⊗ₒ den X)) :
    S.map (tSwapRight A (den X) (den X)).hom (S.ten.cyl (den X) p) = S.ten.cyl (den X) p →
    ∃ q, p = S.ten.cyl (den X) q
  cross {X Y} : Mor X Y → Mor (num X ⊗ₒ den Y) (num Y ⊗ₒ den X)
  iso {X Y} (e : IsoA X Y) : (cross e.hom).IsIso
  triangle {X Y Z} (f : Mor X Y) (g : Mor Y Z) :
    cross f ▷ₐ den Z ≫ₐ (tSwapRight _ _ _).hom ≫ₐ cross g ▷ₐ den X =
    (tSwapRight _ _ _).hom ≫ₐ cross (f ≫ₐ g) ▷ₐ den Y ≫ₐ (tSwapRight _ _ _).hom
  pic {X Y} : IsoA (den X) (den Y) → Mor X Y →+ Mor (num X) (num Y)
  depicts {X Y} (i : IsoA (den X) (den Y)) (f : Mor X Y) :
    num X ◁ₐ i.hom ≫ₐ cross f =
    cross (aid X) ≫ₐ pic i f ▷ₐ den X
  pic_aid (X) : pic (.refl _) (aid X) = aid _
  pic_seq {X Y Z} (i : IsoA (den X) (den Y)) (j : IsoA (den Y) (den Z))
      (f : Mor X Y) (g : Mor Y Z) :
    pic (i.trans j) (f ≫ₐ g) = pic i f ≫ₐ pic j g
  align (X Y Z W : D) :
    ∃ t, Nonempty (Easel den t X) ∧ Nonempty (Easel den t Y) ∧
      Nonempty (Easel den t Z) ∧ Nonempty (Easel den t W)

end OAI.NumberTheory.Langlands.ArithmeticIntersections

end
end

/-!
## Invariant cuts

Transfer maps and inverse images to cuts on numerators, invariant under
the replica swap. Compatibility along an arrow can be tested by padding
on both sides, using the crossed arrow. For direct image, applying the
triangle with the identity first makes the output descendible to the
target numerator; applying it with the identity second gives invariance
there. Dually for inverse image.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] {S : WireSys C}
variable (r : Render S D) {X Y Z : D}

/-- Cut retained in the equalizer. -/
@[ext] structure Cell (X : D) where
  val : S.pred (r.num X)
  fixed : S.map (r.cross (aid X)) (S.ten.cyl (r.den X) val) = S.ten.cyl (r.den X) val

theorem pad_le (X) {A : C} (p q : S.pred A) :
    S.ten.cyl (r.den X) p ≤ S.ten.cyl (r.den X) q ↔ p ≤ q :=
  S.cyl_le_cyl_iff (by rw [r.mass]; exact zero_lt_one) p q

theorem pad_inj (X) {A : C} :
    Function.Injective (S.ten.cyl (r.den X) (X := A)) :=
  fun _ _ h => le_antisymm ((r.pad_le X _ _).mp h.le) ((r.pad_le X _ _).mp h.ge)

/-- Crossed isomorphism. -/
@[expose] def castIso (e : IsoA X Y) :
    IsoA (r.num X ⊗ₒ r.den Y) (r.num Y ⊗ₒ r.den X) :=
  (r.iso e).iso

theorem pre_iff {A B : C} (e : IsoA A B) {p q} :
    S.pre e.hom q = p ↔ q = S.map e.hom p := by
  rw [← S.map_inv, S.map_inv_eq_iff]

theorem pad_swap {A : C} (U V : C) (p : S.pred A) :
    S.map (tSwapRight A U V).hom (S.ten.cyl V (S.ten.cyl U p)) =
      S.ten.cyl U (S.ten.cyl V p) := by
  apply S.map_hom_injective (tAssoc A V U)
  rw [← S.map_seq, tSwapRight_assoc, S.map_seq, S.ten.cyl_assoc, S.ten.cyl_assoc, S.ten.cyl_iso]

private theorem pre_swap {A : C} (U V : C) (p : S.pred A) :
    S.pre (tSwapRight A U V).hom (S.ten.cyl U (S.ten.cyl V p)) =
      S.ten.cyl V (S.ten.cyl U p) := by
  rw [pre_iff, pad_swap]

private theorem map_triangle (f : Mor X Y) (g : Mor Y Z) {p q}
    (h : S.map (r.cross f) (S.ten.cyl (r.den Y) p) = S.ten.cyl (r.den X) q) :
    S.map (tSwapRight _ _ _).hom
      (S.ten.cyl (r.den Y) (S.map (r.cross (f ≫ₐ g)) (S.ten.cyl (r.den Z) p))) =
    S.ten.cyl (r.den X) (S.map (r.cross g) (S.ten.cyl (r.den Z) q)) := by
  have e := congrArg (fun j => S.map j (S.ten.cyl (r.den Z) (S.ten.cyl (r.den Y) p)))
    (r.triangle f g)
  simpa only [S.map_seq, ← S.ten.cyl_map, h, pad_swap] using e.symm

private theorem pre_triangle (f : Mor X Y) (g : Mor Y Z) {p q}
    (h : S.pre (r.cross g) (S.ten.cyl (r.den Y) p) = S.ten.cyl (r.den Z) q) :
    S.pre (tSwapRight _ _ _).hom
      (S.ten.cyl (r.den Y) (S.pre (r.cross (f ≫ₐ g)) (S.ten.cyl (r.den X) p))) =
    S.ten.cyl (r.den Z) (S.pre (r.cross f) (S.ten.cyl (r.den X) q)) := by
  have e := congrArg (fun j => S.pre j (S.ten.cyl (r.den X) (S.ten.cyl (r.den Y) p)))
    (r.triangle f g)
  simpa only [S.pre_seq, ← S.ten.cyl_pre, h, pre_swap] using e.symm

private theorem exists_map (f : Mor X Y) (p : r.Cell X) :
    ∃ q : r.Cell Y,
      S.map (r.cross f) (S.ten.cyl (r.den Y) p.val) = S.ten.cyl (r.den X) q.val := by
  have h := r.map_triangle (aid X) f p.fixed
  rw [Mor.aid_seq] at h
  obtain ⟨q,hq⟩ := r.descend X _ h
  refine ⟨⟨q,?_⟩,hq⟩
  have e := r.map_triangle f (aid Y) hq
  rw [Mor.seq_aid, hq, pad_swap] at e
  exact r.pad_inj X e.symm

private theorem exists_pre (f : Mor X Y) (q : r.Cell Y) :
    ∃ p : r.Cell X,
      S.pre (r.cross f) (S.ten.cyl (r.den X) q.val) = S.ten.cyl (r.den Y) p.val := by
  have h := r.pre_triangle f (aid Y)
    ((pre_iff (r.castIso (.refl Y))).mpr q.fixed.symm)
  rw [Mor.seq_aid, pre_iff] at h
  obtain ⟨p,hp⟩ := r.descend Y _ h.symm
  refine ⟨⟨p,?_⟩,hp⟩
  have e := r.pre_triangle (aid X) f hp
  rw [Mor.aid_seq, hp, pre_swap] at e
  exact ((pre_iff (r.castIso (.refl X))).mp (r.pad_inj Y e.symm)).symm

def map (f : Mor X Y) (p : r.Cell X) : r.Cell Y := (r.exists_map f p).choose
def pre (f : Mor X Y) (q : r.Cell Y) : r.Cell X := (r.exists_pre f q).choose

theorem cross_map (f : Mor X Y) (p : r.Cell X) :
    S.map (r.cross f) (S.ten.cyl (r.den Y) p.val) = S.ten.cyl (r.den X) (r.map f p).val :=
  (r.exists_map f p).choose_spec

theorem cross_pre (f : Mor X Y) (q : r.Cell Y) :
    S.pre (r.cross f) (S.ten.cyl (r.den X) q.val) = S.ten.cyl (r.den Y) (r.pre f q).val :=
  (r.exists_pre f q).choose_spec

theorem map_id (p : r.Cell X) : r.map (aid X) p = p :=
  Cell.ext (r.pad_inj X ((r.cross_map _ _).symm.trans p.fixed))

theorem map_seq (f : Mor X Y) (g : Mor Y Z) (p : r.Cell X) :
    r.map (f ≫ₐ g) p = r.map g (r.map f p) := by
  have e := r.map_triangle f g (r.cross_map f p)
  rw [r.cross_map, r.cross_map, pad_swap] at e
  exact Cell.ext (r.pad_inj Y (r.pad_inj X e))

theorem pic_map (i : IsoA (r.den X) (r.den Y)) (f : Mor X Y) (p : r.Cell X) :
    (r.map f p).val = S.map (r.pic i f) p.val := by
  have h := congrArg (fun j => S.map j (S.ten.cyl _ p.val)) (r.depicts i f)
  rw [S.map_seq, S.map_seq, S.ten.cyl_iso, p.fixed, r.cross_map, ← S.ten.cyl_map] at h
  exact r.pad_inj X h

theorem pic_pre (i : IsoA (r.den X) (r.den Y)) (f : Mor X Y) (q : r.Cell Y) :
    (r.pre f q).val = S.pre (r.pic i f) q.val := by
  have hl : S.pre (r.num X ◁ₐ i.hom) (S.ten.cyl (r.den Y) (r.pre f q).val) =
      S.ten.cyl (r.den X) (r.pre f q).val :=
    (pre_iff ((tLeft _).iso i)).mpr (S.ten.cyl_iso i _).symm
  have h := congrArg (fun j => S.pre j (S.ten.cyl _ q.val)) (r.depicts i f)
  rw [S.pre_seq, S.pre_seq, r.cross_pre, hl, ← S.ten.cyl_pre] at h
  have e := (pre_iff (r.castIso (.refl X))).mp h.symm
  exact r.pad_inj X (e.trans (r.pre f q).fixed).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

end
end

/-!
## The invariant-cut lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] {S : WireSys C}
variable (r : Render S D) {X Y Z : D}

instance : Lattice (r.Cell X) where
  le p q := p.val ≤ q.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := Cell.ext (le_antisymm h k)
  sup p q := ⟨p.val ⊔ q.val, by
    rw [S.ten.cyl_sup, S.map_sup, p.fixed, q.fixed]⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf p q := ⟨p.val ⊓ q.val, by
    rw [S.ten.cyl_inf]
    exact (S.map_hom_inf (r.castIso (.refl X)) _ _).trans (congrArg₂ _ p.fixed q.fixed)⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

instance : BoundedOrder (r.Cell X) where
  top := ⟨⊤, by rw [S.ten.cyl_top]; exact S.map_hom_top (r.castIso (.refl X))⟩
  le_top _ := (le_top (α := S.pred _))
  bot := ⟨⊥, by rw [S.ten.cyl_bot, S.map_bot]⟩
  bot_le _ := (bot_le (α := S.pred _))

theorem adj (f : Mor X Y) : GaloisConnection (r.map f) (r.pre f) := by
  intro p q
  change (r.map f p).val ≤ q.val ↔ p.val ≤ (r.pre f q).val
  rw [← r.pad_le X, ← r.cross_map, S.map_le_iff, r.cross_pre, r.pad_le]

def equiv (e : IsoA X Y) : r.Cell X ≃o r.Cell Y where
  toFun := r.map e.hom
  invFun := r.map e.inv
  left_inv p := by rw [← map_seq, e.hom_inv, map_id]
  right_inv p := by rw [← map_seq, e.inv_hom, map_id]
  map_rel_iff' := by
    intro p q
    change r.map e.hom p ≤ r.map e.hom q ↔ _
    refine ⟨fun h => ?_, fun h => (r.adj _).monotone_l h⟩
    have h := (r.adj e.inv).monotone_l h
    simpa only [← map_seq, e.hom_inv, map_id] using h

@[implicit_reducible] def raw : RawPP D where
  pred := r.Cell
  latt := inferInstance
  bound := inferInstance
  map := r.map
  pre := r.pre

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Render
