module

public import OAI.ArithmeticGeometry.Langlands.DenomCat.Tri
public import OAI.NumberTheory.Langlands.ShapeBatch
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Denominator objects and crossings

A bundle-like object with a spectator denominator; arrows assessed
by clearing against the opposite denominator. Inspired by P1
`uni:v-spectator`; we pass directly to a finite-data model.

We establish the category laws using a triangle calculus, and
show how arrows with identified denominators are simpler.
-/

@[expose] public section

open OAI.CategoryTheory.Langlands OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands.DenomCat
open scoped Ac

/-- Suitable denominators. -/
structure Admits (C : Ac.{0}) [Tensor C] where
  good : C → Prop
  unit : good (tUnit C)
  mul : ∀ {u v}, good u → good v → good (u ⊗ₒ v)
  cancel : ∀ {u}, good u → ∀ {P Q} (f g : Mor P Q),
    f ▷ₐ u = g ▷ₐ u → f = g
  fill : ∀ {u}, good u → ∀ {P Q} (f : Mor (P ⊗ₒ u) (Q ⊗ₒ u)), Slide f →
    ∃ g : Mor P Q, g ▷ₐ u = f

variable {C : Ac.{0}} [Tensor C]

structure Obj (r : Admits C) where
  num : C
  den : C
  ok : r.good den
  swap : Mor (num ⊗ₒ den) (num ⊗ₒ den)
  valid : Swap swap

variable {r : Admits C}

@[ext]
structure Arrow (X Y : Obj r) where
  crossing : Mor (X.num ⊗ₒ Y.den) (Y.num ⊗ₒ X.den)
  left : Tri X.swap crossing crossing
  right : Tri crossing Y.swap crossing

namespace Arrow

variable {X Y : Obj r}

def refl (X : Obj r) : Arrow X X :=
  ⟨X.swap, X.valid.tri, X.valid.tri⟩

instance : Zero (Arrow X Y) := ⟨⟨0, by simp [Tri], by simp [Tri]⟩⟩

instance : Add (Arrow X Y) := ⟨fun f g =>
  ⟨f.crossing + g.crossing,
   by unfold Tri; simp only [add_tMap, Mor.add_seq, Mor.seq_add];
      rw [f.left, g.left],
   by unfold Tri; simp only [add_tMap, Mor.add_seq, Mor.seq_add];
      rw [f.right, g.right]⟩⟩

instance : Neg (Arrow X Y) := ⟨fun f =>
  ⟨-f.crossing,
   by unfold Tri; simp only [neg_tMap, Mor.neg_seq, Mor.seq_neg]; rw [f.left],
   by unfold Tri; simp only [neg_tMap, Mor.neg_seq, Mor.seq_neg]; rw [f.right]⟩⟩

instance : AddCommGroup (Arrow X Y) where
  add_assoc f g h := Arrow.ext (add_assoc f.crossing g.crossing h.crossing)
  add_comm f g := Arrow.ext (add_comm f.crossing g.crossing)
  zero_add f := Arrow.ext (zero_add f.crossing)
  add_zero f := Arrow.ext (add_zero f.crossing)
  neg_add_cancel f := Arrow.ext (neg_add_cancel f.crossing)
  nsmul := nsmulRec
  zsmul := zsmulRec

end Arrow

/-- Side-by-side crossings. -/
noncomputable def beside {P P' Q Q' u u' v v' : C}
    (f : Mor (P ⊗ₒ v) (Q ⊗ₒ u)) (g : Mor (P' ⊗ₒ v') (Q' ⊗ₒ u')) :
    Mor ((P ⊗ₒ P') ⊗ₒ (v ⊗ₒ v')) ((Q ⊗ₒ Q') ⊗ₒ (u ⊗ₒ u')) :=
  (tInterchange ..).hom ≫ₐ f ⊗ₐ g ≫ₐ (tInterchange ..).inv

end OAI.ArithmeticGeometry.Langlands.DenomCat

noncomputable section

/-!
## Composition by crossing
-/

namespace OAI.ArithmeticGeometry.Langlands.DenomCat
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : Admits C}
variable {X Y Z W : Obj r}

section

variable {P Q R S u v w t : C}
  {f : Mor (P ⊗ₒ v) (Q ⊗ₒ u)}
  {g : Mor (Q ⊗ₒ w) (R ⊗ₒ v)}
  {h : Mor (R ⊗ₒ t) (S ⊗ₒ w)}
  {i : Mor (P ⊗ₒ w) (R ⊗ₒ u)}
  {j : Mor (Q ⊗ₒ t) (S ⊗ₒ v)}
  {k : Mor (P ⊗ₒ t) (S ⊗ₒ u)}

/-- Make two crossings with a spectator shared transiently. -/
def two (f : Mor (P ⊗ₒ v) (Q ⊗ₒ u)) (g : Mor (Q ⊗ₒ w) (R ⊗ₒ v)) :
    Mor ((P ⊗ₒ w) ⊗ₒ v) ((R ⊗ₒ u) ⊗ₒ v) :=
  sw .. ≫ₐ f ▷ₐ w ≫ₐ sw .. ≫ₐ g ▷ₐ u ≫ₐ sw ..

lemma tri_iff : Tri f g i ↔ two f g = i ▷ₐ v := by
  unfold Tri two sw
  constructor <;> intro e
  · rw [raₐ% e, raₐ% tSwapRight_invol, tSwapRight_invol, Mor.seq_aid]
  · rw [← e]
    simp only [Mor.seq_assoc, raₐ% tSwapRight_invol, tSwapRight_invol, Mor.seq_aid]

lemma Tri.unique (hv : r.good v) (a : Tri f g i) {m} (b : Tri f g m) : i = m :=
  r.cancel hv _ _ ((tri_iff.mp a).symm.trans (tri_iff.mp b))

/-- Three consecutive crossings, contracting the first two or last two. -/
lemma Tri.diamond (a : Tri f g i) (b : Tri g h j) :
    two i h ▷ₐ v ≫ₐ sw .. = sw .. ≫ₐ two f j ▷ₐ w := by
  -- Bring first spectator to back / last spectator to front.
  let L := fun (P x y z : C) => sw P x y ▷ₐ z ≫ₐ sw ..
  let R' := fun (P x y z : C) => sw (P ⊗ₒ x) y z ≫ₐ sw .. ▷ₐ y
  trans L .. ≫ₐ (i ▷ₐ v) ▷ₐ t ≫ₐ R' .. ≫ₐ (h ▷ₐ u) ▷ₐ v ≫ₐ L ..
  · simp only [L, R', two, sw, tSwapRight_hom]
    strings
  · trans R' .. ≫ₐ (f ▷ₐ t) ▷ₐ w ≫ₐ L .. ≫ₐ (j ▷ₐ w) ▷ₐ u ≫ₐ R' ..
    · rw [← tri_iff.mp a, ← tri_iff.mp b]
      simp only [L, R', two, sw, tSwapRight_hom]
      strings
    · simp only [L, R', two, sw, tSwapRight_hom]
      strings

lemma Tri.tetra (hv : r.good v) (hw : r.good w) (a : Tri f g i) (b : Tri g h j) :
    Tri i h k ↔ Tri f j k := by
  have d := a.diamond b
  rw [tri_iff, tri_iff]
  constructor
  · intro e
    apply r.cancel hw
    apply (tSwapRight _ w v).hom_isIso.cancel_left.mp
    rw [← d, e, tSwapRight_nat]
  · intro e
    apply r.cancel hv
    apply (tSwapRight _ w v).hom_isIso.cancel_right.mp
    rw [d, e, tSwapRight_nat]

end

namespace Arrow

theorem seq_exists (f : Arrow X Y) (g : Arrow Y Z) :
    ∃ h : Arrow X Z, Tri f.crossing g.crossing h.crossing := by
  -- Compare f, sw_Y, g contracting either way.
  obtain ⟨i, e⟩ := r.fill Y.ok _ (show Slide _ from f.right.diamond g.left)
  have c := tri_iff.mpr e.symm
  exact ⟨⟨i, (Tri.tetra X.ok Y.ok f.left c).mp c, (Tri.tetra Y.ok Z.ok c g.right).mpr c⟩, c⟩

def seq (f : Arrow X Y) (g : Arrow Y Z) : Arrow X Z :=
  (seq_exists f g).choose

lemma tri_seq (f : Arrow X Y) (g : Arrow Y Z) :
    Tri f.crossing g.crossing (seq f g).crossing :=
  (seq_exists f g).choose_spec

lemma seq_cross {f : Arrow X Y} {g : Arrow Y Z} {h} (t : Tri f.crossing g.crossing h) :
    (seq f g).crossing = h :=
  Tri.unique Y.ok (tri_seq f g) t

lemma eq {f : Arrow X Y} {g : Arrow Y Z} {h : Arrow X Z}
    (t : Tri f.crossing g.crossing h.crossing) : seq f g = h := Arrow.ext (seq_cross t)

lemma refl_seq (f : Arrow X Y) : seq (refl X) f = f := eq f.left

lemma seq_refl (f : Arrow X Y) : seq f (refl Y) = f := eq f.right

lemma seq_assoc (f : Arrow X Y) (g : Arrow Y Z) (h : Arrow Z W) :
    seq (seq f g) h = seq f (seq g h) :=
  eq ((Tri.tetra Y.ok Z.ok (tri_seq f g) (tri_seq g h)).mpr (tri_seq ..))

lemma add_cross (f g : Arrow X Y) : (f + g).crossing = f.crossing + g.crossing := rfl

lemma add_seq (f g : Arrow X Y) (h : Arrow Y Z) :
    seq (f + g) h = seq f h + seq g h := by
  apply eq
  simp only [Tri, add_cross, add_tMap, Mor.add_seq, Mor.seq_add]
  rw [tri_seq f h, tri_seq g h]

lemma seq_add (f : Arrow X Y) (g h : Arrow Y Z) :
    seq f (g + h) = seq f g + seq f h := by
  apply eq
  simp only [Tri, add_cross, add_tMap, Mor.add_seq, Mor.seq_add]
  rw [tri_seq f g, tri_seq f h]

lemma zero_seq (f : Arrow Y Z) : seq (0 : Arrow X Y) f = 0 := by
  simpa using (add_seq (0 : Arrow X Y) 0 f).symm

lemma seq_zero (f : Arrow X Y) : seq f (0 : Arrow Y Z) = 0 := by
  simpa using (seq_add f (0 : Arrow Y Z) 0).symm

end Arrow

end OAI.ArithmeticGeometry.Langlands.DenomCat

/-!
## Pictures

Synchronized descriptions of arrows using one denominator.
-/

namespace OAI.ArithmeticGeometry.Langlands.DenomCat
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : Admits C}
  {X Y Z : Obj r}

section

variable {P Q R u v w : C} {f : Mor (P ⊗ₒ v) (Q ⊗ₒ u)}
  {g : Mor (Q ⊗ₒ w) (R ⊗ₒ v)} {k : Mor (P ⊗ₒ w) (R ⊗ₒ u)}

private lemma Tri.post (a : Tri f g k) {S t : C} (h : Mor R S) (j : Mor t w) :
    Tri f
      (Q ◁ₐ j ≫ₐ g ≫ₐ h ▷ₐ v)
      (P ◁ₐ j ≫ₐ k ≫ₐ h ▷ₐ u) := by
  unfold Tri sw at *
  refine Eq.trans ?_ ((congrArg (fun m =>
    (P ⊗ₒ v) ◁ₐ j ≫ₐ m ≫ₐ (h ▷ₐ v) ▷ₐ u) a).trans ?_)
  all_goals
    simp only [tSwapRight_hom]
    strings

private lemma Tri.pre (a : Tri f g k) {S t : C} (h : Mor S P) (j : Mor u t) :
    Tri
      (h ▷ₐ v ≫ₐ f ≫ₐ Q ◁ₐ j)
      g
      (h ▷ₐ w ≫ₐ k ≫ₐ R ◁ₐ j) := by
  unfold Tri sw at *
  refine Eq.trans ?_ ((congrArg (fun m =>
    (h ▷ₐ v) ▷ₐ w ≫ₐ m ≫ₐ (R ⊗ₒ v) ◁ₐ j) a).trans ?_)
  all_goals
    simp only [tSwapRight_hom]
    strings

end

lemma Swap.iso {P u : C} {s : Mor (P ⊗ₒ u) (P ⊗ₒ u)} (v : Swap s) :
    s.IsIso := ⟨s, v.inv, v.inv⟩

/-- Picture of an arrow against identified denominators.
If the same denominator is used, crossing = swap then picture tensored
with identity = picture tensored with identity then swap.
We record both formulas for convenience. -/
structure Shot (i : IsoA X.den Y.den) (f : Arrow X Y) (h : Mor X.num Y.num) : Prop where
  source : X.num ◁ₐ i.inv ≫ₐ X.swap ≫ₐ h ▷ₐ X.den = f.crossing
  target : h ▷ₐ Y.den ≫ₐ Y.swap ≫ₐ Y.num ◁ₐ i.inv = f.crossing

namespace Shot

variable {i : IsoA X.den Y.den} {f : Arrow X Y} {h : Mor X.num Y.num}

lemma make (e : h ⊗ₐ i.hom ≫ₐ Y.swap = X.swap ≫ₐ h ⊗ₐ i.hom) :
    ∃ f : Arrow X Y, Shot i f h := by
  have k :
      h ▷ₐ Y.den ≫ₐ Y.swap ≫ₐ Y.num ◁ₐ i.inv =
      X.num ◁ₐ i.inv ≫ₐ X.swap ≫ₐ h ▷ₐ X.den := by
    apply ((tLeft X.num).iso i).hom_isIso.cancel_left.mp
    change X.num ◁ₐ i.hom ≫ₐ _ = X.num ◁ₐ i.hom ≫ₐ _
    rw [← Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid,
      ← Mor.seq_assoc, e, Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid, i.hom_inv,
      ← Mor.seq_assoc (X.num ◁ₐ _), tMap_seq_tMap, Mor.seq_aid, i.hom_inv, tMap_aid, Mor.aid_seq]
  refine ⟨⟨_, X.valid.tri.post h i.inv, ?_⟩, rfl, k⟩
  rw [← k]
  exact Y.valid.tri.pre h i.inv

lemma pre (p : Shot i f h) (g : Arrow Y Z) :
    (f.seq g).crossing = h ▷ₐ Z.den ≫ₐ g.crossing ≫ₐ Z.num ◁ₐ i.inv := by
  apply Arrow.seq_cross
  rw [← p.target]
  exact g.left.pre h i.inv

lemma post (p : Shot i f h) (g : Arrow Z X) :
    (g.seq f).crossing = Z.num ◁ₐ i.inv ≫ₐ g.crossing ≫ₐ h ▷ₐ Z.den := by
  apply Arrow.seq_cross
  rw [← p.source]
  exact g.right.post h i.inv

lemma seq (p : Shot i f h) {j : IsoA Y.den Z.den} {g : Arrow Y Z} {k} (q : Shot j g k) :
    Shot (i.trans j) (f.seq g) (h ≫ₐ k) where
  source := by rw [post q, ← p.source]; strings
  target := by rw [pre p, ← q.target]; strings

lemma refl (X : Obj r) : Shot (.refl _) (Arrow.refl X) (aid _) := by
  constructor <;> simp [Arrow.refl]

lemma zero (i : IsoA X.den Y.den) : Shot i (0 : Arrow X Y) 0 := by
  constructor <;> simp <;> rfl

lemma add (p : Shot i f h) {g k} (q : Shot i g k) : Shot i (f + g) (h + k) where
  source := by
    rw [Arrow.add_cross, ← p.source, ← q.source, add_tMap, Mor.seq_add, Mor.seq_add]
  target := by
    rw [Arrow.add_cross, ← p.target, ← q.target, add_tMap, Mor.add_seq]

lemma unique (p : Shot i f h) {k} (q : Shot i f k) : h = k := by
  have e := p.source.trans q.source.symm
  have t := ((tLeft X.num).iso i).inv_isIso.cancel_left.mp e
  exact r.cancel X.ok _ _ (X.valid.iso.cancel_left.mp t)

lemma detect (p : Shot i f h) {j g k} (q : Shot j g k) (e : i = j) (e' : h = k) :
    f = g := by
  subst j k
  exact Arrow.ext (p.source.symm.trans q.source)

private lemma sliding {P Q u : C} (f : Mor (P ⊗ₒ u) (Q ⊗ₒ u)) {s : Mor (Q ⊗ₒ u) (Q ⊗ₒ u)}
    (v : Swap s) (a : Tri f s f) : Slide (f ≫ₐ s) := by
  have iso : Mor.IsIso (s ▷ₐ u) := (tRight u).map_isIso v.iso
  apply iso.cancel_right.mp
  rw [wr_seq, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, v.tri,
    raₐ% (show _ = _ from a)]
  unfold sw
  rw [tSwapRight_invol, ← wr_seq s, v.inv, tMap_aid]

lemma find (i : IsoA X.den Y.den) (f : Arrow X Y) : ∃ h, Shot i f h := by
  have a := f.right.pre (aid _) i.hom
  rw [tMap_aid, Mor.aid_seq] at a
  obtain ⟨h, e⟩ := r.fill Y.ok _ (sliding _ Y.valid a)
  have t : h ▷ₐ Y.den ≫ₐ Y.swap ≫ₐ Y.num ◁ₐ i.inv = f.crossing := by
    rw [e, Mor.seq_assoc, Mor.seq_assoc,
      raₐ% Y.valid.inv, ← wl_seq, i.hom_inv, tMap_aid, Mor.seq_aid]
  refine ⟨h, ?_, t⟩
  -- To compare the two expressions, whisker by Y.den and follow
  -- with the Y exchange, then convert the spectator by i.
  have iso : Mor.IsIso
      (sw .. ≫ₐ Y.swap ▷ₐ X.den ≫ₐ (Y.num ◁ₐ i.inv) ▷ₐ X.den) :=
    (tSwapRight ..).hom_isIso.seq (((tRight X.den).map_isIso Y.valid.iso).seq
      ((tRight X.den).map_isIso ((tLeft Y.num).map_isIso i.inv_isIso)))
  apply r.cancel Y.ok
  apply iso.cancel_right.mp
  unfold sw
  rw [raₐ% (show _ = _ from f.right)]
  refine Eq.trans ?_
    ((congrArg (fun m => (X.num ◁ₐ i.inv) ▷ₐ Y.den ≫ₐ m) f.left).trans ?_)
  · rw [← t]
    simp only [sw, tSwapRight_hom]
    strings
  · simp only [sw, tSwapRight_hom]
    strings

end Shot

/-- Isomorphism data used before constructing the biproducts. -/
structure Bridge (X Y : Obj r) where
  fwd : Arrow X Y
  fro : Arrow Y X
  to_fro : fwd.seq fro = Arrow.refl X
  fro_to : fro.seq fwd = Arrow.refl Y

lemma Shot.iso (i : IsoA X.den Y.den) (e : IsoA X.num Y.num)
    (sq : e.hom ⊗ₐ i.hom ≫ₐ Y.swap = X.swap ≫ₐ e.hom ⊗ₐ i.hom) :
    ∃ b : Bridge X Y, Shot i b.fwd e.hom := by
  obtain ⟨f, p⟩ := Shot.make sq
  have t : e.inv ⊗ₐ i.symm.hom ≫ₐ X.swap = Y.swap ≫ₐ e.inv ⊗ₐ i.symm.hom := by
    exact (e.tensor i).hom_isIso.cancel_left.mp (by
      change (e.tensor i).hom ≫ₐ (e.tensor i).inv ≫ₐ X.swap =
        e.hom ⊗ₐ i.hom ≫ₐ Y.swap ≫ₐ (e.tensor i).inv
      rw [IsoA.hom_inv_seq, raₐ% sq, show e.hom ⊗ₐ i.hom = (e.tensor i).hom from rfl,
        IsoA.hom_inv, Mor.seq_aid])
  obtain ⟨g, q⟩ := Shot.make t
  refine ⟨⟨f, g, ?_, ?_⟩, p⟩
  · exact (p.seq q).detect (Shot.refl X) (IsoA.ext i.hom_inv) e.hom_inv
  · exact (q.seq p).detect (Shot.refl Y) (IsoA.ext i.inv_hom) e.inv_hom

end OAI.ArithmeticGeometry.Langlands.DenomCat
