module
public import OAI.NumberTheory.BSD.Cat.Gen.API
public import OAI.NumberTheory.BSD.Cat.Gen.Multi

/-!
# Mark calculus

In constructions on the model stage we often have expressions in
generator objects canonically isomorphic to some model object.
A mark records such an identification. We can read off how morphisms
and cuts correspond across arbitrary marked operations. In particular
equations (or incidences of the form `f(U) = V`) hold once they hold
on the corresponding model expressions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.BiAddFun
open Obj

variable {C D E : Stage} {A A' : C.Obj} {B B' : D.Obj}
variable (p : BiAddFun C D E)

def isoMap (e : A ≅ₒ A') (d : B ≅ₒ B') : p.obj A B ≅ₒ p.obj A' B' where
  hom := p.map e.hom d.hom
  bijective := by
    rw [← p.left_comp_right]
    exact ((p.left A').mapIso d).bijective.comp ((p.right B).mapIso e).bijective

theorem map_sq {a a₁ a' a₁' : C.Obj}
    {i : a ⟶ₒ a'} {i₁ : a₁ ⟶ₒ a₁'} {f : a ⟶ₒ a₁} {f' : a' ⟶ₒ a₁'}
    {b b₁ b' b₁' : D.Obj}
    {j : b ⟶ₒ b'} {j₁ : b₁ ⟶ₒ b₁'} {g : b ⟶ₒ b₁} {g' : b' ⟶ₒ b₁'}
    (h : Sq i i₁ f f') (k : Sq j j₁ g g') :
    Sq (p.map i j) (p.map i₁ j₁) (p.map f g) (p.map f' g') :=
  ⟨by rw [← p.map_comp, h.w, k.w, p.map_comp]⟩

theorem iso_right_cut (e : A ≅ₒ A') (d : B ≅ₒ B') (U : A.Cut) :
    (p.map e.hom d.hom).map ((p.right B).cut U) =
      (p.right B').cut (e.hom.map U) := by
  have heq :
      ((p.left A).map d.hom).map ((p.right B).cut U) =
        (p.right B').cut U := by
    have s : Sq ((p.left U.sub).map d.hom) ((p.left A).map d.hom)
        ((p.right B).map U.incl) ((p.right B').map U.incl) :=
      p.map_sq (Sq.vid U.incl) (Sq.hid d.hom)
    rw [AddFun.cut, ← Hom.range_comp, s.w, Hom.range_comp,
      Hom.range_eq_top.mpr ((p.left U.sub).map_bijective d.bijective).2, Hom.map_top]
    rfl
  rw [← p.right_comp_left, Hom.comp_map, heq, AddFun.cut_map_of_injective _ e.injective]

theorem iso_left_cut (e : A ≅ₒ A') (d : B ≅ₒ B') (V : B.Cut) :
    (p.map e.hom d.hom).map ((p.left A).cut V) =
      (p.left A').cut (d.hom.map V) :=
  p.flip.iso_right_cut d e V

end OAI.NumberTheory.ShaFiniteness.Stage.BiAddFun

namespace OAI.NumberTheory.ShaFiniteness.GenProof
open Stage Stage.Obj
open scoped AddSeed

variable {S : AddSeed} {C D : Stage}
variable {X X' Y Y' : S.Obj} {A A' B B' : C.Obj}

structure Mark (M : S.Model C) (X : S.Obj) (A : C.Obj) where
  iso : M.obj X ≅ₒ A

namespace Mark
variable {M : S.Model C}

def Rel (l : Mark M X A) (r : Mark M Y B) (f : X ⟶ₚ Y) (a : A ⟶ₒ B) : Prop :=
  Sq l.iso.hom r.iso.hom (M.map f) a

def Cut (l : Mark M X A) (U : (M.obj X).Cut) (V : A.Cut) : Prop :=
  l.iso.hom.map U = V

def adapt (l : Mark M X A) (r : Mark M Y B) (e : X ≅ₚ Y) : A ≅ₒ B :=
  l.iso.symm.trans ((M.mapIso e).trans r.iso)

theorem rel_adapt (l : Mark M X A) (r : Mark M Y B) (e : X ≅ₚ Y) :
    Rel l r e.hom (adapt l r e).hom :=
  ⟨by rw [adapt, Iso.trans_hom, Iso.trans_hom, Hom.assoc, Iso.symm_hom_comp]; rfl⟩

def base (M : S.Model C) (X : S.Obj) : Mark M X (M.obj X) := ⟨.refl _⟩

theorem rel (M : S.Model C) (f : X ⟶ₚ Y) :
    Rel (base M X) (base M Y) f (M.map f) := Sq.vid _

theorem cut (M : S.Model C) {X : S.Obj} (U : (M.obj X).Cut) :
    Cut (base M X) U U := Hom.id_map _

theorem rel_id (l : Mark M X A) : Rel l l (S.id X) A.id := by
  unfold Rel; rw [M.map_id]; exact Sq.hid _

variable {l : Mark M X A} {r : Mark M Y B}
variable {f : X ⟶ₚ Y} {a : A ⟶ₒ B}

theorem Rel.sq (h : Rel l r f a) : Sq l.iso.hom r.iso.hom (M.map f) a := h

theorem Rel.unique (h : Rel l r f a) {a' : A ⟶ₒ B} (k : Rel l r f a') : a = a' :=
  (Hom.cancel_right l.iso.surjective).mp (h.sq.w.symm.trans k.sq.w)

theorem Rel.comp (h : Rel l r f a)
    {l' : Mark M X' A'} {f' : X' ⟶ₚ X} {a' : A' ⟶ₒ A} (k : Rel l' l f' a') :
    Rel l' r (f ∘ₚ f') (a ∘ₒ a') := by
  unfold Rel; rw [M.map_comp]
  exact k.sq.horiz h.sq

theorem square {l' : Mark M X' A'} {r' : Mark M Y' B'}
    {i : X ⟶ₚ X'} {j : Y ⟶ₚ Y'} {u : A ⟶ₒ A'} {v : B ⟶ₒ B'}
    {f' : X' ⟶ₚ Y'} {a' : A' ⟶ₒ B'}
    (hu : Rel l l' i u) (hv : Rel r r' j v)
    (ha : Rel l r f a) (ha' : Rel l' r' f' a')
    (he : f' ∘ₚ i = j ∘ₚ f) :
    a' ∘ₒ u = v ∘ₒ a :=
  (ha'.comp hu).unique (he.symm ▸ hv.comp ha)

theorem cut_eq {U : (M.obj X).Cut} {V : (M.obj Y).Cut} {u : A.Cut} {v : B.Cut}
    (hu : Cut l U u) (hv : Cut r V v) (ha : Rel l r f a)
    (he : (M.map f).map U = V) :
    a.map u = v := by
  unfold Cut at hu hv
  rw [← hu, ← ha.sq.w_map, he, hv]

variable [S.Tensor]
variable {p : BiAddFun C C C} (b : M.BiExt p)

def mul (l : Mark M X A) (r : Mark M Y B) :
    Mark M (X ⊗ₚ Y) (p.obj A B) :=
  ⟨(b.tens X Y).trans (p.isoMap l.iso r.iso)⟩

theorem mul_hom (l : Mark M X A) (r : Mark M Y B) :
    (mul b l r).iso.hom = p.map l.iso.hom r.iso.hom ∘ₒ (b.tens X Y).hom := rfl

theorem Rel.tens {l' : Mark M X' A'} {r' : Mark M Y' B'}
    {g : X' ⟶ₚ Y'} {d : A' ⟶ₒ B'} (hf : Rel l r f a) (hg : Rel l' r' g d) :
    Rel (mul b l l') (mul b r r') (f ⊗ₘₚ g) (p.map a d) := by
  unfold Rel
  rw [mul_hom, mul_hom]
  exact (Sq.vert ⟨b.naturality f g⟩ (p.map_sq hf.sq hg.sq))

theorem Cut.whiskerRight {U : (M.obj X).Cut} {u : A.Cut}
    (h : Cut l U u) (r : Mark M Y B) :
    Cut (mul b l r) (b.rightCut Y U) ((p.right B).cut u) := by
  unfold Cut at *
  rw [mul_hom, Hom.comp_map, AddSeed.Model.BiExt.rightCut, Iso.hom_symm_map, p.iso_right_cut, h]

theorem Cut.whiskerLeft {V : (M.obj Y).Cut} {v : B.Cut}
    (h : Cut r V v) (l : Mark M X A) :
    Cut (mul b l r) (b.leftCut X V) ((p.left A).cut v) := by
  unfold Cut at *
  rw [mul_hom, Hom.comp_map, AddSeed.Model.BiExt.leftCut, Iso.hom_symm_map, p.iso_left_cut, h]

abbrev leafPair (X Y : S.Obj) := mul b (base M X) (base M Y)

theorem leafPair_hom (X Y : S.Obj) :
    (leafPair b X Y).iso.hom = (b.tens X Y).hom := by
  rw [leafPair, mul_hom, base, base, Iso.refl_hom, Iso.refl_hom, p.map_id]
  rfl

end Mark
end OAI.NumberTheory.ShaFiniteness.GenProof

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model.BiExt
open Stage.Obj

/-!
## Why first-slot compatibility suffices

Transport a cut along a hexagon. Put the cut on the `Y` strand:
this forces compatibility of associator-middle, since the two
other associators use the cut on the first strand. Now put the cut
on the `X` strand, forcing associator-last.
Finally triangle determines compatibility of left unit.
-/

variable {S : AddSeed} [S.Tensor] {C : Stage}
variable {M : S.Model C} {p : Stage.BiAddFun C C C} (b : M.BiExt p)
variable {X X' Y Y' : S.Obj}

private theorem tens_sq (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    Stage.Sq (b.tens X Y).hom (b.tens X' Y').hom (M.map (f ⊗ₘₚ g)) (p.map (M.map f) (M.map g)) :=
  ⟨b.naturality f g⟩

theorem whisker_right (e : X ≅ₚ X') (d : Y ≅ₚ Y') (U : (M.obj X).Cut) :
    (M.map (e.hom ⊗ₘₚ d.hom)).map (b.rightCut Y U) =
      b.rightCut Y' ((M.map e.hom).map U) := by
  rw [rightCut, rightCut, (b.tens_sq _ _).vinv.flip.w_map]
  exact congrArg _ (p.iso_right_cut (M.mapIso e) (M.mapIso d) U)

theorem whisker_left (e : X ≅ₚ X') (d : Y ≅ₚ Y') (V : (M.obj Y).Cut) :
    (M.map (e.hom ⊗ₘₚ d.hom)).map (b.leftCut X V) =
      b.leftCut X' ((M.map d.hom).map V) := by
  rw [leftCut, leftCut, (b.tens_sq _ _).vinv.flip.w_map]
  exact congrArg _ (p.iso_left_cut (M.mapIso e) (M.mapIso d) V)

private theorem hex (X Y Z : S.Obj) :
    (S.associator Y Z X).hom ∘ₚ (S.braid X (Y ⊗ₚ Z)).hom ∘ₚ (S.associator X Y Z).hom =
    (AddSeed.Iso.refl Y).hom ⊗ₘₚ (S.braid X Z).hom ∘ₚ (S.associator Y X Z).hom ∘ₚ
      (S.braid X Y).hom ⊗ₘₚ (AddSeed.Iso.refl Z).hom :=
  Tensor.hexagon X Y Z

omit [S.Tensor] in
private theorem wire_injective (M : S.Model C) (e : X ≅ₚ Y) :
    Function.Injective (M.map e.hom).map :=
  Function.LeftInverse.injective ((M.mapIso e).symm_hom_map)

namespace Compatible

variable {b} (h : b.Compatible)
include h

theorem braid' (X : S.Obj) (V : (M.obj Y).Cut) :
    (M.map (S.braid X Y).hom).map (b.leftCut X V) = b.rightCut X V := by
  have e : (S.braid X Y).hom ∘ₚ (S.braid Y X).hom = S.id _ := Tensor.symmetry Y X
  rw [← h.braid, ← Hom.comp_map, ← M.map_comp, e, M.map_id, Hom.id_map]

theorem assoc₂ (X Z : S.Obj) (V : (M.obj Y).Cut) :
    (M.map (S.associator X Y Z).hom).map (b.rightCut Z (b.leftCut X V)) =
      b.leftCut X (b.rightCut Z V) := by
  have he := congrArg (fun f => (M.map f).map (b.rightCut Z (b.leftCut X V))) (hex X Y Z)
  simp only [M.map_comp, Hom.comp_map, whisker_right, h.braid', h.assoc] at he
  rw [AddSeed.Iso.refl_hom, M.map_id, Hom.id_map] at he
  apply wire_injective M (S.braid X (Y ⊗ₚ Z))
  apply wire_injective M (S.associator Y Z X)
  rw [h.braid' X (b.rightCut Z V), h.assoc]
  exact he

theorem assoc₃ (Y Z : S.Obj) (U : (M.obj X).Cut) :
    (M.map (S.associator Y Z X).hom).map (b.leftCut (Y ⊗ₚ Z) U) =
      b.leftCut Y (b.leftCut Z U) := by
  have he := congrArg (fun f => (M.map f).map (b.rightCut Z (b.rightCut Y U))) (hex X Y Z)
  simpa only [M.map_comp, Hom.comp_map, whisker_right, whisker_left,
    h.assoc, h.assoc₂, h.braid] using he

private theorem cut_injective :
    Function.Injective (b.leftCut S.unit (Y := X)) := by
  intro U V he
  rw [← h.unit U, ← h.unit V, ← h.braid', ← h.braid' S.unit V, he]

theorem unit' (U : (M.obj X).Cut) :
    (M.map (S.unitLeft X).hom).map (b.leftCut S.unit U) = U := by
  have e :
      (AddSeed.Iso.refl S.unit).hom ⊗ₘₚ (S.unitLeft X).hom ∘ₚ (S.associator S.unit S.unit X).hom =
      (S.unitRight S.unit).hom ⊗ₘₚ (AddSeed.Iso.refl X).hom :=
    Tensor.triangle _ _
  have he := congrArg (fun f => (M.map f).map (b.leftCut (S.unit ⊗ₚ S.unit) U)) e
  simp only [M.map_comp, Hom.comp_map, h.assoc₃, whisker_left] at he
  rw [AddSeed.Iso.refl_hom, M.map_id, Hom.id_map] at he
  exact h.cut_injective he

end Compatible
end OAI.NumberTheory.ShaFiniteness.AddSeed.Model.BiExt

namespace OAI.NumberTheory.ShaFiniteness.GenProof

open Stage Stage.Obj Mark
open scoped AddSeed

/-!
## Constructing tensor constraints

We first define on generator objects using marks; then extend.
-/

variable {S : AddSeed} {C D : Stage} {M : S.Model C}

/-- Use the given hypothesis for cut compatibility, or automatic case. -/
theorem good_cases {P : Prop} {F G : AddFun C D}
    (hp : (M.Full ∧ M.Covers) ∨ P)
    (f : Safe M.Covers F) (g : Safe M.Covers G)
    {e : ∀ X, F.obj (M.obj X) ≅ₒ G.obj (M.obj X)}
    (hn : Natural M F G fun X => (e X).hom)
    (hc : P → ∀ X (U : (M.obj X).Cut), (e X).hom.map (F.cut U) = G.cut U) :
    Good M F G e := by
  have := f.rex; have := g.rex
  rcases hp with ⟨u,v⟩ | h
  · exact good_of_full u v hn
  · exact good_of_eq hn (hc h)

variable [S.Tensor] {p : BiAddFun C C C}
variable (d : Dense M) (hp : Safe₂ M.Covers p.curry)
variable (b : M.BiExt p)
variable (hc : (M.Full ∧ M.Covers) ∨ b.Compatible)

include d hp hc

private theorem lift_left :
    ∃ t, IsNatural (p.left (M.obj S.unit)) (.id C) t ∧
      ∀ X, Rel (leafPair b S.unit X) (base M X)
        (S.unitLeft X).hom (t (M.obj X)).hom := by
  let e := fun X => adapt (leafPair b S.unit X) (base M X) (S.unitLeft X)
  have r := fun X => rel_adapt (leafPair b S.unit X) (base M X) (S.unitLeft X)
  have h := hp.left (M.obj S.unit)
  have hid (A : C.Obj) (U : A.Cut) : (AddFun.id C).cut U = U := U.range_incl
  have g : Good M (p.left (M.obj S.unit)) (.id C) e := by
    apply good_cases hc h Safe.id
    · intro X X' f
      exact square ((base M S.unit).rel_id.tens b (rel M f)) (rel M f)
        (r X) (r X') (S.unitLeft_nat f)
    · intro c X U
      rw [hid]
      exact cut_eq ((cut M U).whiskerLeft b (base M S.unit)) (cut M U) (r X) (c.unit' U)
  obtain ⟨t, ht, et⟩ := d.lift h Safe.id g
  exact ⟨t, ht, fun X => by rw [et]; exact r X⟩

private theorem lift_right :
    ∃ t, IsNatural (p.right (M.obj S.unit)) (.id C) t ∧
      ∀ X, Rel (leafPair b X S.unit) (base M X)
        (S.unitRight X).hom (t (M.obj X)).hom := by
  let e := fun X => adapt (leafPair b X S.unit) (base M X) (S.unitRight X)
  have r := fun X => rel_adapt (leafPair b X S.unit) (base M X) (S.unitRight X)
  have h := hp.right (M.obj S.unit)
  have hid (A : C.Obj) (U : A.Cut) : (AddFun.id C).cut U = U := U.range_incl
  have g : Good M (p.right (M.obj S.unit)) (.id C) e := by
    apply good_cases hc h Safe.id
    · intro X X' f
      exact square ((rel M f).tens b (base M S.unit).rel_id) (rel M f)
        (r X) (r X') (S.unitRight_nat f)
    · intro c X U
      rw [hid]
      exact cut_eq ((cut M U).whiskerRight b (base M S.unit)) (cut M U) (r X) (c.unit U)
  obtain ⟨t, ht, et⟩ := d.lift h Safe.id g
  exact ⟨t, ht, fun X => by rw [et]; exact r X⟩

private theorem lift_braid :
    ∃ t : ∀ A B, p.obj A B ≅ₒ p.obj B A,
      (∀ {A A' B B'} (f : A ⟶ₒ A') (g : B ⟶ₒ B'),
        (t A' B').hom ∘ₒ p.map f g = p.map g f ∘ₒ (t A B).hom) ∧
      ∀ X Y, Rel (leafPair b X Y) (leafPair b Y X)
        (S.braid X Y).hom (t (M.obj X) (M.obj Y)).hom := by
  let e := fun X Y => adapt (leafPair b X Y) (leafPair b Y X) (S.braid X Y)
  have r := fun X Y => rel_adapt (leafPair b X Y) (leafPair b Y X) (S.braid X Y)
  have hx (Y : S.Obj) : Good M (p.right (M.obj Y)) (p.left (M.obj Y)) (e · Y) := by
    apply good_cases hc (hp.right _) (hp.left _)
    · intro X X' f
      have i := (base M Y).rel_id
      exact square ((rel M f).tens b i) (i.tens b (rel M f))
        (r X Y) (r X' Y) (S.braid_nat f (S.id Y))
    · intro c X U
      exact cut_eq ((cut M U).whiskerRight b (base M Y))
        ((cut M U).whiskerLeft b (base M Y)) (r X Y) (c.braid Y U)
  have hy (X : S.Obj) : Good M (p.left (M.obj X)) (p.right (M.obj X)) (e X) := by
    apply good_cases hc (hp.left _) (hp.right _)
    · intro Y Y' f
      have i := (base M X).rel_id
      exact square (i.tens b (rel M f)) ((rel M f).tens b i)
        (r X Y) (r X Y') (S.braid_nat (S.id X) f)
    · intro c Y U
      exact cut_eq ((cut M U).whiskerLeft b (base M X))
        ((cut M U).whiskerRight b (base M X)) (r X Y) (c.braid' X U)
  obtain ⟨t, tx, ty, et⟩ := d.lift₂ hp hp.flip e hx hy
  refine ⟨t, ?_, fun X Y => ?_⟩
  · intro A A' B B' f g
    have sx : Sq (t A B).hom (t A' B).hom (p.map f B.id) (p.map B.id f) := ⟨tx B f⟩
    have sy : Sq (t A' B).hom (t A' B').hom (p.map A'.id g) (p.map g A'.id) := ⟨ty A' g⟩
    simpa only [p.map_id_comp, p.map_comp_id] using (sx.horiz sy).w
  · rw [et]
    exact r X Y

open Assoc
variable [p.RExact]

private theorem lift_assoc :
    ∃ t : ∀ a b' c, Cell p a b' c,
      Natural₃ t ∧
      ∀ X Y Z, Rel (mul b (leafPair b X Y) (base M Z))
        (mul b (base M X) (leafPair b Y Z)) (S.associator X Y Z).hom
        (t (M.obj X) (M.obj Y) (M.obj Z)).hom := by
  let e := fun X Y Z => adapt (mul b (leafPair b X Y) (base M Z))
    (mul b (base M X) (leafPair b Y Z)) (S.associator X Y Z)
  have r := fun X Y Z => rel_adapt (mul b (leafPair b X Y) (base M Z))
    (mul b (base M X) (leafPair b Y Z)) (S.associator X Y Z)

  have pl (a) : Safe M.Covers (p.left a) := hp.left a
  have pr (a) : Safe M.Covers (p.right a) := hp.right a
  have hx (Y Z : S.Obj) :
      Good M (l₁ p (M.obj Y) (M.obj Z)) (r₁ p (M.obj Y) (M.obj Z)) (e · Y Z) := by
    apply good_cases hc ((pr _).comp (pr _)) (pr _)
    · intro X X' f
      exact square
        (((rel M f).tens b (base M Y).rel_id).tens b (base M Z).rel_id)
        ((rel M f).tens b (leafPair b Y Z).rel_id)
        (r X Y Z) (r X' Y Z)
        (by simpa only [S.id_tens_id] using S.assoc_nat f (S.id Y) (S.id Z))
    · intro c X U
      rw [AddFun.comp_cut]
      exact cut_eq
        (((cut M U).whiskerRight b (base M Y)).whiskerRight b (base M Z))
        ((cut M U).whiskerRight b (leafPair b Y Z))
        (r X Y Z) (c.assoc Y Z U)

  have hy (X Z : S.Obj) :
      Good M (l₂ p (M.obj X) (M.obj Z)) (r₂ p (M.obj X) (M.obj Z)) (e X · Z) := by
    apply good_cases hc ((pr _).comp (pl _)) ((pl _).comp (pr _))
    · intro Y Y' g
      exact square
        (((base M X).rel_id.tens b (rel M g)).tens b (base M Z).rel_id)
        ((base M X).rel_id.tens b ((rel M g).tens b (base M Z).rel_id))
        (r X Y Z) (r X Y' Z)
        (S.assoc_nat (S.id X) g (S.id Z))
    · intro c Y U
      rw [AddFun.comp_cut, AddFun.comp_cut]
      exact cut_eq
        (((cut M U).whiskerLeft b (base M X)).whiskerRight b (base M Z))
        (((cut M U).whiskerRight b (base M Z)).whiskerLeft b (base M X))
        (r X Y Z) (c.assoc₂ X Z U)

  have hz (X Y : S.Obj) :
      Good M (l₃ p (M.obj X) (M.obj Y)) (r₃ p (M.obj X) (M.obj Y)) (e X Y) := by
    apply good_cases hc (pl _) ((pl _).comp (pl _))
    · intro Z Z' k
      exact square
        ((leafPair b X Y).rel_id.tens b (rel M k))
        ((base M X).rel_id.tens b ((base M Y).rel_id.tens b (rel M k)))
        (r X Y Z) (r X Y Z')
        (by simpa only [S.id_tens_id] using S.assoc_nat (S.id X) (S.id Y) k)
    · intro c Z U
      rw [AddFun.comp_cut]
      exact cut_eq
        ((cut M U).whiskerLeft b (leafPair b X Y))
        (((cut M U).whiskerLeft b (base M Y)).whiskerLeft b (base M X))
        (r X Y Z) (c.assoc₃ X Y U)
  obtain ⟨t, ht, et⟩ := Assoc.lift d hp e hx hy hz
  exact ⟨t, ht, fun X Y Z => by rw [et]; exact r X Y Z⟩

theorem constraints : Nonempty b.Constraints := by
  obtain ⟨l, hl, el⟩ := lift_left d hp b hc
  obtain ⟨r, hr, er⟩ := lift_right d hp b hc
  obtain ⟨br, hb, eb⟩ := lift_braid d hp b hc
  obtain ⟨a, ha, ea⟩ := lift_assoc d hp b hc
  exact ⟨{
    assoc := a
    braid := br
    unitLeft := l
    unitRight := r
    assoc_nat := ha
    braid_nat := hb
    unitLeft_nat := hl
    unitRight_nat := hr
    assoc_compat := fun X Y Z => by
      have h := (ea X Y Z).sq.w
      rw [mul_hom, leafPair_hom, mul_hom, leafPair_hom] at h
      exact h
    braid_compat := fun X Y => by
      have h := (eb X Y).sq.w
      rw [leafPair_hom, leafPair_hom] at h
      exact h
    unitLeft_compat := fun X => by
      have h := (el X).sq.w
      rw [leafPair_hom] at h
      exact h
    unitRight_compat := fun X => by
      have h := (er X).sq.w
      rw [leafPair_hom] at h
      exact h }⟩

end OAI.NumberTheory.ShaFiniteness.GenProof
