module

public import OAI.NumberTheory.Langlands.Probe.Tower
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
public import OAI.NumberTheory.Langlands.DG.Mill
public import OAI.NumberTheory.Langlands.StableFF
import OAI.NumberTheory.Langlands.DG.Grading

/-!
# A rotor: inverse tower of DG categories

Strict limit criteria imply Milnor sequence on the homotopy category,
gluing objects patched by isomorphisms, and comparison of equivalences.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Limits

set_option backward.isDefEq.lazyProjDelta false

universe u v

variable {A : DGCat.{u}} {B : DGCat.{v}}

namespace Strict

/-- Map on Hom after renaming ends. -/
def toMap (F : Strict A B) {X Y X' Y'} (x : F.obj X = X') (y : F.obj Y = Y') :
    Chain (A.hom X Y) (B.hom X' Y') :=
  x ▸ y ▸ F.map

variable {F : Strict A B} {X Y X' Y'} (x : F.obj X = X') (y : F.obj Y = Y')

lemma toMap_surj (h : F.Fib) : Function.Surjective (F.toMap x y) := by
  subst X' Y'; exact h.surj X Y

lemma toMap_quasi (h : F.QPair X Y) : (F.toMap x y).QuasiIso := by
  subst X' Y'; exact h

lemma toMap_heq (a) : F.toMap x y a ≍ F.map a := by subst X' Y'; rfl

lemma toMap_arr (a) :
    F.h.map a ≫ eqToHom y = eqToHom x ≫ (F.toMap x y).arr a := by
  subst X' Y'
  simp [toMap,F.arr_eq]

end Strict

/-- Strict DG inverse tower. -/
structure Rotor (A : DGCat.{u}) where
  cat : ℕ → DGCat.{u}
  d (i) : Strict (cat (i+1)) (cat i)
  r (i) : Strict A (cat i)
  comp (i) : (d i).comp (r (i+1)) = r i


namespace Rotor

variable (R : Rotor A)

abbrev atO (i) (X) := (R.r i).obj X

lemma eq (i X) : (R.d i).obj (R.atO (i+1) X) = R.atO i X :=
  congrArg (fun F => Strict.obj F X) (R.comp i)

abbrev hom (i) (X Y) := (R.cat i).hom (R.atO i X) (R.atO i Y)

/-- Limit conditions. Extra assumption: vertices detect isomorphisms. -/
structure Valid : Prop where
  fib (i) : (R.d i).Fib
  obj (U : ∀ i, (R.cat i).Obj) (h : ∀ i, (R.d i).obj (U (i+1)) = U i) :
    ∃ X, ∀ i, R.atO i X = U i
  sep {X Y} (a b : A.hom X Y) : (∀ i, (R.r i).map a = (R.r i).map b) → a = b
  glue {X Y n} (x : ∀ i, R.hom i X Y) (deg : ∀ i, Deg n (x i))
      (coh : ∀ i, (R.d i).map (x (i+1)) ≍ x i) :
    ∃ a, Deg n a ∧ ∀ i, (R.r i).map a = x i
  detect {X Y : A.Obj} (a : X ⟶ Y) : (∀ i, IsIso ((R.r i).h.map a)) → IsIso a

variable {R}

section

private def part (G : Gr) (n : ℤ) : G →ₗ[ℚ] G :=
  Gr.lift (fun i => if i = n then (G.piece i).subtype else 0)

lemma gradeSurj {G H : Ch} (f : Chain G H)
    (h : Function.Surjective f) : f.GradeSurj := by
  intro n y hy
  obtain ⟨x,rfl⟩ := h y
  have t (a : G) : Deg n (part G n a) ∧ f (part G n a) = part H n (f a) := by
    refine G.ind (fun a => Deg n (part G n a) ∧ f (part G n a) = part H n (f a)) ?_ ?_ a
    · intro i b hb
      unfold part
      rw [Gr.lift_apply _ hb,Gr.lift_apply _ (f.deg hb)]
      obtain rfl|ne := eq_or_ne i n
      · rw [ite_eq_left rfl,ite_eq_left rfl]
        exact ⟨hb,rfl⟩
      · simp [ne]
    · intro b c hb hc
      rw [map_add,map_add,map_add,map_add,hb.2,hc.2]
      exact ⟨hb.1.add hc.1,rfl⟩
  exact ⟨_,(t x).1,(t x).2.trans (by rw [part,Gr.lift_apply _ hy,ite_eq_left rfl];rfl)⟩

end

namespace Valid

lemma heq_map {F G : Strict A B} (e : F = G) {X Y} (a : A.hom X Y) :
    F.map a ≍ G.map a := by rw [e]

variable (v : R.Valid)

def mill (X Y) : Mill (A.hom X Y) where
  obj i := R.hom i X Y
  leg i := (R.r i).map
  down i := (R.d i).toMap (R.eq i X) (R.eq i Y)
  comm i a := eq_of_heq ((Strict.toMap_heq ..).trans (heq_map (R.comp i) a))
  sep := v.sep _ _
  glue x deg coh := v.glue x deg (fun i => (Strict.toMap_heq ..).symm.trans (heq_of_eq (coh i)))
  surj i := gradeSurj _ (Strict.toMap_surj _ _ (v.fib i))

include v

lemma leg_qpair {X Y}
    (q : ∀ i, (R.d i).QPair (R.atO (i+1) X) (R.atO (i+1) Y))
    (i) : (R.r i).QPair X Y :=
  (v.mill X Y).leg_quasiIso (fun j => Strict.toMap_quasi _ _ (q j)) i

lemma lift {X Y} (a : ∀ i, R.atO i X ⟶ R.atO i Y)
    (coh : ∀ i, (R.d i).h.map (a (i+1)) ≫ eqToHom (R.eq i Y) =
      eqToHom (R.eq i X) ≫ a i) :
    ∃ f : X ⟶ Y, ∀ i, (R.r i).h.map f = a i := by
  obtain ⟨f,h⟩ := (v.mill X Y).glue_H (n := 0) a (fun i =>
    (cancel_epi (eqToHom (R.eq i X))).mp
      ((Strict.toMap_arr ..).symm.trans (coh i)))
  exact ⟨f,fun i => ((R.r i).arr_eq f).symm.trans (h i)⟩

lemma compare {S : Rotor B} (w : S.Valid)
    (F : Strict A B) (G : ∀ i, Strict (R.cat i) (S.cat i))
    (e : ∀ i, (G i).comp (R.r i) = (S.r i).comp F)
    {X Y} (q : ∀ i, (G i).QPair (R.atO i X) (R.atO i Y)) : F.QPair X Y :=
  (v.mill X Y).compare_legs (w.mill _ _) F.map
    (fun i => (G i).toMap
      (congrArg (fun H => H.obj X) (e i))
      (congrArg (fun H => H.obj Y) (e i)))
    (fun i a => by
      symm
      exact eq_of_heq ((Strict.toMap_heq ..).trans (heq_map (e i) a)))
    (fun i => Strict.toMap_quasi _ _ (q i))

omit v in
private lemma rectify (F : Strict A B) (h : F.Fib) (U : A.Obj)
    {X Y : B.Obj} (c : X ≅ Y) (e : F.obj U ≅ Y) :
    ∃ V, ∃ d : V ≅ U, ∃ p : F.obj V = X,
      F.h.map d.hom ≫ e.hom = eqToHom p ≫ c.hom := by
  obtain ⟨V,b,i,p,k⟩ := h.lift_h (e.hom ≫ c.inv) inferInstance
  subst X
  refine ⟨V,(asIso b).symm,rfl,?_⟩
  rw [eqToHom_refl,Category.id_comp]
  apply (cancel_epi (F.h.map b)).mp
  rw [← Category.assoc, ← F.h.map_comp]
  rw [show b ≫ (asIso b).symm.hom = 𝟙 _ from (asIso b).hom_inv_id, F.h.map_id,
    eq_of_heq k, Category.id_comp, Category.assoc,c.inv_hom_id,Category.comp_id]

lemma glue_iso (U : ∀ i, (R.cat i).Obj) (e : ∀ i, (R.d i).obj (U (i+1)) ≅ U i) :
    ∃ X, ∃ d : ∀ i, R.atO i X ≅ U i,
      ∀ i, (R.d i).h.map (d (i+1)).hom ≫ (e i).hom =
        eqToHom (R.eq i X) ≫ (d i).hom := by
  have ex : ∃ (W : ∀ i, (R.cat i).Obj), ∃ d : ∀ i, W i ≅ U i,
      ∀ i, ∃ p : (R.d i).obj (W (i+1)) = W i,
        (R.d i).h.map (d (i+1)).hom ≫ (e i).hom = eqToHom p ≫ (d i).hom := by
    obtain ⟨f,_,c⟩ := thread (fun i (_ : Σ W, W ≅ U i) => True)
      (fun i x y => ∃ p : (R.d i).obj y.1 = x.1,
        (R.d i).h.map y.2.hom ≫ (e i).hom = eqToHom p ≫ x.2.hom)
      ⟨⟨_,.refl _⟩,trivial⟩ (by
        intro i x _
        obtain ⟨V,d,t⟩ := rectify _ (v.fib i) _ x.2 (e i)
        exact ⟨⟨V,d⟩,trivial,t⟩)
    exact ⟨fun i => (f i).1,fun i => (f i).2,c⟩
  obtain ⟨W,d,t⟩ := ex
  obtain ⟨X,k⟩ := v.obj W (fun i => (t i).choose)
  have eq : (fun i => R.atO i X) = W := funext k
  subst W
  exact ⟨X,d,fun i => (t i).choose_spec⟩

lemma ess {S : Rotor B} (w : S.Valid)
    (F : Strict A B) (G : ∀ i, Strict (R.cat i) (S.cat i))
    (e : ∀ i, (G i).comp (R.r i) = (S.r i).comp F)
    (de : ∀ i, (S.d i).comp (G (i+1)) = (G i).comp (R.d i))
    (eqv : ∀ i, (G i).h.IsEquivalence) :
    F.h.EssSurj := by
  have δ (i U) : (S.d i).obj ((G (i+1)).obj U) = (G i).obj ((R.d i).obj U) :=
    congrArg (fun f => f.obj U) (de i)
  constructor
  intro Y
  let U (i) := (G i).h.objPreimage (S.atO i Y)
  let a (i) : (G i).obj (U i) ≅ S.atO i Y := (G i).h.objObjPreimageIso _
  have patch (i) : ∃ c : (R.d i).obj (U (i+1)) ≅ U i,
      (S.d i).h.map (a (i+1)).hom ≫ eqToHom (S.eq i Y) =
        eqToHom (δ i _) ≫ (G i).h.map c.hom ≫ (a i).hom := by
    let b := (eqToIso (δ i _)).symm ≪≫
      (S.d i).h.mapIso (a (i+1)) ≪≫ eqToIso (S.eq i Y) ≪≫ (a i).symm
    refine ⟨(G i).h.preimageIso b, ?_⟩
    simp [b]
  choose c patch using patch
  obtain ⟨X,x,k⟩ := v.glue_iso U c
  have g (i) : S.atO i (F.obj X) = (G i).obj (R.atO i X) :=
    congrArg (fun f => f.obj X) (e i).symm
  let arrow i := eqToHom (g i) ≫ (G i).h.map (x i).hom ≫ (a i).hom
  have coh (i) : (S.d i).h.map (arrow (i+1)) ≫ eqToHom (S.eq i Y) =
      eqToHom (S.eq i (F.obj X)) ≫ arrow i := by
    have z := eqToHom_naturality_assoc (fun H => Strict.h H |>.map (x (i+1)).hom) (de i)
      ((G i).h.map (c i).hom ≫ (a i).hom)
    rw [Strict.comp_h_map,Strict.comp_h_map] at z
    unfold arrow
    rw [Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,eqToHom_map]
    erw [patch,z]
    erw [← Functor.map_comp_assoc,k,Functor.map_comp,eqToHom_map]
    simp only [Category.assoc,eqToHom_trans_assoc]
  obtain ⟨f,hf⟩ := w.lift arrow coh
  have := w.detect f (fun i => by rw [hf]; unfold arrow; infer_instance)
  exact ⟨X,⟨asIso f⟩⟩

omit v in
private lemma q_of_h (s : Stable A) (F : Strict A B) (h : F.h.IsEquivalence) :
    F.QEquiv :=
  ⟨fun X Y => (F.qpair_iff_l X Y).mpr (fun _ _ => ⟨F.h.map_injective,F.h.map_surjective⟩),
    inferInstance⟩

lemma equivalence {S : Rotor B} (w : S.Valid)
    (s : ∀ i, Stable (R.cat i))
    (F : Strict A B) (G : ∀ i, Strict (R.cat i) (S.cat i))
    (e : ∀ i, (G i).comp (R.r i) = (S.r i).comp F)
    (de : ∀ i, (S.d i).comp (G (i+1)) = (G i).comp (R.d i))
    (eqv : ∀ i, (G i).h.IsEquivalence) : F.h.IsEquivalence :=
  Strict.QEquiv.isEquivalence
    ⟨fun _ _ => v.compare w F G e (fun i => (q_of_h (s i) _ (eqv i)).1 _ _),
      v.ess w F G e de eqv⟩

lemma leg_equivalence (s : ∀ i, Stable (R.cat i))
    (q : ∀ i, (R.d i).h.IsEquivalence) (i) :
    (R.r i).h.IsEquivalence := by
  have t (j) : (R.d j).TrivFib := ⟨v.fib j,q_of_h (s _) _ (q j)⟩
  refine Strict.QEquiv.isEquivalence
    ⟨fun _ _ => v.leg_qpair (fun j => (t j).2.1 _ _) i,⟨fun x => ?_⟩⟩
  obtain ⟨u,e,h⟩ := anchored (α := fun j => (R.cat j).Obj) (fun j => (R.d j).obj) (fun j => (t j).obj_surjective) i x
  obtain ⟨X,r⟩ := v.obj u h
  exact ⟨X,⟨eqToIso ((r i).trans e)⟩⟩

end Valid

variable {A : DGCat.{0}} [Stable A] (R : Rotor A) [∀ i, Stable (R.cat i)]

def tower : Probe.Tower A.triCat where
  D i := (R.cat i).triCat
  f i := (R.d i).h
  r i := (R.r i).h
  conn i X := eqToIso (R.eq i X)
  natural i _ _ g := by
    have h := eqToHom_naturality (fun H => Strict.h H |>.map g) (R.comp i)
    rw [Strict.comp_h_map] at h
    exact h
  f_exact i := (R.d i).exact
  r_exact i := (R.r i).exact

lemma Valid.milnor (v : R.Valid) : R.tower.Milnor where
  glue := v.glue_iso
  lift := v.lift
  detect := by
    intro X Y z u h
    refine (v.mill X Y).sep_H (n := 0) (fun i b => ⟨0,?_⟩) (fun i => ?_)
    · let s := (R.cat i).shift (R.atO i X) (-(0-1))
      exact (s.source (R.atO i Y)).injective
        ((z i _ s.susp _).trans (z i _ s.susp _).symm)
    · rw [map_zero]
      exact ((R.r i).arr_eq u).trans (h i)

end Rotor
end OAI.NumberTheory.Langlands.DG
