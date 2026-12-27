module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AdditiveClosure.Tables

/-!
# Tensor on additive closures

If a preadditive category has binary sums and is generated under these
by a full subcategory where a braided additive tensor is given, we can
extend the tensor. See `Generates.extend`.

The proof uses probes as a way to work in matrices while keeping track
of independence of coordinates. Tensor of objects X,Y is specified by
the Gram matrix it should realize, indexed by pairs of probes of X and Y.
Then the preceding file supplies the functorial action on morphisms,
and relabeling of tables provides coherence isomorphisms. Diagram
commutation can be tested on ancestral probes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AdditiveClosure

open CategoryTheory Limits MonoidalCategory

variable {C E : Type*} [Category* E] [Category* C] (J : E ⥤ C) {X Y Z : C}

variable {J} [Preadditive C] [J.Full] [J.Faithful]
variable [MonoidalCategory E]

namespace Product

open Probe

/-- Product of objects in the essential image. -/
def base {A B : E} (e : J.obj A ≅ X) (d : J.obj B ≅ Y) : Product J X Y where
  obj := J.obj (A ⊗ B)
  i p q := J.map (p.dot (iso e) ⊗ₘ q.dot (iso d))
  o p q := J.map ((iso e).dot p ⊗ₘ (iso d).dot q)
  dot p r q s := by
    apply J.map_injective
    rw [map_dot]
    change J.map (_ ⊗ₘ _) ≫ J.map (_ ⊗ₘ _) = _
    have x : p.dot (iso e) ≫ (iso e).dot r = p.dot r := by
      apply J.map_injective
      simp [iso]
    have y : q.dot (iso d) ≫ (iso d).dot s = q.dot s := by
      apply J.map_injective
      simp [iso]
    erw [← J.map_comp, tensorHom_comp_tensorHom, x, y]
  total := by
    intro P h _
    specialize h (iso e, iso d)
    change P (J.map (_ ⊗ₘ _) ≫ J.map (_ ⊗ₘ _)) at h
    erw [dot_iso, dot_iso, id_tensorHom_id, J.map_id, Category.id_comp] at h
    exact h

def flip [BraidedCategory E] (T : Product J Y X) : Product J X Y where
  obj := T.obj
  i p q := J.map (β_ _ _).hom ≫ (T.pair q p).i
  o p q := (T.pair q p).o ≫ J.map (β_ _ _).inv
  dot p r q s := by
    apply J.map_injective
    rw [map_dot]
    change (J.map _ ≫ (T.pair q p).i) ≫ (T.pair s r).o ≫ J.map _ = _
    erw [Category.assoc, ← Category.assoc (T.pair q p).i, ← map_dot, T.dot,
      ← J.map_comp, ← J.map_comp, ← Category.assoc, ← BraidedCategory.braiding_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  total := by
    intro P h add
    refine T.total P ?_ add
    rintro ⟨q,p⟩
    specialize h (p,q)
    change P ((_ ≫ J.map _) ≫ J.map _ ≫ _) at h
    erw [Category.assoc, Iso.map_inv_hom_id_assoc] at h
    exact h

variable [Preadditive E] [J.Additive] [MonoidalPreadditive E]

open MonoidalPreadditive

lemma zero (T : Product J X Y) (p : Probe J X) (q : Probe J Y) (hi : p.i = 0) (ho : p.o = 0) :
    (T.pair p q).i = 0 ∧ (T.pair p q).o = 0 := by
  constructor
  · apply T.total.ext'
    rintro ⟨r,s⟩
    have h : p.dot r = 0 := J.map_injective (by simp [hi])
    erw [← map_dot, T.dot, h, zero_tensor, J.map_zero, zero_comp]
  · apply T.total.ext
    rintro ⟨r,s⟩
    have h : r.dot p = 0 := J.map_injective (by simp [ho])
    erw [← map_dot, T.dot, h, zero_tensor, J.map_zero, comp_zero]

variable {X₁ X₂ : C} [HasBinaryBiproducts C] (s : SumFrame X₁ X₂ X)
  (T : Product J X₁ Y) (U : Product J X₂ Y)

abbrev sumData : ProductData J X Y where
  obj := T.obj ⊞ U.obj
  i p q := biprod.lift (T.pair (p.act s.fst s.inl) q).i (U.pair (p.act s.snd s.inr) q).i
  o p q := biprod.desc (T.pair (p.act s.fst s.inl) q).o (U.pair (p.act s.snd s.inr) q).o

lemma sumTotal : Total (fun a : _ × _ => (sumData s T U).pair a.1 a.2) := by
  intro P h add
  erw [← biprod.total]
  apply add
  · refine T.total.affine _ _ _ ?_ add
    rintro ⟨p,q⟩
    let r := p.act s.inl s.fst
    let a := r.act s.fst s.inl
    let b := r.act s.snd s.inr
    obtain ⟨hi,ho⟩ := U.zero b q (by simp [b,r,act]) (by simp [b,r,act])
    have ha : a = p := by simp [a,r,act]
    specialize h (r,q)
    change P (biprod.desc _ _ ≫ biprod.lift _ _) at h
    erw [biprod.desc_eq, biprod.lift_eq, hi, ho, comp_zero, zero_comp, add_zero,
      add_zero, Category.assoc] at h
    rw [← ha]
    exact h
  · refine U.total.affine _ _ _ ?_ add
    rintro ⟨p,q⟩
    let r := p.act s.inr s.snd
    let a := r.act s.snd s.inr
    let b := r.act s.fst s.inl
    obtain ⟨hi,ho⟩ := T.zero b q (by simp [b,r,act]) (by simp [b,r,act])
    have ha : a = p := by simp [a,r,act]
    specialize h (r,q)
    change P (biprod.desc _ _ ≫ biprod.lift _ _) at h
    erw [biprod.desc_eq, biprod.lift_eq, hi, ho, comp_zero, zero_comp, zero_add,
      zero_add, Category.assoc] at h
    rw [← ha]
    exact h

def sum : Product J X Y where
  toProductData := sumData s T U
  total := sumTotal s T U
  dot p r q v := by
    have h : (p.act s.fst s.inl).dot (r.act s.fst s.inl) +
        (p.act s.snd s.inr).dot (r.act s.snd s.inr) = p.dot r := by
      apply J.map_injective
      erw [J.map_add, map_dot, map_dot, map_dot]
      simpa [act, Preadditive.add_comp, Preadditive.comp_add, -SumFrame.total] using
        congrArg (fun f => p.i ≫ f ≫ r.o) s.total
    apply J.map_injective
    rw [map_dot]
    change biprod.lift _ _ ≫ biprod.desc _ _ = _
    erw [biprod.lift_desc, ← map_dot, ← map_dot, T.dot, U.dot,
      ← J.map_add, ← add_tensor, h]

lemma nonempty [BraidedCategory E] (g : Generates J) (X Y : C) : Nonempty (Product J X Y) :=
  g (fun X => Nonempty (Product J X Y))
    (fun {A X} e => (g (fun Y => Nonempty (Product J Y X))
      (fun d => ⟨base d e⟩)
      (by rintro _ _ _ t ⟨x⟩ ⟨y⟩; exact ⟨sum t x y⟩) Y).map flip)
    (by rintro _ _ _ t ⟨x⟩ ⟨y⟩; exact ⟨sum t x y⟩) X

end Product

/-! ## Coherence -/

variable (J) [Preadditive E] [J.Additive] [MonoidalPreadditive E]

structure System where
  gen : Generates J
  T (X Y : C) : Product J X Y

variable {J}

namespace System

variable (d : System J)

open Probe

abbrev prod (X Y : C) : C := (d.T X Y).obj

abbrev mul (p : Probe J X) (q : Probe J Y) : Probe J (d.prod X Y) :=
  (d.T X Y).pair p q

lemma exists_left (X : C) : ∃ e : d.prod (J.obj (𝟙_ E)) X ≅ X,
    ∀ p, Sq (d.mul (self J _) p) p (λ_ p.A).hom e.hom := by
  obtain ⟨e,h⟩ := ((d.T _ _).total_pair (Total.self J (𝟙_ E)) (d.gen.total X)).relabel_iso
    (d.gen.total X) (Equiv.punitProd _) (fun i => λ_ i.2.A)
    (fun _ _ => by erw [Product.dot, dot_self, id_tensorHom, leftUnitor_naturality]; rfl)
  exact ⟨e, fun p => h ((),p)⟩

lemma exists_right (X : C) : ∃ e : d.prod X (J.obj (𝟙_ E)) ≅ X,
    ∀ p, Sq (d.mul p (self J _)) p (ρ_ p.A).hom e.hom := by
  obtain ⟨e,h⟩ := ((d.T _ _).total_pair (d.gen.total X) (Total.self J (𝟙_ E))).relabel_iso
    (d.gen.total X) (Equiv.prodPUnit _) (fun i => ρ_ i.1.A)
    (fun _ _ => by erw [Product.dot, dot_self, tensorHom_id, rightUnitor_naturality]; rfl)
  exact ⟨e, fun p => h (p,())⟩

lemma exists_assoc (X Y Z : C) : ∃ e : d.prod (d.prod X Y) Z ≅ d.prod X (d.prod Y Z),
    ∀ p q r, Sq (d.mul (d.mul p q) r) (d.mul p (d.mul q r)) (α_ p.A q.A r.A).hom e.hom := by
  obtain ⟨e,h⟩ := ((d.T _ _).total_pair (d.T X Y).total (d.gen.total Z)).relabel_iso
    ((d.T _ _).total_pair (d.gen.total X) (d.T Y Z).total)
    (Equiv.prodAssoc ..) (fun i => α_ i.1.1.A i.1.2.A i.2.A)
    (fun _ _ => by
      erw [Product.dot, Product.dot, Product.dot, Product.dot]
      exact associator_naturality ..)
  exact ⟨e, fun p q r => h ((p,q),r)⟩

omit [J.Faithful] [Preadditive E] [J.Additive] [MonoidalPreadditive E] in
lemma exists_braid [BraidedCategory E] (X Y : C) :
    ∃ e : d.prod X Y ≅ d.prod Y X,
      ∀ p q, Sq (d.mul p q) (d.mul q p) (β_ p.A q.A).hom e.hom := by
  obtain ⟨e,h⟩ := (d.T X Y).total.relabel_iso (d.T Y X).total
    (Equiv.prodComm ..) (fun i => β_ i.1.A i.2.A)
    (fun _ _ => by erw [Product.dot, Product.dot]; exact BraidedCategory.braiding_naturality ..)
  exact ⟨e, fun p q => h (p,q)⟩

@[instance_reducible] def raw : MonoidalCategoryStruct C where
  tensorObj := d.prod
  tensorHom := (d.T _ _).map (d.T _ _)
  whiskerLeft X _ _ f := (d.T _ _).map (d.T _ _) (𝟙 X) f
  whiskerRight f X := (d.T _ _).map (d.T _ _) f (𝟙 X)
  tensorUnit := J.obj (𝟙_ E)
  associator X Y Z := (d.exists_assoc X Y Z).choose
  leftUnitor X := (d.exists_left X).choose
  rightUnitor X := (d.exists_right X).choose

variable (J) in
abbrev unit := self J (𝟙_ E)

variable (p : Probe J X) (q : Probe J Y) (r : Probe J Z)

lemma ass : letI := d.raw
    Sq (d.mul (d.mul p q) r) (d.mul p (d.mul q r)) (α_ p.A q.A r.A).hom (α_ X Y Z).hom :=
  (d.exists_assoc X Y Z).choose_spec ..

lemma lu : letI := d.raw
    Sq (d.mul (unit J) p) p (λ_ p.A).hom (λ_ X).hom :=
  (d.exists_left X).choose_spec ..

lemma ru : letI := d.raw
    Sq (d.mul p (unit J)) p (ρ_ p.A).hom (ρ_ X).hom :=
  (d.exists_right X).choose_spec ..

section
variable {p q} {X' Y' : C} {p' : Probe J X'} {q' : Probe J Y'}
  {f : X ⟶ X'} {g : Y ⟶ Y'} {a : p.A ⟶ p'.A} {b : q.A ⟶ q'.A}

lemma tensor (h : Sq p p' a f) (k : Sq q q' b g) : letI := d.raw
    Sq (d.mul p q) (d.mul p' q') (a ⊗ₘ b) (f ⊗ₘ g) :=
  (d.T _ _).sq _ h k

lemma wl (p : Probe J X) (k : Sq q q' b g) : letI := d.raw
    Sq (d.mul p q) (d.mul p q') (p.A ◁ b) (X ◁ g) := by
  erw [← id_tensorHom]
  exact d.tensor p.id k

lemma wr (h : Sq p p' a f) (q : Probe J Y) : letI := d.raw
    Sq (d.mul p q) (d.mul p' q) (a ▷ q.A) (f ▷ Y) := by
  erw [← tensorHom_id]
  exact d.tensor h q.id

lemma total {I K : Type*} {p : I → Probe J X} {q : K → Probe J Y}
    (hp : Total p) (hq : Total q) : Total (fun a : I × K => d.mul (p a.1) (q a.2)) :=
  (d.T _ _).total_pair hp hq

end

@[instance_reducible] def mon : MonoidalCategory C where
  toMonoidalCategoryStruct := d.raw
  tensorHom_def {X X' Y Y'} f g := by
    simpa using! ((d.T _ _).comp (d.T _ _) (d.T _ _) f (𝟙 Y) (𝟙 X') g).symm
  id_tensorHom_id X Y := (d.T X Y).id
  tensorHom_comp_tensorHom := (d.T _ _).comp (d.T _ _) (d.T _ _)
  whiskerLeft_id X Y := (d.T X Y).id
  id_whiskerRight X Y := (d.T X Y).id
  associator_naturality {X Y Z} _ _ _ f g h :=
    (d.total (d.T X Y).total (d.gen.total Z)).ext fun ⟨⟨p,q⟩,r⟩ =>
      ((d.tensor (d.tensor (p.fwd f) (q.fwd g)) (r.fwd h)).pipe (d.ass _ _ _)).matching
        ((d.ass p q r).pipe (d.tensor (p.fwd f) (d.tensor (q.fwd g) (r.fwd h))))
        (associator_naturality ..)
  leftUnitor_naturality {X} _ f :=
    (d.total (Total.self J (𝟙_ E)) (d.gen.total X)).ext fun ⟨_,p⟩ =>
      ((d.wl (unit J) (p.fwd f)).pipe (d.lu _)).matching
        ((d.lu p).pipe (p.fwd f)) (leftUnitor_naturality ..)
  rightUnitor_naturality {X} _ f :=
    (d.total (d.gen.total X) (Total.self J (𝟙_ E))).ext fun ⟨p,_⟩ =>
      ((d.wr (p.fwd f) (unit J)).pipe (d.ru _)).matching
        ((d.ru p).pipe (p.fwd f)) (rightUnitor_naturality ..)
  pentagon X Y Z W :=
    (d.total (d.total (d.T X Y).total (d.gen.total Z)) (d.gen.total W)).ext fun ⟨⟨⟨p,q⟩,r⟩,s⟩ =>
      ((d.wr (d.ass p q r) s).pipe ((d.ass ..).pipe (d.wl p (d.ass q r s)))).matching
        ((d.ass _ r s).pipe (d.ass p q _)) (pentagon ..)
  triangle X Y :=
    (d.total (d.total (d.gen.total X) (Total.self J (𝟙_ E))) (d.gen.total Y)).ext
      fun ⟨⟨p,_⟩,q⟩ =>
        ((d.ass p (unit J) q).pipe (d.wl p (d.lu q))).matching (d.wr (d.ru p) q) (triangle ..)

lemma preadd : letI := d.mon; MonoidalPreadditive C :=
  letI := d.mon
  { whiskerLeft_add := (d.T _ _).add₂ (d.T _ _) _
    add_whiskerRight f g := (d.T _ _).add₁ (d.T _ _) f g _
    whiskerLeft_zero {X Y Z} := by
      simpa using! (d.T X Y).add₂ (d.T X Z) (𝟙 X) 0 0
    zero_whiskerRight {X Y Z} := by
      simpa using! (d.T Y X).add₁ (d.T Z X) 0 0 (𝟙 X) }

section
variable [BraidedCategory E]

omit [J.Faithful] [Preadditive E] [J.Additive] [MonoidalPreadditive E] in
lemma br : Sq (d.mul p q) (d.mul q p) (β_ p.A q.A).hom (d.exists_braid X Y).choose.hom :=
  (d.exists_braid X Y).choose_spec ..

open BraidedCategory

@[instance_reducible] def braid : letI := d.mon; BraidedCategory C :=
  letI := d.mon
  { braiding X Y := (d.exists_braid X Y).choose
    braiding_naturality_right X {Y} _ f :=
      (d.T X Y).total.ext fun ⟨p,q⟩ =>
        ((d.wl p (q.fwd f)).pipe (d.br ..)).matching
          ((d.br p q).pipe (d.wr (q.fwd f) p)) (braiding_naturality_right ..)
    braiding_naturality_left {X} _ f Y :=
      (d.T X Y).total.ext fun ⟨p,q⟩ =>
        ((d.wr (p.fwd f) q).pipe (d.br ..)).matching
          ((d.br p q).pipe (d.wl q (p.fwd f))) (braiding_naturality_left ..)
    hexagon_forward X Y Z :=
      (d.total (d.T X Y).total (d.gen.total Z)).ext fun ⟨⟨p,q⟩,r⟩ =>
        ((d.ass p q r).pipe ((d.br ..).pipe (d.ass ..))).matching
          ((d.wr (d.br p q) r).pipe ((d.ass ..).pipe (d.wl q (d.br p r)))) (hexagon_forward ..)
    hexagon_reverse X Y Z :=
      (d.total (d.gen.total X) (d.T Y Z).total).ext fun ⟨p,q,r⟩ =>
        ((d.ass p q r).inv.pipe ((d.br ..).pipe (d.ass ..).inv)).matching
          ((d.wl p (d.br q r)).pipe ((d.ass ..).inv.pipe (d.wr (d.br p r) q))) (hexagon_reverse ..) }

end

lemma symmetry [BraidedCategory E] (h : ∀ X Y : E, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _)
    (X Y : C) :
    letI := d.mon; letI := d.braid
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ :=
  (d.T X Y).total.ext fun ⟨p,q⟩ =>
    ((d.br p q).pipe (d.br q p)).matching (d.mul p q).id (h ..)

lemma single (A B : E) :
    Total (fun _ : Unit => d.mul (self J A) (self J B)) :=
  (d.total (Total.self J A) (Total.self J B)).equiv (Equiv.punitProd Unit).symm

lemma exists_mu (A B : E) :
    ∃ e : d.prod (J.obj A) (J.obj B) ≅ J.obj (A ⊗ B),
      Sq (d.mul (self J A) (self J B)) (self J (A ⊗ B)) (𝟙 (A ⊗ B)) e.hom := by
  obtain ⟨e,h⟩ := (d.single A B).relabel_iso (Total.self J (A ⊗ B)) (Equiv.refl _)
    (fun _ => Iso.refl (A ⊗ B)) (fun _ _ => by
      erw [Product.dot, dot_self, dot_self, id_tensorHom_id, dot_self]; rfl)
  exact ⟨e, h ()⟩

lemma mu (A B : E) :
    Sq (d.mul (self J A) (self J B)) (self J (A ⊗ B))
      (𝟙 (A ⊗ B)) (d.exists_mu A B).choose.hom :=
  (d.exists_mu A B).choose_spec

def core : letI := d.mon; J.CoreMonoidal :=
  letI := d.mon
  { εIso := Iso.refl _
    μIso A B := (d.exists_mu A B).choose
    μIso_hom_natural_left {A} _ f B :=
      (d.single A B).ext fun _ =>
        ((d.wr (self_sq J f) (self J B)).pipe (d.mu ..)).matching
          ((d.mu A B).pipe (self_sq J (f ▷ B))) (by erw [Category.comp_id, Category.id_comp]; rfl)
    μIso_hom_natural_right {B} _ A f :=
      (d.single A B).ext fun _ =>
        ((d.wl (self J A) (self_sq J f)).pipe (d.mu ..)).matching
          ((d.mu A B).pipe (self_sq J (A ◁ f))) (by erw [Category.comp_id, Category.id_comp]; rfl)
    associativity A B S :=
      (d.total (d.single A B) (Total.self J S)).ext fun _ =>
        ((d.wr (d.mu A B) (self J S)).pipe
          ((d.mu ..).pipe (self_sq J (α_ A B S).hom))).matching
          ((d.ass ..).pipe ((d.wl (self J A) (d.mu B S)).pipe (d.mu ..))) (by
            erw [id_whiskerRight, whiskerLeft_id, Category.id_comp,
              Category.id_comp, Category.id_comp, Category.comp_id]; rfl)
    left_unitality A := by
      erw [Iso.refl_hom, id_whiskerRight, Category.id_comp]
      exact (d.single _ A).ext fun _ =>
        (d.lu (self J A)).matching ((d.mu ..).pipe (self_sq J _)) (Category.id_comp _).symm
    right_unitality A := by
      erw [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
      exact (d.single A _).ext fun _ =>
        (d.ru (self J A)).matching ((d.mu ..).pipe (self_sq J _)) (Category.id_comp _).symm }

@[instance_reducible] def braided [BraidedCategory E] :
    letI := d.mon; letI := d.braid
    J.Braided :=
  letI := d.mon
  letI := d.braid
  { toMonoidal := d.core.toMonoidal
    braided A B :=
      (d.single A B).ext fun _ =>
        ((d.mu A B).pipe (self_sq J (β_ A B).hom)).matching
          ((d.br ..).pipe (d.mu B A)) (by erw [Category.id_comp, Category.comp_id]; rfl) }

end System

variable (J) [BraidedCategory E]

structure Extension where
  [mon : MonoidalCategory C]
  [preadd : MonoidalPreadditive C]
  [braid : BraidedCategory C]
  [braided : J.Braided]
  symmetry (h : ∀ X Y : E, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _) (X Y : C) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _

variable {J}

/-- Extend braided additive tensor to binary additive closure. -/
theorem Generates.extend [HasBinaryBiproducts C] (g : Generates J) :
    Nonempty (Extension J) :=
  let d : System J := ⟨g, fun X Y => (Product.nonempty g X Y).some⟩
  ⟨{ mon := d.mon
     preadd := d.preadd
     braid := d.braid
     braided := d.braided
     symmetry := d.symmetry }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AdditiveClosure
