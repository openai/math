module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Pointwise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor

/-!
# Tagged mapping fibers and parts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex mappingFiber

namespace FTag.Relates

variable {S C D : Type*} [Category* C] [Category* D] [Abelian D]
    [Preadditive C] [HasBinaryBiproducts C]
    [Category* S] [Preadditive S] [HasBinaryBiproducts S]

section
variable {X Y X' Y' : CochainComplex D ℤ} {t : FTag X} {u : FTag Y}
    {g : X ⟶ Y} {d : ∀ p, t.child p ⟶ u.child p}

abbrev fiber (r : t.Relates u g d) : FTag (mappingFiber g) where
  child p := mappingFiber (d p)
  kb := map _ _ _ _ r.kb
  bf := map _ _ _ _ r.bf
  ba := map _ _ _ _ r.ba.symm
  ses := isSES_map t.ses u.ses
  mono := inferInstance

lemma fiber_π (r : t.Relates u g d) :
    r.fiber.Relates t (π g) (fun p => π (d p)) :=
  ⟨map_π _ _ _ _ r.kb,(map_π _ _ _ _ r.ba.symm).symm,map_π _ _ _ _ r.bf⟩

variable {t' : FTag X'} {u' : FTag Y'}
    {g' : X' ⟶ Y'} {d' : ∀ p, t'.child p ⟶ u'.child p}

lemma fiber_map (r : t.Relates u g d) (r' : t'.Relates u' g' d')
    {a : X ⟶ X'} {b : Y ⟶ Y'}
    {i : ∀ p, t.child p ⟶ t'.child p} {j : ∀ p, u.child p ⟶ u'.child p}
    (ha : t.Relates t' a i) (hb : u.Relates u' b j)
    (h : a ≫ g' = g ≫ b) :
    r.fiber.Relates r'.fiber (map _ _ _ _ h)
      (fun p => map _ _ _ _ ((ha.comp r').unique (r.comp hb) h p)) := by
  constructor <;> simp only [fiber,← mappingFiber.map_comp]
  · simp only [ha.kb,hb.kb]
  · simp only [ha.ba,hb.ba]
  · simp only [ha.bf,hb.bf]

end
abbrev e (F : S ⥤ C) [F.Additive] := F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- Fiber of a tagged functor applied to φ maps into the fiber. -/
lemma relates_comm {F : S ⥤ D} [F.Additive] (v : FTag F)
    {R T : CochainComplex S ℤ} (φ : R ⟶ T) :
    ((v.chains _).app (mappingFiber φ)).Relates ((v.chains _).relates_map φ).fiber
      (mappingFiber.comm F φ) (fun p => mappingFiber.comm (v.child p) φ) :=
  ⟨comm_natural_nat _ φ _ v.kb,
    (comm_natural_nat _ φ _ v.ba).symm,
    comm_natural_nat _ φ _ v.bf⟩

variable (E : C ⥤ D) [E.Additive]
    {X Y X' Y' : CochainComplex C ℤ} {t : CTags E X} {u : CTags E Y}
    {g : X ⟶ Y} {d : ∀ p, t.child p ⟶ u.child p}

/-- Tag a fiber on actual, with given child arrows; children are literally
the fibers. -/
abbrev fiberOver (r : t.Relates u ((e E).map g) d) :
    CTags E (mappingFiber g) :=
  r.fiber.onward (CategoryTheory.inv (mappingFiber.comm E g))

@[reassoc]
lemma fiberOver_ba (r : t.Relates u ((e E).map g) d) :
    (r.fiberOver E).ba ≫ mappingFiber.comm E g = map _ _ _ _ r.ba.symm :=
  (Category.assoc ..).trans (by rw [IsIso.inv_hom_id,Category.comp_id])


lemma fiberOver_inv (r : t.Relates u ((e E).map g) d) :
    r.fiber.Relates (r.fiberOver E) (CategoryTheory.inv (mappingFiber.comm E g))
      (fun _ => 𝟙 _) :=
  relates_onward ..

lemma fiberOver_comm (r : t.Relates u ((e E).map g) d) :
    (r.fiberOver E).Relates r.fiber (mappingFiber.comm E g) (fun _ => 𝟙 _) :=
  (relates_onward_inv _ _).congr IsIso.inv_inv (fun _ => rfl)

lemma fiberOver_π (r : t.Relates u ((e E).map g) d) :
    (r.fiberOver E).Relates t ((e E).map (π g)) (fun p => π (d p)) :=
  ((r.fiberOver_comm E).comp r.fiber_π).congr (comm_π ..) (fun _ => Category.id_comp _)

variable {t' : CTags E X'} {u' : CTags E Y'}
    {g' : X' ⟶ Y'} {d' : ∀ p, t'.child p ⟶ u'.child p}

lemma fiberOver_map (r : t.Relates u ((e E).map g) d)
    (r' : t'.Relates u' ((e E).map g') d')
    {a : X ⟶ X'} {b : Y ⟶ Y'}
    {i : ∀ p, t.child p ⟶ t'.child p} {j : ∀ p, u.child p ⟶ u'.child p}
    (ha : t.Relates t' ((e E).map a) i) (hb : u.Relates u' ((e E).map b) j)
    (h : a ≫ g' = g ≫ b) :
    (r.fiberOver E).Relates (r'.fiberOver E) ((e E).map (map _ _ _ _ h))
      (fun p => map (d p) (d' p) (i p) (j p)
        ((ha.comp r').unique (r.comp hb)
          (by rw [← Functor.map_comp,h,Functor.map_comp]) p)) := by
  apply (r.fiber_map r' ha hb (by rw [← Functor.map_comp,h,Functor.map_comp])).onward
  rw [IsIso.inv_comp_eq,← Category.assoc,← comm_natural,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id]

variable {F : S ⥤ C} [F.Additive] {R T : CochainComplex S ℤ} (v : FTag (F ⋙ E))
    (φ : R ⟶ T)
    {a : (e F).obj R ⟶ X} {b : (e F).obj T ⟶ Y}
    {i : ∀ p, (e (v.child p)).obj R ⟶ t.child p}
    {j : ∀ p, (e (v.child p)).obj T ⟶ u.child p}

omit [HasBinaryBiproducts C] [HasBinaryBiproducts S] in
lemma over_sq (r : t.Relates u ((e E).map g) d)
    (ha : ((v.chains _).app R).Relates t ((e E).map a) i)
    (hb : ((v.chains _).app T).Relates u ((e E).map b) j)
    (h : a ≫ g = (e F).map φ ≫ b) (p) :
    i p ≫ d p = (e (v.child p)).map φ ≫ j p :=
  (ha.comp r).unique (((v.chains _).relates_map φ).comp hb)
    (((e E).map_comp ..).symm.trans (by rw [h,Functor.map_comp];rfl)) p

set_option backward.isDefEq.respectTransparency false in
lemma fiberOver_mapOver (r : t.Relates u ((e E).map g) d)
    (ha : ((v.chains _).app R).Relates t ((e E).map a) i)
    (hb : ((v.chains _).app T).Relates u ((e E).map b) j)
    (h : a ≫ g = (e F).map φ ≫ b) :
    ((v.chains _).app (mappingFiber φ)).Relates (r.fiberOver E) ((e E).map (mapOver F φ g a b h))
      (fun p => mapOver (v.child p) φ (d p) (i p) (j p) (r.over_sq E v φ ha hb h p)) := by
  refine (((relates_comm v φ).comp
    (((v.chains _).relates_map φ).fiber_map r ha hb
      (((e E).map_comp ..).symm.trans (by rw [h,Functor.map_comp];rfl)))).comp
    (r.fiberOver_inv E)).congr ?_ (fun _ => Category.comp_id _)
  rw [IsIso.comp_inv_eq,mapOver,(e E).map_comp (mappingFiber.comm F φ),Category.assoc,comm_natural,
    ← Category.assoc,comm_comp]
  rfl

end FTag.Relates

namespace FTag

open SharedCat

variable {I D : Type*} [Category* D] [Abelian D]
    {x y : D} {W : I → D}

/-- Parts on actual and children are mutually compatible. -/
structure HasParts (u : FTag y) (U : ∀ i, FTag (W i)) (P : Parts W y)
    (Q : ∀ p, Parts (fun i => (U i).child p) (u.child p)) : Prop where
  π (i) : u.Relates (U i) (P.π i) (fun p => (Q p).π i)

section
variable (U : ∀ i, FTag (W i)) (P : Parts W y)
    {Z : Child → D} (Q : ∀ p, Parts (fun i => (U i).child p) (Z p))

abbrev ofParts : FTag y where
  child := Z
  kb := (Q _).diag (Q _) (fun i => (U i).kb)
  ba := (Q _).diag P (fun i => (U i).ba)
  bf := (Q _).diag (Q _) (fun i => (U i).bf)
  ses := Parts.isSES_of_π _ _ _ _ _ _ _ (Parts.diag_π _ _ _) (Parts.diag_π _ _ _)
    (fun i => (U i).ses)
  mono := (Parts.mono_iff_of_π _ _ _ _ (Parts.diag_π _ _ _)).mpr (fun i => (U i).mono)

lemma hasParts : (ofParts U P Q).HasParts U P Q :=
  ⟨fun i => ⟨Parts.diag_π ..,((Q _).diag_π P (fun i => (U i).ba) i).symm,Parts.diag_π ..⟩⟩

end

namespace HasParts
variable {t : FTag x} {u : FTag y} {U : ∀ i, FTag (W i)} {P : Parts W y}
    {Q : ∀ p, Parts (fun i => (U i).child p) (u.child p)}
    (s : u.HasParts U P Q)

include s

lemma relates_of_π {g : x ⟶ y} {d : ∀ p, t.child p ⟶ u.child p}
    (h : ∀ i, t.Relates (U i) (g ≫ P.π i) (fun p => d p ≫ (Q p).π i)) :
    t.Relates u g d := by
  constructor
  · apply (Q _).π_ext
    intro i
    rw [Category.assoc,Category.assoc,(s.π i).kb,(h i).kb,Category.assoc]
  · apply P.π_ext
    intro i
    rw [Category.assoc,Category.assoc,← (s.π i).ba,← (h i).ba,Category.assoc]
  · apply (Q _).π_ext
    intro i
    rw [Category.assoc,Category.assoc,(s.π i).bf,(h i).bf,Category.assoc]

lemma ι (i) : (U i).Relates u (P.ι i) (fun p => (Q p).ι i) := by
  apply s.relates_of_π
  intro j
  by_cases h : i = j
  · subst j
    simp only [Parts.ι_π]; exact .id _
  · simp only [Parts.ι_π_ne _ h]; exact .zero ..

lemma relates_of_ι {g : y ⟶ x} {d : ∀ p, u.child p ⟶ t.child p}
    (h : ∀ i, (U i).Relates t (P.ι i ≫ g) (fun p => (Q p).ι i ≫ d p)) :
    u.Relates t g d := by
  constructor
  · apply (Q _).ι_ext
    intro i
    rw [← (s.ι i).kb_assoc,(h i).kb,Category.assoc]
  · apply (Q _).ι_ext
    intro i
    rw [(s.ι i).ba_assoc,← (h i).ba,Category.assoc]
  · apply (Q _).ι_ext
    intro i
    rw [← (s.ι i).bf_assoc,(h i).bf,Category.assoc]

lemma maps_of_π {g : x ⟶ y}
    (h : ∀ i, t.Maps (U i) (g ≫ P.π i)) : t.Maps u g :=
  (s.relates_of_π (d := fun p => (Q p).lift fun i => (h i).child p)
    (fun i => by simp only [Parts.lift_π]; exact (h i).relates)).maps

lemma maps_of_ι {g : y ⟶ x}
    (h : ∀ i, (U i).Maps t (P.ι i ≫ g)) : u.Maps t g :=
  (s.relates_of_ι (d := fun p => (Q p).desc fun i => (h i).child p)
    (fun i => by simp only [Parts.ι_desc]; exact (h i).relates)).maps

lemma lift {g : ∀ i, x ⟶ W i} {d : ∀ i p, t.child p ⟶ (U i).child p}
    (h : ∀ i, t.Relates (U i) (g i) (d i)) :
    t.Relates u (P.lift g) (fun p => (Q p).lift fun i => d i p) := by
  apply s.relates_of_π
  intro i
  simp only [Parts.lift_π]; exact h i

lemma desc {g : ∀ i, W i ⟶ x} {d : ∀ i p, (U i).child p ⟶ t.child p}
    (h : ∀ i, (U i).Relates t (g i) (d i)) :
    u.Relates t (P.desc g) (fun p => (Q p).desc fun i => d i p) := by
  apply s.relates_of_ι
  intro i
  simp only [Parts.ι_desc]; exact h i

lemma diag {W' : I → D} {U' : ∀ i, FTag (W' i)} {P' : Parts W' x}
    {Q' : ∀ p, Parts (fun i => (U' i).child p) (t.child p)}
    (s' : t.HasParts U' P' Q')
    {g : ∀ i, W i ⟶ W' i} {d : ∀ i p, (U i).child p ⟶ (U' i).child p}
    (h : ∀ i, (U i).Relates (U' i) (g i) (d i)) :
    u.Relates t (P.diag P' g) (fun p => (Q p).diag (Q' p) fun i => d i p) := by
  apply s.relates_of_ι
  intro i
  simp only [Parts.ι_diag]
  exact (h i).comp (s'.ι i)

end HasParts

variable {C : Type*} [Category* C] [Preadditive C]

lemma hasParts_app {F : C ⥤ D} [F.Additive] (t : FTag F)
    {V : I → C} {z : C} (P : Parts V z) :
    (t.app z).HasParts (fun i => t.app (V i)) (P.map F)
      (fun p => P.map (t.child p)) :=
  ⟨fun i => t.relates_map (P.π i)⟩

lemma HasParts.push {u : FTag y} {U : ∀ i, FTag (W i)} {P : Parts W y}
    {Q : ∀ p, Parts (fun i => (U i).child p) (u.child p)}
    (s : u.HasParts U P Q)
    {D' : Type*} [Category* D'] [Abelian D'] (F : D ⥤ D')
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Additive] :
    (u.push F).HasParts (fun i => (U i).push F) (P.map F)
      (fun p => (Q p).map F) :=
  ⟨fun i => (s.π i).push F⟩

variable {u : FTag y} {U : ∀ i, FTag (W i)} (P : Parts W y)
    (hπ : ∀ i, u.Maps (U i) (P.π i)) (hι : ∀ i, (U i).Maps u (P.ι i))

/-- Recover parts on children given parts on actual. -/
abbrev childParts (p : Child) : Parts (fun i => (U i).child p) (u.child p) where
  ι i := (hι i).child p
  π i := (hπ i).child p
  ι_π i := ((hι i).relates.comp (hπ i).relates).unique (.id _) (P.ι_π _) p
  ι_π_ne h := ((hι _).relates.comp (hπ _).relates).unique (.zero ..) (P.ι_π_ne h) p
  sum_id := ⟨_,(Relates.sum _ _ _ (fun i _ => (hπ i).relates.comp (hι i).relates)).unique
    (.id _) P.total_support p⟩

lemma hasParts_of_maps : u.HasParts U P (childParts P hπ hι) :=
  ⟨fun i => (hπ i).relates⟩

section
variable (V : ∀ i, FTag (W i))
    [Finite I] [∀ p, HasProduct (fun i => (V i).child p)]

/-- Tags on parts, children taken as products. -/
abbrev product : FTag y :=
  ofParts V P (Z := fun p => ∏ᶜ fun i => (V i).child p) (fun _ => Parts.pi _)

lemma hasParts_pi : (product P V).HasParts V P (fun _ => Parts.pi _) :=
  hasParts ..

end
end FTag
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal
