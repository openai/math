module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Cascade
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Combining bands

For an inclusion of subcomplex diagrams:
* `Clear`: quotient quiet (rooted vanishing and also ordinary vanishing in range).
* `Pay` (given legs): quotient has the rich cohomology we expect.

We can pre- and post-compose a paying inclusion with a clear inclusion.
Thus suppose we have an antitone diagram over ℝ of mono transitions;
one paying interval; and to either side, at that endpoint, clear intervals.
Then the map from upper end (limit) to lower end (colimit) pays as well.

See `Seed.pays` (passing through exact categories).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex

namespace BSD.P3.Absolute.Mobile

open SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {J : Finset ℝ} {X Y Z : Diagram J C} {A : C} {τ : Prop} {p : Fee C}

attribute [local instance] Abelian.hasFiniteBiproducts

def Legs.on (a : Legs X A) (f : X ⟶ Y) : Legs Y A where
  app s := a.app s ≫ f.app s
  along u := by rw [Category.assoc, ← f.naturality, ← Category.assoc,a.along]

def Pay (τ : Prop) (p : Fee C) (f : X ⟶ Y) (a : Legs Y A) : Prop :=
  Rich τ (a.on (cokernel.π f)) p

def Clear (f : X ⟶ Y) : Prop := Quiet (cokernel f)

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem Rooted.middle (l : Rooted X) (r : Rooted Z)
    (e : IsSES f g) : Rooted Y := by
  intro R ne sub n k
  exact (e.map ((Functor.whiskeringLeft _ _ C).obj (toFaces J R) ⋙ (zone J R).cochainFunctor)
    ).les.exactAt₂ n (l ne sub n k) (r ne sub n k)

private lemma Rich.first {a : Legs X A} {b : Legs Y A}
    (size : 4 ≤ J.card) (e : IsSES f g) (l : Rich τ a p)
    (ok : ∀ s, a.app s ≫ f.app s = b.app s) (r : Quiet Z) : Rich τ b p :=
  ⟨Rooted.middle l.root r.root e, (expect_iff (reach_pos size) f (Iso.refl _)
    (fun s => (ok s).trans (Category.id_comp _).symm) (fun _ k =>
      (e.map (F J).cochainFunctor).les.isIso_f _ (r.vanish _ (by omega))
        (r.vanish _ k))).mp l.expect⟩

private lemma Rich.last {a : Legs Y A} {b : Legs Z A}
    (size : 4 ≤ J.card) (e : IsSES f g) (l : Quiet X)
    (ok : ∀ s, a.app s ≫ g.app s = b.app s) (r : Rich τ b p) : Rich τ a p := by
  let s := (e.map (F J).cochainFunctor).les
  exact ⟨Rooted.middle l.root r.root e,
    r.expect.mapped (reach_pos size) g ok
    ⟨fun _ k => s.isIso_g _ (l.vanish _ k.le) (l.vanish _ (by omega)),
      s.mono_g _ (l.vanish _ le_rfl)⟩⟩

private lemma cokernels {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] :
    IsSES (cokernel.map f (f ≫ g) (𝟙 _) g (by simp))
      (cokernel.map (f ≫ g) g f (𝟙 _) (by simp)) := by
  have h := kernelCokernelCompSequence_exact f g
  refine ⟨⟨?_,h.exact 3⟩, (h.exact 2).mono_g ?_,?_⟩
  · exact (kernelCokernelCompSequence f g).sc h.toIsComplex 3 |>.zero
  · have z : IsZero (kernel g) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι g), kernel.ι_of_mono, comp_zero,comp_zero]
    exact z.eq_of_src _ _
  · infer_instance

theorem Pay.before [Mono g] {a : Legs Z A}
    (size : 4 ≤ J.card) (l : Clear f) (r : Pay τ p g a) :
    Pay τ p (f ≫ g) a :=
  Rich.last size (cokernels f g) l (fun s => by
    simp only [Legs.on,Category.assoc,← NatTrans.comp_app,cokernel.map,cokernel.π_desc, Category.id_comp]) r

theorem Pay.after [Mono g] {a : Legs Y A}
    (size : 4 ≤ J.card) (l : Pay τ p f a) (r : Clear g) :
    Pay τ p (f ≫ g) (a.on g) :=
  Rich.first size (cokernels f g) l (fun s => by
    simp only [Legs.on,Category.assoc,← NatTrans.comp_app,cokernel.map,cokernel.π_desc]) r

variable {B : Type*} [Category* B] [Abelian B] (P : C ⥤ B)

abbrev post := (Functor.whiskeringRight (Faces J) C B).obj P

variable [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

lemma Clear.post (h : Clear f) : Clear ((Mobile.post P).map f) :=
  (Quiet.post P h).iso (PreservesCokernel.iso (Mobile.post P) f).symm

lemma Pay.post {a : Legs Y A}
    (size : 4 ≤ J.card) (h : Pay τ p f a) :
    Pay τ (p.post P) ((Mobile.post P).map f) (a.post P) := by
  let e := PreservesCokernel.iso (Mobile.post P) f
  refine Rich.iso size (Rich.post P h) e.inv (fun s => inferInstance) (fun s => ?_)
  simp [e,Legs.on,Legs.post,← NatTrans.comp_app,PreservesCokernel.iso_inv]
  exact congrArg (fun u => P.map (a.app s) ≫ u.app s) (π_comp_cokernelComparison f (Mobile.post P))

lemma Pay.collect {a : Legs Y A} {b : Legs Z A}
    (size : 4 ≤ J.card) (h : Pay τ p f a) (e : IsSES f g)
    (ok : ∀ s, a.app s ≫ g.app s = b.app s) :
    Rich τ b p := by
  let i : Z ≅ cokernel f := e.isCokernel.coconePointUniqueUpToIso (colimit.isColimit _)
  have eq : g ≫ i.hom = cokernel.π f :=
    IsColimit.comp_coconePointUniqueUpToIso_hom e.isCokernel (colimit.isColimit _) .one
  refine Rich.iso size h i.hom (fun _ => inferInstance) (fun s => ?_)
  rw [← ok,Category.assoc,← NatTrans.comp_app, eq]; rfl

variable {ι : Type} [SmallCategory ι]

private lemma refl_zero {X : ι ⥤ C} (h : ∀ i, IsZero (X.obj i)) : IsZero X :=
  (IsZero.iff_id_eq_zero _).mpr (NatTrans.ext (funext fun i => (h i).eq_of_src _ _))

lemma Quiet.evaluated {X : Diagram J (ι ⥤ C)}
    (h : ∀ i, Quiet (X ⋙ (evaluation _ C).obj i)) : Quiet X := by
  constructor
  · intro R ne sub n k
    rw [exactAt_iff_isZero_homology]
    exact refl_zero (fun i => ((h i).root ne sub n k).isZero_homology.of_iso
      (baseH ((evaluation _ C).obj i) (zone J R) (toFaces J R ⋙ X) n).symm)
  · exact fun n k => refl_zero (fun i => ((h i).vanish n k).of_iso
      (baseH ((evaluation _ C).obj i) (F J) X n).symm)

lemma Clear.evaluated {X Y : Diagram J (ι ⥤ C)} {f : X ⟶ Y}
    (h : ∀ i, Clear ((Mobile.post ((evaluation _ C).obj i)).map f)) : Clear f :=
  Quiet.evaluated fun i => Quiet.iso (h i)
    (PreservesCokernel.iso (Mobile.post ((evaluation _ C).obj i)) f)

lemma Clear.iso {X' Y' : Diagram J C} {f' : X' ⟶ Y'}
    (h : Clear f') (i : X ≅ X') (j : Y ≅ Y') (e : f ≫ j.hom = i.hom ≫ f') :
    Clear f :=
  Quiet.iso h (cokernel.mapIso _ _ i j e)

variable {D E : ι ⥤ Diagram J C} {g : D ⟶ E}

private lemma clear_flip (h : ∀ i, Clear (g.app i)) : Clear ((flipFunctor _ _ _).map g) :=
  Clear.evaluated h

lemma clear_lim [HasLimitsOfShape ι C] [HasExactLimitsOfShape ι C]
    (h : ∀ i, Clear (g.app i)) :
    Clear (lim.map g) :=
  have := (lim (J := ι) (C := C)).additive_of_preserves_binary_products
  Clear.iso (Clear.post lim (clear_flip h)) (limIsoFlipCompWhiskerLim.app D)
    (limIsoFlipCompWhiskerLim.app E)
    (limIsoFlipCompWhiskerLim.hom.naturality g)

lemma clear_colim [HasColimitsOfShape ι C] [HasExactColimitsOfShape ι C]
    (h : ∀ i, Clear (g.app i)) :
    Clear (colim.map g) :=
  have := (colim (J := ι) (C := C)).additive_of_preserves_binary_products
  Clear.iso (Clear.post colim (clear_flip h)) (colimIsoFlipCompWhiskerColim.app D)
    (colimIsoFlipCompWhiskerColim.app E)
    (colimIsoFlipCompWhiskerColim.hom.naturality g)

lemma clear_top [HasLimitsOfShape ι C] [HasExactLimitsOfShape ι C]
    {c : Cone D} (h : IsLimit c) (i : ι) (last : IsTerminal i)
    (k : ∀ j, Clear (D.map (last.from j))) : Clear (c.π.app i) := by
  let m : D ⟶ (Functor.const _).obj (D.obj i) :=
    { app j := D.map (last.from j)
      naturality a b f := by
        change D.map f ≫ D.map (last.from b) = D.map (last.from a) ≫ 𝟙 _
        rw [← D.map_comp, Category.comp_id, last.hom_ext (f ≫ last.from b) (last.from a)] }
  have (a b : ι) (f : a ⟶ b) : IsIso (((Functor.const _).obj (D.obj i)).map f) :=
    inferInstanceAs (IsIso (𝟙 _))
  have iso : IsIso (limit.π ((Functor.const _).obj (D.obj i)) i) :=
    isIso_π_of_isTerminal last _
  refine Clear.iso (clear_lim (g := m) k)
    (h.conePointUniqueUpToIso (limit.isLimit D))
    (asIso (limit.π ((Functor.const _).obj (D.obj i)) i)).symm ?_
  change _ ≫ inv (limit.π _ i) = _ ≫ limMap m
  rw [IsIso.comp_inv_eq,Category.assoc,limMap_π]
  change _ = _ ≫ _ ≫ D.map (last.from i)
  rw [last.hom_ext (last.from i) (𝟙 i),D.map_id, Category.comp_id]
  exact (h.conePointUniqueUpToIso_hom_comp _ _).symm

lemma clear_bot [HasColimitsOfShape ι C] [HasExactColimitsOfShape ι C]
    {c : Cocone D} (h : IsColimit c) (i : ι) (b : IsInitial i)
    (k : ∀ j, Clear (D.map (b.to j))) : Clear (c.ι.app i) := by
  let m : (Functor.const _).obj (D.obj i) ⟶ D :=
    { app j := D.map (b.to j)
      naturality s t f := by
        change 𝟙 _ ≫ D.map (b.to t) = D.map (b.to s) ≫ D.map f
        rw [← D.map_comp, Category.id_comp, b.hom_ext (b.to s ≫ f) (b.to t)] }
  have (a b : ι) (f : a ⟶ b) : IsIso (((Functor.const _).obj (D.obj i)).map f) :=
    inferInstanceAs (IsIso (𝟙 _))
  have iso : IsIso (colimit.ι ((Functor.const _).obj (D.obj i)) i) :=
    isIso_ι_of_isInitial b _
  let j := asIso (colimit.ι ((Functor.const _).obj (D.obj i)) i)
  refine Clear.iso (clear_colim (g := m) k) j
    (h.coconePointUniqueUpToIso (colimit.isColimit D)) ?_
  refine Eq.trans ?_ (ι_colimMap m i).symm
  change _ = D.map (b.to i) ≫ _
  rw [b.hom_ext (b.to i) (𝟙 i),D.map_id,Category.id_comp]
  exact h.comp_coconePointUniqueUpToIso_hom _ _


/-! ## Passage to formal ends -/

abbrev Altitude (J : Finset ℝ) (C : Type*) [Category* C] := ℝᵒᵖ ⥤ Diagram J C
open Opposite

/-- Centered and exterior contributions, with two chosen endpoints. -/
structure Seed (τ : Prop) (p : Fee C) (F : Altitude J C) (A : C) where
  l : ℝ
  r : ℝ
  span : l ≤ r
  a : Legs (F.obj (op l)) A
  pay : Pay τ p (F.map (homOfLE span).op) a
  mono : Mono (F.map (homOfLE span).op)
  upperClear {b : ℝ} (k : r ≤ b) : Clear (F.map (homOfLE k).op)
  lowerClear {b : ℝ} (k : b ≤ l) : Clear (F.map (homOfLE k).op)

variable {F : Altitude J C}

abbrev Seed.post (size : 4 ≤ J.card) (h : Seed τ p F A) :
    Seed τ (p.post P) (F ⋙ Mobile.post P) (P.obj A) where
  l := h.l
  r := h.r
  span := h.span
  a := h.a.post P
  pay := h.pay.post P size
  mono :=
    have := h.mono
    (Mobile.post P).map_mono (F.map (homOfLE h.span).op)
  upperClear k := (h.upperClear k).post P
  lowerClear k := (h.lowerClear k).post P

private def ray (S : Set ℝ) : Sᵒᵖ ⥤ ℝᵒᵖ :=
  (Subtype.mono_coe S).functor.op

private lemma right_ray (r : ℝ) : (ray (Set.Ici r)).Initial :=
  Functor.initial_of_exists_of_isCofiltered _
    (fun d => ⟨op ⟨max r d.unop,le_max_left r d.unop⟩,
      ⟨(homOfLE (le_max_right r d.unop)).op⟩⟩)
    (fun _ _ => ⟨_,𝟙 _,Subsingleton.elim _ _⟩)

private lemma left_ray (r : ℝ) : (ray (Set.Iic r)).Final :=
  Functor.final_of_exists_of_isFiltered _
    (fun d => ⟨op ⟨min r d.unop,min_le_left r d.unop⟩,
      ⟨(homOfLE (min_le_right r d.unop)).op⟩⟩)
    (fun _ _ => ⟨_,𝟙 _,Subsingleton.elim _ _⟩)

lemma Seed.upper (h : Seed τ p F A)
    [HasLimitsOfShape (Set.Ici h.r)ᵒᵖ C] [HasExactLimitsOfShape (Set.Ici h.r)ᵒᵖ C]
    (size : 4 ≤ J.card) {t : Cone F} (ht : IsLimit t) :
    Pay τ p (t.π.app (op h.l)) h.a := by
  have := right_ray h.r
  have l : Clear (t.π.app (op h.r)) :=
    clear_top ((Functor.Initial.isLimitWhiskerEquiv (ray (Set.Ici h.r)) _).symm ht)
      (op ⟨_, Set.self_mem_Ici⟩)
      (.ofUniqueHom (fun x => (homOfLE x.unop.property).op) (fun _ _ => rfl))
      (fun x => h.upperClear x.unop.property)
  have := h.mono
  rw [← t.w (homOfLE h.span).op]
  exact Pay.before size l h.pay

lemma Seed.lower (h : Seed τ p F A)
    [HasColimitsOfShape (Set.Iic h.l)ᵒᵖ C] [HasExactColimitsOfShape (Set.Iic h.l)ᵒᵖ C]
    {t : Cocone F} (ht : IsColimit t) :
    Clear (t.ι.app (op h.l)) := by
  have := left_ray h.l
  exact clear_bot ((Functor.Final.isColimitWhiskerEquiv (ray (Set.Iic h.l)) _).symm ht)
    (op ⟨_,Set.self_mem_Iic⟩)
    (.ofUniqueHom (fun x => (homOfLE x.unop.property).op) (fun _ _ => rfl))
    (fun x => h.lowerClear x.unop.property)

/-- Combine. Apply with C=pro base, B=ind pro. -/
theorem Seed.pays (h : Seed τ p F A)
    [HasLimitsOfShape (Set.Ici h.r)ᵒᵖ C] [HasExactLimitsOfShape (Set.Ici h.r)ᵒᵖ C]
    [HasColimitsOfShape (Set.Iic h.l)ᵒᵖ B] [HasExactColimitsOfShape (Set.Iic h.l)ᵒᵖ B]
    (size : 4 ≤ J.card) {c : Cone F} (hc : IsLimit c)
    {t : Cocone (F ⋙ Mobile.post P)} (ht : IsColimit t) (m : Mono (t.ι.app (op h.l))) :
    Pay τ (p.post P)
      ((Mobile.post P).map (c.π.app (op h.l)) ≫ t.ι.app (op h.l))
      ((h.a.post P).on (t.ι.app (op h.l))) :=
  Pay.after (g := t.ι.app (op h.l)) size ((h.upper size hc).post P size)
    ((h.post P size).lower ht)

end BSD.P3.Absolute.Mobile

end OAI.NumberTheory.BirchSwinnertonDyer
