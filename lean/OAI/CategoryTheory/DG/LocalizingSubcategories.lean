import OAI.CategoryTheory.DG.CompactGeneration

/-!
Exact functors preserving coproducts can be compared on compact generators and restricted to
localizing subcategories.
-/

/-! ## Checking equivalence on generators -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive

universe v v' u u'

universe v'' u''

namespace CofiberCalculus

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]
variable {E : Type u''} [Category.{v''} E]

theorem Sums.id : Sums (𝟭 C) := fun _ _ _ _ h => h

theorem Sums.comp {F : C ⥤ D} {G : D ⥤ E} (f : Sums F) (g : Sums G) :
    Sums (F ⋙ G) := fun _ _ _ _ h => g (f h)

theorem Sums.iso {F G : C ⥤ D} (f : Sums F) (e : F ≅ G) : Sums G :=
  fun _ _ _ _ h => (f h).of_iso (fun _ => e.app _) (e.app _) (fun _ => e.hom.naturality _)

section
variable [Preadditive C] [Preadditive D] [Preadditive E]

private theorem diag {F : C ⥤ D} (h : Sums F)
    [F.PreservesZeroMorphisms] {x y : C} {a : Bool → (x ⟶ y)} (s : IsSum a) :
    F.map (a false + a true) = F.map (a false) + F.map (a true) := by
  obtain ⟨r⟩ := s.hasProjections
  have ortho {i j} (ne : i ≠ j) : F.map (a i) ≫ F.map (r.p j) = 0 := by
    rw [← F.map_comp, r.other ne, F.map_zero]
  have self (i) : F.map (a i) ≫ F.map (r.p i) = 𝟙 _ := by
    rw [← F.map_comp, r.self, F.map_id]
  have ft : false ≠ true := by decide
  have id : 𝟙 (F.obj y) = F.map (r.p false) ≫ F.map (a false) +
      F.map (r.p true) ≫ F.map (a true) := by
    refine (h s).hom_ext fun i => ?_
    cases i <;> simp only [comp_id, comp_add, ← assoc, self, ortho ft, ortho ft.symm,
      id_comp, zero_comp, add_zero, zero_add]
  have proj (i) : F.map (a false + a true) ≫ F.map (r.p i) = 𝟙 _ := by
    cases i <;> simp only [← F.map_comp, add_comp, r.self, r.other ft, r.other ft.symm,
      add_zero, zero_add, F.map_id]
  rw [← comp_id (F.map _), id]
  simp only [comp_add, ← assoc, proj, id_comp]

theorem Sums.additive [HasCoproducts.{0} C] {F : C ⥤ D} (h : Sums F) : F.Additive := by
  have : F.PreservesZeroMorphisms := by
    constructor
    intro x y
    let v : Empty → C := fun _ => x
    have e : F.map (0 : ∐ v ⟶ y) = 0 :=
      (h (IsSum.sigma v)).hom_ext (fun i => i.elim)
    rw [← show (0 : x ⟶ ∐ v) ≫ (0 : ∐ v ⟶ y) = 0 from comp_zero, F.map_comp, e, comp_zero]
  constructor
  intro x y f g
  let a := Sigma.ι (fun _ : Bool => x)
  have s : IsSum a := IsSum.sigma _
  obtain ⟨p, hp⟩ := s.exists_desc (fun i => cond i g f)
  have l : a false ≫ p = f := hp false
  have r : a true ≫ p = g := hp true
  rw [← l, ← r, ← add_comp, F.map_comp, diag h s, add_comp, ← F.map_comp, ← F.map_comp]

end

/-- Naturality condition for comparing two Hom functors. -/
def NaturalityPrecomp {F : C ⥤ D} {G : C ⥤ E} {d : D} {e : E}
    (t : ∀ x, (F.obj x ⟶ d) → (G.obj x ⟶ e)) : Prop :=
  ∀ ⦃x y : C⦄ (f : x ⟶ y) (v), t x (F.map f ≫ v) = G.map f ≫ t y v

variable {F : C ⥤ D} {G : C ⥤ E} {d : D} {e : E}
variable {t : ∀ x, (F.obj x ⟶ d) → (G.obj x ⟶ e)}

open Function (Bijective)

theorem NaturalityPrecomp.iso (n : NaturalityPrecomp t) {x y : C} (i : x ≅ y)
    (h : Bijective (t x)) : Bijective (t y) := by
  constructor
  · intro u v eq
    rw [← cancel_epi (F.map i.hom)]
    apply h.injective
    rw [n, n, eq]
  · intro u
    obtain ⟨v, hv⟩ := h.surjective (G.map i.hom ≫ u)
    refine ⟨F.map i.inv ≫ v, ?_⟩
    rw [n, hv, ← assoc, ← G.map_comp, i.inv_hom_id, G.map_id, id_comp]

theorem NaturalityPrecomp.sums (n : NaturalityPrecomp t) (f : Sums F) (g : Sums G)
    {I : Type} {x : I → C} {y : C} {a : ∀ i, x i ⟶ y} (s : IsSum a)
    (h : ∀ i, Bijective (t (x i))) : Bijective (t y) := by
  constructor
  · intro u v eq
    exact (f s).hom_ext fun i => (h i).injective (by rw [n, n, eq])
  · intro u
    choose v hv using fun i => (h i).surjective (G.map (a i) ≫ u)
    obtain ⟨p, hp⟩ := (f s).exists_desc v
    exact ⟨p, (g s).hom_ext fun i => by rw [← n, hp, hv]⟩

variable [Preadditive C] [Preadditive D] [Preadditive E]

theorem NaturalityPrecomp.sub [HasCoproducts.{0} C] (n : NaturalityPrecomp t)
    (f : Sums F) (g : Sums G) (x) (u v) : t x (u - v) = t x u - t x v := by
  have := f.additive
  have := g.additive
  let a := Sigma.ι (fun _ : Bool => x)
  have s : IsSum a := IsSum.sigma _
  obtain ⟨p, hp⟩ := (f s).exists_desc (fun i => cond i v u)
  have l : F.map (a false) ≫ p = u := hp false
  have r : F.map (a true) ≫ p = v := hp true
  rw [← l, ← r, ← sub_comp, ← F.map_sub, n, n, n, G.map_sub, sub_comp]

variable [CofiberCalculus C] [CofiberCalculus D] [CofiberCalculus E]

/-- Five lemma, for comparing cohomological functors. -/
theorem NaturalityPrecomp.cone (n : NaturalityPrecomp t)
    (sub : ∀ x u v, t x (u - v) = t x u - t x v)
    (f : Exact F) (g : Exact G)
    {x y z : C} {a : x ⟶ y} {b : y ⟶ z} (ab : ExactPair a b)
    (hx : Bijective (t x)) (hy : Bijective (t y))
    (hsx : Bijective (t (susp.obj x))) (hsy : Bijective (t (susp.obj y))) :
    Bijective (t z) := by
  obtain ⟨c, bc, ca⟩ := rotate ab
  have zro (x) : t x 0 = 0 := by simpa only [sub_self] using sub x 0 0
  constructor
  · intro u v eq
    have huv : t z (u - v) = 0 := by rw [sub, eq, sub_self]
    obtain ⟨p, hp⟩ := right (f bc) (u - v)
      (hy.injective (by rw [n, huv, comp_zero, zro]))
    obtain ⟨q, hq⟩ := right (g ca) (t _ p) (by rw [← n, hp, huv])
    obtain ⟨r, rfl⟩ := hsy.surjective q
    have : F.map (susp.map a) ≫ r = p := hsx.injective (by rw [n, hq])
    rw [← sub_eq_zero, ← hp, ← this, ← assoc, zero (f ca), zero_comp]
  · intro u
    obtain ⟨p, hp⟩ := hy.surjective (G.map b ≫ u)
    obtain ⟨q, rfl⟩ := right (f ab) p
      (hx.injective (by rw [n, hp, ← assoc, zero (g ab), zero_comp, zro]))
    obtain ⟨r, hr⟩ := right (g bc) (t z q - u) (by rw [comp_sub, ← n, hp, sub_self])
    obtain ⟨v, rfl⟩ := hsx.surjective r
    exact ⟨q - F.map c ≫ v, by rw [sub, n, hr, sub_sub_cancel]⟩

theorem Exact.id : Exact (𝟭 C) := fun _ _ _ _ _ h => h

theorem Exact.comp {F : C ⥤ D} {G : D ⥤ E} (f : Exact F) (g : Exact G) :
    Exact (F ⋙ G) := fun _ _ _ _ _ h => g (f h)

theorem Exact.iso {F G : C ⥤ D} (f : Exact F) (e : F ≅ G) : Exact G :=
  fun _ _ _ _ _ h => CofiberCalculus.iso (f h) (e.app _) (e.app _) (e.app _)
    (e.hom.naturality _) (e.hom.naturality _)

/-- Nonnegative shifts. -/
def iterSusp : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n+1 => iterSusp n ⋙ susp

theorem iterSusp_exact (n : ℕ) : Exact (iterSusp (C := C) n) := by
  induction n with
  | zero => exact Exact.id
  | succ n ih => exact ih.comp (fun _ _ _ f g h => (shift f g).mp h)

theorem iterSusp_sums (n : ℕ) : Sums (iterSusp (C := C) n) := by
  induction n with
  | zero => exact Sums.id
  | succ n ih => exact ih.comp (sums_of_preserves susp)

variable {I : Type} {k : I → C}

theorem Suspends.iterSusp_iso (hk : Suspends k) (i) (n : ℕ) :
    ∃ j, Nonempty ((iterSusp n).obj (k i) ≅ k j) := by
  induction n with
  | zero => exact ⟨i, ⟨Iso.refl _⟩⟩
  | succ n ih =>
    obtain ⟨j, ⟨e⟩⟩ := ih
    obtain ⟨l, ⟨f⟩⟩ := hk j
    exact ⟨l, ⟨susp.mapIso e ≪≫ f⟩⟩

variable [HasCoproducts.{0} C]

/-- Closure lemma for properties requiring cone hypotheses on both endpoints and their
suspensions. -/
theorem CompactGenerators.allIterSusp (hk : CompactGenerators k)
    {P : C → Prop}
    (iso : ∀ ⦃x y : C⦄, (x ≅ y) → P x → P y)
    (sums : ∀ ⦃J : Type⦄ ⦃x : J → C⦄ ⦃y : C⦄ ⦃a : ∀ i, x i ⟶ y⦄,
      IsSum a → (∀ i, P (x i)) → P y)
    (cones : ∀ ⦃x y z : C⦄ ⦃f : x ⟶ y⦄ ⦃g : y ⟶ z⦄, ExactPair f g →
      P x → P y → P (susp.obj x) → P (susp.obj y) → P z)
    (gen : ∀ i n, P ((iterSusp n).obj (k i)))
    (x : C) : P x :=
  hk.induction (P := fun x => ∀ n, P ((iterSusp n).obj x)) gen
    (fun _ _ e hx n => iso ((iterSusp n).mapIso e) (hx n))
    (fun _ _ _ _ h hx n => sums (iterSusp_sums n h) (fun i => hx i n))
    (fun _ _ _ _ _ h hx hy n =>
      cones (iterSusp_exact n h) (hx n) (hy n) (hx (n+1)) (hy (n+1)))
    x 0

/-- Check representation on generators. -/
theorem CompactGenerators.compare (hk : CompactGenerators k) (sk : Suspends k)
    (f : Exact F) (sf : Sums F) (g : Exact G) (sg : Sums G)
    (t : ∀ x, (F.obj x ⟶ d) → (G.obj x ⟶ e)) (n : NaturalityPrecomp t)
    (gen : ∀ i, Bijective (t (k i))) (x : C) : Bijective (t x) := by
  refine hk.allIterSusp (P := fun x => Bijective (t x))
    (fun _ _ => n.iso) (fun _ _ _ _ => n.sums sf sg)
    (fun _ _ _ _ _ => n.cone (n.sub sf sg) f g) ?_ x
  intro i m
  obtain ⟨j, ⟨e⟩⟩ := sk.iterSusp_iso i m
  exact n.iso e.symm (gen j)

/-- Check full faithfulness on maps from generators. -/
theorem CompactGenerators.map_bijective (hk : CompactGenerators k) (sk : Suspends k)
    (f : Exact F) (sf : Sums F)
    (gen : ∀ i y, Bijective (fun u : k i ⟶ y => F.map u))
    (x y : C) : Bijective (fun u : x ⟶ y => F.map u) :=
  hk.compare sk Exact.id Sums.id f sf (d := y)
    (fun _ u => F.map u) (fun _ _ a u => F.map_comp a u) (gen · y) x

theorem ClosedUnderSumsCones.image (f : Exact F) (sf : Sums F) [F.Full] :
    ClosedUnderSumsCones F.essImage := by
  constructor
  · intro J x hx
    choose y h using hx
    let e (j) := (h j).some
    refine ⟨_, fun j => (e j).inv ≫ F.map (Sigma.ι y j), ?_, _, ⟨Iso.refl _⟩⟩
    refine (sf (IsSum.sigma y)).of_iso e (Iso.refl _) fun j => ?_
    rw [Iso.refl_hom, comp_id, Iso.hom_inv_id_assoc]
  · rintro x y a ⟨x', ⟨e⟩⟩ ⟨y', ⟨d⟩⟩
    obtain ⟨a', ha⟩ := F.map_surjective (e.hom ≫ a ≫ d.inv)
    obtain ⟨z, b, h⟩ := cone a'
    refine ⟨_, d.inv ≫ F.map b, iso (f h) e d (Iso.refl _) ?_ ?_, z, ⟨Iso.refl _⟩⟩
    · simp [ha]
    · rw [Iso.refl_hom, comp_id, Iso.hom_inv_id_assoc]

theorem CompactGenerators.essSurj {J : Type} {l : J → D} (hl : CompactGenerators l)
    (f : Exact F) (sf : Sums F) [F.Full] (gen : ∀ j, F.essImage (l j)) :
    F.EssSurj := by
  refine ⟨fun y => ?_⟩
  obtain ⟨_, ⟨x, ⟨e⟩⟩, ⟨d⟩⟩ := hl.generates (ClosedUnderSumsCones.image f sf) gen y
  exact ⟨x, ⟨e ≪≫ d⟩⟩

/-- Equivalence criterion using generators on both sides. -/
theorem CompactGenerators.equivalence (hk : CompactGenerators k) (sk : Suspends k)
    {J : Type} {l : J → D} (hl : CompactGenerators l)
    (f : Exact F) (sf : Sums F)
    (maps : ∀ i y, Bijective (fun u : k i ⟶ y => F.map u))
    (objects : ∀ j, F.essImage (l j)) : F.IsEquivalence := by
  have h := hk.map_bijective sk f sf maps
  have : F.Full := ⟨fun {x y} => (h x y).surjective⟩
  exact ⟨⟨fun {x y} => (h x y).injective⟩, this, hl.essSurj f sf objects⟩

end CofiberCalculus

end

end OAI.CategoryTheory.DG

/-! ## Full stable subcategories and uniqueness of cones -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive

universe v v' u u'

namespace CofiberCalculus

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]

section Sum
variable {I : Type} {x : I → C} {y y' : C} {a : ∀ i, x i ⟶ y}

theorem IsSum.post (h : IsSum a) (f : y ⟶ y') [IsIso f] :
    IsSum (fun i => a i ≫ f) :=
  h.of_iso (fun _ => Iso.refl _) (asIso f) (fun _ => (id_comp _).symm)

theorem IsSum.isIso (h : IsSum a) (f : y ⟶ y')
    (h' : IsSum (fun i => a i ≫ f)) : IsIso f := by
  have : f = (h.iso h').hom := h.hom_ext fun i => (h.ι_iso h' i).symm
  rw [this]
  infer_instance

theorem IsSum.reflect (F : C ⥤ D) [F.Full] [F.Faithful]
    (h : IsSum (fun i => F.map (a i))) : IsSum a := by
  apply mk
  · intro z f g e
    exact F.map_injective (h.hom_ext fun i => by rw [← F.map_comp, ← F.map_comp, e])
  · intro z f
    obtain ⟨g, hg⟩ := h.exists_desc fun i => F.map (f i)
    obtain ⟨g, rfl⟩ := F.map_surjective g
    exact ⟨g, fun i => F.map_injective (by rw [F.map_comp, hg])⟩

theorem hasCoproducts
    (h : ∀ {I : Type} (x : I → C), ∃ (y : C) (a : ∀ i, x i ⟶ y), IsSum a) :
    HasCoproducts.{0} C := by
  choose y a ha using @h
  exact hasCoproducts_of_colimit_cofans (fun x => Cofan.mk (y x) (a x))
    (fun x => (ha x).isColimit)

theorem Sums.mk {F : C ⥤ D}
    (mk : ∀ {I : Type} (x : I → C),
      ∃ (y : C) (a : ∀ i, x i ⟶ y), IsSum a ∧ IsSum (fun i => F.map (a i))) :
    Sums F := by
  intro I x y' a' h'
  obtain ⟨y, a, h, hf⟩ := mk x
  exact hf.of_iso (fun _ => Iso.refl _) (F.mapIso (h.iso h'))
    (fun i => by rw [Functor.mapIso_hom, ← F.map_comp, h.ι_iso, Iso.refl_hom, id_comp])

theorem IsSum.detect [HasCoproduct x]
    (detect : ∀ (f : ∐ x ⟶ y),
      (∀ i, Sigma.ι _ i ≫ f = a i) → IsIso f) : IsSum a := by
  obtain ⟨f, hf⟩ := (sigma x).exists_desc a
  have := detect f hf
  rw [← funext hf]
  exact (sigma x).post f

theorem IsSum.map_detect [HasCoproduct x] (F : C ⥤ D) (sf : Sums F)
    (h : IsSum (fun i => F.map (a i))) (f : ∐ x ⟶ y)
    (hf : ∀ i, Sigma.ι _ i ≫ f = a i) : IsIso (F.map f) := by
  apply (sf (sigma x)).isIso (F.map f)
  simpa only [← F.map_comp, hf] using h

end Sum

variable [Preadditive C] [CofiberCalculus C] [Preadditive D] [CofiberCalculus D]

class UniqueCofibers (C : Type u) [Category.{v} C] [Preadditive C] [CofiberCalculus C] : Prop where
  unique {x y z z' : C} {f : x ⟶ y} {g : y ⟶ z} {g' : y ⟶ z'}
    (h : ExactPair f g) (h' : ExactPair f g') : ∃ e : z ≅ z', g ≫ e.hom = g'

theorem Exact.reflect {F : C ⥤ D} [UniqueCofibers D] (h : Exact F)
    [F.Full] [F.Faithful] {x y z : C} {f : x ⟶ y} {g : y ⟶ z}
    (hf : ExactPair (F.map f) (F.map g)) : ExactPair f g := by
  obtain ⟨z', g', hg⟩ := cone f
  obtain ⟨e, he⟩ := UniqueCofibers.unique (h hg) hf
  refine CofiberCalculus.iso hg (Iso.refl _) (Iso.refl _) (F.preimageIso e) (by simp) ?_
  rw [Iso.refl_hom, id_comp]
  apply F.map_injective
  simpa using he

/-- Closure data for a localizing subcategory. -/
class Localizing (P : ObjectProperty C) : Prop where
  iso : ∀ ⦃x y : C⦄, (x ≅ y) → P x → P y
  sums : ∀ ⦃I : Type⦄ ⦃x : I → C⦄ ⦃y : C⦄ ⦃a : ∀ i, x i ⟶ y⦄,
    IsSum a → (∀ i, P (x i)) → P y
  cone : ∀ ⦃x y z : C⦄ ⦃f : x ⟶ y⦄ ⦃g : y ⟶ z⦄, ExactPair f g → P x → P y → P z
  suspend : ∀ x, P x ↔ P (susp.obj x)

namespace Localizing

variable (P : ObjectProperty C) [Localizing P]

def shift : P.FullSubcategory ⥤ P.FullSubcategory :=
  P.lift (P.ι ⋙ susp) (fun x => (suspend _).mp x.property)

instance : (shift P).Additive :=
  ⟨fun {_ _} _ _ => P.hom_ext susp.map_add⟩

instance : (shift P).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y f g e
    exact P.hom_ext (susp.map_injective (congrArg P.ι.map e))
  · intro x y f
    obtain ⟨g, hg⟩ := susp.map_surjective f.hom
    exact ⟨ObjectProperty.homMk g, P.hom_ext hg⟩
  · intro y
    let e := susp.objObjPreimageIso y.obj
    exact ⟨⟨_, (suspend _).mpr (iso e.symm y.property)⟩, ⟨P.isoMk e⟩⟩

instance : CofiberCalculus P.FullSubcategory where
  ExactPair f g := ExactPair f.hom g.hom
  susp := Localizing.shift P
  zero h := P.hom_ext (CofiberCalculus.zero h)
  left h _ t ht := by
    obtain ⟨s, hs⟩ := CofiberCalculus.left h t.hom (congrArg P.ι.map ht)
    exact ⟨ObjectProperty.homMk s, P.hom_ext hs⟩
  right h _ t ht := by
    obtain ⟨s, hs⟩ := CofiberCalculus.right h t.hom (congrArg P.ι.map ht)
    exact ⟨ObjectProperty.homMk s, P.hom_ext hs⟩
  cone {x y} f := by
    obtain ⟨z, g, h⟩ := CofiberCalculus.cone f.hom
    exact ⟨⟨z, Localizing.cone h x.property y.property⟩, ObjectProperty.homMk g, h⟩
  iso h a b c hf hg := CofiberCalculus.iso h (P.ι.mapIso a) (P.ι.mapIso b) (P.ι.mapIso c)
    (congrArg P.ι.map hf) (congrArg P.ι.map hg)
  shift f g := CofiberCalculus.shift f.hom g.hom
  rotate h := by
    obtain ⟨t, h₁, h₂⟩ := CofiberCalculus.rotate h
    exact ⟨ObjectProperty.homMk t, h₁, h₂⟩

instance [UniqueCofibers C] : UniqueCofibers P.FullSubcategory := by
  constructor
  intro x y z z' f g g' h h'
  change ExactPair f.hom g.hom at h
  change ExactPair f.hom g'.hom at h'
  obtain ⟨e, he⟩ := UniqueCofibers.unique h h'
  exact ⟨P.isoMk e, P.hom_ext he⟩

theorem exact_ι : Exact P.ι := fun _ _ _ _ _ h => h

theorem commutesSuspension_ι : CommutesSuspension P.ι := ⟨Iso.refl _⟩

variable [HasCoproducts.{0} C]

private theorem exists_sum {I : Type} (x : I → P.FullSubcategory) :
    ∃ (y : P.FullSubcategory) (a : ∀ i, x i ⟶ y),
      IsSum a ∧ IsSum (fun i => P.ι.map (a i)) := by
  have s := IsSum.sigma (fun i => (x i).obj)
  refine ⟨⟨_, sums s (fun i => (x i).property)⟩,
    fun i => ObjectProperty.homMk (Sigma.ι (fun i => (x i).obj) i), ?_, s⟩
  exact IsSum.reflect P.ι s

theorem coproducts : HasCoproducts.{0} P.FullSubcategory := by
  apply hasCoproducts
  intro I x
  obtain ⟨y, a, h, _⟩ := exists_sum P x
  exact ⟨y, a, h⟩

theorem sums_ι : Sums P.ι := Sums.mk (exists_sum P)

end Localizing

open Functor

universe v'' u''
theorem CommutesSuspension.comp {E : Type u''} [Category.{v''} E] [Preadditive E]
    [CofiberCalculus E]
    {F : C ⥤ D} {G : D ⥤ E} (h : CommutesSuspension F) (h' : CommutesSuspension G) :
      CommutesSuspension (F ⋙ G) := by
  obtain ⟨c⟩ := h
  obtain ⟨d⟩ := h'
  exact ⟨(associator _ _ _).symm ≪≫ isoWhiskerRight c G ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft F d ≪≫ (associator _ _ _).symm⟩

end CofiberCalculus

end

end OAI.CategoryTheory.DG
