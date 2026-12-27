module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Signal


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb
open Common Strict

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {A : Type*} [Category* A] [Abelian A] {full : Prop}

namespace Reaches

variable {X Y Z : CochainComplex A ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma of_quasi (hf : QuasiIso f) : Reaches f full :=
  ⟨fun _ _ => inferInstance, inferInstance, fun _ => hf⟩

lemma mono {b : Prop} (h : Reaches f full) (hb : b → full) : Reaches f b :=
  ⟨h.iso, h.two, fun t => h.quasi (hb t)⟩

lemma comp (hf : Reaches f full) (hg : Reaches g full) : Reaches (f ≫ g) full where
  iso i hi := by
    have := hf.iso i hi
    have := hg.iso i hi
    infer_instance
  two := by
    rw [homologyMap_comp]
    have := hf.two
    have := hg.two
    infer_instance
  quasi h := by
    have := hf.quasi h
    have := hg.quasi h
    infer_instance

lemma at' (hf : Reaches f full) (i : ℤ) (hi : i ≤ 1 ∨ full) : QuasiIsoAt f i :=
  hi.elim (hf.iso i) fun h => letI := hf.quasi h; inferInstance

lemma atMono (hf : Reaches f full) (i : ℤ) (hi : i ≤ 2 ∨ full) :
    Mono (homologyMap f i) := by
  by_cases he : i = 2
  · subst i; exact hf.two
  have := hf.at' i (hi.imp_left (by omega))
  infer_instance

lemma mk' (ht : Mono (homologyMap f 2)) (h : ∀ i, i ≤ 1 ∨ full → QuasiIsoAt f i) :
    Reaches f full :=
  ⟨fun i hi => h i (.inl hi), ht, fun b => ⟨fun i => h i (.inr b)⟩⟩

open mappingFiber in
lemma source {X' Y' : CochainComplex A ℤ} {a : X ⟶ X'} {b : Y ⟶ Y'} {f' : X' ⟶ Y'}
    (w : a ≫ f' = f ≫ b)
    (hf : Reaches (mappingFiber.map _ _ _ _ w) full) (hb : Reaches b full) :
    Reaches a full := by
  apply mk'
  · have := hb.iso 1 le_rfl
    exact (exact₁' _ 1 2 rfl).four_mono (exact₂ _ 2)
      (exact₁' _ 1 2 rfl) (exact₂ _ 2) _ _ _ _
      (δ'_natural _ _ _ _ w _ _ rfl) (π_natural _ _ _ _ w 2)
      (homologyMap_square w 2) inferInstance hf.two hb.two
  intro i hi
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := hb.at' (i-1) (hi.imp_left (by omega))
  have := hf.at' i hi
  have := hb.at' i hi
  have e : i - 1 + 1 = i := by omega
  exact (exact₁' _ _ _ e).five (exact₂ _ i) (exact₃ _ i)
    (exact₁' _ _ _ e) (exact₂ _ i) (exact₃ _ i) _ _ _ _ _
    (δ'_natural _ _ _ _ w _ _ e) (π_natural _ _ _ _ w i)
    (homologyMap_square w i) (δ_natural _ _ _ _ w i)
    inferInstance inferInstance inferInstance (hf.atMono _ (hi.imp_left (by omega)))

variable {I : Type} [Finite I] {U V : I → CochainComplex A ℤ} {a : ∀ v, U v ⟶ V v}

lemma sum (ha : ∀ v, Reaches (a v) full) : Reaches (biproduct.map a) full := by
  let e (X : I → CochainComplex A ℤ) (i : ℤ) :
      (⨁ X).homology i ≅ ⨁ fun v => (X v).homology i :=
    (homologyFunctor _ _ i).mapBiproduct X
  have hp X i v : (e X i).hom ≫ biproduct.π _ v = homologyMap (biproduct.π X v) i :=
    biproduct.lift_π _ _
  have w i : homologyMap (biproduct.map a) i =
      (e U i).hom ≫ biproduct.map (fun v => homologyMap (a v) i) ≫ (e V i).inv := by
    rw [← cancel_mono (e V i).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    apply biproduct.hom_ext; intro v
    rw [Category.assoc, hp, ← homologyMap_comp, biproduct.map_π, homologyMap_comp,
      Category.assoc, biproduct.map_π, ← Category.assoc, hp]
  apply mk'
  · rw [w]
    have := fun v => (ha v).two
    infer_instance
  intro i hi
  rw [quasiIsoAt_iff_isIso_homologyMap, w]
  have := fun v => (ha v).at' i hi
  let t := biproduct.mapIso (fun v => asIso (homologyMap (a v) i))
  exact inferInstanceAs (IsIso ((e U i).hom ≫ t.hom ≫ (e V i).inv))

end Reaches

variable {p : Nat.Primes} {S : Finset Nat.Primes}
variable {X Y : Plumb S A} {f : X ⟶ Y}

lemma Levels.comp {Z : Plumb S A} {g : Y ⟶ Z} (hf : Levels f p) (hg : Levels g p) :
    Levels (f ≫ g) p where
  compact := by
    rw [Plumb.comp_C]
    have := hf.compact
    have := hg.compact
    infer_instance
  B := hf.B.comp hg.B
  L q := (hf.L q).comp (hg.L q)

lemma Levels.P (h : Levels f p) : Reaches f.P False :=
  .sum fun q => (h.L q).mono False.elim
lemma Levels.D (h : Levels f p) : Reaches f.D False :=
  .source f.loc (.of_quasi h.compact) h.P
lemma Levels.G (h : Levels f p) : Reaches f.G False :=
  .source f.arch h.D h.B

namespace Mask

open mappingFiber

variable (X)

abbrev room : Option S → CochainComplex A ℤ
  | none => X.B
  | some q => X.L q

abbrev arr : ∀ v, X.G ⟶ room X v
  | none => X.arch
  | some q => X.fin q

abbrev cover : Plumb.Cover X where
  T := ⨁ room X
  b := biproduct.π _ none
  l q := biproduct.π _ (some q)
  f := biproduct.lift (arr X)
  fb := biproduct.lift_π _ _
  fl _ := biproduct.lift_π _ _
  split := Plumb.Cover.isIso_split (Equiv.refl _) _ (biproduct.π (room X))
    (biproduct.isBilimit _).isLimit

variable (s : Option S → Prop)

/-- Localization at the selected places. -/
abbrev span : X.G ⟶ ⨁ fun v : Subtype s => room X v :=
  biproduct.lift fun v => arr X v

abbrev pick : ⨁ room X ⟶ ⨁ fun v : Subtype s => room X v :=
  biproduct.lift fun v => biproduct.π _ v.val

lemma pick_arr : (cover X).f ≫ pick X s = span X s := by
  apply biproduct.hom_ext; intro v
  rw [Category.assoc, biproduct.lift_π, biproduct.lift_π, biproduct.lift_π]

instance split : IsIso (biprod.lift (pick X s) (pick X sᶜ)) := by
  classical
  refine ⟨biproduct.lift (fun v => if h : s v then
      biprod.fst ≫ biproduct.π (fun v : Subtype s => room X v) ⟨v,h⟩ else
      biprod.snd ≫ biproduct.π (fun v : Subtype sᶜ => room X v) ⟨v,h⟩), ?_, ?_⟩
  · apply biproduct.hom_ext; intro v
    rw [Category.assoc, biproduct.lift_π, Category.id_comp]
    split
    · rw [biprod.lift_fst_assoc, biproduct.lift_π]
    · rw [biprod.lift_snd_assoc, biproduct.lift_π]
  · apply biprod.hom_ext <;> apply biproduct.hom_ext <;> intro v
    · rw [Category.assoc _ _ (biprod.fst), biprod.lift_fst, Category.id_comp, Category.assoc, biproduct.lift_π,
        biproduct.lift_π, _root_.dite_eq_left v.prop]
    · rw [Category.assoc _ _ (biprod.snd), biprod.lift_snd, Category.id_comp, Category.assoc, biproduct.lift_π,
        biproduct.lift_π, _root_.dite_eq_right (show ¬s v from v.prop)]

abbrev merge : mappingFiber (cover X).f ≅
    mappingFiber (π (span X s) ≫ span X sᶜ) :=
  have := isIso_regroup _ _ _ _ _ (pick_arr X s) (pick_arr X sᶜ)
  asIso (regroup _ _ _ _ _ (pick_arr X s) (pick_arr X sᶜ))

variable {X} (f)

abbrev roomMap : ∀ v, room X v ⟶ room Y v
  | none => f.B
  | some q => f.L q

lemma comm (v : Option S) : f.G ≫ arr Y v = arr X v ≫ roomMap f v := by
  cases v with
  | none => exact f.arch
  | some q => exact f.fin q

lemma comm_cover :
    f.G ≫ (cover Y).f = (cover X).f ≫ biproduct.map (roomMap f) := by
  apply biproduct.hom_ext; intro v
  rw [Category.assoc, biproduct.lift_π, Category.assoc, biproduct.map_π,
    biproduct.lift_π_assoc, comm]

abbrev rooms := biproduct.map (fun v : Subtype s => roomMap f v.val)

lemma comm_span : f.G ≫ span Y s = span X s ≫ rooms f s := by
  apply biproduct.hom_ext; intro v
  rw [Category.assoc, biproduct.lift_π, Category.assoc, biproduct.map_π,
    biproduct.lift_π_assoc, comm]

lemma comm_pick : biproduct.map (roomMap f) ≫ pick Y s = pick X s ≫ rooms f s := by
  apply biproduct.hom_ext; intro v
  rw [Category.assoc, biproduct.lift_π, Category.assoc, biproduct.map_π,
    biproduct.map_π, biproduct.lift_π_assoc]

/-- Map on the partial fibers. -/
abbrev fiber :=
  mappingFiber.map _ _ _ _ (comm_span f s)

lemma comm_fiber : fiber f s ≫ π _ ≫ span Y sᶜ = (π _ ≫ span X sᶜ) ≫ rooms f sᶜ := by
  rw [map_π_assoc, comm_span, Category.assoc]

lemma quasi_fiber (h : QuasiIso f.C) :
    QuasiIso (mappingFiber.map _ _ _ _ (comm_fiber f s)) := by
  let g := mappingFiber.map _ _ _ _ (comm_cover f)
  have h₁ : g ≫ (cover Y).regroup.hom = (cover X).regroup.hom ≫ f.C :=
    (cover X).natural _ f _ _ (biproduct.map_π ..) (fun _ => biproduct.map_π ..)
  have h₂ : g ≫ (merge Y s).hom =
      (merge X s).hom ≫ mappingFiber.map _ _ _ _ (comm_fiber f s) :=
    regroup_natural _ _ _ _ _ (pick_arr X s) (pick_arr X sᶜ)
      _ _ _ _ _ (pick_arr Y s) (pick_arr Y sᶜ) _ _ _ _ (comm_cover f)
      (comm_span f s) (comm_span f sᶜ) (comm_pick f s) (comm_pick f sᶜ)
  rw [← quasiIso_iff_comp_left (merge X s).hom, ← h₂, quasiIso_iff_comp_right,
    ← quasiIso_iff_comp_right g (cover Y).regroup.hom, h₁, quasiIso_iff_comp_left]
  exact h

end Mask

/-- Comparison at the fiber retaining just the indicated local terms. -/
lemma Levels.retain (h : Levels f p) (s : Option S → Prop) :
    Reaches (Mask.fiber f s) (s none ∧ ∀ q : S, q.val = p → s (some q)) := by
  refine .source (Mask.comm_fiber f s) (.of_quasi (Mask.quasi_fiber f s h.compact)) (.sum ?_)
  rintro ⟨_|q, hv⟩
  · exact h.B.mono fun w => hv w.1
  · exact (h.L q).mono fun w e => hv (w.2 q e)

end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
