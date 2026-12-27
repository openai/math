module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh.Roots

/-!
# Excision under enlargement of S

Let GF be the comparison fiber at S, GF' at T. Under comparison
the map GF → GF' just forgets the places in T−S. Thus it is always
surjective on homology. By the octahedral relation, its kernel
identifies with the homology of the enlargement fiber, giving the
desired excision for all the added places simultaneously.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh
open _root_.CategoryTheory CategoryTheory _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Function CRep

namespace Octahedron

variable {R : Type} [CommRing R] {X Y Z : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (e : f ≫ g = k)

abbrev π (j : ℤ) := homologyMap (mappingFiber.π f) j

abbrev δ (j : ℤ) := mappingFiber.δ f j

lemma exact₁ (j : ℤ) : Function.Exact (δ f j) (π f (j+1)) :=
  (mappingFiber.exact₁ _ _).ex
lemma exact₂ (j : ℤ) : Function.Exact (π f j) (homologyMap f j) :=
  (mappingFiber.exact₂ _ _).ex
lemma exact₃ (j : ℤ) : Function.Exact (homologyMap f j) (δ f j) :=
  (mappingFiber.exact₃ _ _).ex

variable {f g k}

include e in
lemma comm₁ : 𝟙 _ ≫ k = f ≫ g := (Category.id_comp k).trans e.symm

include e in
lemma comm₂ : f ≫ g = k ≫ 𝟙 _ := e.trans (Category.comp_id k).symm

abbrev first (j : ℤ) := homologyMap (mappingFiber.map _ _ _ _ (comm₁ e)) j

abbrev second (j : ℤ) := homologyMap (mappingFiber.map _ _ _ _ (comm₂ e)) j

lemma π_first (j : ℤ) (x) : π k j (first e j x) = π f j x := by
  have h := mappingFiber.π_natural _ _ _ _ (comm₁ e) j
  rw [homologyMap_id,Category.comp_id] at h
  exact ConcreteCategory.congr_hom h x

lemma π_second (j : ℤ) (x) :
    π g j (second e j x) = homologyMap f j (π k j x) :=
  ConcreteCategory.congr_hom (mappingFiber.π_natural _ _ _ _ (comm₂ e) j) x

lemma first_δ (j : ℤ) (y) : first e (j+1) (δ f j y) = δ k j (homologyMap g j y) :=
  ConcreteCategory.congr_hom (mappingFiber.δ_natural _ _ _ _ (comm₁ e) j).symm y

lemma second_δ (j : ℤ) (z) : second e (j+1) (δ k j z) = δ g j z := by
  have h := mappingFiber.δ_natural _ _ _ _ (comm₂ e) j
  rw [homologyMap_id,Category.id_comp] at h
  exact ConcreteCategory.congr_hom h.symm z

lemma compH {X' Y' Z' : CochainComplex (ModuleCat.{0} R) ℤ}
    {u : X ⟶ X'} {v : Y ⟶ Y'} {w : Z ⟶ Z'}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {k' : X' ⟶ Z'}
    {h : f ≫ v = u ≫ f'} {h' : g ≫ w = v ≫ g'} {h'' : k ≫ w = u ≫ k'}
    {j : ℤ} (e : f ≫ g = k) (e' : f' ≫ g' = k') :
    homologyMap (mappingFiber.map _ _ _ _ h) j ≫ homologyMap (mappingFiber.map _ _ _ _ h') j =
      homologyMap (mappingFiber.map _ _ _ _ h'') j := by
  subst k k'
  rw [← homologyMap_comp, ← mappingFiber.map_comp]

lemma first_second (j : ℤ) : first e j ≫ second e j = 0 := by
  have ac := (mappingFiber.acyclic_iff (𝟙 Y)).mpr inferInstance
  let a := mappingFiber.map f (𝟙 Y) f (𝟙 Y) rfl
  let b := mappingFiber.map (𝟙 Y) g (𝟙 Y) g rfl
  have : first e j ≫ second e j = homologyMap a j ≫ homologyMap b j := by
    simp only [first, second, a, b, ← homologyMap_comp, ← mappingFiber.map_comp,
      Category.id_comp, Category.comp_id]
  rw [this, (ac j).isZero_homology.eq_of_src (homologyMap b j) 0, Limits.comp_zero]

lemma second_first (j : ℤ) (x) : second e j (first e j x) = 0 :=
  ConcreteCategory.congr_hom (first_second e j) x

lemma exact (j : ℤ) : Function.Exact (first e j) (second e j) := by
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := (exact₂ f _ (π k _ x)).mp (by rw [← π_second e, hx, map_zero])
    obtain ⟨z,hz⟩ := (exact₁ k i (x - first e _ a)).mp
      (by rw [map_sub, π_first, ha, sub_self])
    obtain ⟨y,rfl⟩ := (exact₃ g i z).mp
      (by rw [← second_δ e, hz, map_sub, hx, second_first, sub_self])
    exact ⟨δ f i y + a, by rw [map_add, first_δ, hz, sub_add_cancel]⟩
  · rintro ⟨a,rfl⟩
    exact second_first ..

lemma injective (h : ∀ j, Surjective (second e j)) (j : ℤ) : Function.Injective (first e j) := by
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨y,rfl⟩ := (exact₁ f i a).mp (by rw [← π_first e, ha, map_zero])
  rw [first_δ] at ha
  obtain ⟨x,hx⟩ := (exact₃ k i _).mp ha
  obtain ⟨b,hb⟩ := (exact₂ g i (y - homologyMap f i x)).mp
    (by rw [map_sub, ← ConcreteCategory.comp_apply, ← homologyMap_comp, e, hx, sub_self])
  obtain ⟨c,rfl⟩ := h i b
  exact (exact₃ f i y).mpr ⟨π k i c + x, by rw [map_add, ← π_second e, hb, sub_add_cancel]⟩

end Octahedron

variable {K : Type} [Field K] [NumberField K] [Places K] {S T : Finset Nat.Primes}
    (h : S ⊆ T) (r : Ref K) (M : CRep ℤ (GalS K S))

/-- Places remaining outside. -/
abbrev remain (h : S ⊆ T) (v : Out K T) : Out K S :=
  ⟨v.val, fun a => v.prop (h a)⟩

/-- Places added. -/
abbrev Added (K : Type) [Field K] [NumberField K] [Places K] (S T : Finset Nat.Primes) :=
  {v : Out K S // v.val.p ∈ T}

abbrev Added.incl (v : Added K S T) : SPlace K T := .finite v.val.val v.prop

lemma Added.incl_injective : Function.Injective (incl (K := K) (S := S) (T := T)) :=
  fun _ _ e => Subtype.ext (Subtype.ext (Place.finite.inj (congrArg Subtype.val e)))

instance : Finite (Added K S T) := Finite.of_injective _ Added.incl_injective

include h in
lemma out_cases (v : Out K S) :
    (∃ w : Added K S T, v = w.val) ∨ (∃ w : Out K T, v = remain h w) :=
  if hv : v.val.p ∈ T then .inl ⟨⟨v,hv⟩,rfl⟩ else .inr ⟨⟨v.val,hv⟩,rfl⟩

lemma glue {A : Out K S → Type} [∀ v, Zero (A v)]
    (y : ∀ w : Added K S T, A w.val) (z : ∀ w, A (remain h w)) (hz : FS z) :
    ∃ x : ∀ v, A v, FS x ∧
      (∀ w : Added K S T, x w.val = y w) ∧ (∀ w, x (remain h w) = z w) := by
  let x : ∀ v, A v := fun v =>
    if hv : v.val.p ∈ T then y ⟨v,hv⟩ else z ⟨v.val,hv⟩
  have e (w) : x (remain h w) = z w := _root_.dite_eq_right w.prop
  refine ⟨x, ?_, fun w => _root_.dite_eq_left w.prop, e⟩
  refine ((Set.finite_range (fun w : Added K S T => w.val)).union
    (hz.finite.image (remain h))).subset (fun v hv => ?_)
  rcases out_cases h v with ⟨w,rfl⟩|⟨w,rfl⟩
  · exact .inl ⟨w,rfl⟩
  · exact .inr ⟨w, fun hw => hv ((e w).trans hw), rfl⟩

abbrev EH (j : ℤ) := (mappingFiber (M.enlargeMap h)).homology j

abbrev disc (v : Out K S) (j : ℤ) : EH h M j ⟶ LH r M v j :=
  homologyMap (mappingFiber.map _ _ _ _ (M.discSquare r v.val v.prop h).symm) j

lemma triangle : M.enlargeMap h ≫ inflate (M.enlargeS h) = inflate M :=
  Nonneg.hom_ext cochains_isZero_neg (fun _ => rfl)

abbrev includeH (j : ℤ) : EH h M j ⟶ GH M j :=
  Octahedron.first (triangle h M) j

abbrev forgetH (j : ℤ) : GH M j ⟶ GH (M.enlargeS h) j :=
  Octahedron.second (triangle h M) j

lemma include_comp (v : Out K S) (j : ℤ) :
    includeH h M j ≫ compH r M v j = disc h r M v j := by
  unfold includeH Octahedron.first compH compFiber disc
  exact Octahedron.compH (Category.id_comp _) (inflate_absLoc r (M.enlargeS h) v.place)

/-- Identification of local fibers at the places remaining outside. -/
def stable (v : Out K T) (j : ℤ) :
    LH r (M.enlargeS h) v j ≅ LH r M (remain h v) j := Iso.refl _

lemma forget_comp (v : Out K T) (j : ℤ) :
    forgetH h M j ≫ compH r (M.enlargeS h) v j ≫ (stable h r M v j).hom =
      compH r M (remain h v) j := by
  erw [stable, Iso.refl_hom, Category.comp_id]
  unfold forgetH Octahedron.second compH compFiber
  refine Octahedron.compH ?_ (Category.id_comp _)
  exact Nonneg.hom_ext cochains_isZero_neg (fun _ => rfl)

lemma comp_include (j : ℤ) (x) (v : Out K S) :
    compH r M v j (includeH h M j x) = disc h r M v j x :=
  ConcreteCategory.congr_hom (include_comp ..) x

lemma comp_forget (j : ℤ) (x) (v : Out K T) :
    compH r M (remain h v) j x =
      (stable h r M v j).hom (compH r (M.enlargeS h) v j (forgetH h M j x)) :=
  (ConcreteCategory.congr_hom (forget_comp ..) x).symm

variable [DiscreteTopology M] (hm : Admissible S M)
include hm

omit [DiscreteTopology M] in
lemma enlarge_adm : Admissible T (M.enlargeS h) := hm.mono h

/-- Prescribe both components after splitting GF by the added places. -/
lemma prescribe (j : ℤ) (x : GH (M.enlargeS h) j) (y : ∀ w : Added K S T, LH r M w.val j) :
    ∃ z, forgetH h M j z = x ∧ ∀ w, compH r M w.val j z = y w := by
  obtain ⟨t,ht,ht₁,ht₂⟩ := glue h (A := fun v => LH r M v j) y
    (fun v => (stable h r M v j).hom (compH r (M.enlargeS h) v j x))
    ((compH_support r _ j x).mono (fun v e => by rw [e,map_zero]))
  obtain ⟨z,hz⟩ := (excisionIso r M hm).surj j t ht
  refine ⟨z, (excisionIso r _ (enlarge_adm h M hm)).ext j (fun v => ?_),
    fun w => (hz _).trans (ht₁ w)⟩
  apply (ConcreteCategory.bijective_of_isIso (stable h r M v j).hom).1
  rw [← comp_forget, hz, ht₂]

lemma forget_surj (j : ℤ) : Surjective (forgetH h M j) := by
  intro x
  obtain ⟨z,e,-⟩ := prescribe h (Ref.canon K) M hm j x 0
  exact ⟨z,e⟩

lemma include_forget (j : ℤ) :
    Function.Injective (includeH h M j) ∧ Function.Exact (includeH h M j) (forgetH h M j) :=
  ⟨Octahedron.injective (triangle h M) (forget_surj h M hm) j, Octahedron.exact (triangle h M) j⟩

lemma remain_vanish (j : ℤ) (x) (v : Out K T) :
    compH r M (remain h v) j (includeH h M j x) = 0 := by
  have he : forgetH h M j (includeH h M j x) = 0 :=
    (include_forget h M hm j).2.apply_apply_eq_zero x
  rw [comp_forget, he, map_zero, map_zero]

theorem disc_bijective (j : ℤ) :
    Bijective (fun x (w : Added K S T) => disc h r M w.val j x) := by
  constructor
  · intro x y e
    refine (include_forget h M hm j).1 ((excisionIso r M hm).ext j (fun v => ?_))
    rcases out_cases h v with ⟨w,rfl⟩|⟨w,rfl⟩
    · rw [comp_include, comp_include]
      exact congrFun e w
    · rw [remain_vanish h r M hm, remain_vanish h r M hm]
  intro y
  obtain ⟨z,hz,e⟩ := prescribe h r M hm j 0 y
  obtain ⟨x,rfl⟩ := ((include_forget h M hm j).2 z).mp hz
  exact ⟨x,funext fun w => (comp_include ..).symm.trans (e w)⟩

omit hm

theorem disc_rat (r : Ref ℚ) (M : CRep ℤ (GalS ℚ S)) [DiscreteTopology M]
    (hm : Admissible S M) (v : Out ℚ S) (j : ℤ) :
    Bijective (disc (Finset.subset_insert v.val.p S) r M v j) := by
  let T := insert v.val.p S
  let : Unique (Added ℚ S T) :=
    { default := ⟨v,Finset.mem_insert_self ..⟩
      uniq := fun w => Subtype.ext (Subtype.ext
        ((Finset.mem_insert.mp w.prop).resolve_right w.val.prop)) }
  exact (Equiv.piUnique (fun w : Added ℚ S T => (LH r M w.val j : Type))).bijective.comp
    (disc_bijective (Finset.subset_insert v.val.p S) r M hm j)

include hm in
lemma enlarge_bijective (j : ℤ) (hj : 2 < j) :
    Bijective (homologyMap (M.enlargeMap h) j) := by
  have hb := inf_bijective (M.enlargeS h) (enlarge_adm h M hm) j hj
  have he : homologyMap (M.enlargeMap h) j ≫ infH (M.enlargeS h) j = infH M j := by
    rw [infH, ← homologyMap_comp, triangle]
  apply (hb.of_comp_iff' _).mp
  change Bijective (homologyMap (M.enlargeMap h) j ≫ infH (M.enlargeS h) j)
  rw [he]
  exact inf_bijective M hm j hj

variable (K) in
lemma places_split :
    Bijective (Sum.elim (SPlace.inclusion (K := K) h) (Added.incl (S := S))) := by
  constructor
  · refine Sum.elim_injective.mpr ⟨(SPlace.inclusion h).injective, Added.incl_injective,
      fun v w e => ?_⟩
    have he : v.val = w.val.place := congrArg Subtype.val e
    exact w.val.prop (show w.val.place ∈ Splaces K S from he ▸ v.prop)
  intro v
  cases v using SPlace.cases with
  | infinite v => exact ⟨.inl (.infinite v),rfl⟩
  | finite v hv =>
    by_cases hs : v.p ∈ S
    · exact ⟨.inl (.finite v hs),rfl⟩
    · exact ⟨.inr ⟨⟨v,hs⟩,hv⟩,rfl⟩

variable [Fintype (Added K S T)]

omit [DiscreteTopology M] in
lemma card_local_enlarge (j : ℤ) :
    Nat.card ((M.enlargeS h).localH r j) =
      Nat.card (M.localH r j) *
        ∏ w : Added K S T, Nat.card ((M.loc r w.val.place).H j) := by
  let := Fintype.ofFinite (SPlace K S)
  let := Fintype.ofFinite (SPlace K T)
  rw [Nat.card_congr ((M.enlargeS h).localHEquiv r j).toEquiv,
    Nat.card_congr (M.localHEquiv r j).toEquiv, Nat.card_pi, Nat.card_pi,
    ← (Equiv.ofBijective _ (places_split K h)).prod_comp,
    Fintype.prod_sum_type]
  rfl

include hm in
lemma card_excision (j : ℤ) :
    Nat.card (EH h M j) = ∏ w : Added K S T, Nat.card (LH r M w.val j) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (disc_bijective h r M hm j)), Nat.card_pi]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTHigh
