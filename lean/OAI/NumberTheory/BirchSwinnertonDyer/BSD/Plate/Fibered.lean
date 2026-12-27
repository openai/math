module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.Bundles

/-!
# The fibered condition for a single object
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common Plate
open scoped Common.Analytic


set_option autoImplicit false
open _root_.Topology Topology TopologicalSpace

namespace Plate.QP

variable {R S : Type} [CommRing R] [CommRing S]
  (X : QP R) (r : R →+* ℂ)
  {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
  (σ : Param R B)

instance : OpenLC (X.space.pt r) := X.space.openLC_pt r
instance : MetrizableSpace (X.space.pt r) := X.space.metrizableSpace_pt r
instance : SecondCountableTopology (X.space.pt r) := X.space.secondCountable_pt r
instance : LocallyCompactSpace (X.space.pt r) := X.space.locallyCompact_pt r
instance [X.Proj] : CompactSpace (X.space.pt r) := X.space.compactSpace_pt_of_universallyClosed r

instance : OpenLC (X.pt r) :=
  inferInstanceAs (OpenLC (X.space.pt r))

instance : MetrizableSpace (X.pt r) :=
  inferInstanceAs (MetrizableSpace (X.space.pt r))

instance : SecondCountableTopology (X.pt r) :=
  inferInstanceAs (SecondCountableTopology (X.space.pt r))

instance : LocallyCompactSpace (X.pt r) :=
  inferInstanceAs (LocallyCompactSpace (X.space.pt r))

instance [X.Proj] : CompactSpace (X.pt r) :=
  inferInstanceAs (CompactSpace (X.space.pt r))

lemma exists_embedding_total :
    ∃ (Z : QP ℤ) (f : X.space.total σ → B × Z.space.pt (Int.castRingHom ℂ)), IsEmbedding f := by
  obtain ⟨I,_,u,_⟩ := X.exists_immersion
  exact ⟨ps ℤ I, _, ((ps ℤ I).space.totalConstant
    (σ.pre (Int.castRingHom R)) (Int.castRingHom ℂ)
      (fun _ => Subsingleton.elim ..)).isEmbedding.comp (u.hom.isEmbedding_total σ)⟩

instance [OpenLC B] : OpenLC (X.space.total σ) :=
  X.space.openLC_total σ

instance [T2Space B] : T2Space (X.space.total σ) :=
  X.space.t2Space_total σ

instance [MetrizableSpace B] : MetrizableSpace (X.space.total σ) :=
  let ⟨_,_,h⟩ := X.exists_embedding_total σ
  h.metrizableSpace

instance [SecondCountableTopology B] : SecondCountableTopology (X.space.total σ) :=
  let ⟨_,_,h⟩ := X.exists_embedding_total σ
  h.secondCountableTopology

instance [LocallyCompactSpace B] : LocallyCompactSpace (X.space.total σ) :=
  X.space.locallyCompact_total σ

instance [X.Proj] [CompactSpace B] : CompactSpace (X.space.total σ) :=
  ⟨(X.space.isProperMap_projTotal σ).isCompact_preimage isCompact_univ⟩

instance [OpenLC B] : OpenLC (X.total σ) :=
  inferInstanceAs (OpenLC (X.space.total σ))

instance [T2Space B] : T2Space (X.total σ) :=
  inferInstanceAs (T2Space (X.space.total σ))

instance [MetrizableSpace B] : MetrizableSpace (X.total σ) :=
  inferInstanceAs (MetrizableSpace (X.space.total σ))

instance [SecondCountableTopology B] : SecondCountableTopology (X.total σ) :=
  inferInstanceAs (SecondCountableTopology (X.space.total σ))

instance [LocallyCompactSpace B] : LocallyCompactSpace (X.total σ) :=
  inferInstanceAs (LocallyCompactSpace (X.space.total σ))

instance [X.Proj] [CompactSpace B] : CompactSpace (X.total σ) :=
  inferInstanceAs (CompactSpace (X.space.total σ))

/-- The total space is a bundle over the base. -/
abbrev Fibered : Prop := IsBundle (X.space.projTotal σ)

/-- Fibered on probes. Enough to have transport on cohomology. -/
@[instance_reducible]
def Threaded : Prop :=
  ∀ ⦃A : Type⦄ [TopologicalSpace A] [MetrizableSpace A] [ContractibleSpace A]
    (g : A → B) (hg : Continuous g), X.Fibered (σ.pull g hg)

/-- Universally threaded. -/
@[instance_reducible]
def Woven : Prop :=
  ∀ ⦃A : Type⦄ [TopologicalSpace A] [MetrizableSpace A] [ContractibleSpace A]
    (τ : Param R A), X.Fibered τ

variable {X σ} {Y : QP R}

lemma Fibered.pull (h : X.Fibered σ) (g : C → B) (hg : Continuous g) :
    X.Fibered (σ.pull g hg) :=
  IsBundle.pull h (X.space.topPB_pullTotal σ g hg)

lemma Fibered.of_map (h : X.Fibered σ) (τ : Param R C)
    (g : C → B) (i : ℂ →+* ℂ) (w : ∀ c, i.comp (τ c) = σ (g c))
    (hg : Continuous g) (hi : Continuous i) :
    X.Fibered τ :=
  IsBundle.pull h (X.space.topPB_mapTotal g i w hg hi)

lemma Fibered.of_eq (h : X.Fibered σ) (τ : Param R C)
    (g : C → B) (w : ∀ c, τ c = σ (g c)) (hg : Continuous g) :
    X.Fibered τ :=
  h.of_map τ g (.id _) w hg continuous_id

lemma Fibered.threaded (h : X.Fibered σ) : X.Threaded σ :=
  fun _ _ _ _ _ _ => h.pull _ _

lemma Threaded.pull (h : X.Threaded σ) (g : C → B) (hg : Continuous g) :
    X.Threaded (σ.pull g hg) :=
  fun _ _ _ _ f hf => h (g ∘ f) (hg.comp hf)

lemma Threaded.of_map (h : X.Threaded σ) (τ : Param R C)
    (g : C → B) (i : ℂ →+* ℂ) (w : ∀ c, i.comp (τ c) = σ (g c))
    (hg : Continuous g) (hi : Continuous i) :
    X.Threaded τ :=
  fun _ _ _ _ f hf => (h (g ∘ f) (hg.comp hf)).of_map _ id i (fun _ => w _) continuous_id hi

lemma Threaded.of_eq (h : X.Threaded σ) (τ : Param R C)
    (g : C → B) (w : ∀ c, τ c = σ (g c)) (hg : Continuous g) :
    X.Threaded τ :=
  h.of_map τ g (.id _) w hg continuous_id

lemma Woven.threaded (h : X.Woven) (σ : Param R B) : X.Threaded σ :=
  fun _ _ _ _ _ _ => h _

lemma woven_iff :
    X.Woven ↔ X.Threaded (.universal R) :=
  ⟨fun h => h.threaded _, fun h _ _ _ _ τ =>
    (h τ τ.continuous_val).of_eq τ id (fun _ => rfl) continuous_id⟩

lemma Woven.bc (h : X.Woven) (a : R →+* S) : (X.bc a).Woven :=
  fun _ _ _ _ τ => h (τ.pre a)

lemma Threaded.bc (a : R →+* S) (η : Param S B)
    (h : X.Threaded (η.pre a)) :
    (X.bc a).Threaded η :=
  h

lemma Fibered.local
    (h : ∀ b : B, ∃ s ∈ 𝓝 b, X.Fibered (σ.pull ((↑) : s → B) continuous_subtype_val)) :
    X.Fibered σ := by
  apply IsBundle.local (X.space.continuous_projTotal σ)
  intro b
  obtain ⟨s,hs,k⟩ := h b
  obtain ⟨_,hp,_⟩ := (TopPB.restrictPreimage (X.space.continuous_projTotal σ) s).factor
    (X.space.topPB_pullTotal σ _ continuous_subtype_val) continuous_id (fun _ => rfl)
  exact ⟨s,hs,IsBundle.pull k hp⟩

lemma Threaded.fibered_of_contractible [MetrizableSpace B] [ContractibleSpace B]
    (h : X.Threaded σ) : X.Fibered σ :=
  (h id continuous_id).of_eq σ id (fun _ => rfl) continuous_id

lemma Threaded.fibered_of_cover [MetrizableSpace B] (h : X.Threaded σ)
    (hc : ∀ b : B, ∃ s ∈ 𝓝 b, ContractibleSpace s) :
    X.Fibered σ :=
  Fibered.local fun b =>
    let ⟨s,hs,_⟩ := hc b
    ⟨s,hs,h _ continuous_subtype_val⟩

lemma Threaded.fibered [MetrizableSpace B] [OpenLC B] (h : X.Threaded σ) : X.Fibered σ :=
  h.fibered_of_cover fun b =>
    let ⟨s,hb,hs,hc⟩ := (OpenLC.basis b).ex_mem
    ⟨s,hs.mem_nhds hb,hc⟩

lemma Woven.fibered (h : X.Woven) [MetrizableSpace B] [OpenLC B] (σ : Param R B) :
    X.Fibered σ :=
  (h.threaded σ).fibered

end Plate.QP

namespace Plate.IsBundle

variable {X Y P B : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace B]
  {f : P → X} {g : P → Y} {p : X → B} {q : Y → B}

lemma pb_prod (hp : IsBundle p) (hq : IsBundle q) (h : TopPB f g p q) :
    IsBundle (p ∘ f) :=
  (hp.prodMap hq).pull (a := fun z => (f z,g z)) (f := fun b => (b,b)) {
    continuous_fst := h.embedding.continuous
    continuous_snd := hp.continuous.comp h.continuous_fst
    continuous_right := (hp.prodMap hq).continuous
    continuous_bottom := continuous_id.prodMk continuous_id
    w z := Prod.ext rfl (h.w _).symm
    exists_lift := by
      rintro ⟨x,y⟩ b hb
      obtain rfl : p x = b := congrArg Prod.fst hb
      obtain ⟨z,rfl,rfl⟩ := h.exists_lift x y (congrArg Prod.snd hb.symm)
      exact ⟨z,rfl,rfl⟩
    ext e _ := h.embedding.injective e
    continuous hc _ := h.embedding.continuous_iff.mpr hc
  }

end Plate.IsBundle

namespace Plate.QP

variable {R : Type} [CommRing R] {X Y : QP R}
  {B : Type} [TopologicalSpace B] {σ : Param R B}

lemma Fibered.prod (hx : X.Fibered σ) (hy : Y.Fibered σ) : (X.prod Y).Fibered σ :=
  by
    have := IsBundle.pb_prod hx hy (X.space.topPB_total_prod Y.space σ)
    exact this

lemma Threaded.prod (hx : X.Threaded σ) (hy : Y.Threaded σ) : (X.prod Y).Threaded σ :=
  fun _ _ _ _ g hg => (hx g hg).prod (hy g hg)

lemma Woven.prod (hx : X.Woven) (hy : Y.Woven) : (X.prod Y).Woven :=
  fun _ _ _ _ τ => (hx τ).prod (hy τ)

lemma Fibered.of_iso (hy : Y.Fibered σ) (i : X ≅ Y) : X.Fibered σ :=
  IsBundle.pull hy (f := id) (TopPB.of_isHomeomorph hy.continuous
    (TopCat.homeoOfIso ((totalFunctor σ).mapIso i)).isHomeomorph .id (fun _ => rfl))

lemma Threaded.of_iso (hy : Y.Threaded σ) (i : X ≅ Y) : X.Threaded σ :=
  fun _ _ _ _ g hg => (hy g hg).of_iso i

lemma Woven.of_iso (hy : Y.Woven) (i : X ≅ Y) : X.Woven :=
  fun _ _ _ _ τ => (hy τ).of_iso i

lemma fibered_const (X : QP R) (r : R →+* ℂ) : X.Fibered (.const B r) :=
  IsProduct.isBundle ⟨_,_,X.space.constTotal B r, fun _ => rfl⟩

lemma fibered_trivial (σ : Param R B) : (trivial R).Fibered σ :=
  (Sch.trivialTotal σ).isHomeomorph.isProduct.isBundle

lemma woven_trivial (R : Type) [CommRing R] : (trivial R).Woven :=
  fun _ _ _ _ _ => fibered_trivial _

lemma fibered_affine (ι : Type) [Finite ι] (σ : Param R B) : (affine R ι).Fibered σ :=
  IsProduct.isBundle ⟨_,_,Sch.AffineSpace.totalHomeo ι σ, fun _ => rfl⟩

lemma woven_affine (R : Type) [CommRing R] (ι : Type) [Finite ι] : (affine R ι).Woven :=
  fun _ _ _ _ _ => fibered_affine _ _

variable {k : Type} [CommRing k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Param.equal_of_isAlgebraic (σ : Param k B) [PreconnectedSpace B]
    (b c : B) : σ b = σ c := by
  classical
  ext x
  obtain ⟨p,hp,e⟩ := (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic ℚ x)
  let s := (p.aroots ℂ).toFinset
  have h (t) : σ t x ∈ s := by
    let j : k →ₐ[ℚ] ℂ :=
      ⟨σ t, DFunLike.congr_fun (show (σ t).comp _ = _ from Subsingleton.elim ..)⟩
    refine Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hp,?_⟩)
    rw [show σ t x = j x from rfl, Polynomial.aeval_algHom_apply, e, map_zero]
  let f : B → s := fun t => ⟨_,h t⟩
  have hf : Continuous f := (σ.continuous x).subtype_mk _
  have : f b = f c :=
    (isPreconnected_range hf).subsingleton ⟨_,rfl⟩ ⟨_,rfl⟩
  exact congrArg Subtype.val this

lemma woven_of_isAlgebraic (X : QP k) : X.Woven := by
  intro A _ _ _ τ
  obtain ⟨b⟩ : Nonempty A := inferInstance
  exact (X.fibered_const (B := A) (τ b)).of_eq τ id
    (fun c => τ.equal_of_isAlgebraic c b) continuous_id

lemma woven_iff_threaded_spec (a : k →+* R) :
    X.Woven ↔ ∀ s, X.Threaded (.spec a s) := by
  refine ⟨fun h s => h.threaded _, ?_⟩
  intro h A _ _ _ τ
  obtain ⟨b⟩ : Nonempty A := inferInstance
  let g (c : A) : (Sch.spec a).pt (τ.pre a b) :=
    ⟨τ c, (τ.pre a).equal_of_isAlgebraic c b⟩
  have hg : Continuous g := Sch.continuous_spec_iff.mpr τ.continuous
  exact (h _ g hg).of_eq τ id (fun _ => rfl) continuous_id

lemma woven_of_fibered_spec (a : k →+* R) (h : ∀ s, X.Fibered (.spec a s)) :
    X.Woven :=
  (woven_iff_threaded_spec a).mpr fun s => (h s).threaded

end Plate.QP
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
