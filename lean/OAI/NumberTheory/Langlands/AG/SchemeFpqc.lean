module

public import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! # The fpqc topology on schemes -/

public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
open Space

variable {X Y : Space k}
namespace FpqcSheaf

lemma exists_point [FpqcSheaf X]
    (R : ∀ {B}, (A ⟶ B) → X B → Prop)
    (map : ∀ {B C} (ψ : B ⟶ C) {φ : A ⟶ B} {x}, R φ x → R (φ ≫ ψ) (X.map ψ x))
    (uniq : ∀ {B} {φ : A ⟶ B} {x y}, R φ x → R φ y → x = y)
    (cover : FLocal A fun φ => ∃ x, R φ x) :
    ∃ x : X A, ∀ ⦃B⦄ (φ : A ⟶ B) (y), R φ y → X.map φ x = y := by

  let S : Subsp (Spec A) :=
    { mem := fun φ => ∃ x, R φ x
      map := by rintro _ _ ψ _ ⟨x, h⟩; exact ⟨_, map ψ h⟩ }
  have h {B} (p : S.space B) : ∃ x, R p.val x := p.property
  choose g hg using @h
  let f : S.space ⟶ X :=
    { app := g
      naturality := fun ψ p => uniq (hg _) (map ψ (hg p)) }
  obtain ⟨x, hx⟩ := (existsUnique_glue S cover f).exists
  exact ⟨x, fun _ φ y hy => (hx φ ⟨y, hy⟩).trans (uniq (hg _) hy)⟩

/-- Construct a morphism into a fpqc sheaf by gluing. Provide a relation
which is single-valued and locally total. -/
lemma exists_hom [FpqcSheaf Y] (R : ∀ {A}, X A → Y A → Prop)
    (map : ∀ {A B} (φ : A ⟶ B) {x y}, R x y → R (X.map φ x) (Y.map φ y))
    (uniq : ∀ {A} {x : X A} {y y'}, R x y → R x y' → y = y')
    (cover : ∀ {A} (x : X A), FLocal A fun φ => ∃ y, R (X.map φ x) y) :
    ∃ f : X ⟶ Y, ∀ ⦃A⦄ (x : X A) (y), R x y → f.app x = y := by
  have h {A} (x : X A) : ∃ y : Y A, ∀ ⦃B⦄ (φ : A ⟶ B) (z),
      R (X.map φ x) z → Y.map φ y = z :=
    exists_point (fun φ => R (X.map φ x)) (by
      intro _ _ ψ _ _ h; rw [map_comp]; exact map ψ h) (fun h => uniq h) (cover x)

  choose g hg using @h
  have hn {A B} (φ : A ⟶ B) (x : X A) : g (X.map φ x) = Y.map φ (g x) := by
    apply FpqcSheaf.eq
    apply (cover (X.map φ x)).mono
    rintro _ ψ ⟨z, hz⟩
    rw [hg _ _ z hz, ← map_comp, hg x _ z (by rwa [map_comp])]
  refine ⟨⟨g, hn⟩, fun A x y h => ?_⟩
  simpa only [map_id] using hg x (𝟙 A) y (by rwa [map_id])

end FpqcSheaf

variable {ι : Type*} {Z : ι → Space k} {f : ∀ i, Z i ⟶ X}

lemma FpqcJoint.hom_ext (h : FpqcJoint f) [FpqcSheaf Y]
    {g g' : X ⟶ Y} (e : ∀ i, f i ≫ g = f i ≫ g') :
    g = g' := by
  refine Space.hom_ext fun A x => FpqcSheaf.eq ((h x).mono ?_)
  rintro B φ ⟨i, z, hz⟩
  rw [← g.naturality, ← g'.naturality, ← hz]
  exact congrArg (·.app z) (e i)

lemma FpqcJoint.exists_desc (h : FpqcJoint f) [FpqcSheaf Y]
    (g : ∀ i, Z i ⟶ Y)
    (agree : ∀ i j ⦃A⦄ (z : Z i A) (z' : Z j A), (f i).app z = (f j).app z' →
      (g i).app z = (g j).app z') :
    ∃ t : X ⟶ Y, ∀ i, f i ≫ t = g i := by
  refine Exists.imp ?_ (FpqcSheaf.exists_hom (X := X) (Y := Y)
    (fun x y => ∃ i z, (f i).app z = x ∧ (g i).app z = y) ?_ ?_ ?_)
  · exact fun t ht i => Space.hom_ext fun _ z => ht _ _ ⟨i, z, rfl, rfl⟩
  · rintro A B φ _ _ ⟨i, z, rfl, rfl⟩
    exact ⟨i, _, (f i).naturality φ z, (g i).naturality φ z⟩
  · rintro _ _ _ _ ⟨i, z, rfl, rfl⟩ ⟨j, w, e, rfl⟩
    exact agree i j z w e.symm
  · intro _ x
    refine (h x).mono ?_
    rintro _ _ ⟨i, z, e⟩
    exact ⟨_, i, z, e, rfl⟩

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG
open Space Topology

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

lemma mem_closure_primeMap {Z : Set (PrimeSpectrum B)} (hZ : IsClosed Z)
    (φ : A ⟶ B) (p : PrimeSpectrum A) (h : p ∈ closure (primeMap φ '' Z)) :
    ∃ q ∈ Z, primeMap φ q ⤳ p := by
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
  have hp : p ∈ PrimeSpectrum.zeroLocus (I.comap φ.hom.toRingHom : Ideal A) :=
    closure_minimal (by rintro _ ⟨q, hq, rfl⟩; exact Ideal.comap_mono hq)
      (PrimeSpectrum.isClosed_zeroLocus _) h
  obtain ⟨q, hq, hpr, hqp⟩ := p.asIdeal.exists_ideal_comap_le_prime I hp
  exact ⟨⟨q, hpr⟩, hq, (PrimeSpectrum.le_iff_specializes ..).mp hqp⟩

lemma FlatCover.isClosed (c : FlatCover A) (Z : Set (PrimeSpectrum A))
    (h : ∀ i, IsClosed (primeMap (c.f i) ⁻¹' Z)) : IsClosed Z := by
  have e : Z = ⋃ i, primeMap (c.f i) '' (primeMap (c.f i) ⁻¹' Z) := by
    refine le_antisymm ?_ (Set.iUnion_subset fun i => Set.image_preimage_subset ..)
    intro p hp
    obtain ⟨i, q, rfl⟩ := c.cover p
    exact Set.mem_iUnion.mpr ⟨i, q, hp, rfl⟩
  apply isClosed_of_closure_subset
  intro p hp
  rw [e, closure_iUnion_of_finite] at hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  obtain ⟨q, hq, sp⟩ := mem_closure_primeMap (h i) _ _ hi
  obtain ⟨j, r, rfl⟩ := c.cover p
  obtain ⟨s, sr, es⟩ := (c.flat j).generalizingMap_comap sp
  have hs : s ∈ primeMap (c.f j) ⁻¹' Z := by
    rw [Set.mem_preimage]
    change primeMap (c.f j) s = _ at es
    rw [es]
    exact hq
  exact sr.mem_closed (h j) hs

variable {ι : Type*} {Z : ι → Space k} {f : ∀ i, Z i ⟶ X}

lemma FpqcJoint.isClosed (h : FpqcJoint f) (S : Set X.Pt)
    (hS : ∀ i, IsClosed (ptMap (f i) ⁻¹' S)) : IsClosed S := by
  rw [pt_isClosed]
  intro A x
  obtain ⟨c, hc⟩ := (h x).exists_cover
  apply c.isClosed
  intro j
  obtain ⟨i, z, e⟩ := hc j
  have : point x ∘ primeMap (c.f j) = ptMap (f i) ∘ point z := by
    ext p
    simp [e, point_map]
  rw [← Set.preimage_comp, this]
  exact (hS i).preimage (continuous_point z)

lemma FpqcJoint.isOpen (h : FpqcJoint f) (S : Set X.Pt)
    (hS : ∀ i, IsOpen (ptMap (f i) ⁻¹' S)) : IsOpen S :=
  isClosed_compl_iff.mp (h.isClosed _ fun i => (hS i).isClosed_compl)

lemma FpqcSurj.quotient_pt {g : Y ⟶ X} (h : FpqcSurj g) :
    IsQuotientMap (ptMap g) :=
  isQuotientMap_iff_isClosed.mpr ⟨h.pt, fun _ =>
    ⟨fun hc => hc.preimage (continuous_ptMap _), fun hc => h.joint.isClosed _ fun _ => hc⟩⟩

lemma fpqcSurj_sieve (S : Subsp (Spec A)) (h : FLocal A S.mem) : FpqcSurj S.ι :=
  fun _ φ => (h.base φ).mono fun _ h => ⟨⟨_, h⟩, rfl⟩

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG.SchemeFpqc
open Space
variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k} [IsScheme X]

private lemma eq {x y : X A} (h : FLocal A fun φ => X.map φ x = X.map φ y) : x = y := by
  refine LocEq.eq ((zar_factors_chart x).mono ?_)
  rintro B φ ⟨R, z, hz, a, ha⟩
  let i := ofPoint z
  change i.app a = X.map φ x at ha
  have hi : OpenImm i := hz
  have := hi.mono
  obtain ⟨b, hb⟩ := hi.lift_fLocal (X.map φ y) ((h.base φ).mono (by
    intro C ψ e
    erw [← X.map_comp, ← e, X.map_comp, ← ha, ← i.naturality]
    exact ⟨_, rfl⟩))
  rw [← ha, ← hb]
  refine congrArg i.app (FpqcSheaf.eq (X := Spec R) (x := a) (y := b) ((h.base φ).mono ?_))
  intro C ψ e
  apply app_injective i
  erw [i.naturality, i.naturality, ha, hb, ← X.map_comp, ← X.map_comp, e]

variable {g : Y ⟶ Spec A} [Mono g] (hg : FpqcSurj g) (f : Y ⟶ X)

private def Agrees (g : Y ⟶ Spec A) (f : Y ⟶ X) (φ : A ⟶ B) (x : X B) : Prop :=
  ∀ ⦃C⦄ (ψ : B ⟶ C) (y : Y C), g.app y = φ ≫ ψ → X.map ψ x = f.app y

include hg

omit [IsScheme X] in
private lemma agrees_of_chart (φ : A ⟶ B) {R : CommAlgCat.{0} k} {i : Spec R ⟶ X}
    (hi : OpenImm i)
    (lift : ∀ ⦃C⦄ (ψ : B ⟶ C) (y : Y C), g.app y = φ ≫ ψ →
      ∃ w, i.app w = f.app y) :
    ∃ x, Agrees g f φ x := by
  have := hi.mono
  refine Exists.elim (FpqcSheaf.exists_point (X := Spec R) (A := B)
    (fun ψ w => ∃ y, g.app y = φ ≫ ψ ∧ i.app w = f.app y) ?_ ?_ ?_) ?_
  · rintro C D a ψ w ⟨y, e, t⟩
    exact ⟨Y.map a y, by rw [g.naturality, e]; rfl, by rw [i.naturality, t, f.naturality]⟩
  · rintro C ψ w w' ⟨y, e, t⟩ ⟨y', e', t'⟩
    obtain rfl := app_injective g (e.trans e'.symm)
    exact app_injective i (t.trans t'.symm)
  · refine (hg φ).mono ?_
    rintro C ψ ⟨y, e⟩
    obtain ⟨w, t⟩ := lift ψ y e
    exact ⟨w, y, e, t⟩
  · intro w hw
    refine ⟨i.app w, ?_⟩
    intro C ψ y e
    obtain ⟨z, t⟩ := lift ψ y e
    rw [← i.naturality, hw ψ z ⟨y, e, t⟩, t]

private lemma agrees_local : ZLocal A (fun φ => ∃ x, Agrees g f φ x) := by
  intro p
  obtain ⟨s, es⟩ := hg.pt ((ptSpec A).symm p)
  obtain ⟨R, z, hz, h⟩ := IsScheme.exists_chart (ptMap f s)
  rw [← range_ptMap_ofPoint] at h
  let V := ptMap f ⁻¹' Set.range (ptMap (ofPoint z))
  have ho : IsOpen (ptMap g '' V) := by
    apply hg.joint.isOpen
    intro _
    rw [Set.preimage_image_eq _ (injective_ptMap g)]
    exact hz.isOpen.preimage (continuous_ptMap _)
  refine Near.of_open (ho.preimage (ptSpec A).symm.continuous) ⟨s, h, es⟩ ?_
  intro B φ hp
  apply agrees_of_chart hg f φ hz
  intro C ψ y e
  apply hz.exists_lift_point
  intro q
  change point y q ∈ V
  obtain ⟨t, ht, et⟩ := hp (primeMap ψ q)
  have : point y q = t := by
    apply injective_ptMap g
    apply (ptSpec A).injective
    erw [ptMap_point, e, ptSpec_point, et, Homeomorph.apply_symm_apply]
    rfl
  exact this.symm ▸ ht

private lemma descend : ∃ x : X A, ∀ ⦃B⦄ (y : Y B), X.map (g.app y) x = f.app y := by
  refine Exists.imp ?_ (Zariski.exists_point (Agrees g f) ?_ ?_ (agrees_local hg f))
  · intro x hx B y
    apply hx
    intro C ψ z e
    have : z = Y.map ψ y := app_injective g (e.trans (g.naturality ψ y).symm)
    rw [this, f.naturality]
  · intro B C ψ φ x hx D a y e
    rw [← X.map_comp]
    exact hx _ y e
  · intro B φ x x' h h'
    exact eq ((hg φ).mono fun ψ ⟨y, e⟩ => (h _ y e).trans (h' _ y e).symm)

omit hg

instance : FpqcSheaf X where
  existsUnique_glue S h f := by
    obtain ⟨x, hx⟩ := descend (fpqcSurj_sieve S h) f
    exact ⟨x, fun _ φ hs => hx ⟨φ, hs⟩, fun y hy =>
      eq (h.mono fun φ hs => (hy φ hs).trans (hx ⟨φ, hs⟩).symm)⟩

end OAI.NumberTheory.Langlands.AG.SchemeFpqc
