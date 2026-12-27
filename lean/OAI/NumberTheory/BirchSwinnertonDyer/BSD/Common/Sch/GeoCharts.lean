module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge

/-!
# Affine charts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

variable {X Y : Sch R} {f : R →+* S} {g : R →+* T}

set_option backward.isDefEq.respectTransparency false

/-- Underlying affine probe on the chosen model. -/
def probe (X : Sch R) (x : X.pt f) : Spec (.of S) ⟶ X.scheme.left :=
  (X.model.equiv f x).left

lemma probe_injective (X : Sch R) :
    Function.Injective (X.probe (f := f)) := by
  intro _ _ h
  exact (X.model.equiv f).injective (by ext1; exact h)

lemma probe_over (x : X.pt f) : X.probe x ≫ X.scheme.hom = spMap f :=
  Over.w (X.model.equiv f x)

lemma exists_probe_of_over (p : Spec (.of S) ⟶ X.scheme.left)
    (h : p ≫ X.scheme.hom = spMap f) : ∃ x : X.pt f, X.probe x = p := by
  obtain ⟨x,hx⟩ := (X.model.equiv f).surjective (Over.homMk p h)
  exact ⟨x, congrArg (·.left) hx⟩

lemma exists_probe (p : Spec (.of S) ⟶ X.scheme.left) :
    ∃ (f : R →+* S) (x : X.pt f), X.probe x = p :=
  ⟨_, exists_probe_of_over p (spMap_spPreimage _).symm⟩

lemma probe_map (i : S →+* T) (h : i.comp f = g) (x : X.pt f) :
    X.probe (X.map i h x) = spMap i ≫ X.probe x :=
  congrArg (·.left) (X.model.naturality i h x)

lemma probe_app (u : X ⟶ Y) (x : X.pt f) :
    Y.probe (u.app f x) = X.probe x ≫ u.scheme.left :=
  congrArg (·.left) (scheme_app u f x).symm

lemma probe_bc (a : R →+* S) (b : S →+* T) (x : (X.bc a).pt b) :
    (X.bc a).probe x ≫ X.bcProj a = X.probe (f := b.comp a) x :=
  bcProj_app _ _ _ _

lemma specModel_id (f : R →+* S) :
    (specModel f).equiv f (specId f) = (𝟙 (spOver f)) := by
  ext1
  exact spMap_id

instance probe_specId_isIso : IsIso ((spec f).probe (specId f)) := by
  have e := compareModel_app (X := spec f) (specModel f) (spec f).model f (specId f)
  rw [specModel_id, Category.id_comp] at e
  rw [probe, ← e]
  infer_instance

lemma probe_ofPt (x : X.pt f) :
    (spec f).probe (specId f) ≫ (X.ofPt x).scheme.left = X.probe x := by
  rw [← probe_app, ofPt_app_id]

lemma prop_probe_iff (P : MorphismProperty Scheme.{0}) [P.RespectsIso] (x : X.pt f) :
    P (X.probe x) ↔ P (X.ofPt x).scheme.left := by
  rw [← probe_ofPt, P.cancel_left_of_respectsIso]

lemma NatHom.app_injective_of_mono (u : X ⟶ Y) [Mono u.scheme.left] (f : R →+* S) :
    Function.Injective (u.app f) := by
  intro x y h
  apply X.probe_injective
  rw [← cancel_mono u.scheme.left, ← probe_app, ← probe_app, h]

lemma NatHom.range_app_of_open (u : X ⟶ Y) [IsOpenImmersion u.scheme.left] (y : Y.pt f) :
    y ∈ Set.range (u.app f) ↔ Set.range (Y.probe y) ⊆ Set.range u.scheme.left := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [probe_app]
    rintro _ ⟨p,rfl⟩
    exact ⟨_, rfl⟩
  · intro h
    have over : IsOpenImmersion.lift _ _ h ≫ X.scheme.hom = spMap f := by
      rw [← Over.w u.scheme, ← Category.assoc, IsOpenImmersion.lift_fac, probe_over]
    obtain ⟨x,hx⟩ := exists_probe_of_over _ over
    exact ⟨x, Y.probe_injective (by rw [probe_app, hx, IsOpenImmersion.lift_fac])⟩

open IsLocalRing

/-- Image of the closed point under a local probe. -/
def support (X : Sch R) [IsLocalRing S] (x : X.pt f) : X.scheme.left :=
  X.probe x (closedPoint S)

lemma support_mem_iff [IsLocalRing S] (x : X.pt f) (V : X.scheme.left.Opens) :
    X.support x ∈ V ↔ Set.range (X.probe x) ⊆ V := by
  constructor
  · rintro h _ ⟨p,rfl⟩
    have sp : p ⤳ (closedPoint S) := specializes_closedPoint p
    exact (sp.map (X.probe x).continuous).mem_open V.isOpen h
  · exact fun h => h ⟨_, rfl⟩

lemma support_map [IsLocalRing S] [IsLocalRing T]
    (i : S →+* T) [IsLocalHom i] (h : i.comp f = g) (x : X.pt f) :
    X.support (X.map i h x) = X.support x := by
  rw [support, probe_map, Scheme.Hom.comp_apply]
  exact congrArg _ (comap_closedPoint i)

lemma support_app [IsLocalRing S] (u : X ⟶ Y) (x : X.pt f) :
    Y.support (u.app f x) = u.scheme.left (X.support x) := by
  rw [support, probe_app]
  rfl

lemma support_bc [IsLocalRing T] (a : R →+* S) (b : S →+* T) (x : (X.bc a).pt b) :
    X.bcProj a ((X.bc a).support x) = X.support (f := b.comp a) x := by
  rw [support, ← Scheme.Hom.comp_apply, probe_bc]
  rfl

lemma exists_support_field (p : X.scheme.left) :
    ∃ (K : Type) (_ : Field K) (f : R →+* K) (x : X.pt f), X.support x = p := by
  obtain ⟨f,x,h⟩ := exists_probe (X.scheme.left.fromSpecResidueField p)
  refine ⟨_,inferInstance,f,x,?_⟩
  rw [support, h]
  exact Scheme.fromSpecResidueField_apply p _

lemma NatHom.range_app_local (u : X ⟶ Y) [IsOpenImmersion u.scheme.left]
    [IsLocalRing S] (y : Y.pt f) :
    y ∈ Set.range (u.app f) ↔ Y.support y ∈ u.scheme.left.opensRange :=
  (u.range_app_of_open y).trans (support_mem_iff y u.scheme.left.opensRange).symm

/-- An affine open chart of a scheme, with explicit coordinates. -/
structure AffChart (X : Sch R) where
  S : Type
  [inst : CommRing S]
  a : R →+* S
  pt : X.pt a
  openImmersion : IsOpenImmersion (X.probe pt)

attribute [instance] AffChart.inst AffChart.openImmersion

namespace AffChart

variable (c : X.AffChart)

abbrev hom : spec c.a ⟶ X := X.ofPt c.pt

instance : IsOpenImmersion c.hom.scheme.left :=
  (prop_probe_iff (@IsOpenImmersion) c.pt).mp c.openImmersion

/-- Image of the chart. -/
def opens : X.scheme.left.Opens := (X.probe c.pt).opensRange

lemma mem_opens (p : X.scheme.left) :
    p ∈ c.opens ↔ p ∈ Set.range (X.probe c.pt) := Iff.rfl

lemma range_hom : Set.range c.hom.scheme.left = c.opens := by
  change _ = Set.range (X.probe c.pt)
  rw [← probe_ofPt]
  exact (((spec c.a).probe (specId c.a)).surjective.range_comp c.hom.scheme.left).symm

def contains (x : X.pt f) : Prop := Set.range (X.probe x) ⊆ c.opens

lemma contains_iff [IsLocalRing S] (x : X.pt f) :
    c.contains x ↔ X.support x ∈ c.opens :=
  (support_mem_iff x _).symm

lemma contains_iff_range (x : X.pt f) :
    c.contains x ↔ x ∈ Set.range (c.hom.app f) := by
  rw [c.hom.range_app_of_open, range_hom]
  rfl

lemma contains_pt : c.contains c.pt := Set.Subset.rfl

lemma contains_map {x : X.pt f} (hx : c.contains x) (i : S →+* T) (h : i.comp f = g) :
    c.contains (X.map i h x) := by
  rw [contains, probe_map]
  rintro _ ⟨p,rfl⟩
  exact hx ⟨_,rfl⟩

lemma contains_map_pt (i : c.S →+* S) (h : i.comp c.a = f) :
    c.contains (X.map i h c.pt) :=
  c.contains_map c.contains_pt i h

lemma exists_lift {x : X.pt f} (hx : c.contains x) :
    ∃ (i : c.S →+* S) (h : i.comp c.a = f), X.map i h c.pt = x := by
  obtain ⟨⟨i,h⟩,e⟩ := (c.contains_iff_range x).mp hx
  exact ⟨i,h,e⟩

lemma map_inj {i j : c.S →+* S} {hi : i.comp c.a = f} {hj : j.comp c.a = f}
    (h : X.map i hi c.pt = X.map j hj c.pt) : i = j :=
  have : (⟨i,hi⟩ : (spec c.a).pt f) = ⟨j,hj⟩ := c.hom.app_injective_of_mono f h
  congrArg Subtype.val this

def lift {x : X.pt f} (hx : c.contains x) : c.S →+* S :=
  (c.exists_lift hx).choose

lemma lift_a {x : X.pt f} (hx : c.contains x) : (c.lift hx).comp c.a = f :=
  (c.exists_lift hx).choose_spec.choose

lemma map_lift {x : X.pt f} (hx : c.contains x) :
    X.map _ (c.lift_a hx) c.pt = x :=
  (c.exists_lift hx).choose_spec.choose_spec

lemma lift_map_pt (i : c.S →+* S) (h : i.comp c.a = f) :
    c.lift (c.contains_map_pt i h) = i :=
  c.map_inj (c.map_lift _)

lemma lift_pt : c.lift c.contains_pt = .id _ :=
  c.map_inj ((c.map_lift c.contains_pt).trans (X.map_id _).symm)

lemma lift_map {x : X.pt f} (hx : c.contains x) (i : S →+* T) (h : i.comp f = g) :
    c.lift (c.contains_map hx i h) = i.comp (c.lift hx) :=
  c.map_inj (hi := c.lift_a _) (hj := ringHom_triangle (c.lift_a hx) h)
    (by rw [map_lift, ← X.map_map _ (c.lift_a hx) i h, map_lift])

lemma contains_map_local_iff [IsLocalRing S] [IsLocalRing T]
    (x : X.pt f) (i : S →+* T) [IsLocalHom i] (h : i.comp f = g) :
    c.contains (X.map i h x) ↔ c.contains x := by
  rw [contains_iff, contains_iff, support_map]

instance : Preorder X.AffChart := Preorder.lift opens

variable {c}

lemma le_iff {d : X.AffChart} : d ≤ c ↔ c.contains d.pt := Iff.rfl

def res {d : X.AffChart} (h : d ≤ c) : c.S →+* d.S := c.lift (le_iff.mp h)

lemma res_a {d : X.AffChart} (h : d ≤ c) : (res h).comp c.a = d.a :=
  c.lift_a (le_iff.mp h)

lemma map_res {d : X.AffChart} (h : d ≤ c) :
    X.map _ (res_a h) c.pt = d.pt :=
  c.map_lift (le_iff.mp h)

lemma contains_mono {d : X.AffChart} (h : d ≤ c) {x : X.pt f} (hx : d.contains x) :
    c.contains x :=
  hx.trans h

lemma lift_mono {d : X.AffChart} (h : d ≤ c) {x : X.pt f} (hx : d.contains x) :
    c.lift (contains_mono h hx) = (d.lift hx).comp (res h) :=
  c.map_inj (hi := c.lift_a _) (hj := ringHom_triangle (res_a h) (d.lift_a hx)) (by
    rw [map_lift, ← X.map_map _ (res_a h) _ (d.lift_a hx), map_res, map_lift])

lemma res_refl : res (le_refl c) = .id _ := c.lift_pt

lemma res_trans {d e : X.AffChart} (h : d ≤ c) (k : e ≤ d) :
    res (k.trans h) = (res k).comp (res h) :=
  lift_mono h (le_iff.mp k)

end AffChart

lemma exists_affChart_opens (V : X.scheme.left.Opens) (h : IsAffineOpen V) :
    ∃ c : X.AffChart, c.opens = V := by
  obtain ⟨f,x,hx⟩ := exists_probe h.fromSpec
  refine ⟨⟨_,f,x,?_⟩, ?_⟩
  · rw [hx]
    infer_instance
  · ext p
    change p ∈ Set.range (X.probe x) ↔ _
    rw [hx, h.range_fromSpec]

lemma exists_affChart_le {V : X.scheme.left.Opens} {p : X.scheme.left} (hp : p ∈ V) :
    ∃ c : X.AffChart, p ∈ c.opens ∧ c.opens ≤ V := by
  obtain ⟨W,hW,hp,h⟩ := exists_isAffineOpen_mem_and_subset hp
  obtain ⟨c,rfl⟩ := exists_affChart_opens W hW
  exact ⟨c,hp,h⟩

lemma exists_affChart (X : Sch R) (p : X.scheme.left) :
    ∃ c : X.AffChart, p ∈ c.opens := by
  obtain ⟨c,hc,-⟩ := exists_affChart_le (V := ⊤) (p := p) (by simp)
  exact ⟨c,hc⟩

lemma exists_affChart_contains (X : Sch R) [IsLocalRing S] (x : X.pt f) :
    ∃ c : X.AffChart, c.contains x := by
  obtain ⟨c,hc⟩ := X.exists_affChart (X.support x)
  exact ⟨c, (c.contains_iff x).mpr hc⟩

namespace AffChart

variable (c : X.AffChart)

lemma isAffineOpen : IsAffineOpen c.opens := isAffineOpen_opensRange (X.probe c.pt)

lemma prop (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
    (h : P X.scheme.hom) : P (spMap c.a) := by
  rw [← probe_over c.pt]
  exact IsZariskiLocalAtSource.comp h _

lemma ringProp (P : MorphismProperty Scheme.{0})
    {Q : ∀ {S T : Type}, [CommRing S] → [CommRing T] → (S →+* T) → Prop}
    [HasRingHomProperty P Q] (h : P X.scheme.hom) : Q c.a :=
  (HasRingHomProperty.Spec_iff (P := P)).mp (c.prop P h)

lemma finiteType [h : LocallyOfFiniteType X.scheme.hom] : c.a.FiniteType :=
  c.ringProp (@LocallyOfFiniteType) h

lemma finitePresentation [h : LocallyOfFinitePresentation X.scheme.hom] :
    c.a.FinitePresentation :=
  c.ringProp (@LocallyOfFinitePresentation) h

lemma smooth [h : Smooth X.scheme.hom] : c.a.Smooth :=
  c.ringProp (@Smooth) h

end AffChart

universe v
variable {ι : Type v}

def IsAtlas (c : ι → X.AffChart) : Prop :=
  ∀ p : X.scheme.left, ∃ i, p ∈ (c i).opens

namespace IsAtlas

variable {c : ι → X.AffChart}

@[instance_reducible]
def cover (h : IsAtlas c) : Scheme.OpenCover.{v} X.scheme.left :=
  Scheme.Cover.mkOfCovers ι _ (fun i => X.probe (c i).pt) h

lemma exists_contains (h : IsAtlas c) [IsLocalRing S] (x : X.pt f) :
    ∃ i, (c i).contains x := by
  obtain ⟨i,hi⟩ := h (X.support x)
  exact ⟨_, ((c i).contains_iff x).mpr hi⟩

lemma of_exists_contains_field
    (h : ∀ {K} [Field K] {f : R →+* K} (x : X.pt f), ∃ i, (c i).contains x) :
    IsAtlas c := by
  intro p
  obtain ⟨K,_,f,x,rfl⟩ := exists_support_field p
  obtain ⟨i,hi⟩ := h x
  exact ⟨i, ((c i).contains_iff x).mp hi⟩

lemma prop_iff (h : IsAtlas c) (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P] :
    P X.scheme.hom ↔ ∀ i, P (spMap (c i).a) := by
  constructor
  · exact fun h i => (c i).prop P h
  intro h'
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := P) h.cover]
  intro i
  change P (X.probe (c i).pt ≫ _)
  rw [probe_over]
  exact h' i

lemma ringProp_iff (h : IsAtlas c) (P : MorphismProperty Scheme.{0})
    {Q : ∀ {S T : Type}, [CommRing S] → [CommRing T] → (S →+* T) → Prop}
    [HasRingHomProperty P Q] : P X.scheme.hom ↔ ∀ i, Q (c i).a :=
  (h.prop_iff P).trans (forall_congr' fun _ => HasRingHomProperty.Spec_iff (P := P))

lemma hom_ext (h : IsAtlas c) {u v : X ⟶ Y}
    (e : ∀ i, u.app (c i).a (c i).pt = v.app (c i).a (c i).pt) : u = v := by
  apply (toOver R).map_injective
  ext1
  apply Scheme.Cover.hom_ext h.cover
  intro i
  change X.probe (c i).pt ≫ u.scheme.left = X.probe (c i).pt ≫ v.scheme.left
  rw [← probe_app, ← probe_app, e]

lemma quasiCompact (h : IsAtlas c) [Finite ι] : QuasiCompact X.scheme.hom := by
  have : Finite h.cover.I₀ := ‹Finite ι›
  have (i : h.cover.I₀) : CompactSpace (h.cover.X i) :=
    inferInstanceAs (CompactSpace (Spec (.of (c i).S)))
  rw [quasiCompact_iff_compactSpace]
  exact h.cover.compactSpace

lemma exists_finite (h : IsAtlas c) [QuasiCompact X.scheme.hom] :
    ∃ t : Finset ι, IsAtlas fun i : t => c i := by
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  obtain ⟨t,ht⟩ := (isCompact_univ (X := X.scheme.left)).elim_finite_subcover
    (fun i => ((c i).opens : Set X.scheme.left)) (fun i => (c i).opens.isOpen)
    (by intro p _; rw [Set.mem_iUnion]; exact h p)
  refine ⟨t, fun p => ?_⟩
  simpa using ht (Set.mem_univ p)

end IsAtlas

lemma exists_atlas (X : Sch R) : ∃ (ι : Type) (c : ι → X.AffChart), IsAtlas c := by
  choose c hc using X.exists_affChart
  exact ⟨_,c, fun p => ⟨p, hc p⟩⟩

lemma exists_finite_atlas (X : Sch R) [QuasiCompact X.scheme.hom] :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → X.AffChart), IsAtlas c := by
  obtain ⟨ι,c,h⟩ := X.exists_atlas
  obtain ⟨t,ht⟩ := h.exists_finite
  exact ⟨_,inferInstance,_,ht⟩

end Sch

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
