module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsComponent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Display

/-!
# Intrinsic decorations on a marked site

A clock component with prescribed vanishing is exactly a component whose
loci satisfy the condition; paths between such clocks automatically lie
in that subfamily (both on the nose and locally). We use the description by
unrestricted components and the locus condition.
-/

@[expose] public section
noncomputable section

/-! ## Denominators -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites

variable {k : Type} [Field k]

/-- Systems of denominators on tests. -/
structure Denominators (D : Display k) where
  den (X : D.Test) : Submonoid X.base.unop
  saturated {X : D.Test} {x y} : x ∣ y → y ∈ den X → x ∈ den X
  map {X Y : D.Test} (f : X ⟶ Y) {x} : x ∈ den Y → (baseMap f).unop x ∈ den X

namespace Denominators

variable {D E : Display k}

/-- Cofinality on each pullback. -/
def Exact (δ : Denominators D) : Prop :=
  ∀ {X Y} (f : X ⟶ Y) (y), y ∈ δ.den X → ∃ x ∈ δ.den Y, y ∣ (baseMap f).unop x

/-- Pullback of denominators. -/
def restrict (δ : Denominators E) (F : DisplayMap D E) : Denominators D where
  den X := δ.den (F.obj X)
  saturated {X} := δ.saturated (X := F.obj X)
  map {X Y} f _ hx := by
    have h := δ.map (F.map f) hx
    rw [F.base_map] at h
    exact h

theorem Exact.restrict {δ : Denominators E} (h : δ.Exact) (F : DisplayMap D E) :
    (δ.restrict F).Exact := by
  intro X Y f y hy
  have e := h (F.map f) y hy
  rw [F.base_map] at e
  exact e

end Denominators

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms

/-! ## Trust from approved components -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Sites

variable {k : Type} [Field k]
variable {D E : Display k}

variable {R S T : CommAlgCat.{0} k}

/-- Trust given approved components. -/
def TrustedBy (C : Set (Component R)) (f : R ⟶ S) (m : Mask S) : Prop :=
  ∃ c ∈ C, ∃ x : Clock S, x.mask = m ∧ x.component = c.map f

/-- Trust of a decoration is from approved components. -/
def Deco.ApprovedBy (d : Deco R) (C : Set (Component R)) : Prop :=
  ∀ {S} (f : R ⟶ S) m, d.trust f m ↔ TrustedBy C f m

namespace TrustedBy
variable {C : Set (Component R)}

theorem map (f : R ⟶ S) (g : S ⟶ T) (m) :
    TrustedBy C f m → TrustedBy C (f ≫ g) (m.map g.hom.toRingHom) := by
  rintro ⟨c, hc, x, rfl, hx⟩
  exact ⟨c, hc, x.map g.hom.toRingHom, rfl,
    by rw [← x.map_component g, hx, Component.map_comp]⟩

theorem image_iff (f : R ⟶ S) (g : S ⟶ T) (m) :
    TrustedBy (Component.map f '' C) g m ↔ TrustedBy C (f ≫ g) m := by
  unfold TrustedBy
  rw [Set.exists_mem_image]
  simp_rw [Component.map_comp]

theorem id_iff (m) :
    TrustedBy C (𝟙 R) m ↔ ∃ x : Clock R, x.mask = m ∧ x.component ∈ C := by
  unfold TrustedBy
  simp_rw [Component.map_id]
  exact ⟨fun ⟨_, h, x, he, hx⟩ => ⟨x, he, hx.symm ▸ h⟩, fun ⟨x, h, e⟩ => ⟨_, e, x, h, rfl⟩⟩

variable {C' : Set (Component R)} {f : R ⟶ S} {m : Mask S}

theorem mono (h : TrustedBy C f m) (le : C ⊆ C') : TrustedBy C' f m :=
  let ⟨c, hc, h'⟩ := h; ⟨c, le hc, h'⟩

theorem select [HaveComponent k] (h : TrustedBy C f m)
    (hs : ∀ c ∈ C, ∃ e, c.select e ∈ C') : TrustedBy C' f m := by
  obtain ⟨c, hc, x, rfl, hx⟩ := h
  obtain ⟨e, he⟩ := hs c hc
  exact ⟨_, he, x.select e, rfl,
    by rw [← x.select_component, hx, Component.select_map]⟩

end TrustedBy

theorem Deco.ApprovedBy.push {d : Deco R} {C} (h : d.ApprovedBy C) (f : R ⟶ S) :
    (d.push f).ApprovedBy (Component.map f '' C) :=
  fun g m => (h (f ≫ g) m).trans (TrustedBy.image_iff f g m).symm

/-- Compatible approvals. -/
structure Approvals (D : Display k) where
  approved : ∀ X : D.Test, Set (Component X.base.unop)
  image {X Y : D.Test} (f : X ⟶ Y) :
    Component.map (baseMap f).unop '' approved Y = approved X

namespace Approvals
variable (M : Approvals D)

theorem trust_pull {X Y : D.Test} (f : X ⟶ Y) {R : CommAlgCat k}
    (g : X.base.unop ⟶ R) (m) :
    TrustedBy (M.approved Y) ((baseMap f).unop ≫ g) m ↔ TrustedBy (M.approved X) g m := by
  rw [← TrustedBy.image_iff, M.image]

variable (δ : Denominators D) (u : Prop)

/-- Decoration at a test. -/
def deco (X : D.Test) : Deco X.base.unop where
  denom := δ.den X
  saturated := δ.saturated (X := X)
  trust := TrustedBy (M.approved X)
  trust_map := TrustedBy.map
  unitBills := u

theorem deco_hom {X Y : D.Test} (f : X ⟶ Y) :
    (deco M δ u Y).Hom (deco M δ u X) (baseMap f).unop where
  denom := δ.map f
  trust _ _ := (trust_pull M f _ _).mp
  unitBills := id

theorem deco_exact (he : δ.Exact) {X Y : D.Test} (f : X ⟶ Y) :
    (deco M δ u Y).push (baseMap f).unop = deco M δ u X :=
  Deco.Hom.antisymm (Deco.Hom.of_comp (deco_hom M δ u f))
    { denom := fun hy => he f _ hy
      trust := fun g m => (trust_pull M f g m).mpr
      unitBills := id }

/-- Intrinsic decorations on a display. -/
def family : Deco.Family D where
  dec := deco M δ u
  hom := deco_hom M δ u

theorem family_exact (he : δ.Exact) : (family M δ u).Exact :=
  deco_exact M δ u he

theorem trusted_iff (X : D.Test) (m) :
    (deco M δ u X).Trusted m ↔
      ∃ x : Clock X.base.unop, x.mask = m ∧ x.component ∈ M.approved X :=
  TrustedBy.id_iff m

theorem approvedBy (X : D.Test) :
    (deco M δ u X).ApprovedBy (M.approved X) := fun _ _ => Iff.rfl

/-- Restrict approvals. -/
def restrict (p : DisplayMap E D) : Approvals E where
  approved X := M.approved (p.obj X)
  image f := by
    have h := M.image (p.map f)
    rw [p.base_map] at h
    exact h

/-- Combine any family of approvals. -/
def union {ι : Type*} (F : ι → Approvals D) : Approvals D where
  approved X := ⋃ i, (F i).approved X
  image f := by simp_rw [Set.image_iUnion, image]

variable {M δ u}
variable {N : Approvals E} (p : DisplayMap D E)
variable {δ' : Denominators E} {v : Prop}

theorem mapping (ha : ∀ X, N.approved (p.obj X) ⊆ M.approved X)
    (hd : ∀ X, δ'.den (p.obj X) ≤ δ.den X) (hu : u → v) :
    (family N δ' v).Mapping (family M δ u) p :=
  fun X => {
    denom := fun hx => hd X hx
    trust := fun _ _ h => TrustedBy.mono h (ha X)
    unitBills := hu }

theorem mapping_select [HaveComponent k]
    (ha : ∀ X, ∀ c ∈ N.approved (p.obj X), ∃ e, c.select e ∈ M.approved X)
    (hd : ∀ X, δ'.den (p.obj X) ≤ δ.den X) (hu : u → v) :
    (family N δ' v).Mapping (family M δ u) p :=
  fun X => {
    denom := fun hx => hd X hx
    trust := fun _ _ h => TrustedBy.select h (ha X)
    unitBills := hu }

end Approvals
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms

/-! ## Markings -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Sites

variable {k : Type} [Field k]
variable {D E : Display k}

/-- Retained loci (specified by their open complements). -/
abbrev Markings (D : Display k) := ℕ → D.Patch

namespace Markings
variable (M : Markings D)

/-- The vanishing requirement on a component. -/
def Compatible (X : D.Test) (c : Component X.base.unop) : Prop :=
  ∀ n, c.locus n ≤ (M n).on X

/-- Global section of the component sheaf, with prescribed vanishing. -/
structure Root where
  val (X : D.Test) : Component X.base.unop
  natural {X Y : D.Test} (f : X ⟶ Y) : (val Y).map (baseMap f).unop = val X
  compatible (X) : Compatible M X (val X)

/-- Components approved by global sections with prescribed vanishing. -/
def approvals : Approvals D where
  approved X := Set.range fun r : Root M => r.val X
  image {X Y} f := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext (fun (r : Root M) => r.natural f) :
      Component.map (baseMap f).unop ∘ (fun r : Root M => r.val Y) = fun r => r.val X)

variable [HaveComponent k]

theorem clock_compatible (X : D.Test) (x : Clock X.base.unop) :
    Compatible M X x.component ↔
      ∀ n, PrimeSpectrum.basicOpen (x.r n) ≤ (M n).on X := by
  unfold Compatible
  simp_rw [x.locus_component]

variable {M} {N : Markings E} (p : DisplayMap D E) (e : ℕ ↪ ℕ)
variable (he : ∀ n, (N (e n)).restrict p ≤ M n)

/-- Pull back and select a subfamily of gates. -/
def Root.pull (r : Root N) (he : ∀ n, (N (e n)).restrict p ≤ M n) : Root M where
  val X := (r.val (p.obj X)).select e
  natural f := by
    have h := r.natural (p.map f)
    rw [p.base_map] at h
    rw [← Component.select_map, h]
  compatible X n := by
    rw [Component.locus_select]
    exact (r.compatible _ _).trans (he n X)

include he

theorem select_mem (X : D.Test) {c} (hc : c ∈ (approvals N).approved (p.obj X)) :
    c.select e ∈ (approvals M).approved X :=
  let ⟨r, hr⟩ := hc
  ⟨r.pull p e he, congrArg (Component.select e) hr⟩

theorem mapping {δ : Denominators D} {δ' : Denominators E} {u v : Prop}
    (hd : ∀ X, δ'.den (p.obj X) ≤ δ.den X) (hu : u → v) :
    ((approvals N).family δ' v).Mapping ((approvals M).family δ u) p :=
  Approvals.mapping_select p (fun X _ hc => ⟨_, select_mem p e he X hc⟩) hd hu

end Markings

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
