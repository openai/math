module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Mask
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Localization.Basic

/-!
# Decorated rings for harmonic sections

Two inputs for an affine test: denominators for allowed deletion and trust for masks.
Keeping just these inputs makes the raw constructions functorial.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory

variable {k : Type} [Field k]

/--
Local input for harmonic sections.

* We assume throughout that deletions are cofinal with principal opens. Thus only
  the saturated monoid of denominators is needed.
* We axiomatize trust here. Intrinsically it will come from images of
  global sections of the sheaf of components of clocks.
* On the standard curve set `unitBills := True`.
-/
@[ext]
structure Deco (R : CommAlgCat.{0} k) where
  denom : Submonoid R
  saturated {x y} : x ∣ y → y ∈ denom → x ∈ denom
  trust : ∀ {S : CommAlgCat k}, (R ⟶ S) → Mask S → Prop
  trust_map {S T} (f : R ⟶ S) (g : S ⟶ T) (m : Mask S) :
    trust f m → trust (f ≫ g) (m.map g.hom.toRingHom)
  unitBills : Prop := False

variable {R S T : CommAlgCat.{0} k}

namespace Deco
variable (d : Deco R)

/-- Trusted mask on the ring itself. -/
def Trusted (m : Mask R) : Prop := d.trust (𝟙 R) m

/-- Decoration-preserving arrow, allowing more denominators and more trust in the target. -/
structure Hom (d' : Deco S) (f : R ⟶ S) : Prop where
  denom {x} : x ∈ d.denom → f x ∈ d'.denom
  trust {T : CommAlgCat k} (g : S ⟶ T) (m : Mask T) : d.trust (f ≫ g) m → d'.trust g m
  unitBills : d'.unitBills → d.unitBills

theorem hom_id : d.Hom d (𝟙 R) where
  denom := id
  trust _ _ := id
  unitBills := id

variable {d} {d' : Deco S} {d'' : Deco T} {f : R ⟶ S} {g : S ⟶ T}

theorem Hom.comp (hf : d.Hom d' f) (hg : d'.Hom d'' g) : d.Hom d'' (f ≫ g) where
  denom hx := hg.denom (hf.denom hx)
  trust _ _ h := hg.trust _ _ (hf.trust _ _ h)
  unitBills h := hf.unitBills (hg.unitBills h)

theorem Hom.trusted (hf : d.Hom d' f) {m : Mask R} (h : d.Trusted m) :
    d'.Trusted (m.map f.hom.toRingHom) :=
  hf.trust (𝟙 S) _ (d.trust_map (𝟙 R) f _ h)

variable (d)

/-- Pushed denominators (saturated). -/
def pushedDenom (f : R ⟶ S) : Submonoid S where
  carrier := {x | ∃ y ∈ d.denom, x ∣ f y}
  one_mem' := ⟨1, d.denom.one_mem, one_dvd _⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
    refine ⟨x * y, d.denom.mul_mem hx hy, ?_⟩
    exact (map_mul f.hom x y).symm ▸ mul_dvd_mul hx' hy'

/-- Base change decoration. -/
def push (f : R ⟶ S) : Deco S where
  denom := d.pushedDenom f
  saturated h := by
    rintro ⟨y, hy, hy'⟩
    exact ⟨y, hy, dvd_trans h hy'⟩
  trust g := d.trust (f ≫ g)
  trust_map g l m h := d.trust_map (f ≫ g) l m h
  unitBills := d.unitBills

theorem mem_push (f : R ⟶ S) (x) :
    x ∈ (d.push f).denom ↔ ∃ y ∈ d.denom, x ∣ f y := Iff.rfl

theorem push_trusted (f : R ⟶ S) (m) : (d.push f).Trusted m ↔ d.trust f m := Iff.rfl

theorem hom_push (f : R ⟶ S) : d.Hom (d.push f) f where
  denom hx := ⟨_, hx, dvd_refl _⟩
  trust _ _ := id
  unitBills := id

variable {d}

theorem Hom.of_comp (h : d.Hom d'' (f ≫ g)) : (d.push f).Hom d'' g where
  denom := by
    rintro x ⟨y, hy, hxy⟩
    exact d''.saturated (map_dvd g.hom hxy) (h.denom hy)
  trust _ _ := h.trust _ _
  unitBills := h.unitBills

theorem Hom.antisymm {d' : Deco R} (h : d.Hom d' (𝟙 R)) (h' : d'.Hom d (𝟙 R)) : d = d' := by
  apply Deco.ext
  · exact le_antisymm (fun _ hx => h.denom hx) (fun _ hx => h'.denom hx)
  · funext T g m
    exact propext ⟨h.trust g m, h'.trust g m⟩
  · exact propext ⟨h'.unitBills, h.unitBills⟩

variable (d)

@[simp] theorem push_id : d.push (𝟙 R) = d :=
  Hom.antisymm (Hom.of_comp d.hom_id) (d.hom_push _)

theorem push_push (f : R ⟶ S) (g : S ⟶ T) :
    (d.push f).push g = d.push (f ≫ g) :=
  Hom.antisymm (Hom.of_comp (Hom.of_comp (d.hom_push (f ≫ g))))
    (Hom.of_comp ((d.hom_push f).comp ((d.push f).hom_push g)))

/-- Meromorphic ring: direct limit over allowed deletions. -/
def Mer : CommAlgCat k := CommAlgCat.of k (Localization d.denom)

/-- Restriction to the meromorphic ring. -/
def mer : R ⟶ d.Mer := CommAlgCat.ofHom (Algebra.algHom k R (Localization d.denom))

theorem mer_unit {x} (hx : x ∈ d.denom) : IsUnit (d.mer x) :=
  IsLocalization.map_units (Localization d.denom) (⟨x, hx⟩ : d.denom)

/-- Localization lift. -/
def merLift (f : R ⟶ S) (hf : ∀ x ∈ d.denom, IsUnit (f x)) : d.Mer ⟶ S :=
  CommAlgCat.ofHom (IsLocalization.liftAlgHom (S := Localization d.denom) (f := f.hom)
    (fun x : d.denom => hf x x.2))

theorem mer_merLift (f : R ⟶ S) (hf) : d.mer ≫ d.merLift f hf = f :=
  CommAlgCat.hom_ext <| AlgHom.ext fun x => IsLocalization.lift_eq
    (S := Localization d.denom) (g := f.hom.toRingHom) (fun y : d.denom => hf y y.2) x

instance : Epi d.mer where
  left_cancellation {S} a b h := by
    apply CommAlgCat.hom_ext
    let a' : Localization d.denom →ₐ[k] S := a.hom
    let b' : Localization d.denom →ₐ[k] S := b.hom
    exact IsLocalization.algHom_ext (f := a') (g := b') d.denom
      (congrArg CommAlgCat.Hom.hom h)

variable {d}

/-- Induced map between meromorphic rings. -/
def Hom.merMap (h : d.Hom d' f) : d.Mer ⟶ d'.Mer :=
  d.merLift (f ≫ d'.mer) fun _ hx => d'.mer_unit (h.denom hx)

theorem Hom.mer_merMap (h : d.Hom d' f) :
    d.mer ≫ h.merMap = f ≫ d'.mer := d.mer_merLift _ _

theorem Hom.merMap_comp (h : d.Hom d' f) (h' : d'.Hom d'' g) :
    (h.comp h').merMap = h.merMap ≫ h'.merMap := by
  rw [← cancel_epi d.mer, mer_merMap, ← Category.assoc, mer_merMap,
    Category.assoc, Category.assoc, mer_merMap]

theorem merMap_id (d : Deco R) : d.hom_id.merMap = 𝟙 _ := by
  rw [← cancel_epi d.mer, Hom.mer_merMap, Category.id_comp, Category.comp_id]

variable (d)

/-- Power-bounded generators from trusted masks and idempotents. -/
def generators : Set R :=
  {x | IsIdempotentElem x ∨ ∃ m, d.Trusted m ∧ m.Packable (fun n : ℕ => x ^ n)}

/-- The power-bounded subring. -/
def pb : Subalgebra k R := Algebra.adjoin k d.generators

/-- Bundled power-bounded subring. -/
def Pb : CommAlgCat k := CommAlgCat.of k d.pb

/-- Inclusion of the power-bounded subring. -/
def inc : d.Pb ⟶ R := CommAlgCat.ofHom d.pb.val

theorem pb_idem {x : R} (hx : IsIdempotentElem x) : x ∈ d.pb :=
  Algebra.subset_adjoin (show x ∈ d.generators from Or.inl hx)

theorem pb_pack {x : R} {m} (hm : d.Trusted m) (hx : m.Packable (fun n : ℕ => x ^ n)) :
    x ∈ d.pb := Algebra.subset_adjoin (show x ∈ d.generators from Or.inr ⟨m, hm, hx⟩)

variable {d}

theorem Hom.generators (h : d.Hom d' f) : Set.MapsTo f d.generators d'.generators := by
  rintro x (hx | ⟨m, hm, hx⟩)
  · exact .inl (hx.map f.hom)
  · have := hx.map f.hom.toRingHom
    simp only [map_pow] at this
    exact .inr ⟨_, h.trusted hm, this⟩

theorem Hom.pb (h : d.Hom d' f) : d.pb ≤ d'.pb.comap f.hom :=
  Algebra.adjoin_le (fun _ hx => Algebra.subset_adjoin (h.generators hx))

/-- Induced map between the power-bounded subrings. -/
def Hom.pbMap (h : d.Hom d' f) : d.Pb ⟶ d'.Pb :=
  CommAlgCat.ofHom ((f.hom.comp d.pb.val).codRestrict d'.pb fun x => h.pb x.2)

theorem Hom.pbMap_inc (h : d.Hom d' f) :
    h.pbMap ≫ d'.inc = d.inc ≫ f := rfl

theorem Hom.pbMap_comp (h : d.Hom d' f) (h' : d'.Hom d'' g) :
    (h.comp h').pbMap = h.pbMap ≫ h'.pbMap := rfl

theorem pbMap_id (d : Deco R) : d.hom_id.pbMap = 𝟙 _ := rfl

end Deco
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
