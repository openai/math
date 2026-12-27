module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Ambient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
open CategoryTheory Limits
open BSD.Common

universe v u

variable {D G : Type} [Group D] [TopologicalSpace D] [Group G] [TopologicalSpace G]
variable {R : Type} [CommRing R]

variable (M : CRep R D) (ι : D →ₜ* G) (deg : D →ₜ* Multiplicative ZHat)
variable (F : OpenNormalSubgroup G)

abbrev K : Subgroup D := deg.ker ⊓ F.toSubgroup.comap ι.toMonoidHom

theorem K_normal : (K ι deg F).Normal :=
  letI : (F.toSubgroup.comap ι.toMonoidHom).Normal := F.isNormal'.comap ι.toMonoidHom
  Subgroup.normal_inf_normal _ _

theorem K_mono {F F' : OpenNormalSubgroup G} (h : F ≤ F') :
    K ι deg F ≤ K ι deg F' :=
  fun _ k ↦ ⟨k.1, h k.2⟩

abbrev sub : K ι deg F →ₜ* D := ⟨(K ι deg F).subtype, continuous_subtype_val⟩

abbrev Cover : CochainComplex (ModuleCat R) ℤ :=
  (M.res (sub ι deg F)).ambient (ι.comp (sub ι deg F))

def inc : M.ambient ι ⟶ Cover M ι deg F :=
  CRep.ambientMap (sub ι deg F) (𝟙 _) (.id _) (fun _ _ ↦ rfl)

def res {F F' : OpenNormalSubgroup G} (h : F' ≤ F) :
    Cover M ι deg F ⟶ Cover M ι deg F' :=
  let i : K ι deg F' →ₜ* K ι deg F :=
    ⟨Subgroup.inclusion (K_mono ι deg h),
      continuous_subtype_val.subtype_mk _⟩
  CRep.ambientMap i (𝟙 _) (.id _) (fun _ _ ↦ rfl)

def Splits : Prop :=
  ∀ d : D, ι d ∈ F → ∀ a : M, M.ρ d a = a

theorem Splits.mono {M : CRep R D} {ι : D →ₜ* G} {F F' : OpenNormalSubgroup G}
    (h : Splits M ι F) (h' : F' ≤ F) : Splits M ι F' :=
  fun d hd ↦ h d (h' hd)

abbrev Under : ModuleCat R := CRep.forgetModule.obj M

def const (h : Splits M ι F) : Under M ⟶ (Cover M ι deg F).X 0 :=
  ModuleCat.ofHom {
    toFun a := ⟨.const _ a, fun _ d ↦ (h _ ((d⁻¹).property.2) a).symm⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

lemma inc_apply (n : ℕ) (f : (M.ambient ι).X n) (x) :
    (((inc M ι deg F).f n) f).1 x = f.1 x := rfl

lemma res_apply {F F' : OpenNormalSubgroup G} (h : F' ≤ F)
    (n : ℕ) (f : (Cover M ι deg F).X n) (x) :
    (((res M ι deg h).f n) f).1 x = f.1 x := rfl

lemma const_apply (h : Splits M ι F) (a : M) (x) :
    (const M ι deg F h a).1 x = a := rfl

lemma cover_neg {n : ℤ} (h : n < 0) : IsZero ((Cover M ι deg F).X n) := by
  cases n with
  | ofNat _ => simp at h; omega
  | negSucc _ => exact isZero_zero _

variable [IsTopologicalGroup D] [IsTopologicalGroup G]

def actHom (d : D) : End (Cover M ι deg F) :=
  let s : K ι deg F →ₜ* K ι deg F := {
    toFun x := ⟨d⁻¹ * x * d, (K_normal ι deg F).conj_mem' x x.property d⟩
    map_one' := by exact Subtype.ext (by simp)
    map_mul' := by intro x y; exact Subtype.ext (by simp [mul_assoc])
    continuous_toFun := by fun_prop
  }
  let N := M.res (sub ι deg F)
  let u : N.res s ⟶ N := {
    hom := M.ρ d
    comm j x := by
      change M.ρ d (M.ρ (d⁻¹ * j.1 * d) x) = M.ρ j.1 (M.ρ d x)
      simp only [← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left]
    cont := M.cont.comp (continuous_const.prodMk continuous_id)
  }
  CRep.ambientMap s u ⟨fun x ↦ x * ι d, by fun_prop⟩ (by
    intro x j
    change x * ι j * ι d = x * ι d * ι (d⁻¹ * j.1 * d)
    simp [mul_assoc])

lemma actHom_apply (d : D) (n : ℕ) (f : (Cover M ι deg F).X n) (x) :
    (((actHom M ι deg F d).f n) f).1 x = M.ρ d (f.1 fun j ↦ x j * ι d) := rfl

def act : D →* End (Cover M ι deg F) where
  toFun := actHom M ι deg F
  map_one' := by
    apply Nonneg.hom_ext (cover_neg M ι deg F)
    intro n
    ext f x
    rw [actHom_apply]
    change M.ρ 1 (f.1 _) = f.1 x
    simp
  map_mul' d e := by
    apply Nonneg.hom_ext (cover_neg M ι deg F)
    intro n
    ext f x
    change _ = (((actHom M ι deg F d).f n) (((actHom M ι deg F e).f n) f)).1 x
    rw [actHom_apply, actHom_apply, actHom_apply]
    simp only [map_mul, Module.End.mul_apply, mul_assoc]

lemma act_apply (d : D) (n : ℕ) (f : (Cover M ι deg F).X n) (x) :
    (((act M ι deg F d).f n) f).1 x = M.ρ d (f.1 fun j ↦ x j * ι d) := rfl

/-- Arithmetic inputs for the cover argument. In integral mode (`laur` false),
the residual inertia `K` is trivial; in Laurent mode normalised tame characters
detect H¹, with all higher degrees vanishing. -/
structure SourceGood (laur : Prop) : Prop where
  high (F : OpenNormalSubgroup G) (h : Splits M ι F)
      (n : ℤ) (hn : 0 < n) (hne : n = 1 → ¬laur) :
    IsZero ((Cover M ι deg F).homology n)
  character (F : OpenNormalSubgroup G) (h : Splits M ι F) (hl : laur) :
    ∃ (z : Under M ⟶ (Cover M ι deg F).cycles 1),
      IsIso (z ≫ (Cover M ι deg F).homologyπ 1) ∧
      ∃ (F' : OpenNormalSubgroup G) (h' : F' ≤ F)
        (y : Under M ⟶ (Cover M ι deg F').X 0)
        (k : D), k ∈ K ι deg F ∧
        y ≫ (Cover M ι deg F').d 0 1 =
          z ≫ (Cover M ι deg F).iCycles 1 ≫ (res M ι deg h').f 1 ∧
        (y ≫ (act M ι deg F' k).f 0) - y = const M ι deg F' (h.mono h')
  frob (F : OpenNormalSubgroup G) (h : Splits M ι F)
      (φ : D) (hφ : deg φ = ZHat.gen)
      (n : ℕ) (x : (Cover M ι deg F).X n)
      (hx : ∀ d ∈ deg.ker, (act M ι deg F d).f n x = x) :
    ∃ y : (Cover M ι deg F).X n,
      (∀ d ∈ deg.ker, (act M ι deg F d).f n y = y) ∧
      (act M ι deg F φ).f n y - y = x

variable {W : Type} [Group W] (w : W →* D)
variable {C : Type u} [Category.{v} C]

/-- A product witness for coinduction from `K` (acting trivially) in one degree:
a coordinate projection whose translates exhibit the product over the cosets. -/
def IsCoinduced (H : Subgroup W) {A Y : C} (ρ : W → (Y ⟶ Y)) (j : A ⟶ Y) : Prop :=
  ∃ p : Y ⟶ A, j ≫ p = 𝟙 A ∧
    (∀ ⦃T : C⦄ (f g : T ⟶ Y), (∀ x, f ≫ ρ x ≫ p = g ≫ ρ x ≫ p) → f = g) ∧
    (∀ ⦃T : C⦄ (z : W → (T ⟶ A)), (∀ k ∈ H, ∀ x, z (k * x) = z x) →
      ∃ f : T ⟶ Y, ∀ x, f ≫ ρ x ≫ p = z x)

variable [Abelian C] (Ftr : ModuleCat.{0} R ⥤ C) [Ftr.Additive]

abbrev wire : CochainComplex (ModuleCat.{0} R) ℤ ⥤ CochainComplex C ℤ :=
  Ftr.mapHomologicalComplex (ComplexShape.up ℤ)

variable (laur : Prop) (N : ℤ)
variable {X : CochainComplex C ℤ} (eval : (wire Ftr).obj (M.ambient ι) ⟶ X)

/-- Comparison on one absolute covering, together with the results and
structure at that level required for deck descent. -/
structure LiftAt (F : OpenNormalSubgroup G) (h : Splits M ι F) where
  Y : CochainComplex C ℤ
  ρ : W →* End Y
  trivial (x : W) (hx : w x ∈ K ι deg F) : ρ x = 𝟙 Y
  includeMap : X ⟶ Y
  invariant (x : W) : includeMap ≫ ρ x = includeMap
  product (n : ℤ) :
    IsCoinduced ((K ι deg F).comap w) (fun x ↦ (ρ x).f n) (includeMap.f n)
  compMap : (wire Ftr).obj (Cover M ι deg F) ⟶ Y
  restrict : (wire Ftr).map (inc M ι deg F) ≫ compMap = eval ≫ includeMap
  equivariant (x : W) : (wire Ftr).map (act M ι deg F (w x)) ≫ compMap = compMap ≫ ρ x
  degree_zero :
    ∃ e : Ftr.obj (Under M) ≅ Y.cycles 0,
      Ftr.map (const M ι deg F h) ≫ compMap.f 0 = e.hom ≫ Y.iCycles 0
  vanish (n : ℤ) (hn : 0 < n) (hn' : n ≤ N) (hne : n = 1 → ¬laur) :
    IsZero (Y.homology n)
  /-- Consequence of the degree-one length bound on the covering. -/
  upgrade (hl : laur) (hN : 1 ≤ N) (f : Ftr.obj (Under M) ⟶ Y.homology 1)
      (hf : Mono f) : IsIso f

/-- At a level splitting `M`, comparison lifts. This lift admits refinement to
any higher level; no coherence beyond this is needed. -/
def HasLifts : Prop :=
  ∃ (F : OpenNormalSubgroup G) (h : Splits M ι F)
    (X₁ : LiftAt M ι deg w Ftr laur N eval F h),
  ∀ (F' : OpenNormalSubgroup G) (h' : F' ≤ F),
    ∃ (X₂ : LiftAt M ι deg w Ftr laur N eval F' (h.mono h'))
      (refineMap : X₁.Y ⟶ X₂.Y),
      (∀ x, X₁.ρ x ≫ refineMap = refineMap ≫ X₂.ρ x) ∧
      X₁.compMap ≫ refineMap = (wire Ftr).map (res M ι deg h') ≫ X₂.compMap

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
