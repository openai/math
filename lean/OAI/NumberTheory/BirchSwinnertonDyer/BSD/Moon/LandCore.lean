module
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.MvRatFunc.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Encodable

/-!
Schemes and geometric points for étale cohomology.

We only need a subclass of all schemes; work with noetherian schemes
with countable affine coordinates ("lands"). This gives finite covers,
constructible coherence and other noetherian conveniences. And we can
use just one algebraically closed field per characteristic for geometric
points. Base-changing along a geometric point (for morphisms of finite
type) stays in the class too.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

/-- A possible residue characteristic. -/
abbrev Color := {p : ℕ // Nat.Prime p ∨ p = 0}

def Color.of (R : Type) [CommRing R] [IsDomain R] : Color :=
  ⟨ringChar R, CharP.char_is_prime_or_zero R _⟩

structure Color.Sea (c : Color) where
  Carrier : Type
  [field : Field Carrier]
  [small : Countable Carrier]
  [ac : IsAlgClosed Carrier]
  [char : CharP Carrier c.val]
  rich (k : Type) [Field k] [Countable k] [CharP k c.val] :
    Nonempty (k →+* Carrier)

private theorem sea_of (c : Color) (F : Type) [Field F] [Countable F] [CharP F c.val]
    (h : ∀ (k : Type) [Field k] [CharP k c.val], Nonempty (F →+* k)) :
    Nonempty (Color.Sea c) := by
  let R := FractionRing (MvPolynomial ℕ F)
  let A := AlgebraicClosure R
  have : CharP R c.val :=
    charP_of_injective_algebraMap (algebraMap F R).injective _
  have : CharP A c.val :=
    charP_of_injective_algebraMap (algebraMap R A).injective _
  have : Countable R := by
    unfold R
    rw [← Cardinal.mk_le_aleph0_iff, FractionRing.cardinalMk, MvPolynomial.cardinalMk_eq_max]
    simp
  have : Countable A :=
    Set.countable_univ_iff.mp ((Algebraic.countable R A).mono
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x))
  refine ⟨{Carrier := A, rich := ?_}⟩
  intro k _ _ _
  let : Algebra F k := (h k).some.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat s
  let g : FractionRing (MvPolynomial s F) →+* R :=
    IsFractionRing.map (j := (MvPolynomial.rename (R := F) j).toRingHom)
      (MvPolynomial.rename_injective j hj)
  let K := IntermediateField.adjoin F (Set.range (Subtype.val : s → k))
  let : Algebra K A :=
    (((algebraMap R A).comp g).comp hs.1.reprField.toRingHom).toAlgebra
  have : Algebra.IsAlgebraic K k := hs.isAlgebraic_field
  exact ⟨(IsAlgClosed.lift : k →ₐ[K] A).toRingHom⟩

theorem Color.hasSea (c : Color) : Nonempty (Color.Sea c) := by
  obtain ⟨n, hn⟩ := c
  rcases hn with hn|hn
  · let : Fact (Nat.Prime n) := ⟨hn⟩
    let c : Color := ⟨n, .inl hn⟩
    have : CharP (ZMod n) c.val := inferInstanceAs (CharP (ZMod n) n)
    apply sea_of c (ZMod n)
    intro k _ _
    exact ⟨ZMod.castHom (m := c.val) dvd_rfl k⟩
  · subst n
    let c : Color := ⟨0, .inr rfl⟩
    have : CharP ℚ c.val := inferInstanceAs (CharP ℚ 0)
    apply sea_of c ℚ
    intro k _ _
    have : CharP k 0 := inferInstanceAs (CharP k c.val)
    have : CharZero k := CharP.charP_to_charZero k
    exact ⟨Rat.castHom k⟩

/-- Our universal field for geometric points. -/
def Ω (c : Color) : Type := c.hasSea.some.Carrier
instance (c : Color) : Field (Ω c) := c.hasSea.some.field
instance (c : Color) : Countable (Ω c) := c.hasSea.some.small
instance (c : Color) : IsAlgClosed (Ω c) := c.hasSea.some.ac
instance (c : Color) : CharP (Ω c) c.val := c.hasSea.some.char

theorem Ω.rich (c : Color) (k : Type) [Field k] [Countable k] [CharP k c.val] :
    Nonempty (k →+* Ω c) := c.hasSea.some.rich _

/-- Affine-locally countable coordinates. -/
def Modest (X : Scheme.{0}) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ Countable Γ(X,U)

structure Land where
  scm : Scheme.{0}
  [noeth : IsNoetherian scm]
  modest : Modest scm

attribute [instance] Land.noeth

@[instance_reducible]
def spec (R : Type) [CommRing R] [IsNoetherianRing R] [Countable R] : Land where
  scm := Spec (.of R)
  modest _ := ⟨⊤, trivial, isAffineOpen_top _, by
    exact (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.injective.countable⟩

namespace Land

/-- Small family of probes, to implement strictified arrows. -/
structure Test where
  carrier : Set ℕ
  ring : CommRing carrier

def Test.scm (t : Test) : Scheme.{0} :=
  letI := t.ring
  Spec (.of t.carrier)

lemma Test.exists_spec (R : Type) [CommRing R] [Countable R] :
    ∃ t : Test, Nonempty (t.scm ≅ Spec (.of R)) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat R
  let e := (Equiv.ofInjective f hf).symm
  let := e.commRing
  refine ⟨⟨Set.range f, e.commRing⟩, ⟨?_⟩⟩
  exact (Scheme.Spec.mapIso e.ringEquiv.toCommRingCatIso.symm.op :
    Spec (.of (Set.range f)) ≅ Spec (.of R))

private theorem probe_ext {X Y : Land} (f g : X.scm ⟶ Y.scm)
    (h : ∀ (t : Test) (x : t.scm ⟶ X.scm), x ≫ f = x ≫ g) : f = g := by
  choose U hmem hAff hCnt using X.modest
  let 𝒰 := X.scm.openCoverOfIsOpenCover U (by
    unfold TopologicalSpace.IsOpenCover
    exact top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hmem x⟩))
  refine 𝒰.hom_ext f g fun x => ?_
  have := hCnt x
  obtain ⟨t, ⟨i⟩⟩ := Test.exists_spec Γ(X.scm, U x)
  let j : t.scm ≅ 𝒰.X x := i ≪≫ (hAff x).isoSpec.symm
  rw [← cancel_epi j.hom, ← Category.assoc, ← Category.assoc]
  apply h

/-- Arrow, encoded by action on probes. This gives lightweight,
definitionally associative composition and action on geometric points;
using just a small family of probes to stay in universe 0. -/
structure Arrow (X Y : Land) where
  app (t : Test) : (t.scm ⟶ X.scm) → (t.scm ⟶ Y.scm)
  ok : ∃ h : X.scm ⟶ Y.scm, ∀ t x, app t x = x ≫ h

variable {X Y Z : Land}

/-- Interpret as a scheme morphism. -/
def Arrow.scm (f : Arrow X Y) : X.scm ⟶ Y.scm := f.ok.choose

private lemma app_eq (f : Arrow X Y) (t x) : f.app t x = x ≫ f.scm :=
  f.ok.choose_spec _ _

instance : Category Land where
  Hom := Arrow
  id _ := ⟨fun _ x => x, 𝟙 _, fun _ _ => (Category.comp_id _).symm⟩
  comp f g := ⟨fun t x => g.app t (f.app t x), f.scm ≫ g.scm, fun t x => by
    rw [app_eq, app_eq, Category.assoc]⟩

lemma exists_arrow (h : X.scm ⟶ Y.scm) :
    ∃ f : X ⟶ Y, f.scm = h := by
  let f : X ⟶ Y := ⟨fun _ x => x ≫ h, h, fun _ _ => rfl⟩
  exact ⟨f, probe_ext _ _ fun t x => (app_eq f t x).symm⟩

/-- Build an arrow from a scheme morphism. -/
def arrow (h : X.scm ⟶ Y.scm) : X ⟶ Y := (exists_arrow h).choose

@[simp] theorem arrow_scm (h : X.scm ⟶ Y.scm) : (arrow h).scm = h :=
  (exists_arrow h).choose_spec

@[ext (iff := false)] theorem arrow_ext {f g : X ⟶ Y} (h : f.scm = g.scm) : f = g := by
  have H : @f.app = @g.app := by
    funext t x
    rw [app_eq, app_eq, h]
  cases f
  cases g
  cases H
  rfl

@[simp] theorem arrow_eq (f : X ⟶ Y) : arrow f.scm = f :=
  arrow_ext (arrow_scm _)

@[simp] theorem id_scm (X : Land) : (𝟙 X : X ⟶ X).scm = 𝟙 _ := by
  exact probe_ext _ _ fun t x => ((app_eq (𝟙 X) t x).symm).trans (Category.comp_id x).symm

@[simp] theorem comp_scm (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).scm = f.scm ≫ g.scm := by
  refine probe_ext _ _ fun t x => ?_
  rw [← app_eq]
  change g.app t (f.app t x) = _
  rw [app_eq, app_eq, Category.assoc]

/-- Geometric point (over our chosen fields). -/
structure Pt (X : Land) where
  color : Color
  asArrow : spec (Ω color) ⟶ X

@[instance_reducible] def Pt.scm (x : X.Pt) : Spec (.of (Ω x.color)) ⟶ X.scm :=
  x.asArrow.scm

def Pt.top (x : X.Pt) : X.scm :=
  x.scm (IsLocalRing.closedPoint _)

@[coe, instance_reducible] def Arrow.map (f : X ⟶ Y) (x : X.Pt) : Y.Pt :=
  ⟨x.color, x.asArrow ≫ f⟩

instance : CoeFun (X ⟶ Y) (fun _ => X.Pt → Y.Pt) :=
  ⟨Arrow.map⟩

@[simp] theorem id_apply (x : X.Pt) : (𝟙 X) x = x := rfl

@[simp] theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.Pt) :
    (f ≫ g) x = g (f x) := rfl

@[simp] theorem apply_color (f : X ⟶ Y) (x : X.Pt) : (f x).color = x.color := rfl

@[simp] theorem apply_scm (f : X ⟶ Y) (x : X.Pt) : (f x).scm = x.scm ≫ f.scm :=
  comp_scm x.asArrow f

@[simp] theorem apply_top (f : X ⟶ Y) (x : X.Pt) : (f x).top = f.scm x.top := by
  unfold Pt.top
  rw [apply_scm, Scheme.Hom.comp_apply]
  rfl

theorem apply_asArrow (f : X ⟶ Y) (x : X.Pt) : (f x).asArrow = x.asArrow ≫ f := rfl

theorem asArrow_scm (x : X.Pt) : x.asArrow.scm = x.scm := rfl

def Inv (X : Land) (p : Nat.Primes) : Prop :=
  ∀ x : X.Pt, x.color.val ≠ p.val

theorem Inv.pull {p : Nat.Primes} (h : Y.Inv p) (f : X ⟶ Y) : X.Inv p :=
  fun x => h (f x)

end Land

variable {X Y Z : Land}

@[instance_reducible] def center (c : Color) : (spec (Ω c)).Pt where
  color := c
  asArrow := 𝟙 _

@[simp] theorem center_color (c : Color) : (center c).color = c := rfl

@[simp] theorem center_arrow (c : Color) : (center c).asArrow = 𝟙 _ := rfl

@[simp] theorem center_scm (c : Color) : (center c).scm = 𝟙 _ := Land.id_scm _

@[simp] theorem asArrow_center (x : X.Pt) : x.asArrow (center x.color) = x := rfl

abbrev Et (f : X ⟶ Y) : Prop := Etale f.scm

theorem Et.id (X : Land) : Et (𝟙 X) := by
  unfold Et
  rw [Land.id_scm]
  infer_instance

theorem Et.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Et f) (hg : Et g) : Et (f ≫ g) := by
  unfold Et at *
  rw [Land.comp_scm]
  infer_instance

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
