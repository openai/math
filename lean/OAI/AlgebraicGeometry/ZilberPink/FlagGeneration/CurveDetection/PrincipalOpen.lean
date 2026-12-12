module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleLocalization
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Curves.Patching

/-!
# A canonical principal-open Hall

Uses and adapts throughout the project (`Hall`; geometricity proof
adapts GeometricPeriods.Voyage.Bases `Tin.principal`, see also PeriodBounds.PeriodDetection.Skerries).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- Principal open in affine space defined by `poly`. -/
structure Plain (E : IntermediateField ℚ ℂ) (ι : Type) where
  poly : MvPolynomial ι E
  ne : poly ≠ 0

namespace Plain

variable {E : IntermediateField ℚ ℂ} {ι : Type} (P : Plain E ι)

def eval (x : ι → ℂ) : ℂ := MvPolynomial.aeval x P.poly

def good : Set (ι → ℂ) := {x | P.eval x ≠ 0}

def A : Type := Localization.Away P.poly

instance : CommRing P.A := inferInstanceAs (CommRing (Localization.Away _))
instance : Algebra E P.A := inferInstanceAs (Algebra E (Localization.Away _))
instance : Algebra ℚ P.A := inferInstanceAs (Algebra ℚ (Localization.Away _))
instance : Algebra (MvPolynomial ι E) P.A :=
  inferInstanceAs (Algebra _ (Localization.Away _))
instance : IsScalarTower E (MvPolynomial ι E) P.A :=
  inferInstanceAs (IsScalarTower E _ (Localization.Away _))
instance : IsLocalization.Away P.poly P.A :=
  inferInstanceAs (IsLocalization.Away P.poly (Localization.Away P.poly))

def alg : MvPolynomial ι E →ₐ[E] P.A :=
  IsScalarTower.toAlgHom _ _ _

def X (i : ι) : P.A := P.alg (.X i)

theorem unit : IsUnit (P.alg P.poly) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem exists_field : ∃ x : ι → E, (algebraMap E ℂ) ∘ x ∈ P.good := by
  by_contra h
  apply P.ne
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_contra hz
  apply h
  refine ⟨x, ?_⟩
  change MvPolynomial.aeval _ _ ≠ 0
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval₂_comp]
  exact (map_ne_zero _).mpr hz

theorem nonempty_good : P.good.Nonempty :=
  P.exists_field.elim fun _ hx => ⟨_,hx⟩

theorem continuous_eval : Continuous P.eval := by
  unfold eval
  simp_rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

theorem isOpen_good : IsOpen P.good :=
  isClosed_singleton.isOpen_compl.preimage P.continuous_eval

theorem alg_apply (p : MvPolynomial ι E) : P.alg p = MvPolynomial.aeval P.X p := by
  rw [MvPolynomial.aeval_unique P.alg]
  rfl

def inv : P.A := ↑(P.unit.unit⁻¹)

theorem inv_mul : P.inv * P.alg P.poly = 1 :=
  P.unit.unit.inv_val

variable {R : Type*} [CommRing R]

theorem induction {C : P.A → Prop} (a : P.A)
    (base : ∀ k, C (algebraMap E P.A k))
    (X : ∀ i, C (P.X i))
    (add : ∀ b c, C b → C c → C (b + c))
    (mul : ∀ b c, C b → C c → C (b * c))
    (inv : C P.inv) :
    C a := by
  obtain ⟨⟨p,_,n,rfl⟩, hp⟩ := IsLocalization.surj (Submonoid.powers P.poly) a
  change a * P.alg (P.poly^n) = P.alg p at hp
  have e : a = P.alg p * P.inv ^ n := by
    rw [← hp, mul_assoc, map_pow, ← mul_pow, mul_comm _ P.inv, inv_mul, one_pow, mul_one]
  rw [e]
  clear e hp
  refine mul _ _ ?_ ?_
  · induction p using MvPolynomial.induction_on with
    | C k =>
      rw [P.alg_apply, MvPolynomial.aeval_C]
      exact base k
    | add p q ip iq =>
      rw [map_add]
      exact add _ _ ip iq
    | mul_X p i ip =>
      rw [map_mul]
      exact mul _ _ ip (X i)
  · induction n with
    | zero => rw [pow_zero]; simpa using base 1
    | succ n ih => rw [pow_succ]; exact mul _ _ ih inv

theorem ext_ring {f g : P.A →+* R}
    (h : ∀ k, f (algebraMap E P.A k) = g (algebraMap E P.A k))
    (hx : ∀ i, f (P.X i) = g (P.X i)) : f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers P.poly) ?_
  refine MvPolynomial.ringHom_ext (fun k => ?_) hx
  change f (P.alg _) = g (P.alg _)
  rw [alg_apply, MvPolynomial.aeval_C, h]

def lift (f : E →+* R) (x : ι → R) (h : IsUnit (P.poly.eval₂ f x)) :
    P.A →+* R :=
  IsLocalization.Away.lift P.poly (g := MvPolynomial.eval₂Hom f x) h

theorem lift_alg (f : E →+* R) (x h p) :
    P.lift f x h (P.alg p) = p.eval₂ f x :=
  IsLocalization.Away.lift_eq P.poly (g := MvPolynomial.eval₂Hom f x) h p

theorem lift_X (f : E →+* R) (x h i) :
    P.lift f x h (P.X i) = x i :=
  (P.lift_alg f x h _).trans (MvPolynomial.eval₂_X ..)

theorem lift_base (f : E →+* R) (x h k) :
    P.lift f x h (algebraMap E P.A k) = f k := by
  rw [← P.alg.commutes]
  exact (P.lift_alg f x h _).trans (MvPolynomial.eval₂_C ..)

def rawPoint (x : ι → ℂ) (hx : x ∈ P.good) : Sol (algebraMap E ℂ) P.A :=
  ⟨P.lift (algebraMap E ℂ) x (isUnit_iff_ne_zero.mpr hx), P.lift_base _ _ _⟩

open scoped TensorProduct in
open Algebra.TensorProduct in
private theorem geometricAux {B : Type} [CommRing B] [Algebra E B]
    {r : B} (hr : r ≠ 0) (F : Type) [Field F] [Algebra E F] [IsDomain (B ⊗[E] F)] :
    IsDomain (Localization.Away r ⊗[E] F) := by
  have inj : Function.Injective (algebraMap B (B ⊗[E] F)) :=
    includeLeft_injective (S := E) (algebraMap E F).injective
  have := ReturnBounds.domain_away ((map_ne_zero_iff _ inj).mpr hr)
  exact (cancelBaseChange E B B (Localization.Away r) F).symm.injective.isDomain _

open scoped TensorProduct in
theorem geometric (F : Type) [Field F] [Algebra E F] : IsDomain (P.A ⊗[E] F) := by
  let e := (Algebra.TensorProduct.comm E (MvPolynomial ι E) F).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv E F).toRingEquiv
  let := e.injective.isDomain _
  exact geometricAux (E := E) P.ne F

instance : IsDomain P.A :=
  IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero P.ne))

variable [Finite ι]

instance : Algebra.Smooth E P.A := by
  let : Algebra.Smooth E (MvPolynomial ι E) := {}
  let : Algebra.Smooth (MvPolynomial ι E) P.A := .of_isLocalization_Away P.poly
  exact .comp E (MvPolynomial ι E) _

variable [FiniteDimensional ℚ E]

/-- The canonical Hall (anchor choice otherwise immaterial). -/
abbrev H : Hall where
  E := E
  A := P.A
  geometric := P.geometric
  a := P.rawPoint _ P.nonempty_good.choose_spec

instance : ConnectedSpace P.H.Pt :=
  (inferInstance : ∀ T : Hall, ConnectedSpace T.Pt) P.H

instance : StronglyLocallyContractibleSpace P.H.Pt :=
  (inferInstance : ∀ T : Hall, StronglyLocallyContractibleSpace T.Pt) P.H

instance : PathConnectedSpace P.H.Pt :=
  (inferInstance : ∀ T : Hall, PathConnectedSpace T.Pt) P.H

def point (x : ι → ℂ) (hx : x ∈ P.good) : P.H.Pt := P.rawPoint x hx

def coord (s : P.H.Pt) : ι → ℂ := fun i => s (P.X i)

theorem coord_point (x : ι → ℂ) (hx : x ∈ P.good) : P.coord (P.point x hx) = x :=
  funext fun _ => P.lift_X (algebraMap E ℂ) x (isUnit_iff_ne_zero.mpr hx) _

theorem point_alg (x : ι → ℂ) (hx : x ∈ P.good) (p : MvPolynomial ι E) :
    P.point x hx (P.alg p) = MvPolynomial.aeval x p :=
  P.lift_alg (algebraMap E ℂ) x (isUnit_iff_ne_zero.mpr hx) _

theorem injective_coord : Function.Injective P.coord := by
  intro s t h
  have e : s.toRingHom = t.toRingHom :=
    P.ext_ring (fun k => (s.commutes k).trans (t.commutes k).symm) (congrFun h)
  exact Sol.ext (fun a => by change s.toRingHom a = t.toRingHom a; rw [e])

theorem apply_alg (s : P.H.Pt) (p : MvPolynomial ι E) :
    s (P.alg p) = MvPolynomial.aeval (P.coord s) p := by
  let f : P.A →ₐ[E] ℂ := { s.toRingHom with commutes' := s.commutes }
  change f (P.alg p) = _
  rw [P.alg_apply, MvPolynomial.comp_aeval_apply]
  rfl

theorem good_coord (s : P.H.Pt) : P.coord s ∈ P.good := by
  change MvPolynomial.aeval _ _ ≠ 0
  rw [← P.apply_alg]
  exact (P.unit.map s.toRingHom).ne_zero

theorem point_coord (s : P.H.Pt) : P.point (P.coord s) (P.good_coord s) = s :=
  P.injective_coord (P.coord_point _ _)

theorem apply_inv (s : P.H.Pt) : s P.inv = (P.eval (P.coord s))⁻¹ := by
  rw [eval, ← apply_alg]
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, P.inv_mul, map_one]

theorem continuous_coord : Continuous P.coord :=
  continuous_pi fun _ => Sol.continuous_apply _

theorem continuous_of_coord {T : Type*} [TopologicalSpace T] {s : T → P.H.Pt}
    (h : Continuous fun t => P.coord (s t)) :
    Continuous s := by
  refine (Sol.continuous_iff _).mpr (fun a => ?_)
  change P.A at a
  induction a using P.induction with
  | base =>
    simp_rw [Sol.commutes]
    exact continuous_const
  | X i => exact continuous_pi_iff.mp h i
  | add _ _ hb hc => simp_rw [map_add]; exact hb.add hc
  | mul _ _ hb hc => simp_rw [map_mul]; exact hb.mul hc
  | inv =>
    simp_rw [P.apply_inv]
    exact (P.continuous_eval.comp h).inv₀ (fun _ => P.good_coord _)

def homeo : P.H.Pt ≃ₜ P.good where
  toFun s := ⟨_,P.good_coord s⟩
  invFun x := P.point _ x.prop
  left_inv s := P.point_coord s
  right_inv x := Subtype.ext (P.coord_point _ _)
  continuous_toFun := P.continuous_coord.subtype_mk _
  continuous_invFun := P.continuous_of_coord (by simp_rw [P.coord_point]; exact continuous_subtype_val)

theorem isOpenEmbedding_coord : Topology.IsOpenEmbedding P.coord :=
  P.isOpen_good.isOpenEmbedding_subtypeVal.comp P.homeo.isOpenEmbedding

variable (S : Hall) (le : E ≤ S.E)

abbrev fieldHom : E →+* S.A :=
  (algebraMap S.E S.A).comp (IntermediateField.inclusion le).toRingHom

def Defined (x : ι → S.A) : Prop :=
  IsUnit (P.poly.eval₂ (fieldHom S le) x)

def liftHom (x : ι → S.A) (h : P.Defined S le x) : Hom S P.H where
  ψ := P.lift (fieldHom S le) x h
  le := le
  comm := P.lift_base _ _ _

theorem liftHom_X (x h i) : (P.liftHom S le x h).ψ (P.X i) = x i :=
  P.lift_X _ _ h _

theorem ext_hom {f g : Hom S P.H} (h : ∀ i, f.ψ (P.X i) = g.ψ (P.X i)) : f = g :=
  Hom.ext (P.ext_ring (fun _ => (f.comm _).trans (g.comm _).symm) h)

omit [Finite ι] [FiniteDimensional ℚ E]

lemma eval_poly (x : ι → S.A) (s : S.Pt) :
    s (P.poly.eval₂ (fieldHom S le) x) = P.eval (s ∘ x) := by
  have e : s.toRingHom.comp (fieldHom S le) = algebraMap E ℂ :=
    RingHom.ext fun k => s.commutes _
  change s.toRingHom _ = _
  rw [MvPolynomial.hom_eval₂, e]
  rfl

lemma unit_hall (a : S.A) : IsUnit a ↔ ∀ s : S.Pt, s a ≠ 0 := by
  constructor
  · exact fun h s => (h.map s.toRingHom).ne_zero
  · intro h
    have cp : IsCoprime (0 : S.A) a :=
      Sol.coprime_of_forall (algebraMap S.E ℂ) (fun s _ => h s)
    obtain ⟨x,y,eq⟩ := cp
    exact isUnit_iff_exists_inv'.mpr ⟨y, by simpa using eq⟩

theorem defined_iff (x : ι → S.A) :
    P.Defined S le x ↔ ∀ s : S.Pt, s ∘ x ∈ P.good := by
  rw [Defined, unit_hall]
  simp_rw [eval_poly]
  rfl
