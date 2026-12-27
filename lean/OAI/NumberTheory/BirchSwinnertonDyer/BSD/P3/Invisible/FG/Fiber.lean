module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.FG.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import Mathlib.RingTheory.Localization.FractionRing


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Preadditive

namespace BSD.P3.Invisible.FG

attribute [-simp] End.one_def End.mul_def

variable {R : Type} [CommRing R] {M N : FGModuleCat.{0} R}

def scalar (M : FGModuleCat.{0} R) (x : R) : M ⟶ M :=
  (algebraMap R (End M) x).coeHom

lemma lin_scalar (x : R) (m : M) : lin (scalar M x) m = x • m := rfl

@[reassoc] lemma scalar_natural (f : M ⟶ N) (x : R) :
    scalar M x ≫ f = f ≫ scalar N x :=
  ext fun m => map_smul (lin f) x m

lemma lin_scalar_quot (I : Ideal R) (x : R) (m : R ⧸ I) :
    lin (scalar (quot I) x) m = (Ideal.Quotient.mk I x * m : R ⧸ I) := by
  rw [lin_scalar]; exact Algebra.smul_def x m

lemma scalar_zero (I : Ideal R) (x : R) (hx : x ∈ I) : scalar (quot I) x = 0 :=
  ext fun m => (lin_scalar_quot I x m).trans (by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_mul]; rfl)

lemma scalar_mono [IsNoetherianRing R] (P : Ideal R) [P.IsPrime]
    (x : R) (hx : x ∉ P) : Mono (scalar (quot P) x) :=
  (mono_iff _).mpr fun _ _ e => by
    rw [lin_scalar_quot, lin_scalar_quot] at e
    exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hx) e

variable {C : Type*} [Category* C] [Abelian C] {W : C} {a : R →+* End W}

namespace Extension

variable (F : Extension a)

def fiber (I : Ideal R) : R →+* End (F.E.obj (quot I)) :=
  (F.E.mapEndRingHom _).comp (algebraMap _ _)

lemma fiber_apply (I : Ideal R) (x) :
    (F.fiber I x).coeHom = F.E.map (scalar (quot I) x) := rfl

lemma fiber_zero (I : Ideal R) (x) (hx : x ∈ I) : F.fiber I x = 0 := by
  apply End.coeHom_injective
  rw [fiber_apply, scalar_zero _ _ hx, F.E.map_zero, End.coeHom_zero]

@[reassoc] lemma act (x : R) (m : M) :
    (a x).coeHom ≫ F.send m = F.send (x • m) :=
  F.act_send m x

@[reassoc] lemma π_fiber (I : Ideal R) (x) :
    F.π I ≫ (F.fiber I x).coeHom = (a x).coeHom ≫ F.π I := by
  rw [π_eq, fiber_apply, send_natural, act, lin_scalar]

/-- A ring commuting with R on W acts on the quotient, commuting
with R there too. -/
lemma desc_action {S : Type*} [Ring S] (b : S →+* End W)
    (hc : ∀ x y, Commute (a x) (b y)) (I : Ideal R) [IsNoetherianRing R] :
    ∃ t : S →+* End (F.E.obj (quot I)),
      (∀ y, F.π I ≫ (t y).coeHom = (b y).coeHom ≫ F.π I) ∧
      (∀ x y, Commute (F.fiber I x) (t y)) := by
  have act' (y : S) : ∃ u : End (F.E.obj (quot I)),
      F.π I ≫ u.coeHom = (b y).coeHom ≫ F.π I := by
    obtain ⟨v,hv⟩ := F.lift (M := quot I) ⟨(leftComp _ (b y).coeHom).comp F.send,
      fun x m => by
        change (b y).coeHom ≫ F.send _ = (a x).coeHom ≫ (b y).coeHom ≫ _
        rw [← act, ← Category.assoc, ← Category.assoc, ← End.coeHom_mul, (hc x y).eq,
          End.coeHom_mul]⟩
    exact ⟨End.coeEnd v, by rw [π_eq]; exact hv _⟩
  choose t ht using act'
  have test {u v : End (F.E.obj (quot I))}
      (h : F.π I ≫ u.coeHom = F.π I ≫ v.coeHom) : u = v :=
    End.coeHom_injective ((cancel_epi _).mp h)
  have product {u v : End (F.E.obj (quot I))} {s r : End W}
      (hu : F.π I ≫ u.coeHom = s.coeHom ≫ F.π I)
      (hv : F.π I ≫ v.coeHom = r.coeHom ≫ F.π I) :
      F.π I ≫ (u * v).coeHom = (s * r).coeHom ≫ F.π I := by
    rw [End.coeHom_mul, End.coeHom_mul, ← Category.assoc, hv,
      Category.assoc, hu, Category.assoc]
  refine ⟨{ toFun := t
            map_one' := test (by simp [ht])
            map_zero' := test (by simp [ht])
            map_add' := fun _ _ => test (by simp [ht, comp_add, add_comp])
            map_mul' := fun x y => test (by rw [product (ht x) (ht y), ht, map_mul]) },
    ht, fun x y => test ?_⟩
  change _ ≫ (_ * t y).coeHom = _ ≫ (t y * _).coeHom
  rw [product (F.π_fiber I x) (ht y), product (ht y) (F.π_fiber I x), (hc x y).eq]

lemma epi_scalar {I : Ideal R} {x : R} (h : Epi (F.fiber I x).coeHom)
    (ann : ∀ y ∈ I, scalar M y = 0) : Epi (F.E.map (scalar M x)) := by
  rw [fiber_apply] at h
  refine epi_of_cancel_zero _ (fun u hu => F.send_ext fun m => ?_)
  let f : quot I ⟶ M := arrow (I.liftQ (lin (slot m)) fun y hy => by
    change y • m = 0
    rw [← lin_scalar, ann y hy]; rfl)
  have z : F.E.map f ≫ u = 0 := by
    rw [← cancel_epi (F.E.map (scalar (quot I) x)), ← Category.assoc, ← F.E.map_comp,
      scalar_natural, F.E.map_comp, Category.assoc, hu, comp_zero, comp_zero]
  have l : lin f (1 : R ⧸ I) = m := one_smul R m
  rw [comp_zero, ← l, ← send_natural, Category.assoc, z, comp_zero]

/-- Exactness over R/I via localization, the special step needed:
a subideal containing x maps to an isomorphism once x is inverted. -/
lemma local_step {I : Ideal R} (i : M ⟶ quot I) [Mono i] (j : quot I ⟶ M)
    {x : R} (w : j ≫ i = scalar (quot I) x)
    (h : IsUnit (F.fiber I x)) :
    IsIso (F.E.map i) := by
  rw [End.isUnit_iff] at h
  have : Epi (F.E.map (scalar M x)) := F.epi_scalar (I := I) inferInstance fun y hy => by
    rw [← cancel_mono i, scalar_natural, scalar_zero _ _ hy, comp_zero, zero_comp]
  have w' : i ≫ j = scalar M x := by
    rw [← cancel_mono i, Category.assoc, w, scalar_natural]
  have : Epi (F.E.map j) := epi_of_epi_fac (show F.E.map i ≫ _ = F.E.map (scalar M x) by
    rw [← F.E.map_comp, w'])
  rw [fiber_apply, ← w, F.E.map_comp] at h
  have := mono_of_mono (F.E.map j) (F.E.map i)
  have := isIso_of_mono_of_epi (F.E.map j)
  exact IsIso.of_isIso_comp_left (F.E.map j) _

lemma clears [IsNoetherianRing R] {I P : Ideal R} (g : Good F.E (quot I)) (le : I ≤ P)
    {x : R} (hx : x ∈ P) (h : IsUnit (F.fiber I x)) :
    Good F.E (quot P) ∧ IsZero (F.E.obj (quot P)) := by
  let p : quot I ⟶ quot P := arrow (I.mapQ P LinearMap.id le)
  have := (ses P).epi
  have : Epi p := epi_of_epi_fac (show red I ≫ _ = red P from ext fun _ => rfl)
  have := F.local_step (kernel.ι p)
    (kernel.lift p (scalar (quot I) x) (by
      rw [scalar_natural, scalar_zero _ _ hx, comp_zero]))
    (kernel.lift_ι ..) h
  have s := IsSES.kernel p
  have t : IsSES (F.E.map (kernel.ι p)) (F.E.map p) :=
    ⟨rex F.E s.toExactPair, inferInstance, inferInstance⟩
  exact ⟨good_quotient F.E s g inferInstance, t.isIso_f_iff.mp this⟩

end Extension

/-- Fraction field at a prime. -/
abbrev K (P : Ideal R) := FractionRing (R ⧸ P)
def residue (P : Ideal R) : R →+* K P :=
  (algebraMap _ _).comp (Ideal.Quotient.mk P)

lemma residue_eq_zero (P : Ideal R) [P.IsPrime] (x : R) :
    residue P x = 0 ↔ x ∈ P :=
  ((map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ P) (K P)))).trans
    Ideal.Quotient.eq_zero_iff_mem

open scoped nonZeroDivisors IsMulCommutative

lemma residue_lift (P : Ideal R) {T : Type*} [Ring T]
    (f : R →+* T) (hz : ∀ x ∈ P, f x = 0) (hu : ∀ x ∉ P, IsUnit (f x)) [P.IsPrime] :
    ∃ g : K P →+* T, (∀ x, g (residue P x) = f x) ∧
      ∀ y, (∀ x, Commute (f x) y) → ∀ t, Commute (g t) y := by
  -- Lift within the double commutant
  let S := Subring.centralizer (Set.centralizer (Set.range f))
  have fm (x) : f x ∈ S := fun y hy => (hy _ ⟨x,rfl⟩).symm
  have : IsMulCommutative S := ⟨⟨fun x y => Subtype.ext
    (Set.centralizer_centralizer_comm_of_comm
      (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _; exact (Commute.all i j).map f)
      _ x.property _ y.property)⟩⟩
  let φ : R ⧸ P →+* S := Ideal.Quotient.lift P (f.codRestrict S fm)
    (fun x hx => Subtype.ext (hz x hx))
  have up (y : (R ⧸ P)⁰) : IsUnit (φ y) := by
    rcases y with ⟨y, hy⟩
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    let u := (hu x (mt Ideal.Quotient.eq_zero_iff_mem.mpr (nonZeroDivisors.ne_zero hy))).unit
    exact IsUnit.of_mul_eq_one ⟨u⁻¹.val, fun t ht => Commute.units_inv_right (u := u) (a := t) (fm x t ht)⟩
      (Subtype.ext u.val_inv)
  let ψ : K P →+* S := IsLocalization.lift (S := K P) (P := S) (g := φ) up
  refine ⟨S.subtype.comp ψ, fun x => ?_, fun y hy t => ?_⟩
  · exact congrArg Subtype.val (IsLocalization.lift_eq up (Ideal.Quotient.mk P x))
  · exact ((ψ t).property y (by rintro _ ⟨x,rfl⟩; exact hy x)).symm

end BSD.P3.Invisible.FG

end OAI.NumberTheory.BirchSwinnertonDyer
