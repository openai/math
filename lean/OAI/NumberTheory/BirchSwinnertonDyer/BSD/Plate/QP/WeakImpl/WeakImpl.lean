module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl.WeakBetti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bertini
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryRelative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ehresmann
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Codim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Weak Lefschetz: variation in the cutting parameters and gluing

For any tuple e of functions (not necessarily an embedding). First choose
a polynomial in parameter space so, after inverting it, we get good motion
(`pencil`): the cuts are regular and move in a woven family. By Bertini,
spreading an SNC compactification, and Ehresmann. Thus given two nearby
parameters, vanishing of relative cohomology transfers (`move`):
apply to a family over the ring of continuous functions on a ball,
so relative cohomology is identified via the total pair.

Hence the local calculation on framed affines upgrades from analytically
dense to Zariski generic (`Frame.generic_low`).

Finally, for a closed affine embedding, find framed charts around
each point and apply Mayer–Vietoris induction.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

variable {X Y : QP ℂ} {I : Type} [Fintype I]

section Variation

variable (e : X ⟶ affine ℂ I) (g : X ⟶ ga ℂ)
variable {R S : Type} [CommRing R] [CommRing S]

abbrev ParamRing (I : Type) := MvPolynomial (Option I) ℂ

variable (α : ℂ →+* R) (a : Option I → R)

def family : Cut (X.bc α).space :=
  Cut.scalar (perturb (e.bc α) (g.bc α) a).hom

def coords : Option I → (1 : LineBundle X.space).Section
  | none => (1 : Cut X.space).s
  | some i => (Cut.scalar (e ≫ affineπ _ i).hom).s

lemma generated : LineBundle.Generated (coords e) := by
  intro S _ f x
  change (Ideal.span _ : Ideal S) = ⊤
  exact (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨none, rfl⟩)

lemma family_mix :
    family e g α a =
      Cut.mk _ (Bertini.mix ((Cut.scalar g.hom).s.bc α) (fun i => (coords e i).bc α) a) := by
  change Cut.mk _ _ = _
  refine congrArg (Cut.mk _) ?_
  ext S _ f x
  simp only [Bertini.mix, Fintype.sum_option]
  change _ = (g.bc α).hom.app f x + (f (a none) * (1 : S) + _)
  rw [mul_one, add_comm]
  rfl

lemma woven_away [IsDomain R] [CharZero R] (Z : QP R) :
    ∃ r : R, r ≠ 0 ∧ ∀ {S : Type} [CommRing S] (b : R →+* S), IsUnit (b r) → (Z.bc b).Woven := by
  obtain ⟨r,hr,_,p,_,_,h⟩ := Z.exists_snc_away_basic
  refine ⟨r,hr,?_⟩
  intro S _ b hb
  rw [← IsLocalization.Away.lift_comp (S := Localization.Away r) r hb]
  exact (h.woven p).bc (IsLocalization.Away.lift r hb)

def Works : Prop :=
  ∃ h : (family e g α a).Regular, ((X.bc α).zero _ h).Woven

lemma improve [IsDomain R] [CharZero R] (h : (family e g α a).Regular) :
    ∃ r : R, r ≠ 0 ∧ ∀ {S : Type} [CommRing S] (b : R →+* S), IsUnit (b r) →
      Works e g (b.comp α) (b ∘ a) := by
  obtain ⟨r,hr,w⟩ := woven_away ((X.bc α).zero _ h)
  exact ⟨r,hr, fun b hb => ⟨h.bc b, w b hb⟩⟩

open MvPolynomial (eval₂Hom)

lemma pencil :
    ∃ p : ParamRing I, p ≠ 0 ∧
      ∀ {S : Type} [CommRing S] (b : ℂ →+* S) (a : Option I → S),
        IsUnit (eval₂Hom b a p) → Works e g b a := by
  obtain ⟨p,hp,h⟩ := Bertini.regular (Cut.scalar g.hom).s (generated e)
  let m := algebraMap (ParamRing I) (Localization.Away p)
  have : IsDomain (Localization.Away p) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  let α := m.comp MvPolynomial.C
  have : CharZero (Localization.Away p) := ⟨fun {x y} h =>
    Nat.cast_injective (R := ℂ) (α.injective (by simpa using h))⟩
  let a := m ∘ MvPolynomial.X
  have hm : eval₂Hom α a = m := by ext <;> simp [α, a]
  have hr : (family e g α a).Regular := by
    rw [family_mix]
    exact h α a (by rw [hm]; exact IsLocalization.Away.algebraMap_isUnit _)
  obtain ⟨r,hr,w⟩ := improve _ _ _ _ hr
  obtain ⟨n,q,hq⟩ := IsLocalization.Away.surj p r
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact (mul_ne_zero hr (IsLocalization.Away.algebraMap_pow_isUnit p n).ne_zero) hq
  refine ⟨p * q, mul_ne_zero hp hq0, ?_⟩
  intro S _ b z hz
  rw [map_mul, Commute.isUnit_mul_iff (Commute.all ..)] at hz
  let i : Localization.Away p →+* S := IsLocalization.Away.lift p hz.1
  have ei (x) : i (m x) = eval₂Hom b z x := IsLocalization.Away.lift_eq p hz.1 _
  have eb : i.comp α = b := by
    ext t
    exact (ei _).trans (MvPolynomial.eval₂Hom_C ..)
  have ez : i ∘ a = z :=
    funext (fun j => (ei (MvPolynomial.X j)).trans (by simp))
  rw [← eb, ← ez]
  apply w i
  have : IsUnit (i (m q)) := by rw [ei]; exact hz.2
  rw [← hq, map_mul, Commute.isUnit_mul_iff (Commute.all ..)] at this
  exact this.1

lemma woven (X : QP ℂ) : X.Woven := by
  obtain ⟨r,hr,h⟩ := woven_away X
  exact h (.id ℂ) (isUnit_iff_ne_zero.mpr hr)

section Param

variable {B : Type} [TopologicalSpace B]

def scal (B : Type) [TopologicalSpace B] : ℂ →+* C(B, ℂ) :=
  algebraMap ℂ _

def params (b : C(B, Option I → ℂ)) (i : Option I) : C(B, ℂ) :=
  ⟨fun x => b x i, (continuous_apply i).comp b.continuous⟩

omit [Fintype I] in
lemma eval (b : C(B, Option I → ℂ)) (p : ParamRing I) (x : B) :
    eval₂Hom (scal B) (params b) p x = MvPolynomial.eval (b x) p := by
  have e : (Sch.plotEv ℂ x).comp (eval₂Hom (scal B) (params b)) =
      MvPolynomial.eval (b x) := by
    ext
    · simp; rfl
    · simp; rfl
  exact RingHom.congr_fun e p

def param (B : Type) [TopologicalSpace B] : Param C(B, ℂ) B :=
  Param.of (Sch.plotEv ℂ) fun r => r.continuous

variable [TopologicalSpace.MetrizableSpace B] [ContractibleSpace B]

lemma between (D : Dia (QP R)) (w : D.Woven) (σ : Param R B)
    (x y : B) (n : ℤ) (h : ((D.pt (σ x)).B ℂ).GE n) :
    ((D.pt (σ y)).B ℂ).GE n :=
  (h.of_injective _ ((w.threaded σ).toFiber_bijective ℂ x).injective).of_surjective _
    ((w.threaded σ).toFiber_bijective ℂ y).surjective

lemma between_pair {Z T : QP R} (u : T ⟶ Z)
    (wz : Z.Woven) (w : T.Woven)
    (σ : Param R B) (x y : B) (n : ℤ)
    (hx : (Sing.RelBetti (u.hom.continuous_app (σ x)) ℂ).GE n) :
    (Sing.RelBetti (u.hom.continuous_app (σ y)) ℂ).GE n := by
  have ww : (Dia.pair u).Woven := by
    rintro (_ | _)
    · exact w
    · exact wz
  exact between (Dia.pair u) ww σ x y _ hx

lemma between_low {Z : QP R} (q : Z ⟶ ga R)
    (r : (Cut.scalar q.hom).Regular)
    (wz : Z.Woven) (w : (Z.zero _ r).Woven)
    (σ : Param R B) (x y : B) (d : ℕ)
    (hx : Low (q.bc (σ x)) d) :
    Low (q.bc (σ y)) d :=
  between_pair (Z.zeroι _ r) wz w σ x y _ hx

lemma move (b : C(B, Option I → ℂ)) (w : Works e g (scal B) (params b))
    (x y : B) (d : ℕ) (hx : Low (perturb e g (b x)) d) :
    Low (perturb e g (b y)) d := by
  obtain ⟨r,w⟩ := w
  exact between_low (perturb (e.bc (scal B)) (g.bc (scal B)) (params b)) r
    ((woven X).bc _) w (param B) x y d hx

end Param

def Generic (P : (Option I → ℂ) → Prop) : Prop :=
  ∃ p : MvPolynomial (Option I) ℂ, p ≠ 0 ∧ ∀ a, MvPolynomial.eval a p ≠ 0 → P a

section
omit [Fintype I]

variable {P Q : (Option I → ℂ) → Prop}

lemma Generic.of_all (h : ∀ a, P a) : Generic P :=
  ⟨1, one_ne_zero, fun a _ => h a⟩

lemma Generic.mono (h : Generic P) (f : ∀ a, P a → Q a) :
    Generic Q :=
  let ⟨p,hp,w⟩ := h
  ⟨p,hp,fun a e => f a (w a e)⟩

lemma Generic.and (h : Generic P) (k : Generic Q) :
    Generic (fun a => P a ∧ Q a) := by
  obtain ⟨p,hp,w⟩ := h
  obtain ⟨q,hq,v⟩ := k
  refine ⟨p*q,mul_ne_zero hp hq, fun a e => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at e
  exact ⟨w a e.1,v a e.2⟩

end

lemma generic_regular :
    Generic (fun a => (Cut.scalar (perturb e g a).hom).Regular) := by
  obtain ⟨p,hp,h⟩ := pencil e g
  exact ⟨p,hp, fun a ha => (h (.id ℂ) a (isUnit_iff_ne_zero.mpr ha)).choose⟩

omit [Fintype I] in
lemma continuous_eval (p : ParamRing I) :
    Continuous (fun x => MvPolynomial.eval x p) :=
  (eval₂Hom (scal _) (params (.id _)) p).continuous.congr (eval _ _)

variable {e}

/-- On a framed affine chart, generic relative vanishing below d.
Take a ball of good parameters, pick one parameter by the local calculation,
then move to the center by transport in the family of pairs. -/
theorem Frame.generic_low {d : ℕ} (f : Frame e d) [IsAffine X.space.scheme.left] :
    Generic (fun a => Low (perturb e g a) d) := by
  obtain ⟨p,hp,w⟩ := pencil e g
  refine ⟨p,hp, fun a ha => ?_⟩
  obtain ⟨r,hr,ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_ne_fun (continuous_eval p) continuous_const) a ha
  let B := Metric.ball a r
  have haB : a ∈ B := Metric.mem_ball_self hr
  have hne : B.Nonempty := ⟨a,haB⟩
  obtain ⟨x,hx,h⟩ := f.dense_low g Metric.isOpen_ball hne
  have hx' := h (w (.id ℂ) x (isUnit_iff_ne_zero.mpr (ball hx))).choose
  let b : C(B, Option I → ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
  have : ContractibleSpace B := (convex_ball _ _).contractibleSpace hne
  refine move e g b (w _ _ ?_) ⟨x,hx⟩ ⟨a,haB⟩ d hx'
  refine (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr (fun y => ?_)
  rw [eval]
  exact ball y.property

end Variation

/-! Gluing. -/

variable {d : ℕ} (e : X ⟶ affine ℂ I)

open Sch

def projection (j : Fin d → I) : X ⟶ affine ℂ (Fin d) :=
  affineLift fun t => e ≫ affineπ _ (j t)

lemma select {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (f : V →ₗ[ℂ] (I → ℂ)) (hf : Function.Injective f) (hd : Module.finrank ℂ V = d) :
    ∃ j : Fin d → I, Function.Injective (fun v => f v ∘ j) := by
  classical
  let row : I → Module.Dual ℂ V := fun i => LinearMap.proj i ∘ₗ f
  obtain ⟨J,a,ha,span,lin⟩ := exists_linearIndependent' ℂ row
  let := Fintype.ofInjective a ha
  have h : Function.Injective (LinearMap.pi (row ∘ a)) := by
    intro x y he
    apply hf
    funext i
    have mem : row i ∈ Submodule.span ℂ (Set.range (row ∘ a)) := by
      rw [span]; exact Submodule.subset_span ⟨_,rfl⟩
    refine Submodule.span_induction (p := fun l _ => l x = l y)
      (by rintro _ ⟨j,rfl⟩; exact congrFun he j) (by simp)
      (by intros; simp [*]) (by intros; simp [*]) mem
  have eq : Fintype.card J = d :=
    le_antisymm
      (by simpa [Subspace.dual_finrank_eq, hd] using lin.fintype_card_le_finrank)
      (by simpa [hd] using LinearMap.finrank_le_finrank_of_injective h)
  let e := Fintype.equivFinOfCardEq eq
  refine ⟨a ∘ e.symm, fun x y he => h (funext ?_)⟩
  rintro j
  obtain ⟨k,rfl⟩ := e.symm.surjective j
  exact congrFun he k

lemma exists_projection (hd : X.Dim d) [Mono e.hom.scheme.left] (x : X.space.All) :
    ∃ j : Fin d → I, Function.Bijective ((projection e j).hom.tangent x.pt) := by
  let f := AffineSpace.tangentEquiv (e.hom.app _ x.pt)
  have := X.space.tangent_finite_local x.pt
  obtain ⟨j,hj⟩ := select (f.toLinearMap ∘ₗ e.hom.tangent x.pt)
    (f.injective.comp (Hom.injective_tangent e x.pt))
    (X.space.finrank_tangent d x.pt)
  let g := AffineSpace.tangentEquiv ((projection e j).hom.app _ x.pt)
  have := (QP.affine ℂ (Fin d)).space.tangent_finite_local ((projection e j).hom.app _ x.pt)
  have hi : Function.Injective ((projection e j).hom.tangent x.pt) :=
    fun _ _ h => hj (congrArg g h)
  exact ⟨j,hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [X.space.finrank_tangent d]; exact (g.finrank_eq.trans (by simp)).symm)).mp hi⟩

lemma frame_of_etale [IsAffine X.space.scheme.left] (j : Fin d → I)
    (h : Etale (projection e j).hom.scheme.left) :
    Nonempty (Frame e d) := by
  let c := X.space.entire
  let z := (projection e j).hom.app c.a c.pt
  have hz : c.IsCoord z := by
    apply AffChart.isCoord_of_etale
    have eq : c.toAffine z = c.hom ≫ (projection e j).hom :=
      (ofPt_comp (projection e j).hom c.pt).symm
    rw [eq, scheme_comp, Over.comp_left]
    infer_instance
  exact ⟨{
    p := Boundary.Plaque.plain hz
    all := X.space.mem_entire
    card := Fintype.card_fin d
    index := j
    coord := fun i => funext fun x =>
      (val_chart (e ≫ affineπ _ (j i)) c (X.space.mem_entire x)).symm }⟩

variable (g : X ⟶ ga ℂ)

def LocalLow (d : ℕ) (U : Set X.space.All) : Prop :=
  Generic fun a => LowOn (perturb e g a) d {x | ⟨_,x⟩ ∈ U}

lemma local_cover (hd : X.Dim d) [Mono e.hom.scheme.left] (x : X.space.All) :
    ∃ s ∈ nhds x, ∀ V, All.AffineRegion V → V ⊆ s → LocalLow e g d V := by
  obtain ⟨j,hj⟩ := exists_projection e hd x
  let u := (projection e j).hom
  let s := {y : X.space.All | y.support ∈ u.tangentLocus.opens}
  have hs : IsOpen s := u.tangentLocus.opens.2.preimage All.continuous_support
  have mem (y : X.space.All) : y ∈ s ↔ Function.Bijective (u.tangent y.pt) :=
    (u.tangentLocus.contains_local y.pt).symm.trans (u.tangentLocus_contains _)
  refine ⟨s,hs.mem_nhds ((mem x).mpr hj), ?_⟩
  rintro _ ⟨c,rfl⟩ h
  let w := X.chartι c
  have range : {x : X.space.pt (.id ℂ) | ⟨_,x⟩ ∈ c.region} =
      Set.range (w.hom.app (.id ℂ)) :=
    Set.ext (fun _ => c.contains_iff_range _)
  have het : Etale (w.hom ≫ u).scheme.left := by
    rw [NatHom.etale_iff_tangent_ac]
    intro y
    rw [NatHom.tangent_comp]
    have hy : ⟨_,w.hom.app _ y⟩ ∈ s :=
      h ((c.contains_iff_range _).mpr ⟨y,rfl⟩)
    exact ((mem _).mp hy).comp (w.hom.bijective_tangent y)
  obtain ⟨f⟩ := frame_of_etale (w ≫ e) j het
  apply (f.generic_low (w ≫ g)).mono
  intro a ha
  rw [range, lowOn_range]
  exact ha

lemma global (hd : X.Dim d) [Mono e.hom.scheme.left] :
    Generic fun a => Low (perturb e g a) d := by
  have h : LocalLow e g d Set.univ := by
    apply All.univ_induction
    · exact Generic.of_all (fun _ => lowOn_empty _)
    · exact local_cover e g hd
    · unfold LocalLow
      intro U V hu hv pu pv pi
      refine (pu.and (pv.and pi)).mono ?_
      rintro a ⟨ua,va,ia⟩
      exact lowOn_union _
        (hu.preimage (X.fiberAll (.id ℂ)).continuous)
        (hv.preimage (X.fiberAll (.id ℂ)).continuous)
        ua va ia
  exact Generic.mono h (fun _ ha => (lowOn_univ _).mp ha)

/-- Finish over arbitrary base field by strict base change. -/
public theorem generic {k : Type} [Field k] {X : QP k}
    (s : k →+* ℂ) (e : X ⟶ affine k I) (g : X ⟶ ga k)
    (h : X.Dim d) (he : IsClosedImmersion e.hom.scheme.left) :
    ∃ p : MvPolynomial (Option I) ℂ, p ≠ 0 ∧
      ∀ a : Option I → k, MvPolynomial.eval (s ∘ a) p ≠ 0 →
        (Cut.scalar (perturb e g a).hom).Regular ∧
        ∀ (A : Type) [Field A] [CharZero A],
          (Sing.pull ((Cut.scalar (perturb e g a).hom).ι.continuous_app s) A).Fiber.H.Single d := by
  let e' : X.bc s ⟶ affine ℂ I := e.bc s
  let g' : X.bc s ⟶ ga ℂ := g.bc s
  have : IsClosedImmersion e'.hom.scheme.left := e.prop_bc _ he _
  obtain ⟨p,hp,H⟩ := (generic_regular e' g').and (global e' g' (h.bc s))
  refine ⟨p,hp,fun a ha => ?_⟩
  obtain ⟨reg,low⟩ := H _ ha
  exact finish s _ h (isAffine_of_isAffineHom e.hom.scheme.left) reg low

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl
