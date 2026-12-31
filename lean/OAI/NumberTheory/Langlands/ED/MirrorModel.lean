module

public import OAI.NumberTheory.Langlands.ED.Mirror
public import OAI.NumberTheory.Langlands.ED.Model.Cast
public import OAI.NumberTheory.Langlands.ED.Model.Group
public import OAI.NumberTheory.Langlands.ED.CurveLaw
public import OAI.NumberTheory.Langlands.AG.Section
import OAI.NumberTheory.Langlands.ED.Model.Theta

/-!
# Change of scalars for the elliptic model

Given two embeddings `α`, `β`, we have `β = α ∘ σ` for a Galois
automorphism. For `σ` alone we can identify equations directly
(`glint`); looking at the induced map on closed points, we
see compatibility with addition and CM up to sign, because they
have explicit formulas. The origin lines match by their geometric
characterization. Then base change along `α`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open _root_.CategoryTheory AG QC

variable [Curve] [OriginData] [CurveLaw] [SectionCartierAPI K0]
  {k : Type} [Field k] (α : K0 →+* k) {β : K0 →+* K0}
  (e : E ≅ E.baseChange β)

private abbrev τ {A} : E A → E (restrictAlg β A) := e.hom.app

private lemma make
    (add : ∀ {A} (x y : E A), τ e (x+y) = τ e x + τ e y)
    (plus : ∀ {A} (_ : β K0.I = K0.I) (n : GaussianInt) (x : E A),
      τ e (n • x) = n • τ e x)
    (minus : ∀ {A} (_ : β K0.I ≠ K0.I) (n : GaussianInt) (x : E A),
      τ e (n • x) = star n • τ e x)
    (hinf : Set.Infinite ({0}ᶜ : Set (E Model.BaseAlg))) :
    Mirrors (α := α) (β := α.comp β) ((Space.baseChangeFunctor α).mapIso e) := by
  refine ⟨fun {A} => add (A := restrictAlg α A),
    fun {A} h => plus (A := restrictAlg α A) (α.injective h.symm),
    fun {A} h => minus (A := restrictAlg α A) (fun d => h (congrArg α d.symm)), ?_⟩
  let s : theta.sheaf.Sec := Sec.ofHom thetaSec
  let M : Line (E.baseChange β) :=
    ⟨(QC.baseChange _).obj theta.sheaf, fun _ x => theta.isLine x⟩
  let t : M.sheaf.Sec := Sec.ofHom ((QC.baseChange _).map thetaSec)
  let t' : (M.pull e.hom).sheaf.Sec := t.pull e.hom
  have hz {A} (x : E A) : s.eval x = 0 ↔ x = 0 := CurveLaw.theta_zero A x
  have he : s.zeros = t'.zeros := by
    ext A x
    change s.eval x = 0 ↔ s.eval (τ e x) = 0
    have hi : Function.Injective (τ e (A := A)) :=
      ((Space.isIso_iff_bijective _).mp e.isIso_hom A).1
    rw [hz, hz]
    exact (map_eq_zero_iff (AddMonoidHom.mk' _ add) hi).symm
  have hd : Dense s.nonvanishing := by
    refine (CurveLaw.dense _ hinf).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (Model.ZeroTest.closed theta s x).mpr fun h => hx ((hz _).mp h)
  have : IsScheme E := CurveLaw.ample.isScheme
  obtain ⟨p, -⟩ := theta.iso_of_zeros s _ t' CurveLaw.reduced hd he
  exact ⟨(QC.baseChange α).mapIso p⟩

end OAI.NumberTheory.Langlands.ED

namespace OAI.NumberTheory.Langlands.ED.Model

open _root_.CategoryTheory AG

variable (σ : K0 ≃+* K0)

abbrev twist := σ.toRingHom

def glint : C ≅ C.baseChange (twist σ) where
  hom := castMap (.id K0) (twist σ)
  inv := castMap (twist σ) (.id K0)
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma Rep.glint {A} {p : C A} {x t y} (h : Rep p x t y) :
    Rep (A := restrictAlg (twist σ) A) ((glint σ).hom.app p) x t y := by
  obtain ⟨e, a, b, c⟩ := h
  exact ⟨⟨e.coeffL⟩, a, b, c⟩

section
open WeierstrassCurve Affine
open scoped Classical
variable (e : BaseAlg ≃+* BaseAlg)

def starPoint : G → G
  | .zero => .zero
  | .some x y h => .some (e x) (e y) (good.mpr (by
      rw [← map_pow, good.mp h, map_sub, map_pow]))

lemma star_negY (x y y') : e y = W.negY (e x) (e y') ↔ y = W.negY x y' := by
  rw [negY, negY, ← map_neg, e.injective.eq_iff]

lemma star_slope (x x' y y') :
    e (W.slope x x' y y') = W.slope (e x) (e x') (e y) (e y') := by
  rw [slope, slope, e.injective.eq_iff, star_negY]
  split
  · split
    · rw [map_zero]
    · rw [negY, negY]
      simp [W]
      rw [map_ofNat]
  rw [map_div₀, map_sub, map_sub]

lemma star_add (p q : G) :
    starPoint e (p+q) = starPoint e p + starPoint e q := by
  cases p with
  | zero => change starPoint e (0+q) = 0 + _; rw [zero_add, zero_add]
  | some x y h =>
    cases q with
    | zero => change starPoint e (_+0) = _ + 0; rw [add_zero, add_zero]
    | some x' y' h' =>
      rw [starPoint, starPoint]
      by_cases a : x = x' ∧ y = W.negY x' y'
      · rw [Point.add_of_Y_eq a.1 a.2,
          Point.add_of_Y_eq (congrArg e a.1) ((star_negY ..).mpr a.2)]
        rfl
      rw [Point.add_some a, Point.add_some (by rwa [star_negY, e.injective.eq_iff]),
        starPoint, Point.some.injEq]
      rw [addY, addY, addX, addX, map_sub, map_sub, map_pow, star_slope,
        map_sub, map_mul, map_sub, map_sub, map_sub, map_pow, star_slope]
      exact ⟨rfl, rfl⟩

lemma star_turn (h : e I = I) (p : G) :
    starPoint e (turn p) = turn (starPoint e p) := by
  cases p with
  | zero => rfl
  | some =>
    rw [turn, starPoint, starPoint, turn, Point.some.injEq, map_neg, map_mul, h]
    exact ⟨rfl, rfl⟩

lemma star_neg_turn (h : e I = -I) (p : G) :
    starPoint e (turn p) = -turn (starPoint e p) := by
  cases p with
  | zero => rfl
  | some =>
    rw [turn, starPoint, starPoint, turn, Point.neg_some, Point.some.injEq,
      map_neg, map_mul, h, neg_mul, negY]
    exact ⟨rfl, rfl⟩

end

private def homMk {A B : CommAlgCat.{0} K0} (e : A →+* B)
    (h : ∀ r, e (algebraMap K0 A r) = algebraMap K0 B r) : A ⟶ B :=
  CommAlgCat.ofHom { e with commutes' := h }

def fieldIso : restrictAlg (twist σ) BaseAlg ≅ BaseAlg where
  hom := homMk σ.symm.toRingHom σ.symm_apply_apply
  inv := homMk σ.toRingHom (fun _ => rfl)
  hom_inv_id := by ext x; exact σ.apply_symm_apply _
  inv_hom_id := by ext

variable {A : CommAlgCat.{0} K0}

abbrev turned (p : C A) : C (restrictAlg (twist σ) A) :=
  (glint σ).hom.app p

def readClosed (p : C (restrictAlg (twist σ) BaseAlg)) : G :=
  group (C.map (fieldIso σ).hom p)

abbrev rev : BaseAlg ≃+* BaseAlg := σ.symm

lemma read_turned (p : Closed) :
    readClosed σ (turned σ p) = starPoint (rev σ) (group p) := by
  obtain ⟨q, rfl⟩ := realize_surj p
  rw [readClosed, group_realize, ← Equiv.eq_symm_apply]
  cases q with
  | zero =>
    have h := (rep_zero.glint σ).map (fieldIso σ).hom
    change Rep _ (rev σ 1) (rev σ 0) (rev σ 0) at h
    rw [map_one, map_zero] at h
    exact h.eq rep_zero
  | some x y h =>
    have g := ((rep_some h).glint σ).map (fieldIso σ).hom
    change Rep _ (rev σ x) (rev σ 1) (rev σ y) at g
    rw [map_one] at g
    rw [starPoint]
    exact g.eq (rep_some g.good)

lemma testTurned {X} (h : Test X) (x : X A)
    (f g : X ⟶ C.baseChange (twist σ))
    (eq : ∀ p : X BaseAlg, readClosed σ (f.app p) = readClosed σ (g.app p)) :
    f.app x = g.app x := by
  suffices f = g by rw [this]
  apply (cancel_mono (glint σ).inv).mp
  apply h
  intro p
  have hp := congrArg (C.map (fieldIso σ).inv) (group.injective (eq p))
  erw [← Space.map_comp, ← Space.map_comp, Iso.hom_inv_id, Space.map_id, Space.map_id] at hp
  exact congrArg (glint σ).inv.app hp

variable [GroupReady]
open Space.prod

lemma turned_add (x y : C A) :
    turned σ (x + y) = turned σ x + turned σ y := by
  refine testTurned σ GroupReady.two (x, y) (plus ≫ (glint σ).hom)
    (map (glint σ).hom (glint σ).hom ≫ plus.baseChange (twist σ)) ?_
  intro p
  change readClosed σ (turned σ (plus.app p)) =
    readClosed σ (turned σ p.1 + turned σ p.2)
  rw [read_turned, plus_group, star_add, ← read_turned, ← read_turned]
  unfold readClosed
  rw [map_plus]
  exact (plus_group (_, _)).symm

def turnedHom : C A →+ C (restrictAlg (twist σ) A) :=
  AddMonoidHom.mk' _ (turned_add σ)

lemma read_rot (x) :
    readClosed σ (rot.app x) = turn (readClosed σ x) := by
  rw [readClosed, ← rot.naturality, rot_group]
  rfl

omit [GroupReady] in
lemma read_invol (x) :
    readClosed σ (invol.app x) = -readClosed σ x := by
  rw [readClosed, ← invol.naturality, invol_group]
  rfl

lemma turned_smul (h : σ K0.I = K0.I) (n : GaussianInt) (x : C A) :
    turned σ (n • x) = n • turned σ x := by
  have h' : rev σ I = I := σ.injective ((σ.apply_symm_apply _).trans h.symm)
  change turnedHom σ (n • x) = n • turnedHom σ x
  rw [smul, smul, map_add, map_zsmul, map_zsmul]
  suffices turnedHom σ (rotation x) = rotation (turnedHom σ x) by rw [this]
  refine testTurned σ GroupReady.one x (rot ≫ (glint σ).hom)
    ((glint σ).hom ≫ rot.baseChange (twist σ)) ?_
  intro p
  change readClosed σ (turned σ (rot.app p)) = readClosed σ (rot.app (turned σ p))
  rw [read_turned, rot_group, read_rot, read_turned, star_turn _ h']

lemma turned_conj (h : σ K0.I ≠ K0.I) (n : GaussianInt) (x : C A) :
    turned σ (n • x) = star n • turned σ x := by
  have hs : σ K0.I = -K0.I := by
    apply Or.resolve_left _ h
    rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, sq, K0.I_mul_I, map_neg, map_one]
  have h' : rev σ I = -I :=
    σ.injective ((σ.apply_symm_apply K0.I).trans (by rw [map_neg, I, hs, neg_neg]))
  have ht : turnedHom σ (rotation x) = -rotation (turnedHom σ x) := by
    refine testTurned σ GroupReady.one x (rot ≫ (glint σ).hom)
      ((glint σ).hom ≫ (rot ≫ invol).baseChange (twist σ)) ?_
    intro p
    change readClosed σ (turned σ (rot.app p)) =
      readClosed σ (invol.app (rot.app (turned σ p)))
    rw [read_turned, rot_group, read_invol, read_rot, read_turned, star_neg_turn _ h']
  change turnedHom σ (n • x) = star n • turnedHom σ x
  rw [smul, smul, map_add, map_zsmul, map_zsmul, ht]
  change _ = n.re • turnedHom σ x + (-n.im) • rotation (turnedHom σ x)
  rw [smul_neg, neg_smul]

open QC
attribute [local instance] curve
variable [OriginData] [CurveLaw] [SectionCartierAPI K0]

public theorem cast_mirrors {k : Type} [Field k] (α β : K0 →+* k) :
    Mirrors (α := α) (β := β) (castIso α β) := by
  have : ∃ σ, α.comp (twist σ) = β := by
    have : CharZero k := ⟨fun x y h =>
      CharZero.cast_injective (α.injective (by rw [map_natCast, map_natCast, h]))⟩
    let := α.toAlgebra
    let b : K0 →ₐ[ℚ] k := { β with
      commutes' := DFunLike.congr_fun (Subsingleton.elim (β.comp (algebraMap ℚ K0)) _) }
    exact ⟨(b.restrictNormal' K0).toRingEquiv, RingHom.ext (b.restrictNormal_commutes _)⟩
  obtain ⟨σ, rfl⟩ := this
  exact make α (β := twist σ) (glint σ)
    (turned_add σ) (turned_smul σ) (turned_conj σ)
    (show Set.Infinite ({0}ᶜ : Set (C BaseAlg)) from (Set.finite_singleton _).infinite_compl)

public theorem mirrorLaw : MirrorLaw := ⟨fun α β => ⟨castIso α β, cast_mirrors α β⟩⟩

end OAI.NumberTheory.Langlands.ED.Model
