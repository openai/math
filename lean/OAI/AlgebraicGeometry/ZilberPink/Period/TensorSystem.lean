module

public import OAI.AlgebraicGeometry.ZilberPink.Period.TransitionBound
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorPanels
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorCost
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorFlag

/-!
# AffineSystem of an expression

Applying any tensor operation to the root panel yields
a Good period system on the same base and sectors.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open scoped Matrix.Norms.Elementwise
variable {n : Type} [Fintype n] [DecidableEq n]

lemma lieAction_support {R : Type*} [AddCommGroup R] {A : Matrix n n R}
    {a : n → ℤ} {k : ℤ} (h : ∀ i j, a i < a j - k → A i j = 0)
    (e : TensorExpr) :
    ∀ i j, wt e a i < wt e a j - k → lieAction e A i j = 0 := by
  induction e with
  | x => exact h
  | one => intros; rfl
  | plus _ _ ih jh =>
    rintro (i|i) (j|j) h
    · exact ih _ _ h
    · rfl
    · rfl
    · exact jh _ _ h
  | tens _ _ ih jh =>
    rw [wt_tens, lieAction_tens]
    rintro ⟨i,l⟩ ⟨j,r⟩ h
    simp only [cross, of_apply]
    dsimp only at h
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
    · split
      · subst r
        exact ih _ _ (by omega)
      · rfl
    · split
      · subst j
        exact jh _ _ (by omega)
      · rfl
  | dual _ ih =>
    rw [wt_dual, lieAction_dual]
    intro i j
    simp only [Pi.neg_apply, Matrix.neg_apply, transpose_apply, neg_eq_zero]
    intro h
    exact ih _ _ (by omega)

lemma lieAction_range {R S : Type*} [AddCommGroup R] [AddCommGroup S]
    (f : R →+ S) {A : Matrix n n S}
    (h : ∀ i j, A i j ∈ Set.range f) (e : TensorExpr) (i j) :
    lieAction e A i j ∈ Set.range f := by
  choose b hb using h
  rw [← show (Matrix.of b).map f = A from Matrix.ext hb, ← lieAction_map]
  exact ⟨_, rfl⟩

lemma four_pan {H : Hall} {V : Panel 2 H n} (h : LevelFour V.toArithmeticSystem) (e : TensorExpr) :
    LevelFour (pan V e).toArithmeticSystem := by
  induction e with
  | x => exact h
  | one => exact LevelFour.powers_zero
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tensor jh
  | dual _ ih => exact ih.dual

namespace Form
variable {i : Type}

def act (ω : Form i n) (e : TensorExpr) : Form i (e.idx n) :=
  fun k => lieAction e (ω k)

lemma adapted.act {ω : Form i n} {a : n → ℤ}
    (h : ω.adapted a) (e : TensorExpr) :
    (ω.act e).adapted (wt e a) :=
  fun k => lieAction_support (h k) e

lemma over.act {ω : Form i n} {E : IntermediateField ℚ ℂ}
    (h : ω.over E) (e : TensorExpr) : (ω.act e).over E := by
  intro k r c m
  change ((lieAction e (ω k)).map (MvPolynomial.lcoeff ℂ m)) r c ∈ E
  rw [lieAction_map]
  obtain ⟨x,hx⟩ := lieAction_range (A := (ω k).map (MvPolynomial.lcoeff ℂ m))
    (algebraMap E ℂ).toAddMonoidHom (fun a b => ⟨⟨_, h k a b m⟩, rfl⟩) e r c
  rw [← hx]
  exact x.property

lemma act_atVec [Fintype i] (ω : Form i n) (e : TensorExpr) (x v) :
    (ω.act e).atVec x v = lieAction e (ω.atVec x v) := by
  simp only [atVec, act, lieAction_map, lieAction_sum, lieAction_smul]

end Form

namespace AffineSystem

variable {i : FI}

def tensorSystem (X : AffineSystem i) (e : TensorExpr) : AffineSystem i where
  H := X.H
  coord := X.coord
  patch := X.patch
  U := X.U
  lift := X.lift
  n := .of (e.idx X.n)
  V := pan X.V e
  weight := wt e X.weight
  grade := wt e X.grade
  ω := X.ω.act e
  bud := cost e * X.bud

namespace Good
variable {X : AffineSystem i}

lemma pan_W (h : X.Good) (e : TensorExpr) (s) (p) :
    ((pan X.V e).fiber s).W p = FlagInterpolation.std (-(wt e X.weight)) (-p) := by
  rw [pan_fiber]
  exact eval_W_std (h.W s) e p

lemma pan_F (h : X.Good) (e : TensorExpr) (s) :
    ((pan X.V e).fiber s).F =
      FlagInterpolation.push ((pan X.V e).P s).val (FlagInterpolation.std (wt e X.grade)) := by
  rw [pan_fiber, pan_P]
  exact eval_F_push (h.F s) e

lemma gives_act (h : X.Good) (e : TensorExpr) :
    Gives (pan X.V e) X.coord (X.ω.act e) := by
  intro g
  rw [pan_conn e h.sound, lieAction_map, Form.act_atVec, h.gives g]

lemma pan_growth (h : X.Good) (e : TensorExpr) (j : X.patch) (x : i → ℂ)
    (hx : x ∈ X.U j) :
    biSize ((pan X.V e).P (X.lift j x)) ≤ (2+‖x‖)^(cost e * X.bud) := by
  rw [pan_P, mul_comm, pow_mul]
  exact biSize_eval_le (one_le_pow₀ (by linarith [norm_nonneg x]))
    (h.growth j x hx) e

lemma tensorSystem (h : X.Good) (e : TensorExpr) :
    (X.tensorSystem e).Good where
  adjoin := h.adjoin
  four := four_pan h.four e
  W := h.pan_W e
  F := h.pan_F e
  weight := inScale_wt h.weight e
  grade := inScale_wt h.grade e
  sound := sound_pan e h.sound
  coeff := h.coeff.act e
  gives := h.gives_act e
  adapted := h.adapted.act e
  finite := h.finite
  cover := h.cover
  sa := h.sa
  isOpen := h.isOpen
  preconnected := h.preconnected
  section_lift := h.section_lift
  continuousOn := h.continuousOn
  growth := h.pan_growth e

end Good
end AffineSystem
end OAI.AlgebraicGeometry.ZilberPink.Period
