module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Plane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Proof of the plane theory

See `J.Plane`, `J.PlaneAPI`. We combine the
shadowing and calculus arguments (organizing both around the
hypothesis that a given plane is linked to a given model),
then verify the geometry in coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

noncomputable section

section

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom] {w : ℝ}

namespace UniformZ

open J.Plane

variable {X R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]

section
variable {B S : Type} [Arcs B] [Reps B S] {f g : X → B}

theorem const (b : B) : UniformZ w (fun _ : X => b) :=
  ⟨.const _, fun _ => .const _⟩

variable [Ring B] [Module K B] [Prices B] [Cart B] [Ring S]

theorem add [RepsGroup B S] (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => f x + g x) :=
  ⟨hf.lifts.add hg.lifts, fun x => (hf.hol x).add (hg.hol x)⟩

theorem sub [RepsGroup B S] (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => f x - g x) :=
  ⟨hf.lifts.sub hg.lifts, fun x => (hf.hol x).sub (hg.hol x)⟩

variable [IsScalarTower K B B] [SMulCommClass K B B] [RepsMul B S]

theorem mul (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (fun x => f x * g x) :=
  ⟨hf.lifts.mul hg.lifts, fun x => (hf.hol x).mul (hg.hol x)⟩

theorem sq (hf : UniformZ w f) : UniformZ w (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

end

variable {f g : X → K}

theorem neg (hf : UniformZ w f) : UniformZ w (fun x => -f x) :=
  ⟨hf.lifts.neg, fun x => (hf.hol x).neg⟩

theorem div_const (hf : UniformZ w f) (c : K) : UniformZ w (fun x => f x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (.const c⁻¹)

theorem ofK (hf : UniformZ w f) : UniformZ w (fun x => (f x : KC)) := by
  refine ⟨hf.lifts.ofK, ?_⟩
  intro x y h e
  exact (hf.hol x h e).ofK

theorem div [ArcTheory] (hf : UniformZ w f) (hg : UniformZ w g)
    (unit : ∀ x, Appreciable (g x)) :
    UniformZ w (fun x => f x / g x) :=
  ⟨hf.lifts.div hg.lifts (fun x _ => (unit x).ne),
    fun x => (hf.hol x).div (hg.hol x) (fun y _ => (unit y).exactPrice)⟩

theorem dif [ArcTheory] [TransferTheory] [FilterTheory] {h : K → K} (hf : UniformZ w h) :
    UniformZ w (fun x => difZ h x 1) := by
  refine ⟨?_, fun x => (hf.hol x).hol_difZ_const (.disc ..) 1⟩
  have l := hf.lifts.difZ_local (fun x _ => ⟨Set.subset_univ _, hf.hol x⟩)
  exact l.comp (f := fun x => (x, 1)) (LiftsOn.id.pair (.const 1)) (fun _ _ => ⟨trivial, trivial⟩)

variable [ElemTheory]

theorem phase (hf : UniformZ w f) (lm : ∀ x, Limited (f x)) :
    UniformZ w (fun x => KC.phase (f x)) := by
  refine ⟨hf.lifts.phase, ?_⟩
  intro x y h e
  exact (hf.hol x h e).phase (fun _ _ => (lm _).price.sub (lm _).price)

theorem exp (hf : UniformZ w f) (lm : ∀ x, Limited (f x)) :
    UniformZ w (fun x => K.exp (f x)) := by
  refine ⟨hf.lifts.exp (fun x _ => (lm x).expOK), ?_⟩
  intro x y h e
  exact (hf.hol x h e).exp (lm _).expOK (fun _ _ => (lm _).price.sub (lm _).price)

theorem sqrt (hf : UniformZ w f) (unit : ∀ x, Appreciable (f x)) :
    UniformZ w (fun x => K.sqrt (f x)) := by
  refine ⟨hf.lifts.sqrt, ?_⟩
  intro x y h e
  exact (hf.hol x h e).sqrt (unit _).exactPrice.low
    (fun _ _ => (unit _).price.sub (unit _).price)

end UniformZ

namespace J.Plane

omit [Zoom] in
theorem allFour {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨a, b, c, d⟩ => byFour a b c d⟩

/-! ## Keeping the estimates and identities together -/

variable {f₁ f₂ : K → K} {F₁ F₂ : ℝ → ℝ}

structure Profiles (w : ℝ) (g : K → K) (G : ℝ → ℝ) : Prop where
  regular : Reg g w
  jet : ShadowJet 6 g G

namespace Profiles

theorem uniform (h : Profiles w f₁ F₁) : UniformZ w f₁ := h.regular.uniform

theorem unit (h : Profiles w f₁ F₁) (pos : ∀ t, 0 < F₁ t) (s : K) : Appreciable (f₁ s) :=
  h.jet.models.appreciable h.regular.wraps pos s

theorem limited (h : Profiles w f₁ F₁) : LimitedSix f₁ :=
  h.jet.models.limited h.regular.wraps

theorem make (u : UniformZ w f₁) (even : Function.Even f₁) (wraps : Wraps f₁)
    (jet : ShadowJet 6 f₁ F₁) : Profiles w f₁ F₁ :=
  ⟨⟨u.lifts, u.hol, even, wraps⟩, jet⟩

theorem one : Profiles w (fun _ => 1) (fun _ => 1) :=
  make (.const _) (fun _ => rfl) (fun _ _ _ => rfl) (.const .one)

variable [ArcTheory]

theorem sub (h : Profiles w f₁ F₁) (g : Profiles w f₂ F₂) :
    Profiles w (fun s => f₁ s - f₂ s) (fun t => F₁ t - F₂ t) :=
  make (h.uniform.sub g.uniform)
    (fun s => congrArg₂ _ (h.regular.even s) (g.regular.even s))
    (fun s i hi => congrArg₂ _ (h.regular.periodic s i hi) (g.regular.periodic s i hi))
    (h.jet.sub g.jet)

theorem mul (h : Profiles w f₁ F₁) (g : Profiles w f₂ F₂) :
    Profiles w (fun s => f₁ s * f₂ s) (fun t => F₁ t * F₂ t) :=
  make (h.uniform.mul g.uniform)
    (fun s => congrArg₂ _ (h.regular.even s) (g.regular.even s))
    (fun s i hi => congrArg₂ _ (h.regular.periodic s i hi) (g.regular.periodic s i hi))
    (h.jet.mul g.jet)

theorem sq (h : Profiles w f₁ F₁) : Profiles w (fun s => f₁ s ^ 2) (fun t => F₁ t ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem div (h : Profiles w f₁ F₁) (g : Profiles w f₂ F₂) (pos : ∀ t, 0 < F₂ t) :
    Profiles w (fun s => f₁ s / f₂ s) (fun t => F₁ t / F₂ t) :=
  make (h.uniform.div g.uniform (g.unit pos))
    (fun s => congrArg₂ _ (h.regular.even s) (g.regular.even s))
    (fun s i hi => congrArg₂ _ (h.regular.periodic s i hi) (g.regular.periodic s i hi))
    (h.jet.div g.jet (fun s => (g.unit pos s).ne) (fun t => (pos t).ne'))

end Profiles

structure Primitive (w : ℝ) (g : K → K) (G : ℝ → ℝ) (g' : K → K) (inc : K) : Prop where
  uniform : UniformZ w g
  jet : ShadowJet 6 g G
  dif (s : K) : difZ g s 1 = g' s
  odd : Function.Odd g
  quasi (s i : K) : IntK i → g (s + i * (2 * K.pi)) = g s + i * inc

theorem Profiles.primitive [IntegrationTheory] (h : Profiles w f₁ F₁) {inc : K}
    (hi : inc = integralZ (boxZ 0 (2 * K.pi)) f₁) :
    Primitive w (fun s => integralZ (boxZ 0 s) f₁)
      (fun t => ∫ x in 0..t, F₁ x) f₁ inc where
  uniform := uniform_primitive h.uniform 0
  jet := (h.jet.integral h.regular.lifts .zero).lower
  dif s := (hasDif_primitive h.regular.lifts 0 s).difZ
  odd := primitive_odd h.regular.lifts h.regular.even
  quasi s i n := by
    rw [hi]
    exact primitive_period h.regular.lifts h.regular.wraps.period s i n

/-- Joint validity; for organizing the calculation. -/
structure Linked (w : ℝ) (p : Plane) (q : Model) : Prop where
  left : p.Valid w
  right : q.JCond
  models : p.Models q

variable {p : Plane} {q : Model}

namespace Linked

-- Local proofs below are grouped under common hypotheses.

set_option linter.unusedSectionVars false

variable (h : Linked w p q)
include h

theorem A : Profiles w p.A q.A :=
  ⟨h.left.A_reg, h.models.A.jet h.left.A_reg h.right.A_reg⟩

theorem B : Profiles w p.B q.B :=
  ⟨h.left.B_reg, h.models.B.jet h.left.B_reg h.right.B_reg⟩

theorem C : Profiles w p.C q.C :=
  ⟨h.left.C_reg, h.models.C.jet h.left.C_reg h.right.C_reg⟩

theorem ρ : Profiles w p.ρ q.ρ :=
  ⟨h.left.ρ_reg, h.models.ρ.jet h.left.ρ_reg h.right.ρ_reg⟩

theorem ξ : Profiles w p.ξ q.ξ :=
  ⟨h.left.ξ_reg, h.models.ξ.jet h.left.ξ_reg h.right.ξ_reg⟩

theorem appA (s : K) : Appreciable (p.A s) :=
  h.A.unit h.right.A_pos s

theorem appρ (s : K) : Appreciable (p.ρ s) :=
  h.ρ.unit h.right.ρ_pos s

theorem posA2 (t : ℝ) : 0 < q.A t ^ 2 :=
  pow_pos (h.right.A_pos t) _

theorem posρ2 (t : ℝ) : 0 < q.ρ t ^ 2 :=
  pow_pos (h.right.ρ_pos t) _

variable [ArcTheory]

theorem k : Profiles w p.k q.k :=
  (h.B.sq.div h.A.sq h.posA2).sub h.C

theorem f : Profiles w p.f q.f :=
  h.B.div h.A.sq h.posA2

theorem d : Profiles w p.d q.d :=
  h.ξ.div h.ρ h.right.ρ_pos

theorem E : Profiles w p.E q.E :=
  (h.ρ.div h.A h.right.A_pos).sq

variable [ModelTheory] [IntegrationTheory]

theorem realCal : q.Calculus := h.right.toValid.calculus

theorem psi : Primitive w p.ψ q.ψ (fun s => 1 / p.ρ s ^ 2) (p.Φ * (2 * K.pi)) :=
  (Profiles.one.div h.ρ.sq h.posρ2).primitive
    (div_mul_cancel₀ _ two_kpi_pos.ne')

theorem wprim : Primitive w p.W q.W (fun s => 1 / p.A s ^ 2 - p.f s * p.ξ s)
    (p.c * (4 * K.pi)) :=
  ((Profiles.one.div h.A.sq h.posA2).sub (h.f.mul h.ξ)).primitive
    (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) K.pi_pos.ne'))

theorem sprim : Primitive w p.S q.S (fun s => p.B s / p.A s) ((-p.Ω) * (2 * K.pi)) :=
  (h.B.div h.A h.right.A_pos).primitive (by
    rw [Ω, neg_neg, div_mul_cancel₀ _ two_kpi_pos.ne']; rfl)

theorem shΦ : Shadows p.Φ q.Φ :=
  (h.psi.jet.value shadows_two_pi).div shadows_two_pi Real.two_pi_pos.ne'

theorem shΩ : Shadows p.Ω q.Ω :=
  ((h.sprim.jet.value shadows_two_pi).div shadows_two_pi Real.two_pi_pos.ne').neg

theorem shc : Shadows p.c q.c :=
  (h.wprim.jet.value shadows_two_pi).div ((Shadows.ofNat 4).mul .pi_const)
    (mul_ne_zero (by norm_num) Real.pi_pos.ne')

theorem shκ : Shadows p.κ q.κ :=
  h.shΩ.neg.add (h.shΦ.div (.ofNat 2) two_ne_zero)

theorem appΦ : Appreciable p.Φ :=
  ⟨_, h.shΦ, h.realCal.Φ_pos.ne'⟩

theorem appc : Appreciable p.c :=
  ⟨_, h.shc, h.right.c_neg.ne⟩

theorem Φpos : 0 < p.Φ := h.shΦ.pos h.realCal.Φ_pos

/-! ### The Floquet clock -/

theorem clock : Primitive w p.θ q.θ (fun s => 1 / p.ρ s ^ 2 / p.Φ) (2 * K.pi) where
  uniform := h.psi.uniform.div_const _
  jet := h.psi.jet.div (.const h.shΦ) (fun _ => h.appΦ.ne) (fun _ => h.realCal.Φ_pos.ne')
  dif s := by
    unfold θ
    simp only [div_eq_mul_inv]
    rw [(h.psi.jet.hol s).difZ_mul (.const _), difZ_const, mul_zero, add_zero, h.psi.dif,
      div_eq_mul_inv]
  odd s := by rw [θ, h.psi.odd _, neg_div, θ]
  quasi s i hi := by
    rw [θ, h.psi.quasi _ _ hi, add_div, θ, mul_left_comm i, mul_div_cancel_left₀ _ h.appΦ.ne]

theorem rising : Rising p.θ w where
  uniform := h.clock.uniform
  odd := h.clock.odd
  quasi := h.clock.quasi
  pos s := by
    rw [h.clock.dif]
    exact div_pos (one_div_pos.mpr (pow_pos (h.left.ρ_pos s) _)) h.Φpos
  appreciable s := by
    rw [h.clock.dif, one_div, div_eq_mul_inv]
    exact ((h.appρ s).pow _).inv.mul h.appΦ.inv

theorem inverse_dif (s : K) : difZ p.iθ s 1 = p.ρ (p.iθ s) ^ 2 * p.Φ := by
  unfold iθ
  rw [h.rising.inv_dif, h.clock.dif, one_div, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]

theorem inverse_jet : ShadowJet 6 p.iθ q.iθ := by
  have c := h.realCal
  refine h.rising.inv_jet h.clock.jet (c.iθ_smooth.of_le (by decide)) c.θ_iθ ?_ ?_
  · intro x
    rw [c.iθ_deriv, c.θ_deriv, one_div, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
  · intro x
    rw [c.θ_deriv]
    exact div_ne_zero (one_div_ne_zero (h.posρ2 x).ne') c.Φ_pos.ne'

/-! ### Wronskian -/

theorem d_dif (s : K) : difZ p.d s 1 = p.D s / p.ρ s ^ 2 := by
  unfold Plane.d
  rw [(h.ξ.jet.hol _).difZ_div (h.ρ.jet.hol _) (h.appρ s).ne, D, mul_comm _ (p.ρ s)]

theorem D_dif (s : K) : difZ p.D s 1 = p.ρ s * p.f s - p.d s / p.ρ s ^ 2 := by
  have a := h.ξ.jet.hol s
  have b := h.ρ.jet.hol s
  have c := h.ξ.jet.dif.hol s
  have d' := h.ρ.jet.dif.hol s
  unfold D
  rw [(b.mul c).difZ_sub (a.mul d'), b.difZ_mul c, a.difZ_mul d',
    eq_sub_of_add_eq (h.left.center s), eq_sub_of_add_eq (h.left.width s), Plane.d]
  ring

theorem D_odd : Function.Odd p.D := by
  intro s
  rw [D, D, h.ρ.regular.even _, h.ξ.regular.dif_neg,
    h.ξ.regular.even _, h.ρ.regular.dif_neg]
  ring

theorem D_wraps : Wraps p.D := by
  intro s i hi
  rw [D, D, h.ρ.regular.periodic _ _ hi, h.ξ.regular.dif_periodic _ _ hi,
    h.ξ.regular.periodic _ _ hi, h.ρ.regular.dif_periodic _ _ hi]

theorem D_jet : ShadowJet 6 p.D q.D := by
  have c := h.realCal
  have five : ShadowJet 5 p.D q.D :=
    (h.ρ.jet.lower.mul h.ξ.jet.dif).sub (h.ξ.jet.lower.mul h.ρ.jet.dif)
  refine .of_dif five.hol (c.D_smooth.of_le (by decide)) five.value ?_
  intro m e
  have : m = 5 := Nat.succ.inj e.symm
  subst m
  exact (((h.ρ.mul h.f).sub (h.d.div h.ρ.sq h.posρ2)).jet.lower).congr
    (fun s => (h.D_dif s).symm) (fun t => (c.D_deriv t).symm)

/-! ### Ground-state test

Before exponentiating we check that the phase argument too
is limited (in fact periodic). -/

def arg (p : Plane) (s : K) : K :=
  let N := difZ p.ξ s 1 - p.ξ s * (difZ p.ρ s 1 / p.ρ s)
  (-(p.κ / (-p.c) / 2 * (N * p.ξ s + p.W s))) - p.S s - p.ψ s / 2

def argReal (q : Model) (s : ℝ) : ℝ :=
  let N := deriv q.ξ s - q.ξ s * (deriv q.ρ s / q.ρ s)
  (-(q.κ / (-q.c) / 2 * (N * q.ξ s + q.W s))) - q.S s - q.ψ s / 2

theorem arg_wraps : Wraps (arg p) := by
  intro s i hi
  simp only [arg, h.ξ.regular.dif_periodic s i hi, h.ξ.regular.periodic s i hi,
    h.ρ.regular.dif_periodic s i hi, h.ρ.regular.periodic s i hi]
  rw [h.wprim.quasi s i hi, h.sprim.quasi s i hi, h.psi.quasi s i hi, κ]
  -- Abstract the common offset first.
  generalize (_ - _ : K) * p.ξ s = z
  have hc := h.appc.ne
  field_simp
  ring

theorem shU : Shadows (p.κ / (-p.c)) (q.κ / (-q.c)) :=
  h.shκ.div h.shc.neg (neg_ne_zero.mpr h.right.c_neg.ne)

variable {s : K} {t : ℝ}

theorem ground_shadows (hs : Shadows s t) :
    Shadows (arg p s) (argReal q t) ∧ Shadows (p.ground s) (q.ground t) := by
  have a := h.A.jet.value hs
  have b := h.ρ.jet.value hs
  have x := h.ξ.jet.value hs
  have na := (h.right.A_pos t).ne'
  have nb := (h.right.ρ_pos t).ne'
  have nb₂ := pow_ne_zero 2 nb
  have one : Shadows (1 : K) 1 := .one
  have two : Shadows (2 : K) 2 := .ofNat 2
  have rat := (h.models.ρ.dif hs).div b nb
  have u := h.shU
  have L := (x.div (b.pow 2) nb₂).add (one.div a na)
  have n := (h.models.ξ.dif hs).sub (x.mul rat)
  have r := ((u.mul ((h.d.jet.value hs).pow 2)).div two two_ne_zero).neg
  have j := (((u.div two two_ne_zero).mul
    ((n.mul x).add (h.wprim.jet.value hs))).neg.sub (h.sprim.jet.value hs)).sub
      ((h.psi.jet.value hs).div two two_ne_zero)
  have pos := Real.sqrt_pos.mpr (mul_pos (h.right.A_pos t) (h.right.ρ_pos t))
  have g := (r.exp.div (a.mul b).sqrt pos.ne').ofK.mul j.phase
  have real := (one.div (b.pow 2) nb₂).add ((h.B.jet.value hs).div a na)
  have imag := ((h.models.A.dif hs).div a na).sub rat
  exact ⟨j, g.mul ((real.ofK.add (imag.ofK.mul .I)).sub
    (u.ofK.mul ((L.ofK.add (n.ofK.mul .I)).pow 2)))⟩

theorem arg_limited : ∀ s, Limited (arg p s) :=
  h.arg_wraps.ind_limited (P := Limited) (fun _ ⟨_, hs⟩ => (h.ground_shadows hs).1.limited)

theorem ground_wraps : Wraps p.ground := by
  intro s i hi
  have e := h.arg_wraps s i hi
  simp only [arg] at e
  simp only [ground]
  rw [e, h.A.regular.periodic s i hi, h.B.regular.periodic s i hi,
    h.ρ.regular.periodic s i hi, h.ξ.regular.periodic s i hi,
    h.d.regular.periodic s i hi, h.A.regular.dif_periodic s i hi,
    h.ρ.regular.dif_periodic s i hi, h.ξ.regular.dif_periodic s i hi]

theorem ground_rev (s : K) : p.ground (-s) = conj (p.ground s) := by
  simp only [ground, h.wprim.odd s, h.sprim.odd s, h.psi.odd s,
    h.A.regular.even s, h.B.regular.even s, h.ρ.regular.even s,
    h.ξ.regular.even s, h.d.regular.even s,
    h.A.regular.dif_neg s, h.ρ.regular.dif_neg s, h.ξ.regular.dif_neg s,
    map_mul, map_add, map_sub, map_pow, KC.conj_phase, KC.conj_ofK, KC.conj_I]
  simp only [neg_div, mul_neg, neg_mul, ← neg_add,
    show ∀ a b : K, -a - -b = -(a-b) from fun _ _ => by ring,
    KC.ofK_neg]

theorem sqrt_unit (s : K) : Appreciable (K.sqrt (p.A s * p.ρ s)) := by
  obtain ⟨z, hz, ne⟩ := (h.appA s).mul (h.appρ s)
  have lo := hz.nonneg (mul_pos (h.left.A_pos s) (h.left.ρ_pos s)).le
  exact ⟨_, hz.sqrt, (Real.sqrt_pos.mpr (lt_of_le_of_ne lo (Ne.symm ne))).ne'⟩

variable [TransferTheory] [FilterTheory] [ElemTheory]

theorem ground_uniform : UniformZ w p.ground := by
  have a := h.A.uniform
  have b := h.ρ.uniform
  have x := h.ξ.uniform
  have b₂ (s : K) := (h.appρ s).pow 2
  have one : UniformZ w (fun _ : K => (1 : K)) := .const _
  have i : UniformZ w (fun _ : K => KC.I) := .const _
  have rat := b.dif.div b h.appρ
  have u : UniformZ w (fun _ : K => p.κ / (-p.c)) := .const _
  have L := (x.div b.sq b₂).add (one.div a h.appA)
  have n := x.dif.sub (x.mul rat)
  have r := ((u.mul h.d.uniform.sq).div_const 2).neg
  have rlm (s : K) : Limited (-(p.κ / (-p.c) * p.d s ^ 2 / 2)) := by
    rw [div_eq_mul_inv _ 2]
    exact ((h.shU.limited.mul ((h.d.limited.value s).pow _)).mul
      ((Shadows.ofNat 2).inv two_ne_zero).limited).neg
  have j := (((u.div_const 2).mul
    ((n.mul x).add h.wprim.uniform)).neg.sub h.sprim.uniform).sub
      (h.psi.uniform.div_const 2)
  have sq := (a.mul b).sqrt (fun s => (h.appA s).mul (h.appρ s))
  have g := ((r.exp rlm).div sq h.sqrt_unit).ofK.mul (j.phase h.arg_limited)
  have real := (one.div b.sq b₂).add (h.B.uniform.div a h.appA)
  have imag := (a.dif.div a h.appA).sub rat
  exact g.mul ((real.ofK.add (imag.ofK.mul i)).sub
    (u.ofK.mul (L.ofK.add (n.ofK.mul i)).sq))

theorem mean : Appreciable (integralZ (boxZ 0 (2 * K.pi)) (fun s => (p.ground s).re)) := by
  refine ⟨_, shadow_box h.ground_uniform.lifts.re
    (Complex.continuous_re.comp h.realCal.ground_smooth.continuous)
    (fun hs => (h.ground_shadows hs).2.re) .zero shadows_two_pi, ?_⟩
  intro eqz
  apply h.right.gMean_ne
  change (∫ t in (0:ℝ)..(2*Real.pi), (q.ground t).re) = 0 at eqz
  rw [Model.gMean, eqz, zero_div]

/-! ### Assemble the analysis -/

theorem matches_model : p.Matches q where
  k := h.k.jet.models
  f := h.f.jet.models
  d := h.d.jet.models
  D := h.D_jet.models
  E := h.E.jet.models
  ψ := h.psi.jet.models
  W := h.wprim.jet.models
  S := h.sprim.jet.models
  θ := h.clock.jet.models
  iθ := h.inverse_jet.models
  Φ := h.shΦ
  Ω := h.shΩ
  c := h.shc
  κ := h.shκ
  ground hs := (h.ground_shadows hs).2

theorem calculus : p.Calculus w where
  k := h.k.regular
  f := h.f.regular
  d := h.d.regular
  E := h.E.regular
  d_dif := h.d_dif
  D_dif := h.D_dif
  D_uniform :=
    (h.ρ.uniform.mul h.ξ.uniform.dif).sub (h.ξ.uniform.mul h.ρ.uniform.dif)
  D_odd := h.D_odd
  D_periodic := h.D_wraps
  ψ_uniform := h.psi.uniform
  ψ_dif := h.psi.dif
  ψ_odd := h.psi.odd
  ψ_quasi := h.psi.quasi
  W_uniform := h.wprim.uniform
  W_dif := h.wprim.dif
  W_odd := h.wprim.odd
  W_quasi := h.wprim.quasi
  S_uniform := h.sprim.uniform
  S_dif := h.sprim.dif
  S_odd := h.sprim.odd
  S_quasi := h.sprim.quasi
  θ_uniform := h.clock.uniform
  θ_dif := h.clock.dif
  θ_odd := h.clock.odd
  θ_quasi := h.clock.quasi
  iθ_uniform := h.rising.inv_uniform
  iθ_dif := h.inverse_dif
  iθ_odd := h.rising.inv_odd
  iθ_quasi := h.rising.inv_quasi
  θ_strictMono := h.rising.strictMono
  θ_bijective := h.rising.bijective
  θ_iθ := h.rising.right
  iθ_θ := h.rising.left
  ground_uniform := h.ground_uniform
  ground_periodic := h.ground_wraps
  ground_rev := h.ground_rev

theorem bounds : p.Bounds where
  A := h.A.limited
  B := h.B.limited
  C := h.C.limited
  ρ := h.ρ.limited
  ξ := h.ξ.limited
  k := h.k.limited
  f := h.f.limited
  d := h.d.limited
  E := h.E.limited
  D := h.D_jet.models.limited h.D_wraps
  A_unit := h.appA
  ρ_unit := h.appρ
  ξ_unit := h.ξ.unit h.right.ξ_pos
  ψ := h.psi.jet.models.limited_shift h.shΦ.limited h.psi.quasi
  W := h.wprim.jet.models.limited_shift ((Shadows.ofNat 2).limited.mul h.shc.limited)
    (fun s i hi => by rw [h.wprim.quasi _ _ hi]; ring)
  S := h.sprim.jet.models.limited_shift h.shΩ.limited.neg h.sprim.quasi
  θ s := by
    simpa only [one_mul] using h.clock.jet.models.limited_shift .one
      (fun s i hi => by rw [one_mul]; exact h.clock.quasi s i hi) s
  iθ s := by
    simpa only [one_mul] using h.inverse_jet.models.limited_shift .one
      (fun s i hi => by rw [one_mul]; exact h.rising.inv_quasi s i hi) s
  θ_secant := h.rising.secant
  Φ := h.appΦ
  Ω := h.shΩ.limited
  c := h.appc
  κ := ⟨_, h.shκ, h.right.κ_pos.ne'⟩
  Φ_gt := by
    have sh : Shadows (1.40 : K) 1.40 := by
      norm_num
      exact (Shadows.ofNat _).div (.ofNat _) (by norm_num)
    exact sh.lt h.shΦ h.right.Φ_gt
  Φ_lt := by
    have sh : Shadows (1.45 : K) 1.45 := by
      norm_num
      exact (Shadows.ofNat _).div (.ofNat _) (by norm_num)
    exact h.shΦ.lt sh h.right.Φ_lt
  Φ_pos := h.Φpos
  c_neg := h.shc.lt_zero h.right.c_neg
  κ_pos := h.shκ.pos h.right.κ_pos
  ground := h.ground_wraps.ind_limited (P := Limited)
    (fun _ ⟨_, hs⟩ => (h.ground_shadows hs).2.limited)
  mean := h.mean
  pivot := by
    refine transfer_pivot h.A.sq.jet.models ?_ ?_ h.A.sq.jet.smooth ?_
      h.A.sq.uniform.dif.lifts
    · exact fun s => congrArg (· ^ 2) (h.right.A_reg.periodic s)
    · exact fun s => congrArg (· ^ 2) (h.right.A_reg.even s)
    · obtain ⟨s, t, hst⟩ := h.right.A_var
      exact ⟨s, t, (sq_eq_sq₀ (h.right.A_pos s).le (h.right.A_pos t).le).not.mpr hst⟩

end Linked

/-! ## Geometry

The metric is plane-wave triangular. In verifying the vacuum
identity we use the connection formulation; very few derivatives
of the connection are needed.
-/

open EE.Spot

theorem uniform_pi {f : K4 → K4} (h : ∀ i, UniformZ w (fun X => f X i)) :
    UniformZ w f :=
  ⟨.pi (fun i => (h i).lifts), fun X _ a d i => (h i).hol X a d⟩

theorem uniform_mat {f : Metric} (h : ∀ i j, UniformZ w (fun X => f X i j)) :
    UniformZ w f :=
  ⟨.matrix (fun i j => (h i j).lifts), fun X _ a d i j => (h i j).hol X a d⟩

theorem uniform_coord (i : Fin 4) : UniformZ w (fun X : K4 => X i) :=
  ⟨.apply .id i, fun _ _ a _ => a i⟩

theorem uniform_last (h : UniformZ w f₁) : UniformZ w (fun X : K4 => f₁ (X 3)) := by
  refine ⟨(uniform_coord (w := w) 3).lifts.post h.lifts, ?_⟩
  intro X y a d
  exact h.hol (X 3) (a 3) (fun _ ht => mem_disc.mpr ((mem_disc.mp (d ht)).apply 3))

variable (p)

theorem metric_sym : SymF p.metric := by
  intro X
  unfold Matrix.IsSymm
  apply Matrix.ext
  apply byFour <;> apply byFour <;> rfl

omit [Zoom] in
theorem skips :
    let f (n : Fin 4) := n.succAbove
    f 1 0 = 0 ∧ f 1 1 = 2 ∧ f 1 2 = 3 ∧ f 3 0 = 0 ∧ f 3 1 = 1 ∧ f 3 2 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem metric_det (X : K4) : (p.metric X).det = -(p.A (X 3) ^ 2) := by
  rw [Matrix.det_succ_column _ 1, Fin.sum_univ_four]
  simp only [metric, Matrix.of_apply, getFour, mul_zero, zero_mul, zero_add]
  rw [Matrix.det_fin_three, show (3 : Fin 4).val + (1 : Fin 4).val = 4 from rfl]
  simp only [Matrix.submatrix_apply, skips, Matrix.of_apply, getFour]
  ring

theorem gaussian : p.rest.Gaussian := fun _ => byFour rfl rfl rfl rfl

theorem siteMatrix_det (h : K) (X : K4) : (p.siteMatrix h X).det = 1 := by
  rw [Matrix.det_succ_column _ 1, Fin.sum_univ_four]
  simp only [siteMatrix, Matrix.of_apply, getFour, mul_zero, zero_mul, zero_add, add_zero]
  rw [Matrix.det_fin_three, show (1 : Fin 4).val + (1 : Fin 4).val = 2 from rfl]
  simp only [Matrix.submatrix_apply, skips, Matrix.of_apply, getFour]
  ring

variable {p}
namespace Valid

variable (hp : p.Valid w)
include hp

theorem metric_uniform : UniformZ w p.metric := by
  have x := uniform_coord (w := w) 2
  have a := (uniform_last hp.A_reg.uniform).sq
  have b := (uniform_last hp.B_reg.uniform).mul x
  have c := (uniform_last hp.C_reg.uniform).mul x.sq
  apply uniform_mat
  apply byFour <;> apply byFour <;> simp only [metric, Matrix.of_apply, getFour] <;>
    first | assumption | exact .const _

theorem vol_eq (X : K4) : vol p.metric X = p.A (X 3) := by
  change K.sqrt |(p.metric X).det| = _
  rw [metric_det, abs_neg, abs_of_nonneg (sq_nonneg _), K.sqrt_sq (hp.A_pos _).le]

theorem metric_inv (X : K4) : (p.metric X)⁻¹ = p.cometric X := by
  apply Matrix.inv_eq_left_inv
  apply Matrix.ext
  have ha := (hp.A_pos (X 3)).ne'
  simp +decide only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
    metric, cometric, Matrix.of_apply, f, k, allFour, getFour, mul_zero, zero_mul,
    add_zero, zero_add, one_mul, ite_true, ite_false, and_true, true_and]
  repeat' apply And.intro
  all_goals field_simp
  all_goals ring

theorem reversible : p.rest.Reversible := by
  funext X
  apply Matrix.ext
  change ∀ i j, revF p.metric X i j = p.metric X i j
  simp only [revF, revWeight, rev, metric, Matrix.of_apply, getFour,
    hp.A_reg.even _, hp.B_reg.even _, hp.C_reg.even _, smul_eq_mul,
    allFour, mul_zero, neg_mul_neg, mul_one, one_mul, and_true]

theorem det_neg (X : K4) : (p.metric X).det < 0 := by
  rw [metric_det]
  exact neg_neg_of_pos (pow_pos (hp.A_pos _) _)

theorem valid (hb : p.Bounds) : p.rest.Valid where
  reg := ⟨w, hp.metric_uniform⟩
  still X y u k hk := by
    change p.metric _ = p.metric _
    simp only [metric, Pi.add_apply, shift4, getFour, add_zero, mul_comm _ k,
      hp.A_reg.periodic _ _ hk, hp.B_reg.periodic _ _ hk, hp.C_reg.periodic _ _ hk]
  sym := p.metric_sym
  neg := hp.det_neg
  det X := by
    change ExactPrice 0 (p.metric X).det
    rw [metric_det]
    exact ((hb.A_unit _).pow _).exactPrice.neg

theorem metric_at (X : K4) : IsMetricAt p.metric X :=
  ⟨Cal.niceM_zoom.mpr ⟨w, hp.metric_uniform.hol X⟩,
    Filter.Eventually.of_forall p.metric_sym, (hp.det_neg X).ne⟩

end Valid

/-! ### The connection -/

def dr : K4 := ![0, 0, 1, 0]
def ds : K4 := ![0, 0, 0, 1]

theorem dr_eq (i : Fin 4) : (Pi.single i 1 : K4) 2 = dr i := by
  revert i
  apply byFour <;> rfl

theorem ds_eq (i : Fin 4) : (Pi.single i 1 : K4) 3 = ds i := by
  revert i
  apply byFour <;> rfl

theorem hasCoord (X v : K4) (k : Fin 4) :
    HasDifZ (fun Y => Y k) X v (v k) :=
  HasDifZ.apply (f := fun y => y) (a := v) .id k

theorem hasDr (X : K4) (i : Fin 4) :
    HasDifZ (fun Y => Y 2) X (Pi.single i 1) (dr i) :=
  (hasCoord X (Pi.single i 1) 2).congr_value (dr_eq i)

variable [ArcTheory]

theorem hasLast (X : K4) (i : Fin 4) (h : HolAt f₁ (X 3)) :
    HasDifZ (fun Y => f₁ (Y 3)) X (Pi.single i 1) (ds i * difZ f₁ (X 3) 1) :=
  (HasDifZ.comp (f := fun Y : K4 => Y 3) (hasCoord X (Pi.single i 1) 3) h).congr_value
    (by rw [ds_eq, h.difZ_eq_smul, smul_eq_mul])

namespace Valid

variable (hp : p.Valid w)
include hp

theorem metric_dm (X : K4) (i : Fin 4) :
    dm p.metric X i =
      let s := X 3
      let x := X 2
      let a := ds i * (2 * p.A s * difZ p.A s 1)
      let b := ds i * difZ p.B s 1 * x + p.B s * dr i
      let c := ds i * difZ p.C s 1 * x ^ 2 + dr i * (2 * p.C s * x)
      !![a, 0, 0, b;
         0, 0, 0, 0;
         0, 0, 0, 0;
         b, 0, 0, c] := by
  have x := hasDr X i
  have a := hasLast X i (hp.A_reg.holAt _)
  have b := hasLast X i (hp.B_reg.holAt _)
  have c := hasLast X i (hp.C_reg.holAt _)
  apply Matrix.ext
  simp only [dm_apply, metric, Matrix.of_apply, Cal.D_zoom, pow_two]
  apply byFour <;> apply byFour <;> simp only [getFour, difZ_const]
  · rw [(a.mul a).difZ]; ring
  · exact (b.mul x).difZ
  · exact (b.mul x).difZ
  · rw [(c.mul (x.mul x)).difZ]; ring

theorem connection (X : K4) : christ p.metric X = p.gamma X := by
  have ha := (hp.A_pos (X 3)).ne'
  have clear_a (u : K) : u / p.A (X 3) = (1 / p.A (X 3) ^ 2) * (p.A (X 3) * u) := by
    field_simp
  funext i j k
  -- `allFour` in this order: split `i` first in the simplifier's traversal.
  revert j k i
  simp only [christ, hp.metric_inv, EE.christ, Fin.sum_univ_four, cometric, gamma,
    EE.half, map_inv₀, map_ofNat, Matrix.of_apply, hp.metric_dm, dr, ds, f, clear_a,
    allFour, getFour, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
    sub_zero, sub_self, zero_sub, and_true, true_and]
  repeat' apply And.intro
  all_goals ring

end Valid

/-! ### Vacuum calculation -/

section
variable (p)
omit [ArcTheory]

def slope (s : K) : K := difZ p.A s 1 / p.A s

/-- The small transverse connection blocks. -/
theorem blocks (X : K4) : ∀ i,
    p.gamma X 0 0 i = ds i * p.slope (X 3) ∧
    p.gamma X 0 i 0 = ds i * p.slope (X 3) ∧
    p.gamma X 0 2 i = ds i * (p.f (X 3) / 2) ∧
    p.gamma X 0 i 2 = ds i * (p.f (X 3) / 2) ∧
    p.gamma X 2 0 i = ds i * (-p.B (X 3) / 2) ∧
    p.gamma X 2 i 0 = ds i * (-p.B (X 3) / 2) ∧
    p.gamma X 2 2 i = 0 ∧ p.gamma X 2 i 2 = 0 := by
  simp only [ds, slope, gamma, getFour]
  apply byFour <;> simp only [getFour, zero_mul, one_mul, and_self]

theorem wedge (X : K4) (j l : Fin 4) :
    ∑ i, EE.wedge (p.gamma X) (p.gamma X) i j i l =
      ds j * ds l * (p.f (X 3) * p.B (X 3) / 2 - p.slope (X 3) ^ 2) := by
  simp only [EE.wedge, Fin.sum_univ_four, gamma_last, gamma_one_left, gamma_one_right,
    zero_mul, mul_zero, sub_zero, add_zero]
  have h₀ : ds 0 = 0 := rfl
  have h₂ : ds 2 = 0 := rfl
  simp only [blocks, h₀, h₂, zero_mul, mul_zero]
  ring

theorem parallel (X : K4) (d : Fin 4) (h₂ : 2 ≠ d) (h₃ : 3 ≠ d) (i j k : Fin 4) :
    Cal.D d (fun Y => p.gamma Y i j k) X = 0 := by
  rw [Cal.D_zoom]
  apply HasDifZ.difZ
  refine (HasDifZ.const (x := X) (v := 0) (p.gamma X i j k)).congr_line ?_
  apply Filter.Eventually.of_forall
  intro t
  simp only [gamma, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h₂,
    Pi.single_eq_of_ne h₃, smul_zero, add_zero]

end

namespace Valid

variable (hp : p.Valid w)
include hp

theorem radial (X : K4) : ∀ j l : Fin 4,
    Cal.D 2 (fun Y => p.gamma Y 2 l j) X = ds j * ds l * -p.C (X 3) := by
  have e : ds 2 = 0 := rfl
  have d : dr 2 = 1 := rfl
  have b := (hasLast X 2 (((hp.B_reg.holAt _).neg).div (.const 2) two_ne_zero)).difZ
  have c := ((hasLast X 2 (hp.C_reg.holAt _).neg).mul (hasDr X 2)).difZ
  rw [e, zero_mul] at b c
  rw [zero_mul, zero_add, d, mul_one] at c
  simp only [Cal.D_zoom, ds, gamma, getFour]
  apply byFour <;> apply byFour <;>
    simp only [getFour, difZ_const, b, c, zero_mul, mul_zero, one_mul]

theorem slope_dif (s : K) :
    difZ p.slope s 1 = -(p.C s) + (p.f s * p.B s / 2 - p.slope s ^ 2) := by
  have a := hp.A_reg.holAt s
  have ha := (hp.A_pos s).ne'
  unfold slope f
  rw [(a.holAt_difZ_const 1).difZ_div a ha, hp.vacuum]
  field_simp
  ring

variable [Cal.ZoomTheory]

theorem curl (X : K4) (j l : Fin 4) :
    ∑ i, EE.curl (dChrist p.metric X) i j i l =
      ds j * ds l * -p.C (X 3) - ds j * (ds l * difZ p.slope (X 3) 1) := by
  simp only [EE.curl, ← (hp.metric_at X).D_christ, hp.connection, Finset.sum_sub_distrib,
    Fin.sum_univ_four]
  rw [p.parallel X 0 (by decide) (by decide), p.parallel X 1 (by decide) (by decide),
    hp.radial]
  simp only [blocks, gamma_last, gamma_one_left, Cal.D_zoom, difZ_const, zero_add, add_zero]
  have a := hp.A_reg.holAt (X 3)
  have hs : HolAt p.slope (X 3) := (a.holAt_difZ_const 1).div a (hp.A_pos _).ne'
  rw [((HasDifZ.const (ds j)).mul (hasLast X l hs)).difZ, zero_mul, zero_add]

theorem ricci_zero (X : K4) : ricci p.metric X = 0 := by
  ext j l
  change ∑ i, (EE.curl (dChrist p.metric X) i j i l +
    EE.wedge (christ p.metric X) (christ p.metric X) i j i l) = 0
  rw [hp.connection, Finset.sum_add_distrib, hp.curl, p.wedge, hp.slope_dif]
  ring

theorem vacuum_eq (X : K4) : p.rest.Vacuum X := by
  change ricci p.metric X +
    (0 - EE.half * EE.pair (p.metric X)⁻¹ (ricci p.metric X)) • p.metric X = 0
  rw [hp.ricci_zero]
  simp only [EE.pair, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
    zero_smul, add_zero]

end Valid

/-! ### Site translation -/

omit [ArcTheory] in
theorem pull_algebra (a b c x ξ v v' t h : K)
    (ht : a * t + b * ξ = 1) (hv : v' = b * t + c * ξ) :
    let g (y : K) := !![a, 0, 0, b * y; 0, 0, 0, 1; 0, 0, 1, 0; b * y, 1, 0, c * y ^ 2]
    let d := -h * v' * x - h ^ 2 / 2 * (v' * ξ + v ^ 2 + t)
    let J := !![1, 0, 0, h * t; -h, 1, -h * v, d; 0, 0, 1, h * v; 0, 0, 0, 1]
    Jᵀ * g (x + h * ξ) * J = g x := by
  dsimp only
  apply Matrix.ext
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
    Matrix.of_apply, getFour, allFour, zero_mul, mul_zero, zero_add, add_zero, mul_one,
    one_mul, neg_mul, neg_add_cancel, add_neg_cancel, and_true, true_and]
  repeat' apply And.intro
  · linear_combination h * ht
  · linear_combination h * ht
  · rw [hv]
    linear_combination h ^ 2 * t * ht

namespace Valid
variable (hp : p.Valid w)
include hp

omit [ArcTheory] in
theorem pull (h : K) (X : K4) :
    (p.siteMatrix h X)ᵀ * p.metric (p.site h X) * p.siteMatrix h X = p.metric X := by
  let s := X 3
  have ha := (hp.A_pos s).ne'
  refine pull_algebra (p.A s ^ 2) (p.B s) (p.C s) (X 2) (p.ξ s) (difZ p.ξ s 1)
    (p.f s - p.k s * p.ξ s) (1 / p.A s ^ 2 - p.f s * p.ξ s) h ?_ ?_
  · unfold f
    field_simp
    ring
  · unfold f k
    ring

variable (cal : p.Calculus w)
include cal

theorem site_jac (h : K) (X : K4) : Cal.Jac (p.site h) X = p.siteMatrix h X := by
  ext i j
  have c (r : K) := HasDifZ.const (x := X) (v := Pi.single j 1) r
  have coord := hasCoord X (Pi.single j 1)
  have Wd := hasLast X j (show HolAt p.W _ from ⟨_, cal.W_uniform.hol (X 3)⟩)
  have xi := hp.ξ_reg.holAt (X 3)
  have xid := hasLast X j xi
  have vd := hasLast X j (xi.holAt_difZ_const 1)
  rw [cal.W_dif] at Wd
  rw [eq_sub_of_add_eq (hp.center _)] at vd
  have row1 := ((coord 1).sub ((c h).mul ((vd.mul (coord 2)).add (coord 0)))).sub
    ((c (h ^ 2 / 2)).mul ((vd.mul xid).add Wd))
  revert i
  simp only [Cal.Jac, site, siteMatrix, Cal.D_zoom, Matrix.of_apply]
  apply byFour <;> simp only [getFour]
  case' h₀ => rw [((coord 0).add ((c h).mul Wd)).difZ]
  case' h₁ => rw [row1.difZ]
  case' h₂ => rw [((coord 2).add ((c h).mul xid)).difZ]
  case' h₃ => rw [(coord 3).difZ]
  all_goals
    clear c coord Wd xid vd row1
    revert j
    apply byFour <;>
      simp +decide only [ds, getFour, Pi.single_apply, ite_true, ite_false, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, one_mul, sub_zero] <;> ring

theorem site_jac_still (h : K) : Still (Cal.Jac (p.site h)) := by
  intro X y u k hk
  simp only [hp.site_jac cal, siteMatrix, shift4, Pi.add_apply, getFour, add_zero,
    mul_comm _ k, hp.ξ_reg.periodic _ _ hk, hp.ξ_reg.dif_periodic _ _ hk,
    hp.A_reg.periodic _ _ hk, cal.f.periodic _ _ hk, cal.k.periodic _ _ hk]

theorem site_rev (h : K) (X : K4) : p.site h (rev X) = rev (p.site h X) := by
  simp only [site, rev, getFour, hp.ξ_reg.dif_neg, hp.ξ_reg.even _, cal.W_odd _,
    neg_mul, mul_neg, ← neg_add]
  congr 2
  ring

omit [ArcTheory] in
theorem site_shift (h : K) (X : K4) (y u k : K) (hk : IntK k) :
    p.site h (X + shift4 y u k) =
      p.site h X + shift4 (p.site_Y h y k) (p.site_U h y u k) k := by
  apply funext
  simp only [site, site_Y, site_U, shift4, Pi.add_apply, getFour, add_zero, mul_comm _ k,
    hp.ξ_reg.periodic _ _ hk, hp.ξ_reg.dif_periodic _ _ hk, cal.W_quasi _ _ hk]
  apply byFour <;> simp only [getFour, add_zero] <;> ring

theorem phase_rev (l : Label) (σ : K) (X : K4) :
    p.phase l σ (rev X) = -p.phase l σ X := by
  simp only [phase, hp.site_rev cal]
  simp only [rev, getFour, cal.S_odd _, cal.θ_odd _,
    hp.ρ_reg.dif_neg, hp.ρ_reg.even _, hp.ξ_reg.even _, mul_neg, neg_mul, neg_div, ← neg_add]

omit [ArcTheory] in
theorem phase_shift {l : Label} (hq : l.q ≠ 0) (σ : K) (X : K4) (y u k : K) (hk : IntK k) :
    p.phase l σ (X + shift4 y u k) =
      p.phase l σ X + (l.b * y + l.q * u + 2 * K.pi * (l.ell * k)) := by
  unfold phase
  rw [hp.site_shift cal _ _ _ _ _ hk]
  simp only [shift4, Pi.add_apply, getFour, add_zero, mul_comm _ k,
    hp.ρ_reg.dif_periodic _ _ hk, hp.ρ_reg.periodic _ _ hk, hp.ξ_reg.periodic _ _ hk,
    cal.S_quasi _ _ hk, cal.θ_quasi _ _ hk]
  have e : l.b * y + l.q * u + 2 * K.pi * (k * l.ell) =
      l.q * p.site_U (-l.pitch) y u k + σ * (k * ((-p.Ω) * (2 * K.pi))) +
      p.tune l σ * (k * (2 * K.pi)) := by
    unfold tune site_U Label.pitch
    field_simp
    ring
  rw [e, mul_add l.q, mul_add σ, mul_add (p.tune l σ)]
  ac_rfl

variable [TransferTheory] [FilterTheory]

theorem site_comp_uniform (h : K) :
    ∀ i, UniformZ w (fun X => p.site h X i) := by
  have c (a : K) : UniformZ w (fun _ : K4 => a) := .const _
  have x (i : Fin 4) := uniform_coord (w := w) i
  have xi := uniform_last hp.ξ_reg.uniform
  have v := uniform_last hp.ξ_reg.uniform.dif
  have wu := uniform_last cal.W_uniform
  apply byFour
  · exact (x 0).add ((c h).mul wu)
  · exact ((x 1).sub ((c h).mul ((v.mul (x 2)).add (x 0)))).sub
      ((c _).mul ((v.mul xi).add wu))
  · exact (x 2).add ((c h).mul xi)
  · exact x 3

theorem phase_uniform (hb : p.Bounds) (l : Label) (σ : K) :
    UniformZ w (p.phase l σ) := by
  have c (a : K) : UniformZ w (fun _ : K4 => a) := .const _
  have two : Appreciable (2 : K) := ⟨_, .ofNat 2, two_ne_zero⟩
  have base := ((c l.q).mul (hp.site_comp_uniform cal (-l.pitch) 1)).add
    ((c σ).mul (uniform_last cal.S_uniform))
  have coeff := ((c l.q).mul (uniform_last hp.ρ_reg.uniform.dif)).div
    ((c 2).mul (uniform_last hp.ρ_reg.uniform)) (fun _ => two.mul (hb.ρ_unit _))
  have pos := (uniform_coord 2).sub ((c l.pitch).mul (uniform_last hp.ξ_reg.uniform))
  exact (base.add (coeff.mul pos.sq)).add ((c _).mul (uniform_last cal.θ_uniform))

theorem geometry_proof [Cal.ZoomTheory] (hb : p.Bounds) : p.Geometry w where
  metric_uniform := hp.metric_uniform
  metric_det := p.metric_det
  metric_inv := hp.metric_inv
  vol := hp.vol_eq
  christ := hp.connection
  ricci := hp.ricci_zero
  valid := hp.valid hb
  gaussian := p.gaussian
  reversible := hp.reversible
  vacuum := hp.vacuum_eq
  site_uniform h := uniform_pi (hp.site_comp_uniform cal h)
  site_rev := hp.site_rev cal
  site_shift := hp.site_shift cal
  site_jac := hp.site_jac cal
  site_jac_still := hp.site_jac_still cal
  site_det h X := by rw [hp.site_jac cal, siteMatrix_det]
  site_isometry h X := by rw [hp.site_jac cal]; exact hp.pull h X
  phase_uniform := hp.phase_uniform cal hb
  phase_rev := hp.phase_rev cal
  phase_shift := hp.phase_shift cal

end Valid

end J.Plane

end

section
namespace J

open ZoomCalc Plane

public theorem makePlaneTheory [ArcTheory] [IntegrationTheory] [ElemTheory]
    [TransferTheory] [FilterTheory] [Cal.ZoomTheory] [ModelTheory] : PlaneTheory where
  calculus hp :=
    let ⟨_, hq, m⟩ := hp.has_model
    (Linked.mk hp hq m).calculus
  bounds hp :=
    let ⟨_, hq, m⟩ := hp.has_model
    (Linked.mk hp hq m).bounds
  matches_model hp _ hq m := (Linked.mk hp hq m).matches_model
  geometry hp :=
    let ⟨_, hq, m⟩ := hp.has_model
    let h := Linked.mk hp hq m
    hp.geometry_proof h.calculus h.bounds

end J
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.makePlaneTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
