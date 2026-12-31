module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Kernel.BareKernelEstimatesAtFixedShot
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Score
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Prices

/-!
# Atmosphere for kernel estimates

Paper III Part N. Receipts (`Pay`) tracking comparison
and vertical recovery together at marked grades;
`Air` (chart data for this); `Wind` (modes, for sending
a cloud through the kernel); `Cloud` calculus.
-/

open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

namespace Kernel.Deck

/-!
## Pay
-/

/-- Family on two models. -/
abbrev Twins (E : Type) := Bool → AsymptoticVector3 → E

/-- Price in two models, with error `δ` for the difference.
Includes one vertical step in `J`. Thus the specifications `J = ∅`
and `δ = 1` just turn off these extra requirements, respectively. -/
structure Pay (X : Deck) (δ : ℝ) (J : Set AsymptoticVector3) (k : ℕ)
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (f : Twins E) (b : ℝ) : Prop where
  plus (i) : PlusTab (X.box k) J X.jump (f i) b
  pair : PairTab (X.box k) (f false) (f true) δ b

namespace Pay

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {X : Deck} {J : Set AsymptoticVector3} {δ a b : ℝ} {k : ℕ} {f g : Twins E}

theorem same {h : AsymptoticVector3 → E} (hδ : 0 ≤ δ) (hp : PlusTab (X.box k) J X.jump h a) :
    X.Pay δ J k (fun _ => h) a :=
  ⟨fun _ => hp, .same hδ hp.tab⟩

theorem basic [ModelVectorSpace E E₀] (h : ∀ i, PlusTab (X.box k) J X.jump (f i) a) :
    X.Pay 1 J k f a :=
  ⟨h, (h _).tab, (h _).tab, ((h _).tab.sub (h _).tab).mono (by rw [one_mul, max_self]),
    zero_le_one⟩

theorem nonneg (h : X.Pay δ J k f a) : 0 ≤ a :=
  (h.plus false).nonneg

theorem reg (h : X.Pay δ J k f a) (i) : RegularOn (f i) X.Ω :=
  (h.plus i).tab.reg

theorem mono (h : X.Pay δ J k f a) (hab : a ≤ b) : X.Pay δ J k f b :=
  ⟨fun i => (h.plus i).mono hab, h.pair.mono hab⟩

theorem level (h : X.Pay δ J k f a) {l} (hl : l ≤ k) : X.Pay δ J l f a :=
  ⟨fun i => (h.plus i).level hl, h.pair.restrict (.level hl)⟩

theorem window (h : X.Pay δ J k f a) {K} (hs : K ⊆ J) : X.Pay δ K k f a :=
  ⟨fun i => (h.plus i).restrict (.level le_rfl) X.op.isOpen hs, h.pair⟩

theorem congr (h : X.Pay δ J k f a) (e : ∀ i, EqOn (g i) (f i) X.Ω) :
    X.Pay δ J k g a :=
  ⟨fun i => (h.plus i).congr (e i), h.pair.congr X.op.isOpen (e _) (e _)⟩

theorem const (hδ : 0 ≤ δ) (c : E) : X.Pay δ J k (fun _ _ => c) ‖c‖ :=
  same hδ (.const X.op.isOpen c)

theorem apply {f : Twins (Fin 3 → E)} (h : X.Pay δ J k f a) (n) :
    X.Pay δ J k (fun i x => f i x n) a :=
  ⟨fun i => (h.plus i).apply n, h.pair.apply n⟩

theorem triple {f : Twins (Fin 3 → E)} (h : ∀ n, X.Pay δ J k (fun i x => f i x n) a) :
    X.Pay δ J k f a :=
  ⟨fun i => .pi X.op.isOpen (h 0).nonneg fun n => (h n).plus i,
    .pi (h 0).pair.nonneg (h 0).nonneg fun n => (h n).pair⟩

variable {F : Type} {F₀ : ℕ → Type} [Model F F₀]
    [NormedAddCommGroup F] [NormedSpace 𝓡 F]

theorem fst {f : Twins (E × F)} (h : X.Pay δ J k f a) :
    X.Pay δ J k (fun i x => (f i x).1) a :=
  ⟨fun i => (h.plus i).fst, h.pair.fst⟩

theorem snd {f : Twins (E × F)} (h : X.Pay δ J k f a) :
    X.Pay δ J k (fun i x => (f i x).2) a :=
  ⟨fun i => (h.plus i).snd, h.pair.snd⟩

variable [ModelVectorSpace E E₀]

theorem add (h : X.Pay δ J k f a) (j : X.Pay δ J k g a) :
    X.Pay δ J k (fun i x => f i x + g i x) a :=
  mono ⟨fun i => (h.plus i).add (j.plus i), h.pair.add j.pair⟩ (max_le le_rfl le_rfl)

theorem neg (h : X.Pay δ J k f a) : X.Pay δ J k (fun i x => -f i x) a :=
  ⟨fun i => (h.plus i).neg, h.pair.neg⟩

theorem mul {f g : Twins 𝓡} (h : X.Pay δ J k f a) (j : X.Pay δ J k g b) :
    X.Pay δ J k (fun i x => f i x * g i x) (a * b) :=
  ⟨fun i => (h.plus i).mul (j.plus i), h.pair.mul j.pair⟩

theorem dot {f g : Twins AsymptoticVector3} (h : X.Pay δ J k f a) (j : X.Pay δ J k g b) :
    X.Pay δ J k (fun i x => f i x ⬝ᵥ g i x) (a * b) :=
  ⟨fun i => (h.plus i).dot (j.plus i), h.pair.dot j.pair⟩

theorem entry {f : Twins AsymptoticMatrix3} (h : X.Pay δ J k f a) (r s) :
    X.Pay δ J k (fun i x => f i x r s) a :=
  (h.apply r).apply s

theorem deriv (h : X.Pay δ J k f a) {l} (hl : l < k) {r : Fin 3} (hr : r ≠ 2) :
    X.Pay δ J l (fun i => dirDerivWithin univ (asymptoticUnitVec r) (f i)) (X.D * a) :=
  have e : Fee (X.box k) l (asymptoticUnitVec r) X.D := by
    have hh : Horizontal (asymptoticUnitVec r) := by simp [Horizontal, asymptoticUnitVec, hr.symm]
    obtain ⟨c, hc, u⟩ := hor_scale hh (norm_asymptoticUnitVec _).le (show 0 < X.D by trop)
    exact ⟨by trop, hl.le, fun _ _ _ => ⟨c, hc, Or.inr ⟨hl, X.covers u⟩⟩⟩
  ⟨fun i => (h.plus i).charge e, h.pair.charge X.op.isOpen e⟩

end Pay

/-- Base price. -/
def P (X : Deck) : ℝ := X.D ^ 20

@[trop_rule] theorem base (X : Deck) :
    Trop.Trigger X.P (X.P = X.D ^ 20) := rfl

theorem one_le_P (X : Deck) : 1 ≤ X.P := by trop

/-- Fit the polynomial bookkeeping of Score. -/
def concert (X : Deck) {δ : ℝ} (hδ : 0 ≤ δ) (J : Set AsymptoticVector3)
    (k : ℕ) : Staff Bool AsymptoticVector3 where
  line := {
    has := fun _ m f => X.Pay δ J k f (X.P ^ m)
    raise := fun h n => h.mono (pow_le_pow_right₀ X.one_le_P (Nat.le_add_right _ n))
    add := Pay.add
    neg := Pay.neg
  }
  number hc := (Pay.const hδ _).mono (hc.trans_eq (pow_zero _).symm)
  times := fun h j => (Pay.mul h j).mono (pow_add ..).symm.le
  split := fun h => ⟨Pay.fst h, Pay.snd h⟩
  triple_iff := ⟨Pay.apply, Pay.triple⟩

theorem Pay.plays {X : Deck} {δ J k}
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [ModelVectorSpace E E₀]
    {f : Twins E} (h : X.Pay δ J k f X.P) :
    (X.concert h.pair.nonneg J k).Has .coef 1 f :=
  h.mono (pow_one _).symm.le

/-!
## Vertical on the mast
-/

variable {X : Deck} {δ : ℝ} {s : Bool → Shot}

/-- Full horizontal jets cover all grades. -/
theorem mast_gives (k) : X.mast.Gives (X.box k) :=
  ⟨.rfl, .rfl, fun _ _ h => Or.inl (X.sub h), Or.inr (Or.inr fun _ _ h => Or.inl h)⟩

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

theorem plain {k p} {f : AsymptoticVector3 → E} (h : Tab (X.box k) f p) :
    PlusTab (X.box k) ∅ X.jump f p :=
  .of_thin X.op.isOpen h fun _ _ _ h => h.elim

theorem mast_plus {f : AsymptoticVector3 → E} (h : Tab X.mast f X.D) (k) :
    PlusTab (X.box k) X.A X.jump f X.P := by
  have e : Fee (X.mast.window X.A) 0 X.jump (X.D / X.H) := by
    refine ⟨by trop, le_rfl, fun _ _ hx => ?_⟩
    obtain ⟨c, hc, u⟩ := X.raise hx.2
    exact ⟨c, by rw [inv_div, hc], Or.inl u⟩
  exact ⟨X.op.isOpen, (h.restrict (mast_gives k)).mono (by trop),
    (((h.window X.A).charge X.op.isOpen e).restrict
      ((mast_gives k).window .rfl)).mono (by trop)⟩

theorem mast_pay {f : Twins E} (h : ∀ i, Tab X.mast (f i) X.D)
    (hδ : 0 ≤ δ) (d : Tab X.mast (f true - f false) (δ * X.D)) (k) :
    X.Pay δ X.A k f X.P :=
  ⟨fun i => mast_plus (h i) _, (mast_plus (h _) _).tab, (mast_plus (h _) _).tab,
    (d.restrict (mast_gives k)).mono (by trop [hδ]), hδ⟩

end

/-!
## Pricing data
-/

/-- Chart data for kernel pricing through every grade. Nontrivial
comparison if `δ ≠ 1`; vertical recovery in `A`. -/
structure Air (X : Deck) (s : Bool → Shot) (δ : ℝ) : Prop where
  seed (i) : X.Seed (s i)
  rise : X.Dense ∨ X.A = ∅
  pos : 0 < δ
  step : δ ≠ 1 → X.Dense ∧ δ < 1 ∧
    StepTogether X.Ω X.wide (s false).Y (s true).Y X.H⁻¹ (δ ^ 2)
  close : Tab X.mast (geom (s true) - geom (s false)) (δ * X.D)

theorem Seed.air {q} (h : X.Seed q) (d : X.Dense ∨ X.A = ∅) :
    X.Air (fun _ => q) 1 :=
  ⟨fun _ => h, d, one_pos, fun e => (e rfl).elim,
    (h.tab.sub h.tab).mono (by rw [one_mul, max_self])⟩

namespace Air
variable (a : X.Air s δ)
include a

theorem follow (e : δ ≠ 1) : X.Dense ∧ X.Follow (s false) (s true) δ :=
  let ⟨d, l, h⟩ := a.step e
  ⟨d, a.pos, l, a.close.fst, h⟩

theorem pay (k) : X.Pay δ X.A k (fun i => geom (s i)) X.P :=
  mast_pay (fun i => (a.seed i).tab) a.pos.le a.close k

theorem lamp (k) : X.Pay δ X.A k (fun i x => (s i x).L) X.P :=
  (a.pay k).snd.fst

theorem density (k) : X.Pay δ X.A k (fun i => (s i).density) X.P :=
  (a.pay k).snd.snd.fst

theorem inverse (k) : X.Pay δ X.A k (fun i => (s i).density⁻¹) X.P :=
  (a.pay k).snd.snd.snd

end Air

/-!
## Wind
-/

/-- A mode of kernel use:
multiply incoming payload by `w`, get a factor G on the way out.
Pay with input supported in `zone` and vertical derivative on J;
recover vertical derivative on L.

Two instances in Storm:
* `still`: J empty, L = A. No mask.
* `blow`: J = A, L empty. Mask of primitive cost r; G = H⋅r. -/
structure Wind (X : Deck) (δ : ℝ) where
  J : Set AsymptoticVector3
  L : Set AsymptoticVector3
  zone : Set AsymptoticVector3
  w : AsymptoticVector3 → 𝓡
  G : ℝ
  left : J ⊆ X.A
  right : L ⊆ X.A
  closed : IsClosed zone
  reg : RegularOn w X.Ω
  quiet : ∀ r : Fin 3, r ≠ 2 → EqOn (dirDerivWithin univ (asymptoticUnitVec r) w) 0 X.Ω
  nonneg : 0 ≤ G
  pay {s : Bool → Shot} (a : X.Air s δ) (b : Edge) {k : ℕ} {f : Twins 𝓡} {p : ℝ}
    (h : X.Pay δ J k f p) (hc : ∀ i, Tucked X.Ω (f i)) (hi : ∀ i, Inside X.Ω zone (f i)) :
      X.Pay δ L (k + (b.j + 1)) (fun i => twist X.Ω (s i) b (w * f i)) (G * (X.D ^ 8 * p))

/-!
## Anchor clouds
-/

/-- Parameters of a cloud. -/
structure Drift (X : Deck) (δ : ℝ) where
  J : Set AsymptoticVector3
  K : Set AsymptoticVector3
  w : AsymptoticVector3 → 𝓡
  z : Twins 𝓡
  j : ℕ
  sub : J ⊆ X.A
  mask : RegularOn w X.Ω
  quiet : ∀ r : Fin 3, r ≠ 2 → EqOn (dirDerivWithin univ (asymptoticUnitVec r) w) 0 X.Ω
  closed : IsClosed K
  anchor : ∀ k, X.Pay δ J k z X.P

/-- Fields with an additional free parameter. -/
abbrev Horizon (E : Type) := Bool → 𝓡 → AsymptoticVector3 → E

/-- A field with one anchor factor and an optional mask. -/
def puff (w : AsymptoticVector3 → 𝓡) (z : Twins 𝓡) (d : ℕ) (f : Twins 𝓡) : Horizon 𝓡 :=
  fun i a x => (a - z i x) ^ d * (w x * f i x)

namespace Drift

/-- Cloud of grade `k` and order `j`: a sum of terms
`(a - z)^d w f`, with `d ≤ j`, `f` inside `K`, of grade `k - d`.
Here `a` is a free scalar (anchor); `w` is some common mask.

Used with `j ≤ k`. The grade spent on each individual anchor factor
is recovered if a horizontal derivative hits this factor. It is
also recovered if the factor goes into a kernel, creating a commutation. -/
inductive Cloud (l : X.Drift δ) (k : ℕ) (p : ℝ) : Horizon 𝓡 → Prop
  | atom {d f} (hd : d ≤ l.j) (h : X.Pay δ l.J (k - d) f p) (hi : ∀ i, Inside X.Ω l.K (f i)) :
      Cloud l k p (puff l.w l.z d f)
  | add {f g} : Cloud l k p f → Cloud l k p g →
      Cloud l k p (fun i a x => f i a x + g i a x)
  | congr {f g : Horizon 𝓡} : Cloud l k p f →
      (∀ i a, EqOn (g i a) (f i a) X.Ω) → Cloud l k p g

namespace Cloud

variable {l : X.Drift δ} {k : ℕ} {p q : ℝ} {f : Horizon 𝓡}

theorem nonneg (h : l.Cloud k p f) : 0 ≤ p := by
  induction h with
  | atom _ h => exact h.nonneg
  | add _ _ a _ | congr _ _ a => exact a

theorem mono (h : l.Cloud k p f) (hp : p ≤ q) :
    l.Cloud k q f := by
  induction h with
  | atom d h s => exact atom d (h.mono hp) s
  | add _ _ a b => exact a.add b
  | congr _ e a => exact a.congr e

theorem inside (h : l.Cloud k p f) (i a) : Inside X.Ω l.K (f i a) := by
  induction h with
  | @atom d _ _ _ hi => exact ((hi i).smul l.w).smul (fun x => (a - l.z i x) ^ d)
  | add _ _ l r => exact l.add r
  | congr _ e l => exact l.congr (e i a)

theorem reg (h : l.Cloud k p f) (i a) : RegularOn (f i a) X.Ω := by
  induction h with
  | atom _ h =>
    exact (((RegularOn.const _).sub ((l.anchor 0).reg i)).pow _).mul (l.mask.mul (h.reg i))
  | add _ _ c d => exact c.add d
  | congr _ e c => exact c.congr (e i a)

theorem scale {g : Twins 𝓡} (h : l.Cloud k p f) (hg : X.Pay δ l.J k g q) :
    l.Cloud k (q * p) (fun i a x => g i x * f i a x) := by
  induction h with
  | atom hd h hi =>
    refine (atom hd ((hg.level (Nat.sub_le ..)).mul h) (fun i => (hi i).smul (g i))).congr ?_
    intro i a x _
    unfold puff
    ring
  | add _ _ c d =>
    exact (c.add d).congr fun _ _ _ _ => mul_add ..
  | congr _ e c =>
    exact c.congr fun i a _ hx => congrArg (_ * ·) (e i a hx)

theorem mul {g : Twins 𝓡} (h : l.Cloud k p f) (hg : X.Pay δ l.J k g q) :
    l.Cloud k (q * p) (fun i a x => f i a x * g i x) :=
  (h.scale hg).congr fun _ _ _ _ => mul_comm ..

theorem number (h : l.Cloud k p f) {c : 𝓡} (hc : ‖c‖ ≤ 1) :
    l.Cloud k p (fun i a x => c * f i a x) :=
  (h.scale ((Pay.const (l.anchor k).pair.nonneg c).mono hc)).mono (one_mul _).le

theorem neg (h : l.Cloud k p f) :
    l.Cloud k p (fun i a x => -f i a x) := by
  simpa using h.number (c := -1) (by simp)

theorem sum {d : ℕ} {f : Fin (d + 1) → Horizon 𝓡}
    (h : ∀ r, l.Cloud k p (f r)) :
    l.Cloud k p (fun i a x => ∑ r, f r i a x) := by
  induction d with
  | zero => simpa using h 0
  | succ d ih =>
    exact ((h 0).add (ih fun r => h r.succ)).congr fun _ _ _ _ => Fin.sum_univ_succ _

theorem sum3 {f : Horizon AsymptoticVector3}
    (h : ∀ r, l.Cloud k p (fun i a x => f i a x r)) :
    l.Cloud k p (fun i a x => ∑ r, f i a x r) :=
  sum h

/-- Land at the diagonal anchor; kill positive-degree terms. -/
theorem land (h : l.Cloud k p f) (hw : l.w = 1) :
    X.Pay δ l.J k (fun i x => f i (l.z i x) x) p := by
  induction h with
  | @atom d _ _ h =>
    cases d with
    | zero => simpa [puff, hw]
    | succ d =>
      simp only [puff, sub_self, pow_succ, mul_zero, zero_mul]
      exact (Pay.const h.pair.nonneg _).mono (by simpa using h.nonneg)
  | add _ _ c d => exact c.add d
  | congr _ e c => exact c.congr fun i _ hx => e i _ hx

/-- One horizontal derivative. If this hits an anchor factor,
the payload needs the grade it already had and no more. -/
theorem deriv (h : l.Cloud (k + 1) p f)
    (hk : l.j ≤ k) {r : Fin 3} (hr : r ≠ 2) :
    l.Cloud k (X.D * X.P * p)
      (fun i a => dirDerivWithin univ (asymptoticUnitVec r) (f i a)) := by
  induction h with
  | congr _ e c =>
    exact c.congr fun i a _ hx =>
      dirDerivWithin_congr_near ((e i a).eventuallyEq_of_mem (X.op.isOpen.mem_nhds hx)) _
  | add h g c d =>
    exact (c.add d).congr fun i a _ hx =>
      let n := X.op.isOpen.mem_nhds hx
      ((h.reg i a).regAt n).cdr.dirDerivWithin_add ((g.reg i a).regAt n).cdr _
  | @atom d _ hd h hi =>
    have hz := l.anchor (k + 1)
    refine congr (add
      (((atom (d := d - 1) (by omega) (h.level (by omega)) hi).scale
        (hz.deriv (Nat.lt_succ_self k) hr)).neg.number
        (IsUltrametricDist.norm_natCast_le_one _ d))
      ((atom hd (h.deriv (by omega) hr)
        (fun i => (hi i).cd X.op.isOpen l.closed _)).mono (by trop [h.nonneg]))) ?_
    intro i a x hx
    have n := X.op.isOpen.mem_nhds hx
    have z' := (hz.reg i).regAt n
    have b := (RegularAt.const a).sub z'
    have c := l.mask.regAt n
    have g := (h.reg i).regAt n
    unfold puff
    rw [(b.pow d).cdr.dirDerivWithin_mul (c.mul g).cdr, b.cdr.dirDerivWithin_pow,
        (RegularAt.const a).cdr.dirDerivWithin_sub z'.cdr,
          dirDerivWithin_const, c.cdr.dirDerivWithin_mul g.cdr,
        l.quiet r hr hx, Pi.zero_apply]
    ring

end Cloud
end Drift

/-!
## Before and after the kernel
-/

/-- Compact set for inputs. -/
structure Pocket (X : Deck) where
  K : Set AsymptoticVector3
  small : KSet K
  sub : K ⊆ X.Ω

theorem Pocket.tucked {E : Type} [Zero E] (c : X.Pocket) {f : AsymptoticVector3 → E}
    (h : Inside X.Ω c.K f) : Tucked X.Ω f :=
  ⟨_, c.small, c.sub, h⟩

theorem Pocket.tucked_inter {E : Type} [Zero E] (c : X.Pocket) {S} {f : AsymptoticVector3 → E}
    (h : Inside X.Ω (S ∩ c.K) f) : Tucked X.Ω f :=
  c.tucked (h.mono inter_subset_right)

def Axis.z (b : Axis) (s : Bool → Shot) : Twins 𝓡 :=
  fun i x => b.n ⬝ᵥ (s i).Y x

namespace Air
variable (a : X.Air s δ) (u : X.Wind δ) (b : Axis)
include a

theorem anchor (k) : X.Pay δ X.A k (b.z s) X.P :=
  (((Pay.const a.pos.le _).mono b.unit).dot (a.pay k).fst).mono (one_mul _).le

/-- Cloud parameters going into a kernel. -/
def pre (c : X.Pocket) : X.Drift δ :=
  ⟨u.J, u.zone ∩ c.K, u.w, b.z s, b.j, u.left, u.reg, u.quiet,
    u.closed.inter c.small.isClosed, fun k => (a.anchor b k).window u.left⟩

/-- Cloud parameters after passing through. -/
def post : X.Drift δ :=
  ⟨u.L, univ, 1, b.z s, b.j, u.right, .const 1, fun _ _ _ _ => dirDerivWithin_const _ _,
    isClosed_univ, fun k => (a.anchor b k).window u.right⟩

end Air
end Kernel.Deck
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
