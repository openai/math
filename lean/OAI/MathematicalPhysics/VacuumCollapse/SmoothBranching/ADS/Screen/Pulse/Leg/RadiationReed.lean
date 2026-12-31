module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg.RadiationStereo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# WKB jet accounting

Price calculus for long-leg compact residual estimates.
Split the jet into slow, mid and principal parts, with explicit
compact weights.

Notation at the evaluation point:
* `x`: radius angle; `S = sin x`; `Z = cos x`; `b = S Z`
* `N`: packet scale; `L = N b`, large.
* `p = dφ`, `dp = Z ddφ`; fast variable `τ = N φ`
* `F = S/Z`: weight on compact field. `b²/N`: weight on residual.

The normalized equation on the field is
`J = (S²/L) dS(Y)`
with `dS` the Raw compact linearization,
`Y` the variation jet (in Raw units, multiplied through by F).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

section

open ZoomCalc Ext WAction
open Echo.Rays (Dir)
open scoped Matrix

variable [Zoom]

local notation "V" => KV 4
local notation "M" => KMat 4 4
abbrev Jet := Raw.MJ (Fin 4) K
abbrev State := Raw.State (Fin 4) K

/-! ## Algebra -/

/-- Jet coefficient of `(N Z)²`. -/
def principal (p : V) (y : M) : Jet :=
  (0, 0, fun i j => (p i * p j) • y)

/-- Jet coefficient of `N Z`. -/
def mid (p : V) (dp : Fin 4 → V) (y : M) (dy : Fin 4 → M) : Jet :=
  (0, fun i => p i • y,
    fun i j => dp i j • y + p i • dy j + p j • dy i)

lemma linear (A : State) : IsLinearMap K (Raw.dS A) := Raw.dT_linear ..

structure Metric (A : State) : Prop where
  symm : A.1.1.IsSymm
  inv : A.1.1 * A.2.1 = 1

section
variable {A : State}

lemma Metric.usymm (h : Metric A) : A.2.1.IsSymm := by
  have e := congrArg Matrix.transpose h.inv
  rw [Matrix.transpose_mul, h.symm.eq, Matrix.transpose_one] at e
  calc
    _ = A.2.1ᵀ * (A.1.1 * A.2.1) := by rw [h.inv, mul_one]
    _ = A.2.1 := by rw [← mul_assoc, e, one_mul]

variable [SW.Theory] (h : Metric A) (p : V) {dp : Fin 4 → V} (hd : ∀ i j, dp i j = dp j i)
  {y : M} (hy : y.IsSymm) (dy : Fin 4 → M)

include h hd hy

private lemma expand (t : K) :
    t • Raw.dS A (mid p dp y dy) + t^2 • Raw.dS A (principal p y) =
      (t * A.2.2) • SW.mid A.1.1 A.2.1 A.1.2.1 p dp y dy -
      (t^2 * A.2.2) • EE.symbol A.1.1 A.2.1 p y := by
  let j : Jet := (y,dy,0)
  apply add_left_cancel (a := Raw.dS A j)
  rw [← (linear A).map_smul, ← (linear A).map_smul, ← (linear A).map_add,
    ← (linear A).map_add, ← add_assoc, ← add_sub_assoc]
  rw [Raw.dS_eq _ _ h.usymm, Raw.dS_eq _ _ h.usymm]
  simpa only [j, mid, principal, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    one_smul, smul_zero, add_zero, mul_assoc, mul_smul] using!
    SW.Theory.expanding (-3) A.2.2 h.symm h.inv A.1.2.1 A.1.2.2 p dp hd hy dy 0 1 t

lemma calc_mid :
    Raw.dS A (mid p dp y dy) = A.2.2 • SW.mid A.1.1 A.2.1 A.1.2.1 p dp y dy := by
  have f := expand h p hd hy dy 1
  have g := expand h p hd hy dy (-1)
  simp only [one_pow, neg_sq, one_smul, neg_smul, one_mul, neg_one_mul] at f g
  ext i j
  have f' := Matrix.ext_iff.mpr f i j
  have g' := Matrix.ext_iff.mpr g i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply] at f' g'
  karith [f', g']

omit hd in
lemma calc_principal :
    Raw.dS A (principal p y) = -(A.2.2 • EE.symbol A.1.1 A.2.1 p y) := by
  have he : ∀ i j, (0 : Fin 4 → V) i j = (0 : Fin 4 → V) j i := fun _ _ => rfl
  simpa only [calc_mid h _ he hy, one_pow, one_smul, one_mul, sub_eq_add_neg,
    add_right_inj] using expand h p he hy 0 1

end

/-! ## Jet comparison with weighted derivatives -/

/-- Jet stretch by radial scale. -/
def stretch (s : K) (j : Jet) : Jet := (j.1, s • j.2.1, s^2 • j.2.2)

lemma stretch_one (j) : stretch 1 j = j := by simp [stretch]

lemma stretch_linear (s) : IsLinearMap K (stretch s) := by
  constructor
  · intro _ _; simp [stretch]
  · intro r _; simp [stretch, smul_comm r]

lemma stretch_weight (s r z dz ddz j) :
    stretch s (Raw.weight (r*z) dz ddz j) =
      Raw.weight z (s • dz) ((s^2*r) • ddz) (stretch (s*r) j) := by
  ext <;>
    simp only [stretch, Raw.weight, Pi.smul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  all_goals karith

/-- Distant jets are close with derivative weights. -/
structure Near (e : ℝ) (s : K) (j k : Jet) : Prop where
  val : PA e j.1 k.1
  fst (i) : PA e (s • j.2.1 i) (s • k.2.1 i)
  snd (i j') : PA e (s^2 • j.2.2 i j') (s^2 • k.2.2 i j')

structure Beside (e : ℝ) (s : K) (A B : State) : Prop where
  jet : Near e s A.1 B.1
  inv : PA e A.2.1 B.2.1
  vol : PA e A.2.2 B.2.2

variable {e : ℝ} {s : K} {j k : Jet}

namespace Near

lemma zero : Near e s 0 0 := by
  refine ⟨PA.zero, ?_, ?_⟩ <;> intros <;> simp [PA.zero]

lemma left (h : Near e s j k) : Near e s j j :=
  ⟨.refl h.val.left, fun _ => .refl (h.fst _).left, fun _ _ => .refl (h.snd _ _).left⟩

lemma mono (h : Near e s j k) {e'} (le : e' ≤ e) : Near e' s j k :=
  ⟨h.val.mono le, fun _ => (h.fst _).mono le, fun _ _ => (h.snd _ _).mono le⟩

lemma guard : Near e s j k ↔
    (PA.guard e).jet 0 0 (stretch s j) (stretch s k) :=
  ⟨fun h => ⟨h.val.entry, fun _ => (h.fst _).entry, fun _ _ => (h.snd _ _).entry⟩,
    fun h => ⟨PA.mat h.val, fun _ => PA.mat (h.first _), fun _ _ => PA.mat (h.second _ _)⟩⟩

lemma weight {r z z' : K} {dz dz' : V} {ddz ddz' : M}
    (h : Near e (s*r) j k) (hz : PA e z z')
    (hd : PA e (s • dz) (s • dz')) (hdd : PA e ((s^2*r) • ddz) ((s^2*r) • ddz')) :
    Near e s (Raw.weight (r*z) dz ddz j) (Raw.weight (r*z') dz' ddz' k) := by
  rw [guard, stretch_weight, stretch_weight]
  exact (PA.guard e).weight (q := 0) hz hd.eval hdd.entry (guard.mp h)

/-- The relation tracking derivative fees. -/
def tab (e : ℝ) (hs : Price 0 s) : EE.Rel K K where
  r i x y := PA e (s^i*x) (s^i*y)
  mono h le := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' le
    rw [pow_add, mul_assoc, mul_assoc]
    exact (PA.refl ((hs.pow k).mono (by simp))).mul h
  add h k := by rw [mul_add, mul_add]; exact h.add k
  mul h k := by rw [pow_add, mul_mul_mul_comm, mul_mul_mul_comm (s^_) (s^_)]; exact h.mul k
  neg h := by rw [mul_neg, mul_neg]; exact h.neg
  zero := by rw [mul_zero]; exact PA.zero
  one := by rw [pow_zero, mul_one]; exact PA.one
  half := by rw [pow_zero, one_mul]; exact PA.half

lemma bill (hs : Price 0 s) (h : Near e s j k) : (tab e hs).jet 1 0 j k where
  val := by simpa only [tab, EE.Rel.mat, pow_zero, one_mul] using h.val.entry
  first i := by simpa only [tab, EE.Rel.mat, Nat.zero_add, pow_one] using! (h.fst i).entry
  second i l := (h.snd i l).entry

end Near

variable {A B : State}

namespace Beside

lemma mono (h : Beside e s A B) {e'} (le : e' ≤ e) : Beside e' s A B :=
  ⟨h.jet.mono le, h.inv.mono le, h.vol.mono le⟩

lemma bill (hs : Price 0 s) (h : Beside e s A B) : (Near.tab e hs).state 1 0 A B where
  jet := h.jet.bill hs
  inv := by simpa only [Near.tab, EE.Rel.mat, pow_zero, one_mul] using h.inv.entry
  vol := by simpa only [Near.tab, pow_zero, one_mul] using h.vol

/-- Pay two derivative fees on dS. -/
lemma bound (hs : Price 0 s) (h : Beside e s A B) (g : Near e s j k) :
    PA e (s^2 • Raw.dS A j) (s^2 • Raw.dS B k) :=
  PA.mat ((Near.tab e hs).dT .den (h.bill hs) (g.bill hs))

end Beside

/-! ## Long-leg estimates -/

lemma stretch_mid (p dp y dy) :
    stretch s (mid p dp y dy) = s • mid p (s • dp) y (s • dy) := by
  ext <;>
    simp only [stretch, mid, Prod.smul_fst, Prod.smul_snd, Matrix.zero_apply, mul_zero, Pi.smul_apply,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  karith

lemma price_mid {p p' : V} {dp dp' : Fin 4 → V} {y y' : M} {dy dy' : Fin 4 → M}
    (hs : s ≠ 0) (ps : Price 0 s) (h : Beside e s A B)
    (hp : PA e p p') (hdp : ∀ i, PA e (s • dp i) (s • dp' i)) (hy : PA e y y')
    (hdy : ∀ i, PA e (s • dy i) (s • dy' i)) :
    PA e (s • Raw.dS A (mid p dp y dy)) (s • Raw.dS B (mid p' dp' y' dy')) := by
  have near : Near e s (s⁻¹ • mid p dp y dy) (s⁻¹ • mid p' dp' y' dy') := by
    rw [Near.guard]
    simp only [(stretch_linear _).map_smul, stretch_mid, inv_smul_smul₀ hs]
    exact ⟨PA.zero.entry, fun _ => ((hp.eval _).smul hy).entry,
      fun _ _ => (((((hdp _).eval _).smul hy).add
        ((hp.eval _).smul (hdy _))).add ((hp.eval _).smul (hdy _))).entry⟩
  simpa only [(linear _).map_smul, pow_two, mul_smul, smul_inv_smul₀ hs] using h.bound ps near

/-- The two worlds for the calculation at a point: actual and empty. -/
structure World where
  A : State
  p : V
  dp : Fin 4 → V

/-- Slow compact scaled jets on the field and its τ derivatives. -/
structure Film where
  j : Jet
  d : Jet
  dd : M

instance : Zero Film := ⟨⟨0,0,0⟩⟩

/-- Natural units applied to the compact residual.
`t = NZ`. -/
def residual (s t : K) (A : State) (Y : Jet) : M := (s / t) • Raw.dS A Y

namespace World

def m (w : World) (f : Film) := mid w.p w.dp f.d.1 f.d.2.1

def theta (w : World) (f : Film) (t : K) :=
  f.j + t • w.m f + t^2 • principal w.p f.dd

def J (w : World) (f : Film) (s t : K) := residual s t w.A (w.theta f t)

def M1 (w : World) (f : Film) (s : K) := s • Raw.dS w.A (w.m f)

def sym (w : World) (y : M) := EE.symbol w.A.1.1 w.A.2.1 w.p y

def m2 (w : World) (y : M) := -(w.A.2.2 • w.sym y)

lemma m_zero (w : World) : w.m 0 = 0 := by
  change mid _ _ 0 0 = 0
  exact Prod.ext rfl (Prod.ext (funext fun _ => smul_zero _) (funext fun _ => funext fun _ => by
    simp [mid]))

lemma zero (w : World) : w.M1 0 s = 0 := by
  rw [M1, m_zero, (linear _).map_zero, smul_zero]

lemma m2_smul (w : World) (c : K) (y : M) : w.m2 (c • y) = c • w.m2 y := by
  unfold m2 sym
  rw [(EE.symbol_linear ..).map_smul, smul_neg, smul_comm]

lemma calc_J [SW.Theory] {w : World} (h : Metric w.A) {f : Film} (hf : f.dd.IsSymm)
    (hs : s ≠ 0) {t : K} (ht : t ≠ 0) :
    w.J f s t =
      (s*t)⁻¹ • (s^2 • Raw.dS w.A f.j) + w.M1 f s + (s*t) • w.m2 f.dd := by
  unfold J residual theta M1 m2 sym
  simp only [(linear _).map_add, (linear _).map_smul, calc_principal h _ hf,
    smul_add, smul_smul]
  congr 2
  · congr 1; field_simp
  · congr 1; field_simp
  · field_simp

end World

/-- Worlds are close, and `t` is large enough. -/
structure Twin (e : ℝ) (s t : K) (w w' : World) : Prop where
  nonneg : 0 ≤ e
  sn : s ≠ 0
  price : Price 0 s
  tz : t ≠ 0
  large : Price e (s*t)⁻¹
  metric : Metric w.A
  field : Beside e s w.A w'.A
  mom : PA e w.p w'.p
  dp (i) : PA e (s • w.dp i) (s • w'.dp i)

/-- Slow jets close except possibly on the second τ derivative. -/
structure Pair (e : ℝ) (s : K) (f f' : Film) : Prop where
  symm : f.dd.IsSymm
  base : Near e s f.j f'.j
  slow : Near e s f.d f'.d

namespace Twin

variable {t : K} {w w' : World} (h : Twin e s t w w') {f f' : Film} (hf : Pair e s f f')
include h

lemma m2 {y} (hy : Price 0 y) : PA e (w.m2 y) (w'.m2 y) :=
  (h.field.vol.smul
    (h.field.jet.val.symbol h.field.inv h.mom (.refl hy))).neg

variable [SW.Theory]

include hf in
lemma punch {r} (htop : PA e ((s*t) • w.m2 f.dd) r) :
    PA e (w.J f s t) (w'.M1 f' s + r) := by
  rw [World.calc_J h.metric hf.symm h.sn h.tz]
  refine PA.add ?_ htop
  have z := PA.tiny h.nonneg
    ((h.large.smul (h.field.bound h.price hf.base).left).mono (add_zero _).ge)
  rw [← zero_add (w'.M1 _ _)]
  exact z.add (price_mid h.sn h.price h.field h.mom h.dp hf.slow.val hf.slow.fst)

/-- Small correction: small enough that only the principal term matters. -/
lemma minor (hf : Pair e s f 0) (hy : Price 0 ((s*t) • f.dd)) :
    PA e (w.J f s t) (w'.m2 ((s*t) • f.dd)) := by
  have z := h.m2 hy
  rw [World.m2_smul] at z
  simpa only [World.zero, zero_add] using h.punch hf z

include hf in
/-- Main wave: choose the polarization in the null kernel for a *front* geometry.
This must agree with actual geometry to high precision, to absorb the large
principal factor. -/
lemma major {r} (hr : ExactPrice r (s*t)) {G U y : M}
    (hg : SW.Setup G U w.p time)
    (null : Price (e-r) (SW.sq U w.p))
    (Gfee : PA (e-r) w.A.1.1 G)
    (Ufee : PA (e-r) w.A.2.1 U)
    (hy : Price 0 y)
    (lift : f.dd = SW.virtualTop G w.p time y) :
    PA e (w.J f s t) (w'.M1 f' s) := by
  have HP : PA (e-r) w.p w.p := .refl h.mom.left
  have DY : Price 0 f.dd := by
    rw [lift]
    exact (Gfee.virtualTop HP (.refl price_time) (.refl hy)).right
  have S₀ : Price (e-r) (EE.symbol G U w.p f.dd) := by
    rw [lift, SW.Theory.symbol_virtualTop hg]
    exact (null.smul (HP.test (.refl price_time) (.refl hy)).left).mono (add_zero _).ge
  have S₁ : Price (e-r) (w.sym f.dd) := by
    simpa using! (Gfee.symbol Ufee HP (.refl DY)).diff.add S₀
  rw [← add_zero (w'.M1 _ _)]
  refine h.punch hf (PA.tiny h.nonneg ?_)
  exact (hr.price.smul (h.field.vol.left.smul S₁).neg).mono (by simp)

end Twin

variable (σ : Dir) (x : K) (n : KS2)

/-- Empty world geometry through first derivatives. -/
structure Stereo (w : World) : Prop where
  live : Live x
  g : w.A.1.1 = g x
  dg : w.A.1.2.1 = dg x n
  u : w.A.2.1 = u x
  vol : w.A.2.2 = a x^3
  mom : w.p = p σ x n
  dp : w.dp = dp σ x n

lemma dp_symm (i j) : dp σ x n i j = dp σ x n j i := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [dp, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, ktx_zero, ktx_succ]
  rename_i i j
  simp only [eq_comm (a:=i) (b:=j)]
  karith

/-- Transport inputs. -/
structure Tune (f : Film) (B' : KMat 3 3) : Prop where
  tt : SW.TT (u x) (p σ x n) time f.d.1
  symm (i) : (f.d.2.1 i).IsSymm
  stays : SW.stays (u x) (dg x n) (p σ x n) (dp σ x n) f.d.1 f.d.2.1
  radial : Radial σ x n f.d.1 f.d.2.1 B'

def action (σ : Dir) (x : K) := 2 * σ.val * b x * a x

namespace Stereo

variable {σ x n} {w : World} (h : Stereo σ x n w) {f : Film}
include h

lemma metric : Metric w.A :=
  ⟨by rw [h.g]; exact symm_g _, by rw [h.g,h.u]; exact gu h.live.aa⟩

lemma transport [SW.Theory] {B' C} (ht : Tune σ x n f B') (hc : Free n C) :
    EE.pair (shore C) (w.M1 f (K.sin x)) = EE.pair C (action σ x • B') := by
  unfold World.M1 World.m
  rw [h.mom, h.dp, calc_mid h.metric _ (dp_symm σ x n) ht.tt.slice.1, h.g, h.u, h.dg, h.vol,
    ← mul_smul]
  exact mid_pair h.live ht.tt ht.symm ht.stays ht.radial hc

/-- Sign and normalization for principal correction. -/
lemma minor_input (y : M) :
    w.m2 ((-(a x^3)⁻¹) • y) = EE.symbol (Leg.g x) (Leg.u x) (p σ x n) y := by
  rw [World.m2_smul, World.m2, World.sym, h.g, h.u, h.vol, h.mom, smul_neg, neg_smul,
    neg_neg, inv_smul_smul₀ (pow_ne_zero _ h.live.aa)]

end Stereo

end

section

open ZoomCalc Ext WAction Filter
open scoped Matrix

variable [Zoom]

local notation "V" => KV 4
local notation "M" => KMat 4 4

/-! ## Oscillation calculus -/

def dir (i : Fin 4) : V := Pi.single i 1

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A]

def D (i : Fin 4) (f : V → A) (x : V) := difZ f x (dir i)

def fast (f : K → V → A) (t : K) (x : V) := difZ (f · x) t 1

variable [Arcs A] [Cart A]

lemma fast_leaf (f : K → V → A) (t x) :
    difZ (Function.uncurry f) (t, x) (1,0) = fast f t x := by
  unfold fast
  apply difZ_congr_line
  exact .of_forall fun _ => by simp

lemma D_leaf (f : K → V → A) (t x i) :
    difZ (Function.uncurry f) (t, x) (0,dir i) = D i (f t) x := by
  unfold D
  apply difZ_congr_line
  exact .of_forall fun _ => by simp

variable [ArcTheory]

lemma fast_hol {f : K → V → A} {t x} (hf : HolAt (Function.uncurry f) (t,x)) :
    HolAt (Function.uncurry (fast f)) (t,x) := by
  have eq : Function.uncurry (fast f) =
      fun y => difZ (Function.uncurry f) y (1,0) := funext fun _ => (fast_leaf ..).symm
  exact eq.symm ▸ hf.holAt_difZ_const _

lemma slow_hol {f : K → V → A} {t x} (hf : HolAt (Function.uncurry f) (t,x)) (i) :
    HolAt (Function.uncurry (fun u => D i (f u))) (t,x) := by
  have eq : Function.uncurry (fun u => D i (f u)) =
      fun y => difZ (Function.uncurry f) y (0,dir i) := funext fun _ => (D_leaf ..).symm
  exact eq.symm ▸ hf.holAt_difZ_const _

lemma commute {f : K → V → A} {t x} (hf : HolAt (Function.uncurry f) (t,x)) (i) :
    fast (fun u => D i (f u)) t x = D i (fast f t) x := by
  rw [← fast_leaf, ← D_leaf]
  refine Eq.trans ?_ ((hf.difZ_comm (1,0) (0,dir i)).trans ?_)
  · exact difZ_congr (.of_forall fun _ => (D_leaf ..).symm) _
  · exact difZ_congr (.of_forall fun _ => fast_leaf ..) _

variable {x : V} {φ : V → K} (h : HolAt φ x) {f : K → V → A}
  (hf : HolAt (Function.uncurry f) (φ x, x))
include h hf

lemma osc_one (i) :
    D i (fun y => f (φ y) y) x = D i (f (φ x)) x + D i φ x • fast f (φ x) x := by
  have e := (((h.hasDifZ (dir i)).pair HasDifZ.id).comp hf).difZ
  change D i _ _ = difZ _ _ (D i φ x, _) at e
  refine e.trans ?_
  rw [show (D i φ x, dir i) = (0, dir i) + D i φ x • ((1,0) : K × V) by ext <;> simp,
    hf.difZ_dir_add, hf.difZ_dir_smul, D_leaf, fast_leaf]

lemma osc_two (i j) :
    D i (D j (fun y => f (φ y) y)) x =
      (D i (D j (f (φ x))) x + D i φ x • D j (fast f (φ x)) x) +
      (D i (D j φ) x • fast f (φ x) x +
        D j φ x • (D i (fast f (φ x)) x + D i φ x • fast (fast f) (φ x) x)) := by
  have hp := h.pair .id
  have hs := slow_hol hf j
  have ht := fast_hol hf
  have a : HolAt (fun y => D j (f (φ y)) y) x := hs.comp (f := fun y => (φ y,y)) hp
  have b : HolAt (D j φ) x := h.holAt_difZ_const _
  have c : HolAt (fun y => fast f (φ y) y) x := ht.comp (f := fun y => (φ y,y)) hp
  have e := a.difZ_add (b.smul c) (dir i)
  refine Eq.trans (difZ_congr ?_ _) (e.trans ?_)
  · exact (h.eventually.and (hp.contAtZ.tendsto.eventually hf.eventually)).mono fun y hy =>
      osc_one hy.1 hy.2 j
  rw [b.difZ_smul c]
  have ds := osc_one h hs i
  rw [commute hf] at ds
  rw [← ds, ← osc_one h ht i]
  rfl

end

/-! ### Film of an amplitude -/

def raw (f : V → M) (x : V) : Jet :=
  (f x, fun i => D i f x, fun i j => D i (D j f) x)

def grad (f : V → K) (x : V) : V := fun i => D i f x

def hess (f : V → K) (x : V) : M := Matrix.of fun i j => D i (D j f) x

def weighted (z : V → K) (f : V → M) (x : V) : Jet :=
  Raw.weight (z x) (grad z x) (hess z x) (raw f x)

/-- Compact amplitude `f`, weight `F` frozen at point x. -/
def record (z : V → K) (f : K → V → M) (F t : K) (x : V) : Film :=
  ⟨F • weighted z (f t) x, F • weighted z (fast f t) x,
    F • fast (fast f) t x⟩

variable [ArcTheory]

lemma wave {x : V} {φ : V → K} (h : HolAt φ x) {f : K → V → M}
    (hf : HolAt (Function.uncurry f) (φ x, x))
    {z : V → K} {N : K} {w : World}
    (hp : ∀ i, D i φ x = N * w.p i)
    (hdp : ∀ i j, z x * D i (D j φ) x = N * w.dp i j)
    (F : K) :
    F • weighted z (fun y => f (φ y) y) x =
      w.theta (record z f F (φ x) x) (N * z x) := by
  ext <;>
    simp only [World.theta, World.m, record, principal, mid, weighted, raw, Raw.weight,
      osc_two h hf, osc_one h hf, hp,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Pi.smul_apply, Pi.zero_apply, Pi.add_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
  · karith
  · karith
  rename_i i j k l
  linear_combination (F * z x * fast f (φ x) x k l) * hdp i j

lemma entry {f : V → M} {x} (hf : HolAt f x) (i j v) :
    difZ (fun y => f y i j) x v = difZ f x v i j :=
  hf.difZ_linear ⟨⟨(fun m => m i j),fun _ _ => rfl⟩,fun _ _ => rfl⟩ _

lemma dm {f : V → M} {x} (hf : HolAt f x) (i) : EE.Spot.dm f x i = D i f x :=
  Matrix.ext fun _ _ => entry hf _ _ _

lemma jet_def {f : V → M} {x} (hf : HolAt f x) : jet f x = raw f x := by
  refine Prod.ext rfl (Prod.ext (funext fun _ => dm hf _) (funext fun i => funext fun j => ?_))
  refine Matrix.ext fun k l => ?_
  have eq : (fun y => EE.Spot.dm f y j k l) =ᶠ[nhdsZ x] (fun y => D j f y k l) :=
    hf.eventually.mono fun _ hy => by dsimp only; rw [dm hy]
  have g : HolAt (D j f) x := hf.holAt_difZ_const _
  exact (difZ_congr eq (dir i)).trans (entry g _ _ _)

lemma wjet_def (z) {f : V → M} {x} (hf : HolAt f x) :
    wjet z f x = weighted z f x := by
  rw [wjet, jet_def hf]; rfl

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {x : V} {f g : V → A}

lemma D_hol (h : HolAt f x) (i) : HolAt (D i f) x :=
  h.holAt_difZ_const _

omit [ArcTheory] in
lemma D_congr (eq : f =ᶠ[nhdsZ x] g) (i) : D i f x = D i g x :=
  difZ_congr eq _

omit [ArcTheory] in
lemma D_congr_loc (eq : f =ᶠ[nhdsZ x] g) (i) : D i f =ᶠ[nhdsZ x] D i g :=
  (eventually_eventually_nhdsZ eq).mono fun _ e => D_congr e i

lemma D_sub (hf : HolAt f x) (hg : HolAt g x) (i) :
    D i (f-g) x = D i f x - D i g x :=
  hf.difZ_sub hg _

lemma DD_sub (hf : HolAt f x) (hg : HolAt g x) (i j) :
    D i (D j (f-g)) x = D i (D j f) x - D i (D j g) x :=
  Eq.trans (D_congr ((hf.eventually.and hg.eventually).mono fun _ h =>
    D_sub h.1 h.2 j) i) (D_sub (D_hol hf _) (D_hol hg _) _)

lemma D_cmul (hf : HolAt f x) (c : K) (i) :
    D i (c • f) x = c • D i f x :=
  hf.difZ_const_smul c _

lemma DD_cmul (hf : HolAt f x) (c : K) (i j) :
    D i (D j (c • f)) x = c • D i (D j f) x :=
  Eq.trans (D_congr (hf.eventually.mono fun _ h => D_cmul h c j) i)
    (D_cmul (D_hol hf _) _ _)

end

section

variable {x : V} {f g : V → M}

omit [ArcTheory] in
lemma raw_congr (eq : f =ᶠ[nhdsZ x] g) : raw f x = raw g x :=
  Prod.ext (eq_of_eventuallyEq_nhdsZ eq)
    (Prod.ext (funext fun _ => D_congr eq _)
      (funext fun _ => funext fun _ => D_congr (D_congr_loc eq _) _))

omit [ArcTheory] in
lemma weighted_congr (z) (eq : f =ᶠ[nhdsZ x] g) : weighted z f x = weighted z g x :=
  congrArg _ (raw_congr eq)

lemma raw_sub (hf : HolAt f x) (hg : HolAt g x) :
    raw (f-g) x = raw f x - raw g x :=
  Prod.ext rfl (Prod.ext (funext (D_sub hf hg)) (funext fun _ => funext (DD_sub hf hg _)))

lemma raw_cmul (hf : HolAt f x) (c : K) : raw (c • f) x = c • raw f x :=
  Prod.ext rfl (Prod.ext (funext (D_cmul hf c)) (funext fun _ => funext (DD_cmul hf c _)))

lemma raw_zero : raw 0 x = 0 := by
  have z : HolAt (0 : V → M) x := .const _
  simpa using raw_sub z z

lemma weighted_cmul (z) (hf : HolAt f x) (c : K) :
    weighted z (c • f) x = c • weighted z f x := by
  rw [weighted, raw_cmul hf, (Raw.weight_linear ..).map_smul]; rfl

lemma weighted_zero (z) : weighted z 0 x = 0 := by
  rw [weighted, raw_zero, (Raw.weight_linear ..).map_zero]

end

end

section

open ZoomCalc Ext WAction
open scoped Matrix

/-! ## Schwarz bookkeeping -/

variable [Zoom]

local notation "V" => KV 4
local notation "M" => KMat 4 4

/-- Single price and width. -/
structure Lens {A B : Type} [Sub A] [Prices A] [Arcs A] [Prices B] [Arcs B]
    (r p : ℝ) (x : A) (f : A → B) : Prop where
  hol : Hol f (disc r x)
  bound (y) : y ∈ disc r x → Price p (f y)

variable {p q r s e : ℝ}

lemma price_dir (i) : Price 0 (dir i) := by
  intro j
  rw [dir, Pi.single_apply]
  split
  · exact .one
  · exact .zero

namespace Lens

section
variable {A B : Type} [AddCommGroup A] [Prices A] [Arcs A]
  [Prices B] [Arcs B] {x : A} {f g : A → B}

lemma germ (h : Lens r p x f) : HolAt f x :=
  ⟨_, h.hol⟩

lemma price [PriceGroup A] (h : Lens r p x f) : Price p (f x) :=
  h.bound _ mem_disc_self

lemma mono (h : Lens r p x f) (le : q ≤ p) : Lens r q x f :=
  ⟨h.hol, fun _ hy => (h.bound _ hy).mono le⟩

lemma narrow (h : Lens r p x f) (le : r ≤ s) : Lens s p x f :=
  ⟨h.hol.mono (disc_anti le), fun _ hy => h.bound _ (disc_anti le hy)⟩
end

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

variable [ArcTheory]

lemma dif {x : A} {f : A → B} (h : Lens r p x f) {v} (hv : Price q v) :
    Lens r (p+q-r) x (fun y => difZ f y v) :=
  ⟨h.hol.hol_difZ_const (.disc _ _) _, fun _ hy => h.hol.price_difZ_disc h.bound hy hv⟩

variable {x : V} {w : K}

lemma D {f : V → B} (h : Lens r p x f) (i) : Lens r (p-r) x (D i f) :=
  (h.dif (price_dir i)).mono (by simp)

lemma grad {f : V → K} (h : Lens r p x f) : Price (p-r) (grad f x) :=
  fun i => (h.D i).price

lemma hess {f : V → K} (h : Lens r p x f) : Price (p-r-r) (hess f x) :=
  fun i j => ((h.D j).D i).price

variable {f g : V → M}

lemma tiny (h : Lens r p x f) (hw : Price s w)
    (he : 0 ≤ e) (hp : e ≤ p) (hp' : e ≤ p + 2*(s-r)) :
    Near e w (raw f x) 0 where
  val := PA.tiny he (h.price.mono hp)
  fst i := by
    change PA _ _ (_ • 0)
    rw [smul_zero]
    exact PA.tiny he ((hw.smul (h.D i).price).mono (by linarith))

  snd i j := by
    change PA _ _ (_ • 0)
    rw [smul_zero]
    exact PA.tiny he (((hw.pow 2).smul ((h.D j).D i).price).mono (by push_cast; linarith))

lemma near (h : Lens r p x f) (hw : Price s w) (hp : 0 ≤ p) (hp' : 0 ≤ p + 2*(s-r)) :
    Near e w (raw f x) (raw f x) :=
  let t := h.tiny hw le_rfl hp hp'
  ⟨.refl t.val.left, fun _ => .refl (t.fst _).left, fun _ _ => .refl (t.snd _ _).left⟩

lemma compare (h : Lens r p x (f-g)) (hg : HolAt g x) (ref : Near e w (raw g x) (raw g x))
    (hw : Price s w) (he : 0 ≤ e) (hp : e ≤ p) (hp' : e ≤ p + 2*(s-r)) :
    Near e w (raw f x) (raw g x) := by
  have hf : HolAt f x := by
    have : HolAt (f-g+g) x := h.germ.add hg
    rwa [sub_add_cancel] at this
  have t := h.tiny hw he hp hp'
  rw [raw_sub hf hg] at t
  refine ⟨PA.mkRight he ref.val.right t.val.small,
    fun i => PA.mkRight he (ref.fst i).right ?_,
    fun i j => PA.mkRight he (ref.snd i j).right ?_⟩
  · simpa only [Prod.snd_sub, Prod.fst_sub, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply,
      smul_zero, sub_zero, Pi.sub_apply, smul_sub] using (t.fst i).diff
  · simpa only [Prod.snd_sub, Prod.snd_zero, Pi.zero_apply, smul_zero, sub_zero,
      Pi.sub_apply, smul_sub] using (t.snd i j).diff

end Lens

lemma Lens.weighted [ArcTheory] {z : V → K} {x : V} {w : K}
    (hz : Lens 0 0 x z) (hw : Price 0 w)
    {f g : V → M} (h : Near e (w * z x) (raw f x) (raw g x)) :
    Near e w (weighted z f x) (weighted z g x) := by
  simpa only [mul_one] using!
    h.weight PA.one
      (.refl ((hw.smul hz.grad).mono (by simp)))
      (.refl ((((hw.pow 2).mul hz.price).smul hz.hess).mono (by simp)))

end

open ZoomCalc Ext WAction Filter
open scoped Matrix

variable [Zoom]

local notation "V" => KV 4
local notation "M" => KMat 4 4

/-! ## Matrix prices -/

namespace PA

variable {e : ℝ} {g g' : M}

lemma det (h : PA e g g') : PA e g.det g'.det :=
  (guard e).det (p := 0) h.entry

lemma adjugate (h : PA e g g') : PA e g.adjugate g'.adjugate :=
  mat ((guard e).adjugate (p := 0) h.entry)

variable {x y : K}

lemma low (he : 0 < e) (h : PA e x y) (l : Low 0 y) : Low 0 x := by
  simpa using l.sub (h.symm.diff.high he)

lemma inv (he : 0 < e) (h : PA e x y) (l : Low 0 y) : PA e x⁻¹ y⁻¹ := by
  have k := h.low he l
  refine ⟨by simpa using k.inv, by simpa using l.inv, ?_⟩
  rw [inv_sub_inv k.ne_zero l.ne_zero]
  exact (h.symm.diff.div (k.mul l)).mono (by simp)

lemma root (h : PA e x y) (l : Low 0 y) : PA e (Cal.rt x) (Cal.rt y) := by
  have a := K.sqrt_nonneg |x|
  have b := K.sqrt_nonneg |y|
  have ly : Low 0 (K.sqrt |y|) := by simpa using l.abs.sqrt (abs_nonneg y)
  have d : Low 0 (K.sqrt |x| + K.sqrt |y|) := ly.of_abs_le (by
    rw [abs_of_nonneg b, abs_of_nonneg (add_nonneg a b)]
    exact le_add_of_nonneg_left a)
  change PA _ (K.sqrt _) (K.sqrt _)
  refine ⟨by simpa using h.left.abs.sqrt, by simpa using h.right.abs.sqrt, ?_⟩
  have eq : K.sqrt |x| - K.sqrt |y| = (|x|-|y|)/(K.sqrt |x| + K.sqrt |y|) := by
    rw [eq_div_iff d.ne_zero]
    linear_combination K.sq_sqrt (abs_nonneg x) - K.sq_sqrt (abs_nonneg y)
  rw [eq]
  exact ((h.diff.of_abs_le (abs_abs_sub_abs_le_abs_sub x y)).div d).mono (by simp)

lemma inverse (he : 0 < e) (h : PA e g g') (l : Low 0 g'.det) : PA e g⁻¹ g'⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  exact (h.det.inv he l).smul h.adjugate

end PA

/-- Zoom field state. -/
def scene (z : V → K) (g : V → M) (x : V) : State :=
  (weighted z g x, (g x)⁻¹, Cal.rt (g x).det)

lemma scene_eq [ArcTheory] (z) {g : V → M} {x} (hg : HolAt g x) :
    data z (EE.Spot.vol g) g x = scene z g x := by
  rw [data, wjet_def _ hg]; rfl

lemma beside {z z'} {g g' : V → M} {x x'} {e s}
    (he : 0 < e) (h : Near e s (weighted z g x) (weighted z' g' x'))
    (l : Low 0 (g' x').det) : Beside e s (scene z g x) (scene z' g' x') :=
  ⟨h,h.val.inverse he l,h.val.det.root l⟩

lemma scene_metric {z} {g : V → M} {x} (hs : (g x).IsSymm) (l : Low 0 (g x).det) :
    Metric (scene z g x) :=
  ⟨hs, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr l.ne_zero)⟩

/-! ## Compact divergence -/

/-- Derivatives in this formula have a factor z (except on z itself).
Scales linearly in the whole derivative list. -/
def div (g u : M) (dg : Fin 4 → M) (dz : V) (f : M) (df : Fin 4 → M) :=
  EE.divDen (EE.christ u dg) f df + EE.pair g f • (u *ᵥ dz)

lemma div_zero (g u : M) (f) : div g u 0 0 f 0 = 0 := by
  ext
  simp [div,EE.divDen, EE.christ]

lemma div_add (g u dg dz f df) (p : V) (y : M) :
    div g u dg dz f (fun i => df i + p i • y) = div g u dg dz f df + yᵀ *ᵥ p := by
  ext
  simp only [div, EE.divDen, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Matrix.mulVec,
    Matrix.transpose_apply, dotProduct, smul_eq_mul, mul_comm (p _), Finset.sum_add_distrib]
  abel

lemma PA.div {g g' u u' dg dg' dz dz' f f' df df'} {e}
    (hg : PA e g g') (hu : PA e u u') (hdg : ∀ i, PA e (dg i) (dg' i))
    (hdz : PA e dz dz') (hf : PA e f f') (hdf : ∀ i, PA e (df i) (df' i)) :
    PA e (div g u dg dz f df) (div g' u' dg' dz' f' df') := by
  refine PA.add (PA.vec ?_) ((hg.pair hf).smul (hu.vecmul hdz))
  exact (PA.guard e).divDen (q := 0)
    ((PA.guard e).christ (p := 0) (q := 0) hu.entry fun _ => (hdg _).entry)
    hf.entry fun _ => (hdf _).entry

private lemma christ_smul (u dg) (r : K) (i j k : Fin 4) :
    EE.christ u (fun i => r • dg i) i j k = r * EE.christ u dg i j k := by
  simp only [EE.christ, Matrix.smul_apply, smul_eq_mul, ← mul_add, ← mul_sub,
    mul_left_comm _ r, ← Finset.mul_sum]

variable [ArcTheory] {x : V} {g f : V → M}

lemma div_scale (z : V → K) (hg : HolAt g x) (hf : HolAt f x) (r q : K) :
    (r * q) • divB z g f x =
      div (g x) (g x)⁻¹ (fun i => (r * z x) • D i g x) (r • grad z x)
        (q • f x) (fun i => (r * z x * q) • D i f x) := by
  rw [divB, div, pair_right, Matrix.mulVec_smul,
    show dz K z x = grad z x from rfl, smul_add]
  congr 1
  · ext i
    simp only [EE.Spot.divDen, EE.Spot.christ, EE.divDen, funext (dm hg), funext (dm hf),
      christ_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by karith
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by karith
  · rw [smul_comm _ r, mul_smul, mul_smul]

lemma ward {φ : V → K} {F : K → V → M} {z : V → K} {p : V} {N q : K} {e}
    (he : 0 ≤ e) (hz : z x ≠ 0) (hN : N ≠ 0)
    (hg : HolAt g x) (hφ : HolAt φ x)
    (hp : ∀ i, D i φ x = N * p i)
    (hF : HolAt (Function.uncurry F) (φ x, x))
    (eq : f =ᶠ[nhdsZ x] fun y => F (φ y) y)
    (pg : Price 0 (g x)) (pu : Price 0 (g x)⁻¹)
    (pdg : ∀ i, Price e (N⁻¹ • D i g x))
    (pdz : Price e ((N * z x)⁻¹ • grad z x))
    (pf : Price 0 (q • F (φ x) x))
    (pdf : ∀ i, Price e (N⁻¹ • q • D i (F (φ x)) x))
    (pv : Price e (((N * z x)⁻¹ * q) • divB z g f x)) :
    Price e ((q • fast F (φ x) x)ᵀ *ᵥ p) := by
  have hf : HolAt f x := (hF.comp (f := fun y => (φ y,y)) (hφ.pair .id)).congr eq.symm
  have dx (i) : ((N * z x)⁻¹ * z x * q) • D i f x =
      N⁻¹ • q • D i (F (φ x)) x + p i • q • fast F (φ x) x := by
    rw [D_congr eq, osc_one hφ hF, hp, smul_add]
    simp only [smul_smul]
    congr 2 <;> field_simp
  rw [div_scale z hg hf, funext dx, div_add, eq_of_eventuallyEq_nhdsZ eq,
    show (N * z x)⁻¹ * z x = N⁻¹ by field_simp] at pv
  have h := PA.div (dg' := 0) (df' := 0)
    (.refl pg) (.refl pu) (fun i => PA.tiny he (pdg i))
    (PA.tiny he pdz) (.refl pf) (fun i => PA.tiny he (pdf i))
  rw [div_zero] at h
  simpa using pv.sub h.small

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg
