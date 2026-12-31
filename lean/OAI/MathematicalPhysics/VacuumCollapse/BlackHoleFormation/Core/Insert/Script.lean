module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereListen
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Bill.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Tick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Tape

/-!
# Polynomial program for E disk insertion

`Script` consists of periodic polynomials in the
disk coordinates. We feed a scaled version to the gas controls; after
disk blowup the backward angular dynamics and toll (mod constant toll)
will approximate the polynomials, plus the background radial field.
Here and below `μ` denotes the strength of that background.

Here are the interfaces for

* writing a script that approximates any target, and
* playing the script in a suitable environment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Insert

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
@[expose] public section
open SmoothBranching

section
open scoped SmoothBranching.FastInstances ContDiff
open Set Filter
open Stat (disk)
open scoped Topology
open Toll

abbrev Field := ℝ × V 2 → ℝ × V 2

abbrev TV := V 2 × V 2

/-- Space-tangent lift. -/
def lift (go : ℝ → V 2 → V 2) (t : ℝ) (v : TV) : TV :=
  (go t v.1, fderiv ℝ (go t) v.1 v.2)

/-- Right hand side of the toll and tangent-lifted wind ODEs. -/
def rhs (F : Field) (t : ℝ) (v : TV) : ℝ × TV :=
  ((F (t, v.1)).1, lift (fun s x => (F (s, x)).2) t v)

def target (Q : Stat.Target) : Field :=
  fun z => (Q.q z.2, Q.X z.1 z.2)

/-- Approximation on a ball of the lift. -/
def Contact (Q : Stat.Target) (R ε : ℝ) (F : Field) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : TV, ‖v‖ ≤ R →
    dist (rhs F t v) (rhs (target Q) t v) < ε

/-! ## The script and the target -/

/-- A flow `go` of the velocity `F.2` over unit time, charging
`F.1` per unit time and `fare` in total. -/
structure Performance (F : Field) (go : ℝ → V 2 → V 2) (fare : V 2 → ℝ) : Prop where
  smooth : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ disk,
    ContDiffAt ℝ 2 (Function.uncurry go) (t, x)
  diff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ disk,
    DifferentiableAt ℝ (fun y => (F (t, y)).2) (go t x)
  start : ∀ x ∈ disk, go 0 =ᶠ[𝓝 x] id
  evolves : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ disk, ∀ᶠ y in 𝓝 x,
    HasDerivAt (fun s => go s y) (F (t, go t y)).2 t
  pay : ∀ x ∈ disk, ∃ z : ℝ → ℝ, z 0 = 0 ∧ z 1 = fare x ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (F (t, go t x)).1 t

/-- Robust ODE endpoint control at tolerance ε on a bounded ball. -/
def Control (Q : Stat.Target) (R ε : ℝ) : Prop :=
  ∀ ⦃F go fare⦄, Performance F go fare → Contact Q R ε F →
    (Stat.Turn.mk (go 1) fare).Near Q.turn (Q.tol / 8) 0

structure Script where
  /-- Degree scale: toll leading degree 2n, wind degree 100n+1.
  We only use requests through degree n, so there's a gap. -/
  n : ℕ
  large : 0 < n
  /-- Toll polynomial. Unlike wind it must be autonomous! -/
  toll : V 2 → ℝ
  degree_toll : Taylor.IsPoly n toll
  wind : Bool → ℝ → V 2 → V 2
  cd_wind (b) : ContDiff ℝ ∞ (Function.uncurry (wind b))
  degree_wind (b t) : Taylor.IsPoly n (wind b t)
  periodic (b) : Function.Periodic (wind b) 1

namespace Script

variable (p : Script)

abbrev e := 2*p.n
abbrev m := Bill.m p.n
abbrev depth := Bill.z p.n

/-- The phase field including background term, in scaled variables and
modulo a constant price. -/
def play (μ : ℝ) (b : Bool) : Field := fun z =>
  (μ * rad z.2 ^ p.e + p.toll z.2,
    (-μ * mark b * rad z.2 ^ p.m) • z.2 + p.wind b z.1 z.2)

/-- Script good for this background strength. -/
structure Good (Q : Stat.Target) (μ : ℝ) : Prop where
  pos : 0 < μ
  sign : ∀ b t x, 1 ≤ rad x → mark b * (x ⬝ᵥ p.wind b t x) < 0
  contact : ∃ R ε, Control Q R ε ∧ Contact Q R ε (p.play μ true)
  south : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ disk,
    dist (fderiv ℝ (fun y => (p.play μ false (t, y)).2) x)
      ((100 : ℝ) • ContinuousLinearMap.id ℝ (V 2)) < 1

lemma even_e : Even p.e := (by decide : Even 2).mul_right _
lemma even_m : Even p.m := (by decide : Even 100).mul_right _

end Script

class ScriptAPI : Prop where
  write (Q : Stat.Target) : ∃ p : Script, ∀ᶠ μ in 𝓝[>] 0, p.Good Q μ

/-! ## Smoothness and contact openness -/

section
open SmoothBranching.Ultra.Extensions

lemma cd_target (Q : Stat.Target) : ContDiff ℝ ∞ (target Q) :=
  (Q.smoothq.comp contDiff_snd).prodMk Q.smoothX

lemma cd_lift {go : ℝ → V 2 → V 2} (h : ContDiff ℝ ∞ (Function.uncurry go)) :
    ContDiff ℝ ∞ (Function.uncurry (lift go)) :=
  (h.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
    ((ContDiff.fderiv (f := fun z : ℝ × TV => go z.1)
      (h.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd.fst
      (by simp)).clm_apply contDiff_snd.snd)

lemma cd_rhs {F : Field} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (Function.uncurry (rhs F)) :=
  (h.comp (contDiff_fst.prodMk contDiff_snd.fst)).fst.prodMk (cd_lift h.snd)

open SmoothBranching.Ultra
variable {Q : Stat.Target} {R ε : ℝ} {G : Field}

/-- Openness of the velocity/price tolerance condition. It suffices
to have spatial C¹ convergence at times near each standard time;
we do not require a bound on time derivatives. -/
lemma Contact.stable {F : Hy Field} (h : Contact Q R ε G)
    (ha : ∀ {t : Hy ℝ} {t₀}, Near (𝓝 t₀) t → ∀ x, ‖x‖ ≤ R →
      TendsCAt 1 uf (fun _ y => F (t, y)) (fun y => G (t₀, y)) x) :
    Ev (Contact Q R ε F) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  obtain ⟨t₀, ht₀, ht⟩ := isCompact_Icc.exists_near ht
  obtain ⟨v₀, vn⟩ := exists_near_of_norm_le hv
  have hv₀ := vn.norm.le (.const R) hv
  have hc := (ht.prodMk vn).map_nhds (cd_rhs (cd_target Q)).continuous.continuousAt
  have tf := ha ht v₀.1 (le_trans (le_max_left ..) hv₀)
  have f := tf.near vn.fst
  have d := ((tf.snd.fderiv_right (m := 0) (by simp)).near vn.fst).clm_apply vn.snd
  exact ((f.fst.prodMk (f.snd.prodMk d)).dist hc).ev_lt (.const ε) (h t₀ ht₀ v₀ hv₀)

end

/-!
## Scaling the program

Dilation by `d`: disk shrinks by `d`, time expands by `d⁻ᵐ`.
The message is scaled to produce corresponding dynamics:
velocity scales by `d^(m+1)` and price differences by `d^e`.
Wind request coefficients are **very** small (`O(d^(m+1-n))`,
thanks to the degree gap); price requests are larger but
constant in time, so they don't hurt the slow variation estimate.
-/

namespace Script

open SmoothBranching.Taylor
section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficient request before final scaling down by `d^gap` for wind
(or `d^n` for the toll). The argument m here is the degree budget of
the polynomial being scaled. -/
def shrink (j m : ℕ) (d : ℝ) (f : V 2 → E) (i : jetSlots j) :=
  d^(m-i.val.card) • coeff f i

private lemma cd_shrink (j m : ℕ) {F : ℝ × V 2 → E} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => shrink j m z.1 (fun x => F (z.2, x))) := by
  refine contDiff_pi.mpr fun i => (contDiff_fst.pow _).smul ?_
  have hd : ContDiff ℝ ∞ (fun t => coeff (fun x => F (t, x)) i.val) :=
    contDiff_iff_contDiffAt.mpr fun _ => Frame.cd_coeff h.contDiffAt _ (by
      rw [← WithTop.coe_natCast, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr le_top)
  exact hd.comp contDiff_snd

private lemma shrink_one {j} (m : ℕ) {f : V 2 → E} (h : IsPoly j f) :
    unpack (shrink j m 1 f) = f := by
  rw [show shrink j m 1 f = pack (jetSlots j) f from funext (by intro; simp [shrink, pack])]
  exact h.unpack_pack

private lemma shrink_scale (j) {m n g : ℕ} (hm : n+g=m) {f : V 2 → E}
    (hf : IsPoly n f) (s d : ℝ) (x) :
    unpack ((s*d)^g • shrink j n (s*d) f) (s • x) =
      s^m • unpack (d^g • shrink j n d f) x := by
  rw [unpack, unpack, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : n < i.val.card
  · simp [shrink, hf.coeff_zero h]
  simp only [Pi.smul_apply, shrink, mon_smul, ← mul_smul, mul_pow]
  congr 1
  have e : s^m = s^i.val.card * s^g * s^(n-i.val.card) := by
    rw [← pow_add, ← pow_add, show i.val.card+g+(n-i.val.card) = m by omega]
  rw [e]
  ring

end

variable (p : Script)

abbrev gap := 99*p.n+1

/-- Request for the gas controls; `χ` is the constant price target. -/
def send (χ d t : ℝ) : Message p.depth := fun b =>
  (χ • pack _ (fun _ => (1 : ℝ)) + d^p.n • shrink p.depth p.n d p.toll,
   d^p.gap • shrink p.depth p.n d (p.wind b t))

lemma cd_send : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => p.send z.1 z.2.1 z.2.2) := by
  have ct : ContDiff ℝ ∞ p.toll := p.degree_toll.contDiff
  have a := cd_shrink p.depth p.n (ct.comp (contDiff_snd (E := ℝ)))
  refine contDiff_pi.mpr fun b => ?_
  have w := cd_shrink p.depth p.n (p.cd_wind b)
  exact ((contDiff_fst.smul contDiff_const).add
    ((contDiff_snd.fst.pow _).smul (a.comp contDiff_snd))).prodMk
      ((contDiff_snd.fst.pow _).smul (w.comp contDiff_snd))

lemma periodic_send (χ d) : Function.Periodic (p.send χ d) 1 := by
  intro t
  funext b
  simp only [send, p.periodic b t]

lemma send_zero (t) : p.send 0 0 t = 0 := by
  funext b
  simp [send, p.large.ne', gap]

/-- Only the quieter wind controls are time-varying. -/
def quiet (d t : ℝ) : Message p.depth := fun b =>
  (0, shrink p.depth p.n d (p.wind b t))

lemma cd_quiet : ContDiff ℝ ∞ (Function.uncurry p.quiet) :=
  contDiff_pi.mpr fun b => contDiff_const.prodMk (cd_shrink _ _ (p.cd_wind b))

lemma send_sub (χ d t u) :
    p.send χ d t - p.send χ d u = d^p.gap • (p.quiet d t - p.quiet d u) := by
  funext b
  simp [send, quiet, smul_sub]

/-- Target readings at any scale, with baseline price subtracted. -/
def tone (b) (μ d t : ℝ) (x : V 2) :=
  (μ * rad x ^ p.e + unpack (p.send 0 d t b).1 x,
   (-μ * mark b * rad x ^ p.m) • x + unpack (p.send 0 d t b).2 x)

lemma cd_tone (b) : ContDiff ℝ ∞
    (fun z : (ℝ × ℝ × ℝ) × V 2 => p.tone b z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  have h : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × V 2 => p.send 0 z.1.2.1 z.1.2.2 b) :=
    (contDiff_pi.mp p.cd_send b).comp (contDiff_const.prodMk contDiff_fst.snd)
  have hd : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × V 2 => z.2) := contDiff_snd
  have he := (cd_rad_pow p.even_e).comp hd
  have a := contDiff_uncurry_unpack.comp (h.fst.prodMk contDiff_snd)
  have w := contDiff_uncurry_unpack.comp (h.snd.prodMk contDiff_snd)
  have hm := (cd_rad_pow p.even_m).comp hd
  have f₁ := (contDiff_fst.fst.mul he).add a
  have f₂ := (((contDiff_fst.fst.neg.mul (contDiff_const (c := mark b))).mul hm).smul
    contDiff_snd).add w
  dsimp only [Function.comp_def] at f₁ f₂
  exact f₁.prodMk f₂

lemma tone_zero (b μ t x) : p.tone b μ 0 t x =
    (μ * rad x ^ p.e, (-μ * mark b * rad x ^ p.m) • x) := by
  rw [tone, send_zero, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
    unpack_zero, unpack_zero, add_zero, add_zero]

lemma tone_one (b μ t x) : p.tone b μ 1 t x = p.play μ b (t, x) := by
  have hj : p.n ≤ p.depth := by unfold depth Bill.z Bill.b; omega
  simp only [tone, send, zero_smul, zero_add, one_pow, one_smul]
  rw [shrink_one _ (p.degree_toll.mono hj), shrink_one _ ((p.degree_wind b t).mono hj)]
  rfl

lemma tone_scale (b μ d t x) {s : ℝ} (hs : 0 ≤ s) :
    p.tone b μ (s*d) t (s • x) =
      (s^p.e * (p.tone b μ d t x).1, s^(p.m+1) • (p.tone b μ d t x).2) := by
  have he : p.n + p.n = p.e := by unfold e; omega
  have hm : p.n + p.gap = p.m+1 := by unfold gap m Bill.m; omega
  simp only [tone, send, zero_smul, zero_add]
  rw [shrink_scale _ he p.degree_toll, shrink_scale _ hm (p.degree_wind b t),
    rad_smul, abs_of_nonneg hs, mul_pow, mul_pow, smul_add,
    ← mul_smul, ← mul_smul, pow_succ, smul_eq_mul]
  congr 1
  · ring
  · congr 2; ring

private lemma radial (b μ) (y : V 2) :
    mark b * (y ⬝ᵥ ((-μ * mark b * rad y ^ p.m) • y)) =
      -μ * rad y ^ p.m * rad y^2 := by
  rw [dotProduct_smul, smul_eq_mul, ← rad_sq, ← mul_assoc, ← mul_assoc,
    mul_comm (-μ), ← mul_assoc, mark_mul, one_mul]

lemma Good.tone_sign {p : Script} {Q : Stat.Target}
    {μ d} (hp : p.Good Q μ) (hd : d ∈ Icc (0 : ℝ) 1)
    (b t) {x} (hx : rad x = 1) :
    mark b * (x ⬝ᵥ (p.tone b μ d t x).2) < 0 := by
  have hμ := hp.pos
  rcases hd.1.eq_or_lt with e | h
  · rw [← e, tone_zero]
    simp only [p.radial]
    simpa only [hx, one_pow, mul_one, neg_neg_iff_pos]
  let y := d⁻¹ • x
  have hy : 1 ≤ rad y := by
    rw [rad_smul, abs_of_pos (inv_pos.mpr h), hx, mul_one]
    exact (one_le_inv₀ h).mpr hd.2
  have hi : mark b * (y ⬝ᵥ (p.play μ b (t, y)).2) < 0 := by
    simp only [play, dotProduct_add, mul_add, p.radial]
    have r := rad_nonneg y
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (pow_nonneg r _))
        (sq_nonneg _)) (hp.sign b t y hy)
  have hs := p.tone_scale b μ 1 t y h.le
  rw [mul_one, tone_one] at hs
  rw [show x = d • y by exact (smul_inv_smul₀ h.ne' x).symm, hs,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_left_comm,
      mul_left_comm (mark b)]
  exact mul_neg_of_pos_of_neg h (mul_neg_of_pos_of_neg (pow_pos h _) hi)

/-- Constant price offset. When s = 1 this is χ, the desired
per-time price. The other settings only matter for opening a
strict E-horizon all along the access path. -/
def bias (μ s c χ : ℝ) := μ * (2*(1-s)*√c) + s*χ

open SmoothBranching.Bichar
open scoped Matrix.Norms.Elementwise

lemma pitch {μ s c χ d t R : ℝ} {g : Met}
    (h : Reed.Pitch p.m p.n R c s μ (s • p.send χ d t) g) (b) :
    EqJet p.depth (readCap g 0 R b) (fun x =>
      (0, bias μ s c χ + s*(p.tone b μ d t x).1, s • (p.tone b μ d t x).2)) 0 := by
  refine Eq.mp (congrArg (fun f => EqJet p.depth _ f 0) ?_) (h b)
  funext x
  have hu : unpack (pack (jetSlots p.depth) (fun _ => (1 : ℝ))) x = 1 :=
    congrFun ((show IsPoly p.depth (fun _ : V 2 => (1 : ℝ)) from .const 1).unpack_pack) x
  simp only [send, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, tone, bias,
    zero_smul, zero_add, unpack_smul, unpack_add, hu, smul_eq_mul]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only
    unfold e
    ring
  · dsimp only
    rw [smul_add, ← mul_smul _ _ x]
    congr 2
    ring

end Script
end

/-!
## Periodic implant criterion

A hyperfamily satisfying `Current` has periodic geometry, with base
a fixed steady geometry. The period is unlimited; convergence on standard windows suffices.

When s is high,
`sample` is the only condition with a rate. It describes how each window
resembles the sampled station appropriate to that phase of the loop.
Note stations may sample pitched controls at a slightly displaced phase:
we need no rate here since our ultimate targets are window-by-window
(caps) and insensitive to phase errors (graph opening).
-/

open scoped VacuumCollapse.Extensions.Matrix
open Set Filter
open scoped ContDiff Topology
open SmoothBranching.Geometry SmoothBranching.Bichar Listen
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open SmoothBranching.Ultra Toll SmoothBranching.World

/-- Turn time `T`, disk scale `d`, price placement `χ`. The game is
to place prices through the constant lift in the requested message,
with ample room at scale `d^e`: in particular at full volume each pole
will have positive infinitesimal toll in actual pitched playbacks. -/
structure Tempo (p : Script) (d T χ : Hy ℝ) : Prop where
  tiny : Near (𝓝[>] 0) d
  large : Near atTop T
  period : Ev (T = (d^p.m)⁻¹)
  quiet : Near (𝓝 0) χ
  ratio : Near atTop (χ/d^p.e)

/-- Our scale regime plus conditions on a periodic playback. -/
structure Current (p : Script) (Q : Stat.Target) (J : ℕ) (d T χ μ s c R : Hy ℝ)
    (μ₀ s₀ c₀ R₀ : ℝ) (g₀ : Met) (g : Hy Met) : Prop extends Tempo p d T χ where
  budget : p.depth ≤ J
  strength : Near (𝓝 μ₀) μ
  good : p.Good Q μ₀
  volume : Near (𝓝 s₀) s
  low : Ev (s ≤ 1)
  coeff : Near (𝓝 c₀) c
  radius : Near (𝓝 R₀) R
  center : R₀ ∈ Icc 0.165 0.175
  sliced : ∀ z ∈ shell rim stop, Sliced (g₀ z)
  deck : Bill.Deck J p.n s₀ μ₀ R₀ g₀
  tends (τ : Hy ℝ) :
    TendsCOn (J+5 : ℕ) uf (fun _ => shift τ g) g₀ (shell rim stop)
  setup : Ev (EdgeSetup g T rim stop J)
  sample : 0.95 ≤ s₀ → ∀ {τ : Hy ℝ} {t}, Sphere.Tick T (-τ) t →
    ∃ station : Hy Met, ∃ u : Hy ℝ, Near (𝓝 t) u ∧
      Ev (Reed.Pitch p.m p.n R c s μ (s • p.send χ d u) station) ∧
      TendsCOn (J+5 : ℕ) uf
        (fun _ => (d^p.depth)⁻¹ • (shift τ g - station)) 0 univ

/-- What to listen for. `s` is the path setting (volume);
intermediate volumes need only geometric tests.
The turn coupon is priced at χT; the fluctuation scale is d^e T. -/
def Finish (p : Script) (Q : Stat.Target) (J : ℕ) (d T χ s : ℝ) (g : Met) : Prop :=
  StrictEdge g rim stop J ∧
  (∀ t x, (edge g rim stop).r t x ∈ Ioo 0.14 0.18) ∧
  (s = 1 → Hit Q (d^p.e * T) (χ*T) d (-height d) g (edge g rim stop) 0 (-T))

class CurrentAPI : Prop where
  finish {p : Script} {J : ℕ} {d T χ μ s c R : Hy ℝ} {μ₀ s₀ c₀ R₀ : ℝ} {g₀ : Met} {g : Hy Met}
    {Q : Stat.Target}
    (w : Current p Q J d T χ μ s c R μ₀ s₀ c₀ R₀ g₀ g) :
    Ev (Finish p Q J d T χ s g)

namespace Current
export CurrentAPI (finish)
end Current

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Insert
