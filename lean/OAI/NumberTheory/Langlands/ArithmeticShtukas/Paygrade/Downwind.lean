module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paygrade.Clew
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Amp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
## Cap evaluations at the fixed angle

Given a payment regime at a chamber palette, evaluate the state by WT
using the cycle associated to the state and this chamber.
These are the fixed-angle laws for the resulting salary.
In particular the normalization here is such that all the comparison
laws involve no change of scale in comparing raw script wages.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Wall

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}

open Supply FieldSetup Scope.Quake Sunset.Tables

namespace Paygrade

open AG AG.Space Cyclic MarkCH

variable {f r : Fold g.d.Leg} {X Y : Col → g.clock.Color} {c d : Face}

section
variable (p) (r₀ : g.d.Leg → ℝ)

/-- The correction for the normalized payment regime, combined with the amp factor
in unit-normalized rotation. I.e. we're evaluating WT using the already
discounted payment regime (payments divided by the volume). -/
def scale (f : Fold g.d.Leg) : ℝ :=
  g.amp (r₀ - f.lag p) * g.clock.vol (r₀ - f.lag p)

lemma amp_mul_scale (f : Fold g.d.Leg) :
    g.amp (r₀ - f.lag p) * scale p r₀ f = 1 := by
  have h := g.clock.vol_pos (r₀ - f.lag p)
  rw [scale, Config.amp, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

lemma scale_rotate_real (a : f.Rotate r) :
    scale p r₀ r * Real.sqrt p ^ (g.n-1) = scale p r₀ f := by
  have hn : 1 ≤ g.n := le_trans (by decide : 1 ≤ 2) g.setup.hn
  have e : (((g.n : ℝ) - 1) / 2) = (1 / 2 : ℝ) * ((g.n-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  apply mul_left_cancel₀ (g.amp_pos (r₀ - f.lag p)).ne'
  rw [mul_comm (scale ..), ← mul_assoc, amp_mul_scale]
  have hp := g.amp_rotate r₀ p.prop.pos a
  rw [e, Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow] at hp
  rw [← hp, amp_mul_scale]

lemma tate_pow (k : ℕ) :
    tate p k * (p : ℂ) ^ k = (Real.sqrt p : ℂ) ^ k := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  have e : (p : ℂ) = (Real.sqrt p : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt hp.le).symm
  have nz : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos_of_pos hp).ne'
  rw [tate, e, sq, mul_pow, zpow_neg, zpow_natCast,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ nz), one_mul]

lemma scale_rotate (a : f.Rotate r) :
    (scale p r₀ r : ℂ) * (tate p (g.n-1) * (p : ℂ) ^ (g.n-1)) =
      (scale p r₀ f : ℂ) := by
  rw [tate_pow]
  exact_mod_cast scale_rotate_real p r₀ a

lemma scale_wall (w : f.Wall r) : scale p r₀ f = scale p r₀ r := by
  unfold scale Fold.lag
  rw [w.1]

end

abbrev degree (g : Config F) :=
  g.clock.totalDim / 2

variable [BM (Space l.ground.k)] [Biv (Space l.ground.k)]
variable [Good (pt l.ground.k)] [MarkActionLaws p l.ground.k g.n g.setup.Emb]
variable [Crossing p l.ground.k g.n g.setup.Emb]
variable {roots : g.setup.Emb → Fin g.n → ℂˣ}

variable (l roots) in
abbrev States := TurnStates g.d roots (markedTurns (l.setting Unit).wtRep)

variable [WTProgram (l.roster Unit)]
variable {s : Sunset l} (b : s.Tables)
  (t : States l roots) (r₀ : g.d.Leg → ℝ)

/-- Evaluation against a payment stamp. -/
def salary (f : Fold g.d.Leg) (X : Col → g.clock.Color) (c : Face)
    (μ : (leeward b f X c).book.Stamp) : t.orbit.V →ₗ[ℂ] ℂ :=
  (scale p r₀ f : ℂ) • (b.yieldOn _ (sound l f f) c (site l f f X).sched
    (degree g) 0 μ ∘ₗ clew t f)

lemma salary_apply (μ : (leeward b f X c).book.Stamp) (z) :
    salary b t r₀ f X c μ z =
      scale p r₀ f * b.yieldOn _ (sound l f f) c (site l f f X).sched
        (degree g) 0 μ (clew t f z) :=
  rfl

variable {b}
variable {μ : (leeward b f X c).book.Stamp}

lemma wristDim (l : g.setup.Scope p) (f : Fold g.d.Leg) (i) :
    wordDim [wrist l f i] = g.n-1 := by
  have h := wordDim_letters (n := g.n) [symbol l f i]
  rw [List.length_singleton, one_mul] at h
  exact h

/-- Invariance on rotating (the payment comparison goes right-to-left). -/
lemma salary_rotate (law : b.Subscribe)
    {m i} (a : Quarter f r m i)
    (lft : Eligible s f f X c) (rgt : Eligible s r r Y c)
    (e : ∀ j ∈ c, X j = Y j)
    {ν : (leeward b r Y c).book.Stamp}
    (hu : (leeward b f X c).book.Trusted μ)
    (hv : (leeward b r Y c).book.Trusted ν)
    (cmp : (leeward b r Y c).FundsBelow (leeward b f X c)
      (.ccw false false i) ν μ) :
    salary b t r₀ f X c μ = salary b t r₀ r Y c ν := by
  have rot : f.Rotate r := ⟨m, i, a.left, a.right, a.here, a.there⟩
  apply LinearMap.ext; intro z
  let y := b.yieldOn _ (sound l f f) c (site l f f X).sched (degree g) 0 μ
  let y' := b.yieldOn _ (sound l r r) c (site l r r Y).sched (degree g) 0 ν
  have k :
      y' (rotation _ (m.map (wrist l f)) [wrist l f i]
        (a.wristLeft l) (a.wristRight l) (clew t f z)) =
        (p : ℂ) ^ wordDim [wrist l f i] * y (clew t f z) :=
    law.rotate.charge (a.ripple l) lft.sunset rfl rfl
      (fun _ h => h) (a.shift l e) lft.valid rgt.valid hu hv cmp
      a.left _ _ (degree g) 0 _
  rw [salary_apply, salary_apply, clew_rotate t a, map_smul, k, wristDim]
  rw [smul_eq_mul, ← mul_assoc (tate ..), ← mul_assoc (scale p r₀ r : ℂ), scale_rotate _ _ rot]

/-- Invariance across walls when the payments lift through a common wall payment. -/
lemma salary_wall (law : b.Subscribe) {R} (rd : b.Ready R)
    (w : f.Wall r)
    (lft : Eligible s f f X c) (rgt : Eligible s r r Y d)
    {Z : Col → g.clock.Color} {e : Face} (mid : Eligible s f r Z e)
    (ce : c ⊆ e) (de : d ⊆ e)
    (xz : ∀ j ∈ c, X j = Z j) (yz : ∀ j ∈ d, Y j = Z j)
    {ν : (leeward b r Y d).book.Stamp} {ω : (windward b f r Z e).book.Stamp}
    (hu : (leeward b f X c).book.Trusted μ)
    (hv : (leeward b r Y d).book.Trusted ν)
    (hw : ω.Calm)
    (cmp : (leeward b f X c).FundsBelow (windward b f r Z e) (.cross false false) μ ω)
    (cmp' : (leeward b r Y d).FundsBelow (windward b f r Z e) (.cross false true) ν ω) :
    salary b t r₀ f X c μ = salary b t r₀ r Y d ν := by
  obtain ⟨P⟩ := hinge l w
  apply LinearMap.ext; intro z
  rw [salary_apply, salary_apply, clew_exchange t w P, scale_wall p r₀ w]
  refine congrArg ((scale p r₀ r : ℂ) * ·) ?_
  exact law.exchange.charge rd (bank_eq l w false).symm (bank_eq l w true).symm
    P mid.sunset mid.divided (lft.bank w false ce xz) (rgt.bank w true de yz)
    lft.valid rgt.valid mid.brackets hu hv hw cmp cmp'
    _ _ (degree g) 0 _

variable [WTBasicAPI (l.roster Unit)]

lemma Eligible.state (law : b.Subscribe) (h : Eligible s f f X c) :
    WTProgram.State (s.ord _ (sound l f f)) (compass l f f X c) () (degree g) 0 :=
  WTBasicAPI.state _ (law.wtReady _ _ h.sunset h.divided) _ h.valid ..

/-- Invariance on growing the palette. -/
lemma salary_include (law : b.Subscribe)
    (lft : Eligible s f f X c) (rgt : Eligible s f f Y d)
    (cd : c ⊆ d) (e : ∀ j ∈ c, X j = Y j)
    {ν : (leeward b f Y d).book.Stamp}
    (hu : (leeward b f X c).book.Trusted μ)
    (hv : (leeward b f Y d).book.Trusted ν)
    (cmp : (leeward b f X c).book.FromBelow (leeward b f Y d).book Eq
      (c.extendTo d) 1 μ ν) :
    salary b t r₀ f X c μ = salary b t r₀ f Y d ν := by
  apply LinearMap.ext; intro z
  rw [salary_apply, salary_apply]
  refine congrArg ((scale p r₀ f : ℂ) * ·) ?_
  exact ((lft.state law).includes _ rgt.valid _
    (compass_includes l f f cd e) 1 hu hv cmp _ |>.trans (one_mul _)).symm

end Paygrade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
