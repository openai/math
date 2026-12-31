module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.RadModel
-- Shared internal tools for Power arithmetic.
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Coefficient supply for window transmission

* Interface between optical coefficient extension and window feedback.
* Power arithmetic and coefficient algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window

set_option autoImplicit false

open StableAttractors StableAttractors.Torus
open scoped StableAttractors.Accelerate StableAttractors.FastAdditive

open scoped StableAttractors.Price

/-!
## Supply of coefficients

What we need of the extension is spelled out in `Synced`.
The particular construction, using the optical table, is in `Printing`.
-/

section
open Axial

/-- Slightly larger buffers. -/
def belt (W : Window) : Set ℝ :=
  {u | 1.5 * W.deck.w ≤ |u| ∧ |u| ≤ 5.5 * W.deck.w}

/-- Rules for extending coefficients. Each maps a recipe for a scalar coefficient in a
box to a scalar coefficient globally in optical coordinates.

* Host extension: simply evaluate recipe on host, at coordinate given by `track`.
* Actual extension: `extend`, used to encode the actual operators.
* Reference extension: `via`, for running the radiative solver.

Indexed by window to keep track of deck, Galerkin parameters etc. -/
structure Supply (_w : Window) where
  track : X 4 → X 4
  extend : CF → X 4 → ℝ
  via : CF → X 4 → ℝ

def blade (i j : Fin 2) : CF := fun b x => b.E i x (screen j)

/-- Principal coefficients, from an extension rule `r`.
We extend the frame, *then* compute the screen form. -/
def sheet (r : CF → X 4 → ℝ) : Principal where
  β i := r (·.beta i)
  c i := r (·.shift i)
  v := r Box.v
  b := r Box.lapse
  γ i j := ∑ a, r (blade a i) * r (blade a j)

namespace Supply
variable {w : Window} (S : Supply w)

def host (z : CF) : X 4 → ℝ := z w.deck.host ∘ S.track

/-- Slow (host) principal coefficients. -/
def H : Principal := sheet S.host

/-- Actual principal coefficients. -/
def P : Principal := sheet S.extend

/-- Reference principal coefficients. -/
def R : Principal := sheet S.via

/-- Actual axial medium. -/
def M : Medium where
  gal := w.gal
  coef z := S.extend z.val
  reg i j := S.extend (fun b x => (b.J x).inv j i)
  beta := S.P.β
  l i := S.extend (fun b x => b.L x i)
  e i j := S.extend (blade i j)

lemma γ_screen (i j) : S.P.γ i j = ∑ a, S.M.e a i * S.M.e a j := rfl

lemma γ_symm (i j) : S.R.γ i j = S.R.γ j i := by
  simp only [R, sheet]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma γ_host (x : X 4) (i j) :
    S.H.γ i j x = w.deck.host.gamma i j (S.track x) := by
  simp only [H, sheet, Finset.sum_apply]
  rfl

end Supply

namespace Scene
variable {W : ℋ Window} (s : Scene W)

/-- Spacetime frequency allowed for coefficients: U-frequency detuned
about multiples of the fast frequency (we round this frequency to an integer),
t-frequency small, screen frequency roughly at most inverse waist. -/
structure Color (ξ : ℋ (X 4)) : Prop where
  u : ∃ n : ℋ ℤ, s.K.Bd s.σ (Int.cast (R := ℝ) n) ∧
    s.K.Bd s.σ (ξ 0 - n * (⌊W.deck.Ω⌋ : ℝ))
  t : s.K.Bd s.σ (ξ 1)
  y (i : Fin 2) : s.K.Bd (s.h + s.σ) (ξ i.succ.succ)

/-- Spectral constraints on coefficients: globally and on buffer slices. -/
structure Soft (f : ℋ Signal) : Prop where
  reg : s.K.RegT f
  color (k : ℋ (Z 4)) : s.K.Spec f k → s.Color (lat k)
  slice (u : ℋ ℝ) : Ev (u ∈ W.belt) → s.Mic (s.K.Bd s.σ) (atU u f)

/-- Isotropic frequency bound. -/
def Tiny (a : ℝ) (f : ℋ Signal) : Prop :=
  ∀ k : ℋ (Z 4), s.K.Spec f k → s.K.Bd a (lat k)

/-- Coefficient bounds: spectral constraints and a size bound. -/
structure Field (a : ℝ) (f : ℋ Signal) : Prop extends s.Soft f where
  sup : s.K.SupT a f

/-- Stronger bounds, including first spatial derivatives.
`y`: exponent for screen derivatives (0 in regular case). -/
structure Velocity (y : ℝ) (f : ℋ Signal) : Prop extends s.Field 0 f where
  t : s.K.SupT 0 (pd 1 f)
  dy (i : Fin 2) : s.K.SupT y (pd i.succ.succ f)

/-- Common estimates on the three versions of a principal coefficient. -/
structure Trio (y : ℝ) (h p r : ℋ Signal) : Prop where
  host : s.Velocity 0 h
  full : s.Velocity y p
  ref : s.Velocity y r
  tiny : s.Tiny s.σ h
  tight : Ev W.Born → s.Tiny (s.m - 100 * s.δ) r
  close : s.K.SupT (s.σ - s.h) (p - h)
  rclose : s.K.SupT (s.σ - s.h) (r - h)

/-- Regular trios: difference between actual and reference is small even paying
for one spatial derivative on a radiative field. -/
structure First (h p r : ℋ Signal) : Prop extends s.Trio 0 h p r where
  error : s.K.SupT (-s.m - s.δ) (p - r)

/-- v-trio: larger error allowed in the dispersive case. -/
structure Veer (h p r : ℋ Signal) : Prop extends s.Trio s.δ h p r where
  error : s.K.SupT (-s.m - s.δ) (p - r) ∨
    (0.997*s.h ≤ s.m ∧ s.m ≤ 1.003*s.h ∧
      ∀ x : ℋ (X 4), Ev (x ∈ cube 4) →
        ¬ s.K.Bd (-s.m - s.δ) (p x - r x) →
        s.K.Bd (-0.89 * s.h) (W.deck.radius x))

/-- Localized allowance for singular coefficients. -/
structure Waist (a : ℝ) (f : ℋ Signal) : Prop extends s.Soft f where
  bound (x : ℋ (X 4)) (hx : Ev (x ∈ cube 4)) :
    s.K.g.Dom (f x) (s.K.val ^ a * Opt.weight W.deck x)

/-- Condition on a supply representing the optical window. Estimates
on actual, reference and host coefficients. Includes `force`, placing
any large screen derivative (of reference `v`) in the strong region. -/
structure Synced (S : ℋ (Supply W)) : Prop where
  used : Ev (∀ x ∈ W.patch, ∀ z : CF, S.extend z x = z W.deck.act x)
  track : Ev (∀ x, S.track x ∈ W.deck.dom)
  -- principal
  c (i) : s.First (cx (S.H.c i)) (cx (S.P.c i)) (cx (S.R.c i))
  v : s.Veer (cx S.H.v) (cx S.P.v) (cx S.R.v)
  b : s.First (cx S.H.b) (cx S.P.b) (cx S.R.b)
  β (i) : s.First (cx (S.H.β i)) (cx (S.P.β i)) (cx (S.R.β i))
  blades (i j) : s.First (cx (S.host (blade i j)))
    (cx (S.extend (blade i j))) (cx (S.via (blade i j)))
  force (x : ℋ (X 4)) (hx : Ev (x ∈ cube 4)) (i : Fin 2) :
    ¬ s.K.Bd 0 (pd i.succ.succ (cx S.R.v) x) →
    0.997*s.h ≤ s.m ∧ Ev (S.track x = x) ∧ Ev (x ∈ W.deck.strong)
  -- axial
  reg (i j) : s.Field s.c (cx (S.M.reg i j))
  l (i) : s.Field s.c (cx (S.M.l i))
  coef (z : Coef) : s.Field (((z.cost : ℝ) + 1) * s.c) (cx (S.M.coef z))
  czero : Ev (S.M.coef 0 = 0)
  -- tagged coefficients
  tagged {z k} : z.In k → s.K.SupT s.c (cx (S.M.coef z))
  dd {z} : z.In .d → ∀ i : Fin 2, s.K.SupT (2*s.σ) (pd i.succ.succ (cx (S.M.coef z)))
  tagged_b {z} : z.In .b → s.Field 0 (cx (S.M.coef z))
  tagged_B {z} : z.In .B → s.Field s.σ (cx (S.M.coef z))
  mild {z} : z.In .s → s.Waist 0 (cx (S.M.coef z))
  heavy {z} : z.In .S → s.Waist s.σ (cx (S.M.coef z))

/-- Estimates for coupling fields, independent of the supply. -/
def Linked {ι : Type} (A : ℋ (Wave.LinearEq ι)) : Prop :=
  ∀ z : Wave.Coeff ι →ₗ[ℝ] ℝ, s.Field s.c (cx (fun x => z (A x)))

end Scene
end

/-!
## Power arithmetic in a window

Lemmas and notation for the internal proofs of Passage.
-/

section
namespace Scene
open scoped StableAttractors.Dominance

variable {W : ℋ Window} (s : Scene W)

theorem ledger :
    0 < s.δ ∧ s.δ ≤ s.σ ∧ 10000 * s.σ ≤ s.m ∧
    1000000 * s.σ ≤ s.h ∧ 3 * s.h ≤ s.c ∧
    s.strip.m = s.m ∧ s.strip.q = max s.m (s.h + s.σ) ∧
    s.strip.d = s.δ / 100 ∧ s.strip.w = s.m + 3 * s.h :=
  ⟨s.pos, s.shutter_le, s.soft_le, s.waist_ge, s.cost_ge, rfl, rfl, rfl, rfl⟩

/-- Pay in a window: price arithmetic with window parameter facts. -/
scoped macro "wp " s:term:max : tactic => `(tactic| price [ledger $s])

section
include s

theorem mpos : 0 < s.m := by wp s
theorem hpos : 0 < s.h := by wp s
theorem cpos : 0 < s.c := by wp s
theorem σpos : 0 < s.σ := by wp s

theorem pos_w : Ev (0 < W.deck.w) := s.table.scales.mono (·.2.2.1)
theorem pos_ℓ : Ev (0 < W.deck.ℓ) := s.table.scales.mono (·.1)
theorem pos_Ω : Ev (0 < W.deck.Ω) := s.table.scales.mono (·.2.2.2.2.2)

end

variable {K : Scale} {G : Gauge} {a b : ℝ}

lemma mag_w (p : ℝ) : s.K.Mag ((-s.δ) * p) (W.deck.w ^ p) := by
  dominance only [s.shutter, s.pos_w]

lemma mag_ℓ (p : ℝ) : s.K.Mag ((-s.h) * p) (W.deck.ℓ ^ p) := by
  dominance only [s.waist, s.pos_ℓ]

lemma bd_cx {x : ℋ ℝ} (hx : K.Bd a x) : K.Bd a (Complex.ofReal x) :=
  hx.mono_left (Ev.all (Complex.norm_real _).le)

variable {E : Type*} [Norm E]

lemma any_dom {x : ℋ E} {y : ℋ ℝ}
    (hx : K.Bd a x) (hy : K.Lo b y) (hab : a < b) :
    G.Dom x y :=
  .of_le ((hx.ev_lt hy hab).mono (fun h => h.le))

lemma below (p : ℝ) (hb : Ev (|W.τ| ≤ W.deck.ℓ ^ (-p))) : s.m ≤ p * s.h := by
  dominance only [hb, s.carrier, s.waist, s.pos_ℓ]

lemma above (p : ℝ) (hb : Ev (¬ |W.τ| ≤ W.deck.ℓ ^ (-p))) : p * s.h ≤ s.m := by
  dominance only [hb, s.carrier, s.waist, s.pos_ℓ]

lemma born_max (hb : Ev W.Born) : s.m ≤ 1.003 * s.h := s.below _ hb

lemma thick_min (hb : Ev (¬ W.Born)) : 1.003 * s.h ≤ s.m := s.above _ hb

lemma bd_Ω : s.K.Bd (2*s.h + s.σ) W.deck.Ω := by
  dominance only [s.table.phase, s.loss, s.waist]

lemma lo_Ω : s.K.Lo (2*s.h - s.σ) W.deck.Ω := by
  dominance only [s.table.phase_inv, s.loss, s.waist, s.pos_Ω, s.pos_ℓ]

lemma bd_floor_error (x : ℋ ℝ) : K.Bd 0 (x - ⌊x⌋) := by
  refine (K.const_bd (1 : ℝ)).mono_left ?_
  evt []
  price

lemma bd_N : s.K.Bd (2*s.h + s.σ) (Int.cast (R := ℝ) ⌊W.deck.Ω⌋) := by
  refine (s.bd_Ω.sub ((bd_floor_error W.deck.Ω).mono (by wp s))).congr ?_
  exact Ev.all (sub_sub_cancel ..)

lemma lo_N : s.K.Lo (2*s.h - s.σ) (Int.cast (R := ℝ) ⌊W.deck.Ω⌋) := by
  refine (s.lo_Ω.add (Scale.not_lo_iff.mpr ⟨_, ?_, (bd_floor_error W.deck.Ω).neg⟩)).congr ?_
  · wp s
  · exact Ev.all (sub_sub_cancel ..)

end Scene
end

/-!
## Spectral and algebraic bounds for coefficients

Basic lemmas for `Soft`, `Field` and `First`.
-/

namespace Scene
open scoped StableAttractors.EvRW
open Axial

variable {W : ℋ Window} {s : Scene W}
  {a b : ℝ} {f g : ℋ Signal}

variable {p q : ℋ (X 4)}

lemma Color.add (hp : s.Color p) (hq : s.Color q) : s.Color (p + q) := by
  refine ⟨?_, hp.t.add hq.t, fun i => (hp.y i).add (hq.y i)⟩
  obtain ⟨n, hn, hp⟩ := hp.u
  obtain ⟨m, hm, hq⟩ := hq.u
  refine ⟨n + m, (hn.add hm).congr ?_, (hp.add hq).congr ?_⟩
  · exact Ev.all (Int.cast_add ..).symm
  · evt []
    rw [Pi.add_apply, Int.cast_add, add_mul, add_sub_add_comm]

lemma Color.of_tiny (hp : s.K.Bd s.σ p) : s.Color p := by
  refine ⟨⟨0, ?_, ?_⟩, hp.coord 1, fun i => (hp.coord _).mono (by wp s)⟩
  · simp only [Int.cast_zero]
    exact .zero
  · simpa only [Int.cast_zero, zero_mul, sub_zero] using hp.coord 0

lemma Color.rect (hp : s.Color p) : s.strip.Rect 0 p := by
  refine ⟨?_, ?_, fun i => (hp.y i).mono (by wp s)⟩
  · obtain ⟨n, hn, hp⟩ := hp.u
    simpa only [sub_add_cancel] using!
      (hp.mono (show s.σ ≤ s.strip.w by wp s)).add ((hn.mul s.bd_N).mono (by wp s))
  · simp only [sub_zero]
    exact hp.t.mono (by wp s)

lemma Color.tail (hp : s.Color p) :
    s.K.Bd (s.h+s.σ) (X.tail p) := by
  apply Scale.Bd.pi
  intro i
  cases i using Fin.cases with
  | zero => exact hp.t.mono (by wp s)
  | succ j => exact hp.y j

lemma Soft.mult (hf : s.Soft f) : s.strip.Mult f :=
  ⟨hf.reg, fun k hk => (hf.color k hk).rect⟩

lemma Field.factor {h : ℋ (X 4 → ℝ)}
    (hf : s.Field a (cx h)) : Factor s.strip a h :=
  ⟨hf.mult, hf.sup⟩

lemma Tiny.slice (h : s.Tiny a f) (rf : s.K.RegT f) (u : ℋ ℝ) :
    s.Mic (s.K.Bd a) (atU u f) := by
  intro k hk
  obtain ⟨j, he, hj⟩ := hk.of_atU rf
  evrw [← he]
  exact (h j hj).tail

lemma Tiny.soft (hf : s.Tiny s.σ f) (rf : s.K.RegT f) : s.Soft f where
  reg := rf
  color k hk := .of_tiny (hf k hk)
  slice u _ := hf.slice rf u

lemma Tiny.mono (hf : s.Tiny a f) (hab : a ≤ b) : s.Tiny b f :=
  fun k hk => (hf k hk).mono hab

lemma Tiny.congr (hf : s.Tiny a f) (he : Ev (f = g)) : s.Tiny a g :=
  fun k hk => hf k (hk.congr (he.mono (·.symm)) (Ev.all rfl))

lemma Soft.congr (hf : s.Soft f) (he : Ev (f = g)) : s.Soft g where
  reg := hf.reg.congr he
  color k hk := hf.color k (hk.congr (he.mono (·.symm)) (Ev.all rfl))
  slice u hu k hk := hf.slice u hu k (hk.congr (by evt [he]; rw [he]) (Ev.all rfl))

lemma Field.mono (hf : s.Field a f) (hab : a ≤ b) : s.Field b f :=
  ⟨hf.toSoft, hf.sup.mono hab⟩

lemma Field.congr (hf : s.Field a f) (he : Ev (f = g)) : s.Field a g :=
  ⟨hf.toSoft.congr he, fun x => (hf.sup x).congr (he.mono fun h => congrFun h _)⟩

lemma Tiny.add (hf : s.Tiny a f) (hg : s.Tiny a g)
    (rf : s.K.RegT f) (rg : s.K.RegT g) :
    s.Tiny a (f+g) :=
  fun k hk => (hk.of_add rf rg).elim (hf k) (hg k)

lemma Soft.add (hf : s.Soft f) (hg : s.Soft g) : s.Soft (f+g) where
  reg := hf.reg.add hg.reg
  color k hk := (hk.of_add hf.reg hg.reg).elim (hf.color k) (hg.color k)
  slice u hu k hk := by
    change s.K.Spec (atU u f + atU u g) k at hk
    exact (hk.of_add (hf.reg.atU u) (hg.reg.atU u)).elim (hf.slice u hu k) (hg.slice u hu k)

lemma Field.add (hf : s.Field a f) (hg : s.Field a g) : s.Field a (f+g) :=
  ⟨hf.toSoft.add hg.toSoft, hf.sup.add hg.sup⟩

lemma Soft.neg (hf : s.Soft f) : s.Soft (-f) where
  reg := hf.reg.neg
  color k hk := hf.color k hk.of_neg
  slice u hu k hk := hf.slice u hu k (Scale.Spec.of_neg hk)

lemma Field.sub (hf : s.Field a f) (hg : s.Field a g) : s.Field a (f-g) := by
  simp only [sub_eq_add_neg]
  exact hf.add ⟨hg.toSoft.neg, fun x => (hg.sup x).neg⟩

lemma lat_join {n : ℕ} (k i : Z n) : lat i + lat (k - i) = lat k := by
  rw [← lat_add, add_sub_cancel]

lemma Tiny.mul (hf : s.Tiny a f) (hg : s.Tiny a g)
    (rf : s.K.RegT f) (rg : s.K.RegT g) :
    s.Tiny a (f*g) := by
  intro k hk
  obtain ⟨i, hi, hj⟩ := hk.of_mul rf rg
  simpa only [lat_join] using (hf i hi).add (hg _ hj)

lemma Soft.mul (hf : s.Soft f) (hg : s.Soft g) : s.Soft (f*g) where
  reg := hf.reg.mul hg.reg
  color k hk := by
    obtain ⟨i, hi, hj⟩ := hk.of_mul hf.reg hg.reg
    simpa only [lat_join] using (hf.color i hi).add (hg.color _ hj)
  slice u hu k hk := by
    change s.K.Spec (atU u f * atU u g) k at hk
    obtain ⟨i, hi, hj⟩ := hk.of_mul (hf.reg.atU u) (hg.reg.atU u)
    simpa only [lat_join] using (hf.slice u hu i hi).add (hg.slice u hu _ hj)

lemma Field.mul (hf : s.Field a f) (hg : s.Field b g) : s.Field (a+b) (f*g) :=
  ⟨hf.toSoft.mul hg.toSoft, hf.sup.mul hg.sup⟩

lemma Field.dy (hf : s.Field a f) (i : Fin 2) :
    s.K.SupT (a + (s.h+s.σ)) (pd i.succ.succ f) :=
  hf.reg.sup_pd hf.sup fun k hk => (hf.color k hk).y i

lemma Field.dt (hf : s.Field a f) :
    s.K.SupT (a + s.σ) (pd 1 f) :=
  hf.reg.sup_pd hf.sup fun k hk => (hf.color k hk).t

/-! ### Velocity and trio algebra -/
variable {K : Scale} {i : Fin 4}

lemma diff (rf : K.RegT f) : Ev (Differentiable ℝ f) :=
  (rf.contDiff 1).mono fun h => h.differentiable (by simp)

lemma pd_sum2 (rf : K.RegT f) (rg : K.RegT g) (i : Fin 4) :
    Ev (pd i (f+g) = pd i f + pd i g) := by
  evt [diff rf, diff rg] with df dg
  exact funext fun x => pd_add i (df x) (dg x)

lemma pd_product (rf : K.RegT f) (rg : K.RegT g) (i : Fin 4) :
    Ev (pd i (f*g) = pd i f * g + f * pd i g) := by
  evt [diff rf, diff rg] with df dg
  exact funext fun x => pd_mul i (df x) (dg x)

lemma sup_pd_add (rf : K.RegT f) (rg : K.RegT g)
    (hf : K.SupT a (pd i f)) (hg : K.SupT a (pd i g)) :
    K.SupT a (pd i (f+g)) := by
  evrw [pd_sum2 rf rg i]
  exact hf.add hg

private lemma sup_pd_mul (hf : s.Field 0 f) (hg : s.Field 0 g)
    (df : s.K.SupT a (pd i f)) (dg : s.K.SupT a (pd i g)) :
    s.K.SupT a (pd i (f*g)) := by
  evrw [pd_product hf.reg hg.reg i]
  exact ((df.mul hg.sup).mono (add_zero _).le).add
    ((hf.sup.mul dg).mono (zero_add _).le)

lemma Velocity.add (hf : s.Velocity a f) (hg : s.Velocity a g) :
    s.Velocity a (f+g) where
  toField := hf.toField.add hg.toField
  t := sup_pd_add hf.reg hg.reg hf.t hg.t
  dy i := sup_pd_add hf.reg hg.reg (hf.dy i) (hg.dy i)

lemma Velocity.mul (hf : s.Velocity a f) (hg : s.Velocity a g) :
    s.Velocity a (f*g) where
  toField := (hf.toField.mul hg.toField).mono (zero_add _).le
  t := sup_pd_mul hf.toField hg.toField hf.t hg.t
  dy i := sup_pd_mul hf.toField hg.toField (hf.dy i) (hg.dy i)

lemma Velocity.mono (hf : s.Velocity a f) (hab : a ≤ b) : s.Velocity b f :=
  ⟨hf.toField, hf.t, fun i => (hf.dy i).mono hab⟩

lemma Velocity.congr (hf : s.Velocity a f) (he : Ev (f = g)) : s.Velocity a g where
  toField := hf.toField.congr he
  t := by evrw [← he]; exact hf.t
  dy i := by evrw [← he]; exact hf.dy i

variable {f' g' : ℋ Signal}

private lemma near_add
    (hf : K.SupT a (f-f')) (hg : K.SupT a (g-g')) :
    K.SupT a ((f+g)-(f'+g')) := by
  simpa only [sub_add_sub_comm] using hf.add hg

private lemma near_mul (hf : K.SupT 0 f) (hg : K.SupT 0 g')
    (df : K.SupT a (f-f')) (dg : K.SupT a (g-g')) :
    K.SupT a (f*g - f'*g') := by
  have h := ((hf.mul dg).mono (zero_add _).le).add ((df.mul hg).mono (add_zero _).le)
  simpa only [sub_mul, mul_sub, sub_add_sub_cancel] using h

variable {h p₁ r h' p₂ r' : ℋ Signal}

lemma First.add (x : s.First h p₁ r) (y : s.First h' p₂ r') :
    s.First (h+h') (p₁+p₂) (r+r') where
  host := x.host.add y.host
  full := x.full.add y.full
  ref := x.ref.add y.ref
  tiny := x.tiny.add y.tiny x.host.reg y.host.reg
  tight hb := (x.tight hb).add (y.tight hb) x.ref.reg y.ref.reg
  close := near_add x.close y.close
  rclose := near_add x.rclose y.rclose
  error := near_add x.error y.error

lemma First.mul (x : s.First h p₁ r) (y : s.First h' p₂ r') :
    s.First (h*h') (p₁*p₂) (r*r') where
  host := x.host.mul y.host
  full := x.full.mul y.full
  ref := x.ref.mul y.ref
  tiny := x.tiny.mul y.tiny x.host.reg y.host.reg
  tight hb := (x.tight hb).mul (y.tight hb) x.ref.reg y.ref.reg
  close := near_mul x.full.sup y.host.sup x.close y.close
  rclose := near_mul x.ref.sup y.host.sup x.rclose y.rclose
  error := near_mul x.full.sup y.ref.sup x.error y.error

lemma cx_add (u v : X 4 → ℝ) : cx (u+v) = cx u + cx v :=
  funext fun _ => Complex.ofReal_add ..

lemma cx_mul (u v : X 4 → ℝ) : cx (u*v) = cx u * cx v :=
  funext fun _ => Complex.ofReal_mul ..

lemma cx_zero : cx (0 : X 4 → ℝ) = 0 :=
  funext fun _ => Complex.ofReal_zero

/-! ### Consequences -/
variable {r₀ : ℋ (X 4 → ℝ)}

/-- Reference spectral compactness from color and extra Born smallness. -/
lemma Velocity.lead (hv : s.Velocity a (cx r₀))
    (ht : Ev W.Born → s.Tiny (s.m - 100*s.δ) (cx r₀)) :
    s.Lead a r₀ where
  reg := hv.reg
  sup := hv.sup
  t := hv.t
  trans := hv.dy
  space k hk := by
    by_cases hb : Ev W.Born
    · exact (ht hb k hk).tail
    · have hm := s.thick_min (Ev.not_iff.mpr hb)
      exact (hv.color k hk).tail.mono (by wp s)
  time k hk := (hv.color k hk).rect.u
  slow k hb hk := (ht hb k hk).coord 0

lemma Trio.lead (ht : s.Trio a h p₁ (cx r₀)) : s.Lead a r₀ :=
  ht.ref.lead ht.tight

lemma Trio.lead_host (ht : s.Trio a (cx r₀) p₁ r) : s.Lead 0 r₀ :=
  ht.host.lead (fun _ => ht.tiny.mono (by wp s))

lemma Trio.host_pd (ht : s.Trio a h p₁ r) (i : Fin 4) :
    s.K.SupT s.σ (pd i h) :=
  (ht.host.reg.sup_pd ht.host.sup (fun k hk => (ht.tiny k hk).coord i)).mono (zero_add _).le

private lemma small_of (d : s.K.SupT (s.σ - s.h) (f - cx r₀)) (h0 : Ev (r₀ = 0)) :
    s.K.SupT (-(s.h - s.σ)) f := by
  evrw [h0] at d
  simpa only [neg_sub, cx_zero, sub_zero] using d

variable {S : ℋ (Supply W)}

lemma Linked.link {ι : Type} {A : ℋ (Wave.LinearEq ι)}
    (l : s.Linked A) : Link s.strip s.c A :=
  fun z => (l z).factor

lemma Synced.agrees (v : s.Synced S) : Ev (S.M.Agrees W.deck.act W.patch) := by
  evt [v.used, s.table.valid, s.room, s.small] with h hv hr hs
  exact {
    valid := hv.act
    isOpen := Metric.isOpen_ball
    sub := (Metric.ball_subset_ball (by price)).trans hr
    coef z _ hx := h _ hx z.val
    reg i j _ hx := h _ hx (fun b x => (b.J x).inv j i)
    beta i _ hx := h _ hx (·.beta i)
    l i _ hx := h _ hx (fun b x => b.L x i)
    e i j _ hx := h _ hx (blade i j)
  }

lemma Synced.d (v : s.Synced S) {z} (hz : z.In .d) :
    s.Field 0 (cx (S.M.coef z)) :=
  v.tagged_b (Tagged.mono hz le_rfl (by decide))

lemma Synced.e (v : s.Synced S) (i j) :
    s.Velocity 0 (cx (S.M.e i j)) :=
  (v.blades i j).full

lemma Synced.γ (v : s.Synced S) (i j : Fin 2) :
    s.First (cx (S.H.γ i j)) (cx (S.P.γ i j)) (cx (S.R.γ i j)) := by
  simp only [Supply.H, Supply.P, Supply.R, sheet, Fin.sum_univ_two, cx_add, cx_mul]
  exact ((v.blades _ _).mul (v.blades _ _)).add ((v.blades _ _).mul (v.blades _ _))

lemma Synced.βzero (v : s.Synced S) (i : Fin 2) : Ev (S.H.β i = 0) := by
  evt [v.track, s.table.valid] with h hv
  funext x
  change W.deck.host.D _ (screen i) = 0
  rw [hv.straight _ (h x)]
  exact Axes.ne (E := X 4) (screen.ne_one i)

lemma Synced.drift (v : s.Synced S) :
    Gal.Drift s.strip (s.h - s.σ) S.P.β where
  mult i := (v.β i).full.mult
  sup i := small_of (v.β i).close (v.βzero i)

lemma Synced.drift_ref (v : s.Synced S) :
    Gal.Drift s.strip (s.h - s.σ) S.R.β where
  mult i := (v.β i).ref.mult
  sup i := small_of (v.β i).rclose (v.βzero i)

lemma Synced.metric (v : s.Synced S) (i j : Fin 2) :
    s.First (cx (S.H.metric i j)) (cx (S.P.metric i j)) (cx (S.R.metric i j)) := by
  simpa only [Principal.metric, cx_mul] using v.b.mul (v.γ i j)

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window
