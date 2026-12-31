module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearDiagonal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Prices for linear evolutions

`UWP`: well-posed with constants within budget. `UWPOn` asks this
uniformly on subintervals. Includes qualitative well-posedness, but also
controls responses (including lower levels when simultaneously available)
to sources of arbitrary time profile.

When well-posedness is known but with uncontrolled constants, to get
`UWPOn` at an energy level, we can rule out `Amplifies`: homogeneous solution
stays bounded by 2, has tiny initial value but final norm 1.
Here we can restrict to finite initial values (and e.g. real) and require
all the regularity available to such solutions. Uses the Duhamel upgrade.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll Ultra.Grow

section
namespace Ultra

open Set

private def leastCost (P : ℝ → Prop) : ℝ :=
  sInf {c | 0 ≤ c ∧ P c}

private theorem leastCost_spec {P : ℝ → Prop} (hm : Monotone P)
    {c} (hc : P c) :
    0 ≤ leastCost P ∧ leastCost P ≤ |c| ∧ P (leastCost P + 1) := by
  have hmem : |c| ∈ {x | 0 ≤ x ∧ P x} :=
    ⟨abs_nonneg _, hm (le_abs_self _) hc⟩
  have hb : BddBelow {x | 0 ≤ x ∧ P x} := ⟨0, fun _ h => h.1⟩
  refine ⟨le_csInf ⟨_,hmem⟩ (fun _ h => h.1), csInf_le hb hmem, ?_⟩
  obtain ⟨_, hx, hl⟩ := exists_lt_of_csInf_lt ⟨_, hmem⟩ (lt_add_one _)
  exact hm hl.le hx.2

/-- Uniformization with a monotone cost or threshold. -/
theorem Budget.uniform_mono (B : Budget)
    {α : Hy (Type*)} [∀ [UIdx], Nonempty α]
    (p : [UIdx] → α → Prop) (P : [UIdx] → α → ℝ → Prop)
    (hm : Ev (∀ x, Monotone (P x)))
    (h : ∀ x : ([UIdx] → α), Ev (p x) →
      ∃ C : Hy ℝ, C ≲[B] 1 ∧ Ev (P x C)) :
    ∃ C : Hy ℝ, C ≲[B] 1 ∧ Ev (0 < C) ∧ Ev (∀ x, p x → P x C) := by
  obtain ⟨C,hC,hpos,hb⟩ :=
    B.uniform p (fun x => leastCost (P x) + 1) (fun _ => 1) fun x hx => by
      obtain ⟨d, hd, he⟩ := h x hx
      have h₁ : Ev (0 ≤ leastCost (P x) ∧ leastCost (P x) ≤ |d|) :=
        filter_all _ => ⟨(leastCost_spec ((¡hm) x) ¡he).1,
          (leastCost_spec ((¡hm) x) ¡he).2.1⟩
      ugrow [h₁, hd]
  refine ⟨C, B.bound_one.mpr hC, hpos, ev_forall'.mpr fun x => ev_imp.mpr fun hx => ?_⟩
  obtain ⟨_, _, he⟩ := h x hx
  filter_upwards [hm,hb,hx,he] with i hm hb hx he
  refine hm x ?_ (leastCost_spec (hm x) he).2.2
  simpa only [abs_one,mul_one] using (le_abs_self _).trans (hb x hx)

end Ultra
end

section
namespace Micro

open Ultra Set

section Basics

variable {I : Hy Type}

/-- Well-posed with price controlled by budget `B`. -/
def UWP (B : Budget) (q : [UIdx] → ℝ → Gauge (Arr I))
    (a b : Hy ℝ) (L : [UIdx] → TrajOp I I) : Prop :=
  ∃ C : Hy ℝ, C ≲[B] 1 ∧ Ev (WP q a b L C)

/-- Well-posed with price controlled by budget `B`, uniformly on subintervals. -/
def UWPOn (B : Budget) (q : [UIdx] → ℝ → Gauge (Arr I))
    (T : Hy (Set ℝ)) (L : [UIdx] → TrajOp I I) : Prop :=
  ∃ C : Hy ℝ, C ≲[B] 1 ∧ Ev (WPOn q T L C)

variable {R : Hy ℝ → Hy ℝ → Prop} {B : Budget}
  {q : [UIdx] → ℝ → Gauge (Arr I)} {a b t r s : Hy ℝ}
  {L : [UIdx] → TrajOp I I} {S T : Hy (Set ℝ)}
  {x : [UIdx] → Arr I} {y z f : [UIdx] → Traj I}

/-! ## Path gauges -/

theorem pg_gbound_eval (h : GBound R (pg T q) y r)
    (ht : Ev (t ∈ T)) : GBound R (q t) (y t) r :=
  h.map (filter_all _ => fun _ h => (pathBall h).bound _ ¡ht)

theorem pg_gbound_mono (h : GBound R (pg T q) y r)
    (hs : Ev (S ⊆ T)) : GBound R (pg S q) y r :=
  h.map (filter_all _ => fun _ h => (pathBall h).mono ¡hs)

theorem pg_gbound_congr (h : GBound R (pg T q) y r)
    (he : Ev (EqOn y z T)) : GBound R (pg T q) z r :=
  h.map (filter_all _ => fun _ h => (pathBall h).congr ¡he)

theorem pg_gbound_iff [GRel R B] (hq : Ev (∀ t ∈ T, (q t).Valid)) :
    GBound R (pg T q) y r ↔ Ev (ContinuousOn y T) ∧
      ∀ t : Hy ℝ, Ev (t ∈ T) → GBound R (q t) (y t) r := by
  refine ⟨fun h => ⟨h.mem.mono pg_cont, fun _ => pg_gbound_eval h⟩, ?_⟩
  rintro ⟨hc,h⟩
  obtain ⟨C,hC,hpos,hb⟩ := gbound_uniform _ q y (fun _ => r) hq h
  exact ⟨C * |r|, filter_all _ =>
    ⟨mul_nonneg (¡hpos).le (abs_nonneg _), ¡hc, ¡hb⟩, GRel.scale hC r⟩

variable {w : [UIdx] → Wt I}

theorem wpg_gbound_iff [GRel R B] :
    GBound R (wpg T w) y r ↔ Ev (ContinuousOn y T) ∧
      ∀ t : Hy ℝ, Ev (t ∈ T) → RBall R w (y t) r :=
  pg_gbound_iff (.of_forall fun _ _ => wg_valid _)

theorem wpg_gbound_eval (h : GBound R (wpg T w) y r)
    (ht : Ev (t ∈ T)) : RBall R w (y t) r :=
  pg_gbound_eval h ht

theorem wpg_evValid (T : Hy (Set ℝ)) (w : [UIdx] → Wt I) :
    EvValid (wpg T w) :=
  Ev.of_forall (wpg_valid ..)

theorem rball_uniform [GRel R B]
    (h : ∀ t : Hy ℝ, Ev (t ∈ T) → RBall R w (y t) r) :
    ∃ C : Hy ℝ, R C r ∧ Ev (0 ≤ C) ∧ Ev (BallOn T w y C) :=
  (wg_evValid w).uniform_const (fun t => t ∈ T) y r h

variable {J : Hy Type} {v : [UIdx] → Wt J} {A : [UIdx] → ℝ → Op I J}

theorem rbd_uniform [GRel R B]
    (h : ∀ t : Hy ℝ, Ev (t ∈ T) → RBd R w v (A t) r) :
    ∃ C : Hy ℝ, R C r ∧ Ev (0 ≤ C) ∧ Ev (BdOn T w v A C) :=
  (opGauge_evValid w v).uniform_const (fun t => t ∈ T) A r h

/-! ## WP with prices -/

namespace UWP

variable (h : UWP B q a b L)
include h

theorem mono {B'} (hle : B ≤ B') : UWP B' q a b L :=
  let ⟨_,hc,hw⟩ := h
  ⟨_,hc.mono hle,hw⟩

theorem ev : Ev (∃ C, WP q a b L C) :=
  let ⟨_,_,hw⟩ := h
  hw.mono fun h => ⟨_,h⟩

theorem le : Ev (a ≤ b) := h.ev.mono fun h => h.choose_spec.le

theorem solve (hx : Ev ((q a).mem x)) (hf : Ev ((pg (Icc a b) q).mem f)) :
    Ev (TrajSol q a b L x f (wpSolve q a b L (x,f))) :=
  filter_all _ => (¡(h.ev)).choose_spec.solve ¡hx ¡hf

theorem est_major [GRel R B]
    (hy : Ev (TrajSol q a b L x f y)) (hf : Ev ((pg (Icc a b) q).mem f))
    (hx : GBound R (q a) x r) (ht : Ev (t ∈ Icc a b))
    {d : Hy (ℝ → ℝ)}
    (hd : Ev (ContinuousOn d (Icc a t)))
    (hb : Ev (∀ u ∈ Icc a t, q u (f u) (d u)))
    (hi : R (∫ u in a..t, d u) r) :
    GBound R (q t) (y t) r := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨s,hx,hs⟩ := hx
  exact ⟨C * (s + ∫ u in a..t, d u),
    filter_all _ => (¡h).est ¡hy ¡hf ¡hx ¡ht ¡hd ¡hb,
    by simpa only [one_mul] using GRel.mul_right hC (GRel.add hs hi)⟩

theorem bound_at [GRel R B]
    (hy : Ev (TrajSol q a b L x f y))
    (hx : GBound R (q a) x r)
    (hf : GBound R (pg (Icc a b) q) f s)
    (hlen : (b-a) * s ≲[B] r) :
    GBound R (pg (Icc a b) q) y r := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨p,hx,hp⟩ := hx
  obtain ⟨d,hf,hd⟩ := hf
  refine ⟨C * (p + (b-a)*d), filter_all _ => (¡h).bound ¡hy ¡hx ¡hf, ?_⟩
  simpa only [one_mul] using GRel.mul_right hC
    (GRel.add hp (GRel.post (GRel.mul_right (.refl _) hd) hlen))

theorem bound [GRel R B]
    (hlen : b - a ≲[B] 1)
    (hy : Ev (TrajSol q a b L x f y))
    (hx : GBound R (q a) x r)
    (hf : GBound R (pg (Icc a b) q) f r) :
    GBound R (pg (Icc a b) q) y r :=
  h.bound_at hy hx hf (by simpa only [one_mul] using hlen.mul (.refl r))

theorem bound_zero [GRel R B]
    (hy : Ev (TrajSol q a b L x 0 y))
    (hx : GBound R (q a) x r) :
    GBound R (pg (Icc a b) q) y r :=
  let ⟨_,hc,h⟩ := h
  let ⟨_,hx,hs⟩ := hx
  ⟨_, filter_all _ => (¡h).bound_zero ¡hy ¡hx,
    by simpa only [one_mul] using GRel.mul_right hc hs⟩

end UWP

theorem UWP.flow_bd (h : UWP B (fixedQ w) a b L) :
    OBd B w w (wpFlow (fixedQ w) a b L) 1 :=
  let ⟨_,hc,h⟩ := h
  ⟨_, h.mono WP.flow_bd, hc⟩

namespace UWPOn

variable (h : UWPOn B q T L)
include h

theorem mono {B'} (hle : B ≤ B') : UWPOn B' q T L :=
  let ⟨_,hc,h⟩ := h
  ⟨_,hc.mono hle,h⟩

theorem ev : Ev (∃ C, WPOn q T L C) :=
  let ⟨_,_,h⟩ := h
  h.mono fun h => ⟨_,h⟩

theorem restrict (hs : Ev (S ⊆ T)) : UWPOn B q S L :=
  let ⟨_,hc,h⟩ := h
  ⟨_, hc, filter_all _ => (¡h).restrict ¡hs⟩

theorem wp (hab : Ev (a ≤ b)) (hs : Ev (Icc a b ⊆ T)) :
    UWP B q a b L :=
  let ⟨_,hc,h⟩ := h
  ⟨_, hc, filter_all _ => (¡h).wp ¡hab ¡hs⟩

omit h

theorem mk
    (hp : ∀ a b : Hy ℝ, Ev (a ≤ b) → Ev (Icc a b ⊆ T) → UWP B q a b L) :
    UWPOn B q T L :=
  let ⟨_,hc,hpos,h⟩ := B.uniform_mono
    (fun i : ℝ × ℝ => i.1 ≤ i.2 ∧ Icc i.1 i.2 ⊆ T)
    (fun i => WP q i.1 i.2 L)
    (.of_forall fun _ _ _ hle g => WP.mono g hle)
    (fun _ hi => hp _ _ hi.left hi.right)
  ⟨_, hc, filter_all _ =>
    ⟨(¡hpos).le, fun hab hs => (¡h) (_,_) ⟨hab,hs⟩⟩⟩

end UWPOn

theorem UWP.base_iff :
    UWP Budget.base q a b L ↔ ∃ C : ℝ, Ev (WP q a b L C) := by
  constructor
  · rintro ⟨_,hc,h⟩
    obtain ⟨C,hb⟩ := bound_one_iff.mp (Budget.bound_base.mp hc)
    exact ⟨C, filter_all _ => (¡h).mono ((le_abs_self _).trans ¡hb)⟩
  · rintro ⟨C,h⟩
    exact ⟨C, by ugrow [], h⟩

theorem UWPOn.base_iff :
    UWPOn Budget.base q T L ↔ ∃ C : ℝ, 0 < C ∧ Ev (WPOn q T L C) := by
  constructor
  · rintro ⟨_,hc,h⟩
    obtain ⟨C,hb⟩ := bound_one_iff.mp (Budget.bound_base.mp hc)
    exact ⟨max C 1, lt_max_of_lt_right zero_lt_one, filter_all _ =>
      (¡h).mono (le_max_of_le_left ((le_abs_self _).trans ¡hb))⟩
  · rintro ⟨C,-,h⟩
    exact ⟨C, by ugrow [], h⟩

/-! ## Perturbations -/

open Real in
theorem WP.perturb' {ι : Type} {q : ℝ → Gauge (Arr ι)} {a b C N : ℝ}
    {L P : TrajOp ι ι}
    (h : WP q a b L C) (hp : RetardedBd q q a b P N) :
    WP q a b (L + P) (exp (2*C*N*(b-a) + 1) * (2*C)) := by
  have hC := h.nonneg
  have hp0 := hp.nonneg
  have hlen := sub_nonneg.mpr h.le
  have hd : 0 < b-a+1 := by positivity
  refine (h.perturb_of_pos hp (k := 2*C*N + (b-a+1)⁻¹)
    (by positivity) (le_add_of_nonneg_right (by positivity))).mono ?_
  rw [add_mul]
  gcongr
  rw [← div_eq_inv_mul, div_le_one hd]
  exact le_add_of_nonneg_right zero_le_one

variable {P : [UIdx] → TrajOp I I} {N : Hy ℝ}

theorem UWP.perturb_of_exp {C : Hy ℝ} (hc : C ≲[B] 1) (h : Ev (WP q a b L C))
    (hp : Ev (RetardedBd q q a b P N))
    (hexp : Real.exp (2*C*N*(b-a) + 1) ≲[B] 1) :
    UWP B q a b (L + P) :=
  ⟨Real.exp (2*C*N*(b-a) + 1) * (2*C), by ugrow [hexp, hc],
    filter_all _ => (¡h).perturb' ¡hp⟩

private theorem exp_one {x : Hy ℝ} (hx : x ≲ 1) : Real.exp x ≲ 1 :=
  let ⟨d,he⟩ := bound_one_iff.mp hx
  bound_one_iff.mpr ⟨Real.exp d, he.mono fun h => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans h)⟩

theorem UWP.perturb (h : UWP B q a b L)
    (hp : Ev (RetardedBd q q a b P N)) (htiny : N*(b-a) ≺₀[B] 1) :
    UWP B q a b (L + P) :=
  let ⟨_,hc,h⟩ := h
  perturb_of_exp hc h hp (B.of_bound (exp_one (by ugrow [hc, htiny])))

theorem UWP.perturb_base (h : UWP Budget.base q a b L)
    (hp : Ev (RetardedBd q q a b P N)) (hlen : N*(b-a) ≲ 1) :
    UWP Budget.base q a b (L + P) :=
  let ⟨_,hc,h⟩ := h
  perturb_of_exp hc h hp (Budget.base.of_bound (exp_one (by ugrow [hc, hlen])))

-- Shortcut: instantaneous perturbation tiny on the interval,
-- length itself within budget.

theorem UWPOn.perturb
    {G : [UIdx] → ℝ → Op I I}
    (h : UWPOn B (fixedQ w) T L)
    (hlen : ∀ a b : Hy ℝ, Ev (a ≤ b) → Ev (Icc a b ⊆ T) → b-a ≲[B] 1)
    (hc : Ev (∀ a b, Icc a b ⊆ T → ∀ y, (wpg (Icc a b) w).mem y →
      ContinuousOn (instant G y) (Icc a b)))
    (hb : ∀ t : Hy ℝ, Ev (t ∈ T) → RBd B.Little w w (G t) 1) :
    UWPOn B (fixedQ w) T (L + instant G) := by
  obtain ⟨c,hd,hpos,hb⟩ := rbd_uniform hb
  refine .mk fun a b hab hs => (h.wp hab hs).perturb (N := c) ?_ (by
    ugrow [hd, hlen a b hab hs])
  exact filter_all _ => .of_instant ¡hpos
    (fun t ht _ _ hx => ((¡hb) t ((¡hs) ht)).ap hx) ((¡hc) _ _ ¡hs)

/-! ## Logarithmic subdivision -/

section
open Real

/-- An exponential budget bound transfers to a comparable nonnegative argument. -/
theorem exp_cost {x y : Hy ℝ} (hy : Ev (0 ≤ y)) (hx : x ≲ y)
    (he : exp y ≲[B] 1) : exp x ≲[B] 1 := by
  obtain ⟨C,-,hC⟩ := hx
  obtain ⟨n,hn⟩ := exists_nat_gt C
  have hb : exp y ^ n ≲[B] 1 := by simpa only [one_pow] using he.pow n
  refine Budget.Bound.trans (.of_le (.of_forall (exp_pos _).le) ?_) hb
  filter_upwards [hy, hC] with i hy hC
  rw [← exp_nat_mul, exp_le_exp]
  exact (le_abs_self _).trans (hC.trans (by rw [abs_of_nonneg hy]; gcongr))

theorem exp_cost_log {x k : Hy ℝ} (hk : Ev (1 ≤ k)) (hk' : k ≲[B] 1)
    (hx : x ≲ Real.log k) : exp x ≲[B] 1 :=
  exp_cost (hk.mono Real.log_nonneg) hx
    (.trans (.of_le (.of_forall (exp_pos _).le)
      (hk.mono fun h => (Real.exp_log (zero_lt_one.trans_le h)).le)) hk')

theorem pow_cost {x : Hy ℝ} {n : Hy ℕ}
    (hx : Ev (0 ≤ x)) (hx' : x ≲ 1)
    (he : exp n ≲[B] 1) :
    x^n ≲[B] 1 := by
  have hb : exp (n*x) ≲[B] 1 :=
    exp_cost (.of_forall (Nat.cast_nonneg _)) (by ugrow [hx']) he
  refine Budget.Bound.trans (.of_le (hx.mono fun h => pow_nonneg h _) ?_) hb
  exact hx.mono fun h => by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ h ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _)) _

private theorem exp_ceil_cost {x : Hy ℝ} (hx : Ev (0 ≤ x)) (he : exp x ≲[B] 1) :
    exp ⌈x⌉₊ ≲[B] 1 := by
  have hb : exp (x + 1) ≲[B] 1 := by
    simp only [exp_add]
    ugrow [he]
  exact Budget.Bound.trans (.of_le (.of_forall (exp_pos _).le)
    (hx.mono fun h => exp_le_exp.mpr (Nat.ceil_lt_add_one h).le)) hb

theorem UWP.subdivide {δ : Hy ℝ} (hδ : Ev (0 < δ))
    (hlen : exp ((b-a)/δ) ≲[B] 1) (hex : Ev (∃ C, WP q a b L C))
    (hloc : ∀ u v : Hy ℝ, Ev (u ≤ v) → Ev (Icc u v ⊆ Icc a b) →
      Ev (v-u ≤ δ) → UWP Budget.base q u v L) :
    UWP B q a b L := by
  obtain ⟨D,hD⟩ := ev_exists.mp hex
  obtain ⟨C,hC,-,hs⟩ := Budget.base.uniform_mono
    (fun p : ℝ × ℝ => p.1 ≤ p.2 ∧ Icc p.1 p.2 ⊆ Icc a b ∧ p.2-p.1 ≤ δ)
    (fun p => WP q p.1 p.2 L)
    (.of_forall fun _ _ _ he h => h.mono he)
    (fun _ h => hloc _ _ h.left h.right.left h.right.right)
  let K : Hy ℝ := max C 1
  have hK : K ≲ 1 :=
    (Budget.bound_base.mp (Budget.base.bound_one.mpr (Budget.base.max_ok
      (Budget.base.bound_one.mp hC) (Budget.base.const _))))
  have hl : Ev (0 ≤ (b-a)/δ) :=
    filter_all _ => div_nonneg (sub_nonneg.mpr (¡hD).le) (¡hδ).le
  refine ⟨_, pow_cost (.of_forall (le_max_of_le_right zero_le_one)) hK
    (exp_ceil_cost hl hlen), ?_⟩
  filter_upwards [hD,hδ,hs] with i hd hδ hs
  refine hd.subdivide (le_max_right ..) hδ.le
    (fun _ _ h s d => (hs (_,_) ⟨h,s,d⟩).mono (le_max_left ..)) ?_
  exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)

end

end Basics

/-! ## Bounded-solution test -/

section Growth

variable {M : Type}

/-- Internally normalized test solution on a subinterval. -/
structure NormTest (w : Wt M) (T : Set ℝ) (L : TrajOp M M)
    (a b : ℝ) (x : Arr M) (y : Traj M) : Prop where
  le : a ≤ b
  sub : Icc a b ⊆ T
  sol : TrajSol (fixedQ w) a b L x 0 y
  bound : BallOn (Icc a b) w y 2
  endpoint : wnorm w (y b) = 1

/-- A sufficient set of initial data for testing the flow. -/
structure TestSet (w : Wt M) (P : Arr M → Prop) : Prop where
  smul {x} (c : ℝ) : P x → P (c • x)
  span {x : Arr M} {r} : FinSupp x → Ball w x r →
    ∃ y z, P y ∧ P z ∧ Ball w y r ∧ Ball w z r ∧ x = y + Complex.I • z

theorem TestSet.finite_data (w : Wt M) : TestSet w FinSupp where
  smul c h := h.rsmul c
  span hx hb := ⟨_,0,hx,.zero,hb,Ball.zero.mono hb.nonneg, by rw [smul_zero, add_zero]⟩

variable {w : Wt M} {T : Set ℝ} {P : Arr M → Prop} {L : TrajOp M M}
  {a b C : ℝ} {x : Arr M} {y : Traj M}

private theorem wnorm_rsmul_aux (hx : Fits w x) (c : ℝ) :
    wnorm w (c • x) = |c| * wnorm w x :=
  (wg_valid w).norm_smul c hx

/-- Testing on normalized trajectories costs a factor two. -/
theorem bound_of_normTest (hp : TestSet w P)
    (hC : 0 ≤ C)
    (h : ∀ a b x y, NormTest w T L a b x y → P x → 1 ≤ C * wnorm w x)
    (hab : a ≤ b) (hs : Icc a b ⊆ T)
    (hy : TrajSol (fixedQ w) a b L x 0 y) (hx : P x) :
    Ball w (y b) (2*C * wnorm w x) := by
  let p := wpg (Icc a b) w
  let d := p.norm y
  have hpv : p.Valid := wpg_valid ..
  have hd : PathBall (Icc a b) (fixedQ w) y d := hpv.self hy.mem
  refine (hd.ballOn _ (right_mem_Icc.mpr hab)).mono ?_
  rcases hd.nonneg.eq_or_lt with he | hpos
  · exact he ▸ mul_nonneg (mul_nonneg zero_le_two hC) (wnorm_nonneg ..)
  obtain ⟨t,ht,hlt⟩ : ∃ t ∈ Icc a b, d/2 < wnorm w (y t) := by
    by_contra! hn
    exact (half_lt_self hpos).not_ge
      (hpv.norm_le ⟨(half_pos hpos).le, hd.cont, fun _ ht =>
        (hd.ballOn _ ht).fits.ball_iff.mpr (hn _ ht)⟩)
  let z := wnorm w (y t)
  have hz : 0 < z := (half_pos hpos).trans hlt
  have hdt : d ≤ 2*z := by rw [mul_comm]; exact (div_lt_iff₀ zero_lt_two).mp hlt |>.le
  have hst : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hu : NormTest w T L a t (z⁻¹ • x) (z⁻¹ • y) := by
    refine ⟨ht.1,hst.trans hs,?_,?_,?_⟩
    · simpa only [hy.init, smul_zero, Complex.coe_smul] using
        (hy.restrict hst).smul (fixedQ_good ..) (z⁻¹ : ℝ)
    · intro s hs
      refine ((hd.ballOn _ (hst hs)).rsmul _).mono ?_
      rwa [abs_of_pos (inv_pos.mpr hz), inv_mul_le_iff₀ hz, mul_comm]
    · rw [Pi.smul_apply, wnorm_rsmul_aux (hd.ballOn _ ht).fits,
        abs_of_pos (inv_pos.mpr hz)]
      exact inv_mul_cancel₀ hz.ne'
  have hx' : Fits w x := hy.init ▸ (hd.ballOn _ (left_mem_Icc.mpr hab)).fits
  have hl := h _ _ _ _ hu (hp.smul _ hx)
  rw [wnorm_rsmul_aux hx', abs_of_pos (inv_pos.mpr hz), mul_left_comm,
    le_inv_mul_iff₀ hz, mul_one] at hl
  rw [mul_assoc]
  exact hdt.trans (mul_le_mul_of_nonneg_left hl zero_le_two)

/-- Qualitative input about the two adjacent levels.
Suffices for homogeneous-solution tests to control the full price at `hi`. -/
structure PairWP (T : Set ℝ) (hi lo : Wt M) (G : ℝ → Op M M) : Prop where
  le : lo ≤ hi
  compact : CompactWt hi lo
  cont : EntryContinuousOn T G
  maps : MapsOn T hi lo G
  high : ∃ C, WPOn (fixedQ hi) T (instant G) C
  low : ∃ C, WPOn (fixedQ lo) T (instant G) C

variable {G : ℝ → Op M M} {hi lo : Wt M}

namespace PairWP

variable (g : PairWP T hi lo G)
include g

theorem restrict {S} (hs : S ⊆ T) : PairWP S hi lo G where
  le := g.le
  compact := g.compact
  cont := g.cont.mono hs
  maps := g.maps.restrict hs
  high := let ⟨_,h⟩ := g.high; ⟨_,h.restrict hs⟩
  low := let ⟨_,h⟩ := g.low; ⟨_,h.restrict hs⟩

theorem upgrade_fin (hC : 0 ≤ C)
    (h : ∀ a b, a ≤ b → Icc a b ⊆ T → ∀ x, FinSupp x → ∀ r,
      Ball hi x r → Ball hi (wpFlow (fixedQ hi) a b (instant G) x) (C*r)) :
    WPOn (fixedQ hi) T (instant G) C := by
  obtain ⟨_,hl⟩ := g.low
  obtain ⟨_,hh⟩ := g.high
  apply hl.upgrade_fin g.compact g.maps g.cont hC
  intro a b hab hs x hx r hr
  rw [(hh.wp hab hs).flow_eq_of_le (hl.wp hab hs) g.le hr.fits]
  exact h a b hab hs x hx r hr

theorem of_normTest (hp : TestSet hi P)
    (hC : 0 ≤ C)
    (h : ∀ a b x y, NormTest hi T (instant G) a b x y → P x → 1 ≤ C * wnorm hi x) :
    WPOn (fixedQ hi) T (instant G) (4*C) := by
  obtain ⟨_,hh⟩ := g.high
  apply g.upgrade_fin (by positivity)
  intro a b hab hs x hx r hr
  obtain ⟨y,z,py,pz,hy,hz,rfl⟩ := hp.span hx hr
  have aux x (hx : P x) (hr : Ball hi x r) :
      Ball hi (wpFlow (fixedQ hi) a b (instant G) x) (2*C*r) :=
    (bound_of_normTest hp hC h hab hs (hh.flow_sol hab hs hr.fits) hx).mono
      (mul_le_mul_of_nonneg_left hr.wnorm_le (by positivity))
  rw [map_add, map_smul]
  refine ((aux y py hy).add ((aux z pz hz).smul Complex.I)).mono ?_
  rw [Complex.norm_I, one_mul]
  exact le_of_eq (by ring)

end PairWP

end Growth

variable {I : Hy Type}

/-- A homogeneous solution on a subinterval amplifying a tiny input. -/
structure Amplifies (B : Budget)
    (w : [UIdx] → Wt I) (T : Hy (Set ℝ)) (L : [UIdx] → TrajOp I I)
    (a b : Hy ℝ) (x : [UIdx] → Arr I) (y : [UIdx] → Traj I) : Prop where
  test : Ev (NormTest w T L a b x y)
  tiny : RBall B.Little w x 1

variable {B : Budget} {w hi lo : [UIdx] → Wt I}
  {T : Hy (Set ℝ)} {L : [UIdx] → TrajOp I I}
  {a b : Hy ℝ} {x : [UIdx] → Arr I} {y : [UIdx] → Traj I}
  {G : [UIdx] → ℝ → Op I I}

namespace Amplifies

variable (h : Amplifies B w T L a b x y)
include h

theorem le : Ev (a ≤ b) := h.test.mono NormTest.le

theorem sub : Ev (Icc a b ⊆ T) := h.test.mono NormTest.sub

theorem sol : Ev (TrajSol (fixedQ w) a b L x 0 y) :=
  h.test.mono NormTest.sol

theorem path : y ≲g[wpg (Icc a b) w] 1 :=
  ⟨2, h.test.mono fun g =>
    ⟨zero_le_two, pg_cont g.sol.mem, g.bound⟩, by ugrow []⟩

theorem endpoint : Ev (wnorm w (y b) = 1) :=
  h.test.mono NormTest.endpoint

theorem false_of_tiny (ht : RBall B.Little w (y b) 1) : False := by
  ugrow [ht.norm, h.endpoint]

theorem false_of_path (ht : y ≺₀g[B, wpg (Icc a b) w] 1) : False :=
  h.false_of_tiny (wpg_gbound_eval ht (h.le.mono right_mem_Icc.mpr))

theorem not_wp : ¬ UWPOn B (fixedQ w) T L :=
  fun g => h.false_of_path ((g.wp h.le h.sub).bound_zero h.sol h.tiny)

end Amplifies

theorem UWPOn.of_test
    (g : Ev (PairWP T hi lo G))
    {P : [UIdx] → Arr I → Prop} (hp : Ev (TestSet hi P))
    (h : ∀ (a b : Hy ℝ) (x : [UIdx] → Arr I) (y : [UIdx] → Traj I),
      Amplifies B hi T (instant G) a b x y → Ev (P x) → False) :
    UWPOn B (fixedQ hi) T (instant G) := by
  obtain ⟨C,hC,hpos,hb⟩ := B.uniform
    (fun i : ℝ × ℝ × Arr I × Traj I =>
      NormTest hi T (instant G) i.1 i.2.1 i.2.2.1 i.2.2.2 ∧ P i.2.2.1)
    (fun _ => 1) (fun i => wnorm hi i.2.2.1)
    (fun i hi' => by
      by_contra hn
      refine h _ _ _ _ ⟨hi'.left, RBall.iff.mpr ⟨?_, .inr hn⟩⟩ hi'.right
      exact hi'.left.mono fun t => t.sol.init ▸
        (t.bound _ (left_mem_Icc.mpr t.le)).fits)
  refine ⟨4*C, by ugrow [hC], ?_⟩
  filter_upwards [g,hp,hpos,hb] with _ g hp hc hb
  refine g.of_normTest hp hc.le ?_
  intro a b x y h hx
  simpa only [abs_one, abs_of_nonneg (wnorm_nonneg ..)]
    using hb (a,b,x,y) ⟨h,hx⟩

theorem UWPOn.of_test_fin (g : Ev (PairWP T hi lo G))
    (h : ∀ (a b : Hy ℝ) (x : [UIdx] → Arr I) (y : [UIdx] → Traj I),
      Amplifies B hi T (instant G) a b x y → Ev (FinSupp x) → False) :
    UWPOn B (fixedQ hi) T (instant G) :=
  of_test g (.of_forall (TestSet.finite_data _)) h

theorem TrajSol.upgrade {I : Type} {hi lo : Wt I} {a b : ℝ}
    {L : TrajOp I I} {x : Arr I} {y f : Traj I}
    {C D : ℝ} (hy : TrajSol (fixedQ lo) a b L x f y)
    (hle : lo ≤ hi)
    (gh : WP (fixedQ hi) a b L C)
    (gl : WP (fixedQ lo) a b L D)
    (hx : Fits hi x) (hf : (wpg (Icc a b) hi).mem f) :
    TrajSol (fixedQ hi) a b L x f y := by
  obtain ⟨z,hz⟩ := gh.ex hx hf
  exact ⟨pg_congr hz.mem (gl.unique (hz.wmono hle) hy),
    hy.init, hy.deriv⟩

theorem Amplifies.upgrade (h : Amplifies B lo T L a b x y)
    (hfin : Ev (FinSupp x)) (hle : Ev (lo ≤ hi))
    (gh : Ev (∃ C, WPOn (fixedQ hi) T L C))
    (gl : Ev (∃ C, WPOn (fixedQ lo) T L C)) :
    Ev (TrajSol (fixedQ hi) a b L x 0 y) := by
  filter_upwards [h.test,hfin,hle,gh,gl] with _ h hf he gh gl
  exact h.sol.upgrade he (gh.choose_spec.wp h.le h.sub) (gl.choose_spec.wp h.le h.sub)
    (hf.fits _) (wpg_valid ..).zero_mem

theorem Amplifies.tiny_below (h : Amplifies B hi T L a b x y)
    (hle : Ev (lo ≤ hi)) (g : UWPOn B (fixedQ lo) T L) :
    y ≺₀g[B, wpg (Icc a b) lo] 1 :=
  (g.wp h.le h.sub).bound_zero
    (filter_all _ => (¡(h.sol)).wmono ¡hle)
    (GBound.map h.tiny (hle.mono fun he _ hx => Ball.wmono hx he))

/-! ## Smoothing comparison -/

/-- Ascend one level by comparison with an equation already controlled there.
`low` here need not be the same lower level used in `PairWP`. -/
theorem UWPOn.ascend {F : [UIdx] → ℝ → Op I I}
    {low : [UIdx] → Wt I}
    (pair : Ev (PairWP T hi lo G))
    (hle : Ev (low ≤ hi))
    (g : UWPOn B (fixedQ low) T (instant G))
    (f : UWPOn B (fixedQ hi) T (instant F))
    (hlen : ∀ a b : Hy ℝ, Ev (a ≤ b) → Ev (Icc a b ⊆ T) → b-a ≲[B] 1)
    (hc : Ev (∀ a b, Icc a b ⊆ T → ∀ z, (wpg (Icc a b) hi).mem z →
      ContinuousOn (instant (G-F) z) (Icc a b)))
    (hd : ∀ t : Hy ℝ, Ev (t ∈ T) → OBd B low hi (G t - F t) 1) :
    UWPOn B (fixedQ hi) T (instant G) := by
  apply of_test_fin pair
  intro a b x y h _
  have hh : Ev (TrajSol (fixedQ hi) a b (instant F) x
      (instant (G-F) y) y) := by
    filter_upwards [h.sol] with _ hy
    refine ⟨hy.mem,hy.init,?_⟩
    rw [map_sub, LinearMap.sub_apply, add_sub_cancel]
    simpa only [add_zero] using hy.deriv
  refine h.false_of_path ((f.wp h.le h.sub).bound
    (hlen _ _ h.le h.sub) hh h.tiny (wpg_gbound_iff.mpr ⟨?_, ?_⟩))
  · exact filter_all _ => (¡hc) _ _ ¡(h.sub) _ (¡(h.sol)).mem
  · intro t ht
    have hw := wpg_gbound_eval (h.tiny_below hle g) ht
    simpa only [instant_apply, Pi.sub_apply, one_mul] using
      (hd t (filter_all _ => (¡(h.sub)) ¡ht)).ap_right hw

end Micro
end

namespace Micro

open Ultra Finset

/-! ## Cubes of linear evolutions -/

section

variable {I : Type} {T : Set ℝ} {s : Finset ℕ}

theorem PathDerivOn.cdif {y z : Cu (Traj I)} (h : OnCube s (PathDerivOn T y z)) :
    PathDerivOn T (cdif s y) (cdif s z) := by
  induction s using Finset.induction_on generalizing y z with
  | empty => simpa only [cdif_empty] using! h.vertex Subset.rfl
  | @insert i s hi ih =>
    rw [cdif_insert hi, cdif_insert hi]
    exact (ih ((h.shift (singleton_subset_iff.mpr (mem_insert_self ..))).subset
      (subset_insert _ _))).sub (ih (h.subset (subset_insert _ _)))

private theorem wpg_cdif {w : Wt I} {y : Cu (Traj I)}
    (h : OnCube s ((wpg T w).mem y)) :
    (wpg T w).mem (cdif s y) := by
  induction s using Finset.induction_on generalizing y with
  | empty => simpa only [cdif_empty] using! h.vertex Subset.rfl
  | @insert i s hi ih =>
    rw [cdif_insert hi]
    exact (wpg_valid _ _).sub_mem
      (ih ((h.shift (singleton_subset_iff.mpr (mem_insert_self ..))).subset
        (subset_insert _ _))) (ih (h.subset (subset_insert _ _)))

theorem TrajSol.cdif {a b : ℝ} {w : Wt I}
    {x : Cu (Arr I)} {y f : Cu (Traj I)} {L : Cu (TrajOp I I)}
    (h : OnCube s (TrajSol (fixedQ w) a b L x f y)) :
    TrajSol (fixedQ w) a b (vertex s L) (cdif s x)
      ((∑ t ∈ s.powerset.erase s, cdif (s \ t) (cshift t L) (cdif t y)) + cdif s f)
      (cdif s y) where
  mem := wpg_cdif (fun _ ht => (h ht).mem)
  init := (cdif_apply s y a).trans (cdif_congr (fun _ ht => (h ht).init))
  deriv := by
    have hd : OnCube s (PathDerivOn (Set.Icc a b) y (L y + f)) :=
      fun _ ht => (h ht).deriv
    have hb : Biadditive (fun (z : Traj I) (M : TrajOp I I) => M z) :=
      ⟨fun _ _ _ => map_add .., fun _ _ _ => rfl⟩
    have e := PathDerivOn.cdif hd
    rw [cdif_add, cdif_bilinear hb, ← add_sum_erase _ _ (mem_powerset.mpr Subset.rfl),
      show s \ s = ∅ from sdiff_self, cdif_empty, vertex_cshift, empty_union, add_assoc] at e
    exact e
end

private theorem sum_charge {E : Hy Type} [∀ [UIdx], AddCommGroup E]
    [∀ [UIdx], Module ℝ E] {p : [UIdx] → Gauge E} (hp : EvValid p)
    {ι : Type} [Nonempty ι] {s : Hy (Finset ι)} {f : [UIdx] → ι → E}
    {R} {B : Budget} [GRel R B] {r : Hy ℝ}
    (hs : ↑s.card ≲[B] 1)
    (h : ∀ i : Hy ι, Ev (i ∈ s) → GBound R p (f i) r) :
    GBound R p (∑ i ∈ s, f i) r := by
  obtain ⟨c,hc,-,hb⟩ := hp.uniform_const _ f r h
  refine ⟨↑s.card*c, ?_,
    by simpa only [one_mul] using GRel.mul_right hs hc⟩
  filter_upwards [hp.ev,hb] with _ hp hb
  simpa only [sum_const, nsmul_eq_mul] using hp.sum hb

variable {I : Hy Type} {R : Hy ℝ → Hy ℝ → Prop} {B : Budget}
  {a b : Hy ℝ} {Q : Hy Ultra.Box} {r : Hy ℝ} {d : ℕ}

section
variable [GRel R B]
  (w : [UIdx] → Finset ℕ → Wt I)
  {L : [UIdx] → Cu (TrajOp I I)}
  {x : [UIdx] → Cu (Arr I)}
  {y f : [UIdx] → Cu (Traj I)}
  (hl : b-a ≲[B] 1)

-- Axis system has
-- standard-bounded dimension; induction external in this dimension.

local notation "Σq" => Hy (Finset ℕ)

variable
  (hy : ∀ s : Σq, Ev (s ⊆ Q.axes) → Ev (OnCube s (TrajSol (fixedQ (w s)) a b L x f y)))
  (hp : ∀ s : Σq, Ev (s ⊆ Q.axes) → UWP B (fixedQ (w s)) a b (vertex s L))
  (hx : ∀ s : Σq, Ev (s ⊆ Q.axes) → RBall R (w s) (cdif s x) (Q.step s * r))
  (hf : ∀ s : Σq, Ev (s ⊆ Q.axes) → GBound R (wpg (Set.Icc a b) (w s)) (cdif s f) (Q.step s * r))
  (hL : ∀ s t : Σq, Ev (s ⊆ Q.axes) → Ev (t ⊂ s) →
    GBound B.Bound ((wpg (Set.Icc a b) (w t)).op (wpg (Set.Icc a b) (w s)))
      (fun y => cdif (s \ t) (cshift t L) y) (Q.step (s \ t)))
include hl hy hp hx hf hL

theorem cube_trajectory (s : Σq) (hs : Ev (s ⊆ Q.axes)) (hd : Ev (s.card ≤ d)) :
    GBound R (wpg (Set.Icc a b) (w s)) (cdif s y) (Q.step s * r) := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    apply (hp s hs).bound hl ((hy s hs).mono TrajSol.cdif) (hx s hs)
    refine (wpg_evValid _ (w s)).add ?_ (hf s hs)
    refine sum_charge (wpg_evValid ..) ?_ fun t ht => ?_
    · refine B.of_bound (bound_one_iff.mpr ⟨↑(2^d : ℕ), ?_⟩)
      filter_upwards [hd] with _ hd
      rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
      apply (card_erase_le ..).trans
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) hd
    · have hts : Ev (t ⊂ s) :=
        ht.mono fun h => Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp h).2,
          (mem_erase.mp h).1⟩
      have hlt : Ev (t.card < d) :=
        filter_all _ => (card_lt_card ¡hts).trans_le ¡hd
      have hd0 : 0 < d := ev_const.mp (hlt.mono fun h => Nat.zero_le _ |>.trans_lt h)
      have he := ih (d-1) (by omega) t
        (filter_all _ => (¡hts).1.trans ¡hs)
        (hlt.mono fun h => Nat.le_sub_one_of_lt h)
      refine ((hL s t hs hts).apply_right he).trans_base ?_
      apply Bound.of_abs_le
      filter_upwards [hts] with _ hts
      rw [← mul_assoc, mul_comm (Q.step (s \ t)), Q.step_mul_sdiff hts.1]
end

private theorem cdif_const_gauge {E : Type} {p : Gauge E}
    [AddCommGroup E] [Module ℝ E]
    {x : E} (hp : p.Valid) (hx : p x 1)
    (Q : Ultra.Box) (s : Finset ℕ) :
    p (cdif s x) (Q.step s * 1) := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simpa only [cdif_empty, vertex_const, Q.step_empty, mul_one]
  · rw [cdif_const h, mul_one]
    exact hp.mono hp.zero (Q.step_nonneg _)

/-- Lift a fixed operator bound to paths on `T`. -/
theorem Bd.instant_const {I J : Type} {w : Wt I} {v : Wt J} {A : Op I J}
    {C : ℝ} (h : Bd w v A C) (T : Set ℝ) :
    (wpg T w).op (wpg T v) (fun y => instant (fun _ => A) y) C := by
  refine ⟨h.nonneg, fun y r hy => ?_⟩
  have hb := pathBall hy
  exact ⟨mul_nonneg h.nonneg hb.nonneg, h.maps.cont hb.mem,
    fun t ht => h.ap (hb.bound t ht)⟩

private theorem instant_cdif {I : Type} (G : Cu (Op I I))
    (s : Finset ℕ) :
    cdif s (instant fun _ => G) = instant (fun _ => cdif s G) :=
  (map_cdif (instant ∘ₗ LinearMap.pi fun _ => LinearMap.id) s G).symm

variable (w : [UIdx] → Finset ℕ → Wt I)
  {G : [UIdx] → Cu (Op I I)}
  (hl : b-a ≲[B] 1)
  (hw : ∀ s : Hy (Finset ℕ), Ev (s ⊆ Q.axes) → Ev (w s ≤ w ∅))
  (hg : ∀ s : Hy (Finset ℕ), Ev (s ⊆ Q.axes) →
    Ev (∃ lo ll C, DiagCriterion (Set.Icc a b) (w ∅) lo ll (fun _ => vertex s G) C))
  (hp : ∀ s : Hy (Finset ℕ), Ev (s ⊆ Q.axes) →
    UWP B (fixedQ (w s)) a b (instant fun _ => vertex s G))
  (hG : ∀ s t : Hy (Finset ℕ), Ev (s ⊆ Q.axes) → Ev (t ⊂ s) →
    OBd B (w t) (w s) (cdif (s \ t) (cshift t G)) (Q.step (s \ t)))
  (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ Q.axes)) (hd : Ev (s.card ≤ d))
include hl hw hg hp hG hs hd

private theorem gal_cdif_sol
    {x z : [UIdx] → Arr I} (hx : Ev (Ball (w ∅) x 1)) (hz : Ev (Ball (w ∅) z 1)) :
    OBall B (w s) (cdif s (galSolve (fun _ => G) a (x, fun _ => z) b)) (Q.step s) := by
  let y : [UIdx] → Cu (Traj I) := galSolve (fun _ => G) a (x, fun _ => z)
  have hab := (hp s hs).le
  suffices hb : cdif s y ≲g[B, wpg (Set.Icc a b) (w s)] Q.step s * 1 by
    simp only [mul_one] at hb
    exact (wpg_gbound_eval hb (hab.mono Set.right_mem_Icc.mpr)).congr
      (.of_forall (cdif_apply s y b))
  refine cube_trajectory (L := instant fun _ => G) (x := x) (f := fun _ => z)
    w hl ?_ hp ?_ ?_ ?_ s hs hd
  · intro t ht
    refine Ev.mono (ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_)
      (fun h => onCube_iff.mpr h)
    have hu' : Ev (u ⊆ Q.axes) := filter_all _ => (¡hu).trans ¡ht
    filter_upwards [hab,hx,hz,hg u hu', hw t ht] with _ hab hx hz hg hw
    obtain ⟨lo,ll,C,h⟩ := hg
    exact (h.gal_sol hab hx.fits
      ((FitsOn.const hz.fits).wpg_mem continuousOn_const)).wmono hw
  · intro t ht
    exact .of_ball (filter_all _ =>
      cdif_const_gauge (wg_valid _) ((¡hx).wmono ¡(hw t ht)) _ _)
  · intro t ht
    refine .of_ball ?_
    filter_upwards [hz,hw t ht] with _ hz hw
    exact cdif_const_gauge (wpg_valid ..)
      ⟨zero_le_one,continuousOn_const,fun _ _ => hz.wmono hw⟩ _ _
  · intro u t hu ht
    obtain ⟨C,hc,hb⟩ := hG u t hu ht
    refine ⟨C, ?_, hb⟩
    filter_upwards [hc] with _ hc
    rw [show cdif (u \ t) (cshift t (instant fun _ => G)) = _ from
      instant_cdif (cshift t G) (u \ t)]
    exact Bd.instant_const hc _

theorem galFlow_cdif :
    OBd B (w ∅) (w s) (cdif s (galFlow (fun _ => G) b a)) (Q.step s) := by
  refine .of_unit_ball (fun x hx => ?_)
  refine (gal_cdif_sol w hl hw hg hp hG s hs hd hx
    (z := 0) (.of_forall (Ball.zero.mono zero_le_one))).congr (.of_forall ?_)
  exact (map_cdif (LinearMap.applyₗ x) s (galFlow (fun _ => G) b a)).symm

theorem galInt_cdif :
    OBd B (w ∅) (w s) (cdif s (galInt (fun _ => G) b a)) (Q.step s) := by
  refine .of_unit_ball (fun x hx => ?_)
  refine (gal_cdif_sol w hl hw hg hp hG s hs hd
    (x := 0) (.of_forall (Ball.zero.mono zero_le_one)) hx).congr (.of_forall ?_)
  exact (map_cdif (LinearMap.applyₗ x) s (galInt (fun _ => G) b a)).symm

end Micro

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
