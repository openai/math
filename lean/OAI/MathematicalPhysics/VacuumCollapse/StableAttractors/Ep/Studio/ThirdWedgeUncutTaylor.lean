module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutCouple
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutClimateGeometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts

/-!
# Taylor estimates for the slow map

Prove `SlowTaylor`, one of the engines of `Couple`.

1. On an edge of a plot, take differences and derivatives while preserving
   symbols or slow split estimates: `Snap.sym`, `Snap.splits`. Prices
   capture small factors (even in high spatial derivatives). We do four
   such operations in parallel.
2. In particular, compare an edge difference with the derivative in the
   same direction at some other point: use also a second edge connecting
   the base of the first edge with that other point. Thus, via plot
   estimates, one gets Taylor estimates with *station* linearization.
3. Implement this for the equation and for trimming, using two affine
   plots of samples and the `Forward` estimates: `Segment.taylorPair`.
   (We allow also nonconstant prices in some of the derivative estimates,
   in preparation for solving linearized problems with envelopes.)

Also draw consequences for a fixed (already trimmed) sample (`Seat`),
or a pair (`Passage`); continued in `Geometry`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance EvRW

open Filter Topology Function ER Wedge
open scoped Accelerate FastAdditive

/-! ## Operations on the unit edge

On a plot with n lanes, take the segment from 0 out to the first axis vector.
We estimate four operations (`Snap`), in a single argument, to avoid
repeating (especially for the splits). -/

inductive Snap
  /-- Difference. -/
  | tick
  /-- Difference minus derivative at zero. -/
  | round
  /-- Derivative at zero in an auxiliary lane. -/
  | slope
  /-- Difference of derivatives in the auxiliary lane. -/
  | turn

namespace Snap

/-- Operation on `f`, given its derivative `δ`, endpoints `x` and `y`,
step `e` (y−x), auxiliary direction `d`. -/
def op {E F : Type} [Sub F] (s : Snap) (f : E → F) (δ : E → E → F) (x y e d : E) : F :=
  match s with
  | tick => f y - f x
  | round => f y - f x - δ x e
  | slope => δ x d
  | turn => δ y d - δ x d

/-- Price, given the lane prices. -/
def cost (s : Snap) (u v : ℝ) : ℝ :=
  match s with
  | tick => u
  | round => u * u
  | slope => v
  | turn => v * u

/-- Orders lost in the UCAt (joint regularity) estimate. -/
def debit : Snap → ℕ∞
  | tick => 0
  | _ => 1

variable {n : ℕ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Slope in a lane. -/
def D (i : Fin n) (f : X n → F) (p : X n) : F := lineDeriv ℝ f p (axis _ i)

/-- Same, on fields. -/
def joint (i : Fin n) (f : X n → E → F) (p : X n) (x : E) : F :=
  D i (fun q => f q x) p

local notation "tip" => (axis (X n) 0)

section
variable [NeZero n]

/-- Operation on a plot. Auxiliary lane is lane 1 (mod n; for n=1 we
will only need tick). -/
def eval (s : Snap) (f : X n → F) : F :=
  s.op f (lineDeriv ℝ f) 0 tip tip (axis _ 1)

/-- Same, on fields. -/
def take (s : Snap) (f : X n → E → F) (x : E) : F :=
  s.eval (fun q => f q x)

/-- Hypothesis along the whole edge. -/
def Along (P : ℋ (X n) → Prop) : Prop :=
  ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc (0 : ℝ) 1) → P (t • tip)

theorem Along.start {P : ℋ (X n) → Prop} (h : Along P) : P 0 := by
  simpa only [zero_smul] using h 0 (.all ⟨le_rfl, zero_le_one⟩)

theorem Along.finish {P : ℋ (X n) → Prop} (h : Along P) : P tip := by
  simpa only [one_smul] using h 1 (.all ⟨zero_le_one, le_rfl⟩)

end

/-! ### Joint regularity -/

section
variable {f : ℋ (X n → E → F)} {p : ℋ (X n)} {x : ℋ E} {k : ℕ∞}

private theorem uc_slice (hf : UCAt k (uncurry f) (p, x)) : UCAt k (f p) x :=
  fun m hm => (hf m hm).mono fun h => h.right

private theorem uc_sub {g h : ℋ (E → F)}
    (hg : UCAt k g x) (hh : UCAt k h x) : UCAt k (g - h) x := by
  intro m hm
  evt [hg m hm, hh m hm] with a b
  exact a.sub b

variable {ι : Type} [Axes E ι]

theorem slope_pd (i : Fin n) {f : X n → E → F} {p : X n} {x : E}
    (hf : CAt 1 (uncurry f) (p, x)) :
    uncurry (joint i f) =ᶠ[𝓝 (p, x)] pd (.inl i) (uncurry f) := by
  filter_upwards [CAt.ev_nat (n := 1) hf] with ⟨q, y⟩ hy
  exact hy.left.diff1.lineDeriv_eq_fderiv.trans (pd_inl _ hy.diff1).symm

include ι in
private theorem uc_slope (hf : UCAt (k+1) (uncurry f) (p, x)) (i : Fin n) :
    UCAt k (joint i f p) x := by
  apply uc_slice
  refine (hf.pd (.inl i) le_rfl).congr ?_
  filter_upwards [hf.ev_one le_add_self] with _ h
  exact slope_pd _ h

include ι in
/-- Regularity: slope costs one order; the difference itself needs no additional order. -/
theorem uc [NeZero n] (o : Snap)
    (hf : Along fun q => UCAt (k+o.debit) (uncurry f) (q, x)) :
    UCAt k (o.take f) x := by
  have step := uc_sub
    (uc_slice (hf.finish.lower le_self_add))
    (uc_slice (hf.start.lower le_self_add))
  cases o with
  | tick => exact step
  | slope => exact uc_slope hf.start _
  | round => exact uc_sub step (uc_slope hf.start _)
  | turn => exact uc_sub (uc_slope hf.finish _) (uc_slope hf.start _)

/-! ### Symbol estimates -/

variable {G : Gauge} {c : ℋ (X n)} {d : ℋ (ι → ℝ)} {s : ℋ ℝ} {m : Mask (Fin n)}
  {l : ℕ∞} {i : Fin n}

theorem slope_joint (hi : [i] ∈ m)
    (hf : G.Sym k (uncurry f) (p, x) (Sum.elim c d) s m.left) (hl : l + 1 ≤ k) :
    G.Sym l (uncurry (joint i f)) (p, x) (Sum.elim c d) (s * c i) (m.after [i] hi).left := by
  refine (hf.pd_mask (.inl i) hl ?_).congr ?_
  · intro w hw; rw [Mask.mem_via, List.filterMap_append]; exact hw
  · exact (hf.uc.ev_one (le_trans le_add_self hl)).mono fun h => slope_pd _ h

end

section
variable [NeZero n]

private theorem deriv_walk (f : X n → F) (t : ℝ) :
    deriv (fun u => f (u • tip)) t = D 0 f (t • tip) := by
  simpa [D, lineDeriv, add_smul] using
    (deriv_comp_const_add (fun u => f (u • tip)) t 0).symm

private theorem two (f : X n → F) (t : ℝ) :
    pathCoeff 2 (fun u => f (u • tip)) t = D 0 (D 0 f) (t • tip) := by
  change deriv (fun t => deriv _ t) t = _
  rw [← deriv_walk]
  exact congrArg (fun g : ℝ → F => deriv g t) (funext (deriv_walk f))

private theorem rem (f : X n → F) :
    pathRem 2 (fun u => f (u • tip)) = round.eval f := by
  simp only [pathRem, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, zero_add]
  change f _ - (f ((0 : ℝ) • _) + deriv (fun u => f (u • tip)) 0) = _
  rw [deriv_walk, zero_smul, sub_add_eq_sub_sub]; rfl

variable {f : ℋ (X n → E → F)} {x : ℋ E} {k : ℕ∞}

private theorem uc_walk {t : ℋ ℝ} (hf : UCAt k (uncurry f) (t • tip, x)) :
    UCAt k (fun z : E × ℝ => f (z.2 • tip) z.1) (x, t) :=
  UCAt.comp (g := uncurry f) (x := (x, t)) (f := fun z : E × ℝ => (z.2 • tip, z.1)) hf
    (fun _ _ => .all ((contDiffAt_snd.smul contDiffAt_const).prodMk contDiffAt_fst))

variable {ι : Type} [Axes E ι] [Fintype ι]
  {G : Gauge} {c : ℋ (X n)} {d : ℋ (ι → ℝ)} {s : ℋ ℝ} {m : Mask (Fin n)}

/-- Tick estimate, even with a finite number of derivatives
(and needing just the singleton in the mask). -/
theorem tick_sym (hi : [0] ∈ m)
    (hf : Along fun q => G.Sym k (uncurry f) (q, x) (Sum.elim c d) s m.left)
    {l : ℕ∞} (hl : l + 1 ≤ k) :
    G.Sym l (f tip - f 0) x d (s * c 0) := by
  refine (Gauge.sym_step (fun z : E × ℝ => f (z.2 • tip) z.1)
    (fun t ht => uc_walk ((hf t ht).uc.lower hl)) ?_).congr ?_
  · intro t ht
    exact (slope_joint hi (hf t ht) hl).onFiber.congr
      (.all <| Eventually.of_forall fun y => deriv_walk (fun q => f q y) t)
  · simp only [one_smul, zero_smul]
    exact .all (EventuallyEq.refl _ _)

-- Now use second order Taylor instead of first, hence two slopes.

private theorem round_sym
    (hf : Along fun q => G.Sym ⊤ (uncurry f) (q, x) (Sum.elim c d) s (⊤ : Mask (Fin n)).left) :
    G.Sym ⊤ (round.take f) x d (s * c 0 * c 0) := by
  refine (Gauge.sym_path (n := 2) (g := id)
    (H := fun z : E × ℝ => f (z.2 • tip) z.1)
    (fun _ _ => .all contDiffAt_id)
    (fun t ht => uc_walk ((hf t ht).uc.lower le_top)) ?_).congr ?_
  · intro t ht
    have v := slope_joint (Mask.mem_top [0]) (hf t ht) (l := ⊤) le_top
    exact (slope_joint (Mask.mem_top [0]) v le_top).onFiber.congr
      (.all <| Eventually.of_forall fun y => two (fun q => f q y) t)
  · exact .all <| Eventually.of_forall fun y => (rem (fun q => f q y)).symm

/-- Symbol estimate with the extra cost of the edge operation.
The tick case allows a mask in the lanes, containing the singleton. -/
theorem sym (o : Snap) (hm : m = ⊤ ∨ (o = tick ∧ [0] ∈ m))
    (hf : Along fun q => G.Sym ⊤ (uncurry f) (q, x) (Sum.elim c d) s m.left) :
    G.Sym ⊤ (o.take f) x d (s * o.cost (c 0) (c 1)) := by
  rcases hm with rfl | ⟨rfl, hi⟩
  · cases o with
    | tick => exact tick_sym (Mask.mem_top _) hf le_top
    | slope => exact (slope_joint (Mask.mem_top [1]) hf.start le_top).onFiber
    | round =>
      simp only [cost, ← mul_assoc]
      exact round_sym hf
    | turn =>
      simp only [cost, ← mul_assoc]
      exact tick_sym (f := joint 1 f) (Mask.mem_top _)
        (fun t ht => slope_joint (Mask.mem_top _) (hf t ht) le_top) le_top
  · exact tick_sym hi hf le_top

end

/-! ### Split estimates -/

theorem ev_diff {f : X n → E → F} {p : X n} {x : E}
    (hf : CAt 1 (uncurry f) (p, x)) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun q => f q y) p := by
  filter_upwards [continuousAt_const.prodMk_nhds continuousAt_id
    (hf.ev (by decide))] with _ h
  exact h.left.diff1

private theorem line_add {p v : X n} {f g : X n → F}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    lineDeriv ℝ (f + g) p v = lineDeriv ℝ f p v + lineDeriv ℝ g p v := by
  rw [((hf.hasFDerivAt.add hg.hasFDerivAt).hasLineDerivAt v).lineDeriv,
    (hf.hasFDerivAt.hasLineDerivAt v).lineDeriv, (hg.hasFDerivAt.hasLineDerivAt v).lineDeriv]
  rfl

variable [NeZero n]

private theorem eval_congr (o : Snap) {f g : X n → F}
    (h : f =ᶠ[𝓝 0] g) (h' : f =ᶠ[𝓝 tip] g) : o.eval f = o.eval g := by
  cases o with
  | tick => exact congrArg₂ (·-·) h'.self_of_nhds h.self_of_nhds
  | slope => exact h.lineDeriv_eq
  | round => exact congrArg₂ (·-·) (congrArg₂ (·-·) h'.self_of_nhds h.self_of_nhds) h.lineDeriv_eq
  | turn => exact congrArg₂ (·-·) h'.lineDeriv_eq h.lineDeriv_eq

private theorem eval_add (o : Snap) {f g : X n → F}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (hf' : DifferentiableAt ℝ f tip) (hg' : DifferentiableAt ℝ g tip) :
    o.eval (f + g) = o.eval f + o.eval g := by
  cases o <;> simp only [eval, op, Pi.add_apply, line_add hf hg, line_add hf' hg'] <;> abel

-- Separate the regular part before taking the edge operation.

private theorem tail_germ (o : Snap) {x y : E} {box : E → E}
    {f B : X n → E → F} (hb : Tendsto box (𝓝 y) (𝓝 x))
    (hB : CAt 1 (uncurry B) (0, x))
    (hB' : CAt 1 (uncurry B) (tip, x))
    (hf : CAt 1 (uncurry fun q => (f q - B q) ∘ box) (0, y))
    (hf' : CAt 1 (uncurry fun q => (f q - B q) ∘ box) (tip, y)) :
    (o.take f - o.take B) ∘ box =ᶠ[𝓝 y] o.take (fun q => (f q - B q) ∘ box) := by
  filter_upwards [ev_diff hf, ev_diff hf', hb.eventually (ev_diff hB),
    hb.eventually (ev_diff hB')] with z a b c d
  simp only [comp_apply, Pi.sub_apply, take]
  refine sub_eq_iff_eq_add.mpr (Eq.trans ?_ (eval_add o a c b d))
  apply congrArg (eval o); funext; simp

variable {G : Gauge} {S : ℋ Slow} {k l : ℕ∞} {a : ℋ ℝ} {w : ℋ (ℝ → ℝ)}
  {pc : ℋ (ℝ → X n)} {f B : ℋ (X n → X 4 → F)} {m : Mask (Fin n)}

omit [NeZero n] [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem fix_param {Q : X 4 → Prop} {p : X n} {x : X 4} {f B : X n → X 4 → F}
    (hx : Q x) (h : ∀ᶠ z : X n × X 4 in 𝓝 (p, x), Q z.2 → f z.1 z.2 = B z.1 z.2) :
    (fun q => f q x) =ᶠ[𝓝 p] (fun q => B q x) :=
  ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h).mono fun _ he => he hx

/-- Edge operation preserves a split, with extra price and regularity debit. -/
theorem splits (o : Snap) (hm : m = ⊤ ∨ (o = tick ∧ [0] ∈ m))
    (hf : Along fun q => SplitsPlot G S k a w pc f B q m) (hl : l + o.debit ≤ k) :
    Splits G S l a (fun t => w t * o.cost (pc t 0) (pc t 1)) (o.take f) (o.take B) := by
  intro x
  constructor
  · exact fun hx => o.uc fun t ht => ((hf t ht x).uc hx).lower hl
  · exact fun hx => o.uc fun t ht => ((hf t ht x).smooth hx).lower le_top
  · exact fun hx => o.sym hm fun t ht => (hf t ht x).ordinary hx
  · exact fun hx => o.sym hm fun t ht => (hf t ht x).regular hx
  · filter_upwards [(hf.start x).agrees, (hf.finish x).agrees] with _ h h' hx
    exact eval_congr o (fix_param hx (h hx)) (fix_param hx (h' hx))
  · intro hx
    have hz : Ev (x ∈ S.zone) := hx.mono fun h => h.1.1
    conv => arg 6; intro; rw [mul_right_comm]
    refine (o.sym (f := fun q => (f q - B q) ∘ S.boxMap x) hm
      (fun t ht => (hf t ht x).tail hx)).congr ?_
    filter_upwards [((hf.start x).regular hz).uc.ev_one le_top,
      ((hf.finish x).regular hz).uc.ev_one le_top, ((hf.start x).tail hx).uc.ev_one le_top,
      ((hf.finish x).tail hx).uc.ev_one le_top] with _ h i j k'
    refine tail_germ o ?_ h i j k'
    simpa [Drum.boxMap, Drum.boxPt] using
      (com_reg S.o S.b (S.offset x) (S.boxPt x)).continuousAt.tendsto

end Snap

/-! ## Affine panels

Work also in modules like `Draft`, not normed. Differentiate *through*
affine panels: line derivatives give us the velocities in the original
space, without a joint notion of differentiability there.
-/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type}

/-- Affine plot on two lanes. -/
def panel (x d e : E) (p : X 2) : E :=
  x + (p 0 • d + p 1 • e)

@[simp]
theorem panel_zero (x d e : E) :
    panel x d e 0 = x := by
  simp [panel]

theorem panel_eq (x d e : E) (p q : X 2) :
    panel x d e q = panel x d e p + ∑ i, (q i - p i) • ![d, e] i := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold panel
  rw [sub_smul, sub_smul]
  abel

variable {x d e : E}

theorem panel_chain (f : E → F) (p v : X 2) :
    lineDeriv ℝ f (panel x d e p) (v 0 • d + v 1 • e) =
    lineDeriv ℝ (f ∘ panel x d e) p v := by
  have h : (fun t : ℝ => f (panel x d e p + t • (v 0 • d + v 1 • e))) =
      fun t => f (panel x d e (p + t • v)) := by
    funext t
    apply congrArg
    unfold panel
    simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_add, smul_assoc]
    abel
  unfold lineDeriv
  rw [h]
  rfl

/-- Get additivity of line derivatives from differentiability on a panel. -/
theorem panel_add (f : E → F)
    (h : DifferentiableAt ℝ (f ∘ panel x d e) 0) :
    lineDeriv ℝ f x (d + e) = lineDeriv ℝ f x d + lineDeriv ℝ f x e := by
  have aux (v : X 2) :=
    (panel_chain (x := x) (d := d) (e := e) f 0 v).trans h.lineDeriv_eq_fderiv
  have ha := aux ![1, 0]
  have hb := aux ![0, 1]
  have hc := aux (![1, 0] + ![0, 1])
  simp only [panel_zero, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_smul, zero_smul, zero_add, add_zero] at ha hb hc
  rw [ha, hb, hc, map_add]

/-- Line velocity, uniformly over the spatial domain (derivative is still pointwise). -/
def changeAt (f : E → G → F) (x d : E) : G → F :=
  fun y => lineDeriv ℝ (fun z => f z y) x d

theorem changeAt_scale (f : E → G → F) (x d : E) (c : ℝ) :
    changeAt f x (c • d) = c • changeAt f x d := by
  funext
  exact lineDeriv_smul

theorem changeAt_add [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G → F) (y : G)
    (h : CAt 1 (uncurry (f ∘ panel x d e)) (0, y)) :
    changeAt f x (d + e) =ᶠ[𝓝 y] changeAt f x d + changeAt f x e := by
  filter_upwards [Snap.ev_diff h] with z hz
  exact panel_add (fun a => f a z) hz

/-- Edge operation on `f` on the segment `x`–`y` with auxiliary
direction `d`. -/
abbrev Snap.act (s : Snap) (f : E → G → F) (x y d : E) : G → F :=
  s.op f (changeAt f) x y (y-x) d

private theorem Snap.eval_eq (s : Snap) (f : E → F) (x y d : E) :
    s.eval (f ∘ panel x (y-x) d) = s.op f (lineDeriv ℝ f) x y (y-x) d := by
  cases s <;> simp only [eval, op, ← panel_chain] <;> simp [panel, axis_pi]

/-- Compute it as an edge operation on a panel. -/
theorem Snap.take_panel (s : Snap) (f : E → G → F) (x y d : E) :
    s.take (f ∘ panel x (y-x) d) = s.act f x y d := by
  funext z
  cases s <;> exact Snap.eval_eq _ (fun a => f a z) x y d

end

variable [Epoch]

/-! ## Plots of samples -/

/-- A draft paired with its regular part. -/
abbrev Sample := Draft × TenF

def stationary : ℋ Sample := (still, stillPart)

/-- Acceleration regular part (always after trimming). -/
def accPart [Cur] (x : Sample) : TenF :=
  x.1.trim.accPart (x.1.trimPart x.2)

/-- And its differential. -/
def vPart [Cur] (x d : Sample) : TenF :=
  changeAt accPart x d

/-- Sample size. (`TraceSize` if constant time weight, priced at a power.) -/
abbrev Tiny (S : Spool) (w : ℋ (ℝ → ℝ)) (x : ℋ Sample) :=
  S.Tiny w x.1 x.2

/-- Allowed direction at given parameter cost. -/
structure Charge (S : Spool) (cost : ℋ (ℝ → ℝ)) (d : ℋ Sample) : Prop where
  env : K.g.SoftEnv cost
  tiny : Tiny S (fun t => trimSmall * cost t) d

abbrev TraceSize (S : Spool) (b : ℝ) (x : ℋ Sample) := Tiny S (fun _ => ε b) x

/-- Sample near enough for coupling. -/
structure Base (S : Spool) (x : ℋ Sample) : Prop where
  ok : S.Ok
  near : TraceSize S 0.60 (x - stationary)

/-- Segment from a base sample with short increment. -/
structure Segment (S : Spool) (b : ℝ) (x y : ℋ Sample) : Prop where
  left : Base S x
  short : 0.60 ≤ b
  step : TraceSize S b (y-x)

/-- Valid plot of samples for the `Forward` estimates. -/
structure Canvas (S : Spool) {n : ℕ} (pc : ℋ (ℝ → X n)) (p : ℋ (X n))
    (x : ℋ (X n → Sample)) : Prop where
  ok : S.Ok
  plot : S.Plot pc p (fun q => (x q).1) (fun q => (x q).2)

variable {S : Spool} {u v : ℋ (ℝ → ℝ)} {x y d e : ℋ Sample} {a b : ℝ}

-- Lift Spool API across the product type.

theorem Tiny.add (hx : Tiny S u x) (hy : Tiny S u y) : Tiny S u (x+y) :=
  Spool.Tiny.add hx hy

theorem Tiny.sub (hx : Tiny S u x) (hy : Tiny S u y) : Tiny S u (x-y) :=
  Spool.Tiny.sub hx hy

theorem Tiny.smul (hx : Tiny S u x) (r : ℋ ℝ) : Tiny S (fun t => r * u t) (r • x) :=
  Spool.Tiny.const_smul hx r

theorem Tiny.mono (hx : Tiny S u x) (h : ∀ t : ℋ ℝ, K.g.Dom (u t) (v t)) :
    Tiny S v x := Spool.Tiny.mono hx h

theorem Tiny.zero : Tiny S u 0 := Spool.Tiny.zero

theorem Tiny.lerp (hx : Tiny S u x) (hy : Tiny S u y)
    {t : ℋ ℝ} (ht : K.g.Dom t 1) : Tiny S u (x + t • (y-x)) := by
  exact hx.add (((hy.sub hx).smul t).mono fun _ => by dominance only [ht])

theorem Tiny.trans {z : ℋ Sample} (hx : Tiny S u (x-y)) (hy : Tiny S u (y-z)) :
    Tiny S u (x-z) := by simpa using hx.add hy

theorem TraceSize.lower (hx : TraceSize S b x) (h : a ≤ b) : TraceSize S a x :=
  Tiny.mono hx fun _ => ε_mono h

theorem Base.loose (hx : Base S x) : Tiny S (fun _ => trimSmall) (x - stationary) :=
  hx.near.lower (a := 0.0001) (by norm_num)

theorem Base.lerp (hx : Base S x) (hy : Base S y)
    {t : ℋ ℝ} (ht : K.g.Dom t 1) : Base S (x + t • (y-x)) :=
  ⟨hx.ok, by
    simpa only [add_sub_right_comm, sub_sub_sub_cancel_right]
      using Tiny.lerp hx.near hy.near ht⟩

theorem Segment.right (h : Segment S b x y) : Base S y :=
  ⟨h.left.ok, Tiny.trans (h.step.lower h.short) h.left.near⟩

theorem base_stationary (ok : S.Ok) : Base S stationary :=
  ⟨ok, by simp only [sub_self]; exact Tiny.zero⟩

theorem Base.segment (hx : Base S x) : Segment S 0.60 stationary x :=
  ⟨base_stationary hx.ok, le_rfl, hx.near⟩

omit [Epoch] in
theorem dom_unit {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) : K.g.Dom t 1 := by
  apply Gauge.Dom.of_le
  filter_upwards [ht] with _ h
  rw [Real.norm_of_nonneg h.1, abs_one]
  exact h.2

/-- Simple charge constructor. -/
theorem charge {w : ℋ (ℝ → ℝ)} (hw : K.g.SoftEnv w)
    (hd : Tiny S w d) : Charge S (fun t => ε (-0.0001) * w t) d :=
  ⟨hw.const_mul (ε_pos _), hd.mono (fun _ => by
    unfold ε trimSmall; dominance only)⟩

theorem Charge.billed (h : Charge S u d) : Tiny S u d :=
  Tiny.mono h.tiny fun _ => by unfold trimSmall; dominance only

/-- Parameter price for steps of size H^{-b}. -/
abbrev toll (b : ℝ) : ℋ ℝ := ε (b - 0.001)

theorem TraceSize.charge (hd : TraceSize S b d) : Charge S (fun _ => toll b) d :=
  ⟨.const (ε_pos _), Tiny.mono hd fun _ => by unfold toll ε trimSmall; dominance only⟩

theorem Base.plot (hx : Base S x) : Canvas S (n := 0) 1 0 (fun _ => x) := by
  refine ⟨hx.ok, fun i => Fin.elim0 i, hx.loose, 0, 0, ?_, ?_, fun i => Fin.elim0 i⟩
  all_goals apply Ev.all; intro; simp

theorem Canvas.direct [Climate] {n : ℕ} {pc : ℋ (ℝ → X n)} {p : ℋ (X n)} {x : ℋ (X n → Sample)}
    (h : Canvas S pc p x) :
    S.Direct pc p (fun q => (x q).1) (fun q => (x q).2) :=
  Climate.fw.direct h.ok h.plot

/-- Get a valid plot from a panel with charged directions. -/
theorem plot_panel {p : ℋ (X 2)} (hd : Charge S u d) (he : Charge S v e)
    (hx : Base S (panel x d e p)) :
    Canvas S (fun t => ![u t, v t]) p (panel x d e) where
  ok := hx.ok
  plot.weight i := by
    fin_cases i
    · exact hd.env
    · exact he.env
  plot.base := hx.loose
  plot.affine := by
    refine ⟨![d.1, e.1], ![d.2, e.2], ?_, ?_, ?_⟩
    · exact .all fun q => panel_eq x.1 d.1 e.1 p q
    · exact .all fun q => panel_eq x.2 d.2 e.2 p q
    · intro i
      fin_cases i
      · exact hd.tiny
      · exact he.tiny

theorem plot_panel_zero (hd : Charge S u d) (he : Charge S v e)
    (hx : Base S x) :
    Canvas S (fun t => ![u t, v t]) 0 (panel x d e) := by
  refine plot_panel hd he ?_
  simpa only [panel_zero]

/-! ### Additivity at the base sample -/

theorem dacc_add [Climate] (hx : Base S x)
    (hd : Charge S u d) (he : Charge S v e) {y : ℋ (X 4)}
    (hy : Ev (y ∈ S.slow.wedge)) :
    Ev (x.1.dacc (d.1 + e.1) =ᶠ[𝓝 y] x.1.dacc d.1 + x.1.dacc e.1) := by
  have ha := ((plot_panel_zero hd he hx).direct.acc y).uc hy 1 (by
    simp only [Nat.cast_one]
    exact le_add_left (by decide))
  evt [ha]
  exact changeAt_add (x := x) (d := d) (e := e) (fun z => z.1.trim.acc) y ha

theorem vPart_add [Climate] (hx : Base S x)
    (hd : Charge S u d) (he : Charge S v e) {y : ℋ (X 4)}
    (hy : Ev (y ∈ S.slow.zone)) :
    Ev (vPart x (d + e) =ᶠ[𝓝 y] vPart x d + vPart x e) := by
  have ha := (((plot_panel_zero hd he hx).direct.acc y).regular hy).uc 1 le_top
  evt [ha]
  exact changeAt_add _ _ ha

section
variable [Cur]

theorem dacc_scale (x d : Draft) (c : ℝ) : x.dacc (c • d) = c • x.dacc d :=
  changeAt_scale (fun x : Draft => x.trim.acc) x d c

theorem dlab_scale (x d : Draft) (c : ℝ) : x.dlab (c • d) = c • x.dlab d :=
  changeAt_scale (fun x : Draft => x.trim.lab) x d c

end

/-! ## Segment estimates -/

namespace Segment
variable (h : Segment S b x y) (hd : Charge S v d)
include h hd

/-- Valid plot along an entire edge, using the given segment `h` and
auxiliary direction with price `hd`. -/
theorem plot :
    Snap.Along fun p => Canvas S (fun t => ![toll b, v t]) p (panel x (y-x) d) := by
  intro t ht
  apply plot_panel h.step.charge hd
  simpa [panel, axis_pi] using h.left.lerp h.right (dom_unit ht)

/-- Apply the symbol estimate to any plotted field indexed by the sample. -/
theorem sym {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Snap) {f : ℋ (Sample → E → F)} {z : ℋ E} {c : ℋ (ι → ℝ)} {t : ℋ ℝ}
    (hf : ∀ {p : ℋ (X 2)}, Canvas S (fun t => ![toll b, v t]) p (panel x (y-x) d) →
      K.g.Sym ⊤ (uncurry (f ∘ panel x (y-x) d)) (p, z) (Sum.elim ![toll b, v t] c) 1) :
    K.g.Sym ⊤ (s.act f x y d) z c (s.cost (toll b) (v t)) := by
  simpa only [Snap.take_panel, one_mul] using!
    s.sym (.inl rfl) (fun t ht => hf (h.plot hd t ht))

/-- Apply the split estimate. -/
theorem splits (s : Snap) {f B : ℋ (Sample → TenF)} {k l : ℕ∞} {m : ℋ ℝ}
    (hf : ∀ {p : ℋ (X 2)}, Canvas S (fun t => ![toll b, v t]) p (panel x (y-x) d) →
      SplitsPlot K.g S.slow k m 1 (fun t => ![toll b, v t])
        (f ∘ panel x (y-x) d) (B ∘ panel x (y-x) d) p ⊤)
    (hl : l + s.debit ≤ k) :
    Splits K.g S.slow l m (fun t => s.cost (toll b) (v t)) (s.act f x y d) (s.act B x y d) := by
  simpa only [Snap.take_panel, Pi.one_apply, one_mul] using!
    s.splits (.inl rfl) (fun t ht => hf (h.plot hd t ht)) hl

variable [Climate]

theorem frame (s : Snap) :
    S.Frame (fun t => s.cost (toll b) (v t))
      (s.act (fun z : Sample => z.1.trim.frame) x y d) := by
  intro t
  exact h.sym hd s (fun hp => hp.direct.frame t)

/-- Apply to trimmed acceleration. -/
theorem acc (s : Snap) :
    Splits K.g S.slow kAcc (nTail - 1) (fun t => s.cost (toll b) (v t))
      (s.act (fun z : Sample => z.1.trim.acc) x y d) (s.act accPart x y d) :=
  h.splits hd s (fun hp => hp.direct.acc) (by
    gcongr
    cases s <;> norm_num [Snap.debit])

end Segment

/-! ### Estimate trimming

We can't just apply the split estimate above to the remainder of the
trimmed draft: we need e.g. `round` without losing even one derivative
in regularity. Instead, split out the correction made in trimming;
we have smooth estimates for that. -/

def cor (x : Sample) : TenF := (x.1.conf.correction rates).rem

theorem trim_rem (x : Sample) : x.1.trim.rem = x.1.rem + cor x := rfl

private theorem dtrim_at (x d : Sample) (z : X 4)
    (h : DifferentiableAt ℝ (uncurry (cor ∘ panel x d d)) (0, z)) :
    (x.1.dtrim d.1).rem z = d.1.rem z + changeAt cor x d z := by
  have hc : DifferentiableAt ℝ (fun t : ℝ => cor (x + t • d) z) 0 := by
    have hp : DifferentiableAt ℝ (fun t : ℝ => (t • axis (X 2) 0, z)) 0 := by fun_prop
    have h' := DifferentiableAt.comp (0 : ℝ) (g := uncurry (cor ∘ panel x d d))
      (by simpa only [zero_smul]) hp
    simpa [panel, axis_pi, Function.comp_def] using h'
  have hr : HasDerivAt (fun t : ℝ => x.1.rem z + t • d.1.rem z) (d.1.rem z) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (d.1.rem z)).const_add (x.1.rem z)
  exact (hr.add hc.hasDerivAt).deriv

theorem dtrim_rem [Climate] (hx : Base S x) (hd : Charge S u d) :
    Ev ((x.1.dtrim d.1).rem = d.1.rem + changeAt cor x d) := by
  have h : Ev (∀ z : X 4, DifferentiableAt ℝ (uncurry (cor ∘ panel x d d)) (0, z)) :=
    Ev.forall_iff.mpr fun z =>
      ((plot_panel_zero hd hd hx).direct.correction z).uc.diff le_top
  exact h.mono fun h' => funext fun z => dtrim_at _ _ _ (h' z)

/-- Operation on the draft itself. -/
abbrev Snap.raw (s : Snap) (x y d : Draft) := s.op id (fun _ => id) x y (y-x) d

/-- And after trimming. -/
abbrev Snap.neat (s : Snap) (x y d : Draft) := s.op Draft.trim Draft.dtrim x y (y-x) d

namespace Segment
variable (h : Segment S b x y) (hd : Charge S v d)
include h hd

theorem raw (s : Snap) :
    S.Small (fun t => s.cost (toll b) (v t)) (s.raw x.1 y.1 d.1) := by
  cases s with
  | tick => exact h.step.charge.billed.small
  | slope => exact hd.billed.small
  | round | turn =>
    simpa [Snap.raw, Snap.op] using Spool.Small.zero

variable [Climate]

theorem neat_rem (s : Snap) :
    Ev ((s.neat x.1 y.1 d.1).rem =
      (s.raw x.1 y.1 d.1).rem + s.act cor x y d) := by
  evt [dtrim_rem h.left h.step.charge, dtrim_rem h.left hd,
    dtrim_rem h.right hd] with a b c
  have sub (x y : Draft) : (x-y).rem = x.rem - y.rem := rfl
  simp only [Prod.fst_sub] at a
  cases s <;>
    simp only [Snap.neat, Snap.raw, Snap.act, Snap.op, id_eq, sub, trim_rem y, trim_rem x,
      a, b, c] <;> abel

/-- Estimate for trimming as a whole. -/
theorem neat (s : Snap) :
    S.Small (fun t => s.cost (toll b) (v t)) (s.neat x.1 y.1 d.1) := by
  have raw := h.raw hd s
  refine .mk ?_ ?_ ?_
  · convert h.frame hd s using 1
    cases s <;> rfl
  · evrw [h.neat_rem hd s]
    refine raw.rem.add ⟨_, fun z => SplitAt.of_sym fun _ => ?_⟩
    exact h.sym hd s (fun hp => hp.direct.correction z)
  · convert raw.msg using 1
    cases s <;> rfl

end Segment

/-! ## Taylor estimates for the iteration -/

/-- Attach regular parts at both ends to make a segment. -/
theorem segment (ok : spool.Ok) (hb : 0.60 ≤ b) {x y : ℋ Draft}
    (hx : Close x) (hd : Size b (y-x)) :
    ∃ B C : ℋ TenF, Segment spool b (x, B) (y, C) := by
  obtain ⟨B, hB⟩ := hx
  obtain ⟨D, hD⟩ := hd
  refine ⟨B + stillPart, D + (B + stillPart), ⟨ok, ?_⟩, hb, ?_⟩
  · simpa [TraceSize, Tiny, stationary]
  · simpa [TraceSize, Tiny]

variable [Climate]

/-- Difference estimates by `tick`. For the station-linearization
estimate, add two prices: `round` on the segment itself and `turn` on the
segment connecting the stationary sample to the left endpoint (with the
same derivative direction). -/
theorem Segment.taylorPair (h : Segment spool b x y) :
    TaylorPair b x.1 y.1 := by
  have hd := h.step.charge
  have t := h.left.segment
  have rr : K.g.Dom (ε (b - 0.001) * ε (b - 0.001)) (ε (b + 0.54)) := by
    unfold ε; dominance only [h.short]
  have tt : K.g.Dom (ε (b - 0.001) * ε (0.60 - 0.001)) (ε (b + 0.54)) := by
    unfold ε; dominance only
  constructor
  · exact (h.acc hd .tick).split
  · have dr : Error (b+0.54) (y.1.trim.acc - x.1.trim.acc - x.1.dacc (y.1-x.1)) :=
      (h.acc hd .round).split.mono fun _ => rr
    have dt : Error (b+0.54) (x.1.dacc (y.1-x.1) - still.dacc (y.1-x.1)) :=
      (t.acc hd .turn).split.mono fun _ => tt
    simpa only [sub_add_sub_cancel] using dr.add dt
  · exact h.neat hd .tick
  · have dr : Size (b+0.54) (y.1.trim - x.1.trim - x.1.dtrim (y.1-x.1)) :=
      (h.neat hd .round).mono fun _ => rr
    have dt : Size (b+0.54) (x.1.dtrim (y.1-x.1) - still.dtrim (y.1-x.1)) :=
      (t.neat hd .turn).mono fun _ => tt
    simpa only [sub_add_sub_cancel] using dr.add dt

theorem Base.acc (hx : Base S x) :
    Splits K.g S.slow kAcc (nTail-1) 1 x.1.trim.acc (accPart x) :=
  hx.plot.direct.acc.at_param.lower le_self_add

/-- Our slow Taylor estimates for coupling. -/
theorem slowTaylor (ok : spool.Ok) : SlowTaylor := by
  constructor
  · have h : spool.Force 1 still.trim.acc := (base_stationary ok).acc.split
    evrw [Climate.fw.trim] at h
    exact fun _ => Split.zero.reprice (ok.good Climate.rim) h (Climate.fw.acc.mono fun e => e.symm)
  · intro a x y hx ha hd
    obtain ⟨_, _, s⟩ := segment ok ha hx hd
    exact s.taylorPair

/-! ## Fixed samples

("Fixed" by trim.) Transfer through segments, in particular for aligned
samples admitting the ribbon construction.
-/

/-- Fixed base sample. -/
structure Seat (S : Spool) (x : ℋ Sample) : Prop extends Base S x where
  fixed : Ev (x.1.trim = x.1)

/-- Segment between fixed samples. -/
structure Passage (S : Spool) (b : ℝ) (x y : ℋ Sample) : Prop extends Segment S b x y where
  fixed : Ev (x.1.trim = x.1)
  fixed' : Ev (y.1.trim = y.1)

theorem Base.proper (h : Base S x) : S.Proper x.1 :=
  Climate.fw.proper h.ok h.loose.small

theorem Base.fixed_of_aligned (h : Base S x) (ha : Ev x.1.Aligned) : Ev (x.1.trim = x.1) :=
  ha.mp h.proper.fixed

omit [Climate] in
theorem Passage.seat (h : Passage S b x y) : Seat S x := ⟨h.left, h.fixed⟩

omit [Climate] in
theorem Passage.seat' (h : Passage S b x y) : Seat S y := ⟨h.right, h.fixed'⟩

theorem Seat.start (h : Seat S x) : Passage S 0.60 stationary x :=
  ⟨h.segment, Climate.fw.trim, h.fixed⟩

/-- Like `segment`, for two alignments. -/
theorem passage (ok : spool.Ok) {x y : ℋ Draft} (hx : Admits x) (hy : Admits y)
    (hb : 0.60 ≤ b) (hd : Size b (y-x)) :
    ∃ B C : ℋ TenF, Passage spool b (x, B) (y, C) := by
  obtain ⟨B, C, s⟩ := segment ok hb hx.close hd
  exact ⟨B, C, s, s.left.fixed_of_aligned hx.aligned, s.right.fixed_of_aligned hy.aligned⟩

theorem Admits.seat {x : ℋ Draft} (hx : Admits x) (ok : spool.Ok) :
    ∃ B : ℋ TenF, Seat spool (x, B) := by
  obtain ⟨_, _, h⟩ := passage ok hx hx le_rfl (Size.refl _)
  exact ⟨_, h.seat⟩

theorem Base.tiny (h : Base S x) : Tiny S 1 x := by
  have st : Tiny S 1 stationary := Climate.fw.tiny.cost (h.ok.plain_le Climate.rim)
  have ht : Tiny S 1 (x-stationary) :=
    Tiny.mono h.near fun _ => by simp only [Pi.one_apply, ε]; dominance only
  simpa only [sub_add_cancel] using ht.add st

namespace Seat

variable (h : Seat S x)
include h

omit [Climate] in
theorem part_fixed : Ev (x.1.trimPart x.2 = x.2) :=
  h.fixed.mono fun e => Draft.trimPart_fixed e _

theorem acc : Splits K.g S.slow kAcc (nTail-1) 1 x.1.acc (x.1.accPart x.2) := by
  have z := h.toBase.acc
  unfold accPart at z
  evrw [h.part_fixed, h.fixed] at z
  exact z

theorem host : Splits K.g S.slow kRem (Source.m rates) 1 x.1.host x.2 := by
  have z := h.plot.direct.host.at_param
  evrw [h.part_fixed, h.fixed] at z
  exact z

theorem slots (t : ℋ ℝ) : K.g.Sym ⊤ x.1.slots t (fun _ => S.R) 1 := by
  have z := h.plot.direct.slots t
  evrw [h.fixed] at z
  exact z.onFiber (m := ⊤)

/-- Read off the skew and slot equations on axis. -/
theorem tracks : Ev (∀ t,
    let G := x.2 ∘ x.1.back
    (x.1.frame t).Valid ∧
      HasDerivAt x.1.slots
        (Source.velocity (station.law .inner).base G rates t (x.1.slots t)) t ∧
      skew cfg rates (fun a => pullMetric x.1.chart (tensor G) (X.cons t a)) = 0) := by
  have z := h.plot.direct.germ
  evrw [h.part_fixed, h.fixed] at z
  exact z.mono fun ht t => (ht t).self_of_nhds t le_rfl

end Seat

namespace Passage
variable (h : Passage S b x y)
include h

/-- Split difference estimate with the same regular parts. -/
theorem host :
    Splits K.g S.slow kRem (Source.m rates) (fun _ => ε (b - 0.001))
      (y.1.host - x.1.host) (y.2 - x.2) := by
  have z := h.splits h.step.charge .tick
    (f := fun z => z.1.trim.host) (B := fun z => z.1.trimPart z.2)
    (fun hp => hp.direct.host) (l := kRem) (by simp [Snap.debit])
  simp only [Snap.act, Snap.op] at z
  evrw [h.seat.part_fixed, h.seat'.part_fixed, h.fixed, h.fixed'] at z
  exact z

theorem slots (t : ℋ ℝ) :
    K.g.Sym ⊤ (y.1.slots - x.1.slots) t (fun _ => S.R) (ε (b - 0.001)) := by
  have z := h.sym h.step.charge .tick (f := fun z => z.1.trim.slots) (t := t)
    (fun hp => hp.direct.slots t)
  simp only [Snap.act, Snap.op] at z
  evrw [h.fixed, h.fixed'] at z
  exact z

end Passage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
