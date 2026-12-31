module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract.Traverse
public import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
public import OAI.MathematicalPhysics.NewtonianGravity.Read

import OAI.MathematicalPhysics.NewtonianGravity.Taylor
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
open Set Filter Metric Cplx
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast
open scoped Topology

variable {d : ℕ} {m : Machine d} {k l : ℕ}
local notation "E" => PC d
local notation "Ec" => Cplx E

section

/-! ### Elementary estimates -/

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {x : X} {f g f' g' : X → Y} {a b c δ : ℝ}

/-- Approximate equality in spatial order `l` at `x`. -/
def Err (l : ℕ) (x : X) (f g : X → Y) (a : ℝ) :=
  CBound l (f - g) x a

namespace Err

theorem bound (h : Err l x f g a) : CBound l (fun y => f y - g y) x a := h

theorem mono (h : Err l x f g a) (hab : a ≤ b) : Err l x f g b :=
  CBound.mono h hab

theorem of_le (h : Err k x f g a) (hl : l ≤ k) : Err l x f g a :=
  CBound.of_le h hl

theorem refl : Err l x f f 0 := by
  rw [Err, sub_self]
  exact CBound.zero

theorem zero (h : CBound l f x a) : Err l x f 0 a := by rwa [Err, sub_zero]

theorem of_zero (h : Err l x f 0 a) : CBound l f x a := by rwa [Err, sub_zero] at h

theorem symm (h : Err l x f g a) : Err l x g f a := by
  rw [Err, ← neg_sub]
  exact h.bound.neg

theorem trans (h : Err l x f g a) (h' : Err l x g f' b) :
    Err l x f f' (a + b) := by
  rw [Err, ← sub_add_sub_cancel f g f']
  exact h.bound.add h'.bound

theorem halves (h : Err l x f g (a / 2)) (h' : Err l x g f' (a / 2)) :
    Err l x f f' a :=
  (h.trans h').mono (add_halves _).le

theorem left (h : Err l x f g a) (h' : CBound l g x b) : CBound l f x (a + b) :=
  (h.trans (zero h')).of_zero

theorem add (h : Err l x f g a) (h' : Err l x f' g' b) :
    Err l x (f + f') (g + g') (a + b) := by
  rw [Err, add_sub_add_comm]
  exact h.bound.add h'.bound

theorem sub (h : Err l x f g a) (h' : Err l x f' g' b) :
    Err l x (f - f') (g - g') (a + b) := by
  rw [Err, sub_sub_sub_comm]
  exact h.bound.sub h'.bound

theorem neg (h : Err l x f g a) : Err l x (-f) (-g) a := by
  rw [Err, neg_sub_neg]
  exact h.symm

theorem smul (h : Err l x f g a) (hc : 0 < c) : Err l x (c • f) (c • g) (c * a) := by
  rw [Err, ← smul_sub]
  exact (h.bound.const_smul c).mono (by rw [abs_of_pos hc])

theorem via (h : Err l x f g a) (he : ∀ᶠ y in 𝓝 x, f' y - g' y = f y - g y) :
    Err l x f' g' a := h.bound.congr he

end Err

theorem project {f g : X → Cplx Y} (q : Bool) (h : Err l x f g a) :
    Err l x (proj q ∘ f) (proj q ∘ g) a :=
  (bound_proj q h.bound).congr (Eventually.of_forall fun _ => (map_sub ..).symm)

def sec (δ : ℝ) (a b : Y) := δ⁻¹ • (a - b)

theorem sec_bound (hd : 0 < δ) (h : Err l x f g (a * δ)) :
    CBound l (fun y => sec δ (f y) (g y)) x a :=
  (h.bound.const_smul δ⁻¹).mono
    (by rw [abs_of_pos (inv_pos.mpr hd), mul_comm a, inv_mul_cancel_left₀ hd.ne'])

end

/-! ### Chain rules up to errors -/

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {x : X} {f g f' g' : X → Y} {B C δ η : ℝ}

structure PairBound (l : ℕ) (x : X) (f g : X → Y) (C δ : ℝ) : Prop where
  left : CBound l f x C
  right : CBound l g x C
  err : Err l x f g (C * δ)

-- Scalars budgeting the chain rules
def curvature (l : ℕ) (C B : ℝ) := 2 ^ l * lipCoeff l C * B * C

def slack (l : ℕ) (C : ℝ) := lipCoeff l C * C

theorem curvature_pos (l : ℕ) (hC : 0 < C) (hB : 0 < B) : 0 < curvature l C B :=
  mul_pos (mul_pos (mul_pos (pow_pos zero_lt_two _) (lipCoeff_pos ..)) hB) hC

theorem slack_pos (l : ℕ) (hC : 0 < C) : 0 < slack l C := mul_pos (lipCoeff_pos ..) hC

/-- Linearizing postcomposition with fixed `φ`, around `p`. -/
theorem fixed_chain {φ : Y → Y} {p : X → Y}
    (hδ : 0 < δ) (hφ : ∀ y ∈ closedBall 0 C, CBound (l + 2) φ y B)
    (hp : CBound l p x C)
    (h : PairBound l x f g C δ)
    (hf : Err l x f p η) (hg : Err l x g p η)
    (he : ∀ᶠ y in 𝓝 x, f' y = φ (f y) ∧ g' y = φ (g y)) :
    Err l x (fun y => sec δ (f' y) (g' y))
      (fun y => fderiv ℝ φ (p y) (sec δ (f y) (g y))) (curvature l C B * η) := by
  have h1 : Err l x
      (fun y => φ (f y) - φ (g y))
      (fun y => fderiv ℝ φ (p y) (f y - g y))
      (curvature l C B * η * δ) := by
    rw [curvature, mul_right_comm _ C η, mul_assoc _ C]
    exact CBound.comp_sub_rem hφ h.left.sub_center h.right.sub_center hp.sub_center
      h.err.bound hf.bound hg.bound (convex_closedBall ..)
      (mem_closedBall_zero_iff.mpr h.left.norm_le)
      (mem_closedBall_zero_iff.mpr h.right.norm_le)
      (mem_closedBall_zero_iff.mpr hp.norm_le)
  refine (sec_bound hδ h1).congr (he.mono fun y hy => ?_)
  simp only [Pi.sub_apply, hy.1, hy.2, sec, map_smul]
  rw [← smul_sub]

/-- Secant of composition with `F,G` near identity: in the leading
contribution we can use a common input `f`. -/
theorem error_chain {F G : Y → Y} {S : Set Y}
    (hδ : 0 < δ) (hG : ∀ y ∈ S, CBound (l + 1) (G - id) y η)
    (h : PairBound l x f g C δ)
    (hs : Convex ℝ S) (hf : f x ∈ S) (hg : g x ∈ S)
    (he : ∀ᶠ y in 𝓝 x, f' y = F (f y) ∧ g' y = G (g y)) :
    Err l x (fun y => sec δ (f' y) (g' y) - sec δ (f y) (g y))
      (fun y => sec δ (F (f y)) (G (f y))) (slack l C * η) := by
  have h1 : Err l x ((G - id) ∘ f) ((G - id) ∘ g) (slack l C * η * δ) := by
    rw [slack, mul_right_comm _ C η, mul_assoc _ C]
    exact CBound.comp_sub (fun y hy => hG y (hs.segment_subset hf hg hy))
      h.left.sub_center h.right.sub_center h.err.bound
  refine (sec_bound hδ h1).congr (he.mono fun y hy => ?_)
  simp only [Pi.sub_apply, Function.comp_apply, id_eq, hy.1, hy.2, sec]
  rw [← smul_sub, ← smul_sub, sub_right_comm, sub_sub_sub_cancel_left, sub_sub_sub_comm]

end

/-! ### Shots: the secants being tested -/

/-- One comparison to make: the chosen pair with its order `l` and scale
`δ`, the component `c` for projection, and a shift `z` in the complex
spatial argument. The pair is treated with uniformity even if `δ` is
arbitrarily small. -/
structure Shot (m : Machine d) (k l : ℕ) where
  size : Size
  pair : Pair m
  δ : ℝ
  pos : 0 < δ
  use : pair.Usable k l size.t size.ε
  close : pair.Close l size.t δ
  c : Bool
  z : Ec
  offset : ‖z‖ < size.t

/-- All such comparisons, for tolerance `ε` sufficiently small. -/
def sweep (m : Machine d) (k l : ℕ) : Filter (Shot m k l) :=
  comap Shot.size tiny

theorem sweep_of {P : Size → Prop} (m : Machine d) (k l : ℕ) (h : ∀ᶠ u in tiny, P u) :
    ∀ᶠ i in sweep m k l, P i.size :=
  tendsto_comap.eventually h

theorem sweep_all {P : Shot m k l → Prop} (h : ∀ᶠ i in sweep m k l, P i) :
    ∀ᶠ u in tiny, ∀ i, i.size = u → P i := by
  obtain ⟨_, hs, h⟩ := h
  exact eventually_of_mem hs fun u hu i he => by subst u; exact h hu

namespace Shot
variable (i : Shot m k l)

/-- Normalized difference for an observation. -/
def delta (f : Obs m) (w : Ec) :=
  sec i.δ (i.pair.left.eval f w) (i.pair.right.eval f w)

/-- Complex-shifted argument. -/
def arg (y : E) := i.z + ofReal y

/-- After shift and projection. -/
def variation (f : Obs m) (y : E) : E :=
  proj i.c (i.delta f (i.arg y))

def L (f : Obs m) (y : E) := i.pair.left.eval f (i.arg y)

def R (f : Obs m) (y : E) := i.pair.right.eval f (i.arg y)

variable {K : Set (PC d)} {x : PC d} {f : Obs m} {C : ℝ}

theorem mem (hx : x ∈ K) : i.arg x ∈ tube (1 * i.size.t) K := by
  rw [one_mul]; exact tube_add i.offset hx

theorem eventually_mem (hx : x ∈ K) :
    ∀ᶠ y in 𝓝 x, i.arg y ∈ tube (1 * i.size.t) K :=
  (continuous_const.add ofRealL.continuous).continuousAt (tube_nhds (i.mem hx))

theorem pairBound (h : Control k 1 K f i.size C) (hx : x ∈ K) :
    PairBound l x (i.L f) (i.R f) C i.δ where
  left := bound_shift_restrict ((h.size _ i.use.left _ (i.mem hx)).of_le i.use.le)
  right := bound_shift_restrict ((h.size _ i.use.right _ (i.mem hx)).of_le i.use.le)
  err := bound_shift_restrict (h.diff i.use i.close i.pos _ (i.mem hx))

theorem lookup_bound (e : m.Edge) (b : Bool) :
    OnTube l i.size.t e.K (i.delta (lookup e b)) 1 := by
  intro w hw
  apply sec_bound i.pos
  rw [one_mul]
  exact i.close e b w hw

end Shot

/-! ### Closeness with the offset -/

variable {K : Set (PC d)} {x : PC d} {f g : Obs m} {R S : Table m → ℝ}
  {a b C η : ℝ} {i : Shot m k l}

theorem bound_real_center (x : E) : CBound l (fun y => ofReal y - ofReal x) x 1 :=
  (bound_ofReal CBound.sub_id).congr (Eventually.of_forall fun _ => (ofReal_sub ..).symm)

theorem Shot.arg_center (i : Shot m k l) (x : E) :
    CBound l (fun y => i.arg y - i.arg x) x 1 :=
  (bound_real_center x).congr (Eventually.of_forall fun _ => add_sub_add_left_eq_sub ..)

theorem Shot.arg_err (i : Shot m k l) (x : E) : Err l x i.arg ofReal i.size.ε :=
  ((CBound.const i.z).mono (i.offset.le.trans i.size.tle)).congr
    (Eventually.of_forall fun _ => add_sub_cancel_right ..)

theorem Control.shift (h : Control k 1 K f i.size C) (hx : x ∈ K) :
    Err l x (extend (f nominal) ∘ i.arg) (ofReal ∘ f nominal)
      (lipCoeff l 1 * C * i.size.ε) := by
  have hm : segment ℝ (i.arg x) (ofReal x) ⊆ tube (1 * i.size.t) K := by
    rw [one_mul]
    refine Subset.trans ((convex_ball _ _).segment_subset ?_ (mem_ball_self i.size.tpos))
      (tube_ball hx)
    simpa only [Shot.arg, mem_ball, dist_eq_norm, add_sub_cancel_right] using i.offset
  rw [show ofReal ∘ f nominal = extend (f nominal) ∘ ofReal from
    funext (fun _ => (extend_ofReal ..).symm)]
  exact CBound.comp_sub (fun y hy => (h.nominal_bound y (hm hy)).of_le
      (Nat.succ_le_succ i.use.le))
    (i.arg_center x) (bound_real_center x) (i.arg_err x).bound

theorem Stable.shifted (hf : Stable k 1 K f R) (hη : 0 < η) (l : ℕ) :
    ∀ᶠ i in sweep m k l, ∀ x ∈ K,
      Err l x (i.L f) (ofReal ∘ f nominal) η ∧
      Err l x (i.R f) (ofReal ∘ f nominal) η := by
  obtain ⟨C, hC, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and hf.control).exists
  filter_upwards [sweep_of m k l h, sweep_of m k l (tiny_mul hC (half_pos hη)),
    sweep_of m k l (tiny_mul (mul_pos (lipCoeff_pos l 1) hC) (half_pos hη))]
    with i h h1 h2 x hx
  have hs := (h.shift hx).mono h2
  have hp (p : Trial m) (hp : p.family.Good k i.size.t i.size.ε) :
      Err l x (p.eval f ∘ i.arg) (ofReal ∘ f nominal) η :=
    Err.halves (bound_shift_restrict (((h.small p hp _ (i.mem hx)).mono h1).of_le i.use.le)) hs
  exact ⟨hp _ i.use.left, hp _ i.use.right⟩

theorem Stable.extra_err (hf : Stable k a K f R) (hn : f nominal = Equiv.refl _)
    (hk : 1 ≤ k) (hη : 0 < η) (l : ℕ) :
    ∀ᶠ i in sweep m k l, OnTube (l + 1) (a * i.size.t) K (i.pair.right.eval f - id) η := by
  obtain ⟨C, hC, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and hf.control).exists
  filter_upwards [sweep_of m k l h, sweep_of m k l (tiny_mul hC hη)] with i h h1
  rcases i.use.order with hl | ⟨_, hflat⟩
  · rw [show l + 1 = k by rw [hl, Nat.sub_add_cancel hk]]
    have he : extend (f nominal) = id :=
      Entire.of_map_eq (fun _ => analyticAt_id) (by rw [hn]; intro x; rfl)
    rw [← he]
    exact (h.small _ i.use.right).mono h1
  · rw [Trial.eval, hflat.eval_id hn i.pair.right.arg.property, sub_self]
    exact fun _ _ => CBound.zero.mono hη.le

/-! ### To marked coordinates -/

variable {φ : PC d ≃ PC d} {σ : ℝ}

def push (φ : E ≃ E) (v : E → E) (x : E) := fderiv ℝ φ x (v x)

theorem Entire.proj_deriv (h : Entire φ) (c : Bool) (x : E) (z : Ec) :
    proj c (fderiv ℝ (extend φ) (ofReal x) z) =
      fderiv ℝ φ x (proj c z) := by
  rw [h.deriv]
  cases c
  · exact re_map _ z
  · exact im_map _ z

theorem Stable.marked (hf : Stable k 1 K f R) (hn : f nominal = Equiv.refl _)
    (hc : Chart φ σ) (hη : 0 < η) (l : ℕ) :
    ∀ᶠ i in sweep m k l, ∀ x ∈ K,
      Err l x (i.variation (Contract.mark f φ)) (push φ (i.variation f)) η := by
  obtain ⟨C, hC, h, hp⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hf.control.and
    (around_bound hf.compact (k := l) (f := ofReal) (fun _ _ =>
      ofRealL.contDiff.contDiffAt)))).exists
  obtain ⟨B, hB, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (around_bound (isCompact_closedBall 0 C) (k := l + 2)
      (fun y _ => (hc.entire y).restrictScalars.contDiffAt))).exists
  have hpos := curvature_pos l hC hB
  filter_upwards [sweep_of m k l h, sweep_of m k l hf.hol, hf.shifted (div_pos hη hpos) l]
    with i h hol hs x hx
  obtain ⟨hL, hR⟩ := hs x hx
  rw [hn] at hL hR
  have he : ∀ᶠ y in 𝓝 x,
      i.L (Contract.mark f φ) y = extend φ (i.L f y) ∧
      i.R (Contract.mark f φ) y = extend φ (i.R f y) :=
    (i.eventually_mem hx).mono fun _ hy =>
      ⟨eval_mark hc _ (hol i.use.left) hy, eval_mark hc _ (hol i.use.right) hy⟩
  have h := project i.c (fixed_chain i.pos hb (hp x hx) (i.pairBound h hx) hL hR he)
  rw [mul_div_cancel₀ _ hpos.ne'] at h
  exact h.via (Eventually.of_forall fun y =>
    congrArg (_ - ·) (hc.entire.proj_deriv i.c y _).symm)

/-! ### Across the primitive -/

variable {L : Set (PC d)}

theorem across (hk : 1 ≤ k)
    (hf : Stable k 1 K f R)
    (hg : Stable k b L g S) (hn : g nominal = Equiv.refl _)
    (he : Enters 1 K b L (f nominal)) (hη : 0 < η) (l : ℕ) :
    ∀ᶠ i in sweep m k l, ∀ x ∈ K,
      i.L f x ∈ tube (b * i.size.t) L ∧
      Err l x (i.variation (post f g) - i.variation f)
        (proj i.c ∘ i.delta g ∘ i.L f) η := by
  obtain ⟨C, hC, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and hf.control).exists
  have hp := slack_pos l hC
  have hc := he.convex
  filter_upwards [sweep_of m k l h, sweep_of m k l hf.hol, sweep_of m k l hg.hol,
    sweep_of m k l (hf.entered hk hg.pos he), hg.extra_err hn hk (div_pos hη hp) l]
    with i h hf hg he herr x hx
  have el := he i.use.left
  have er := he i.use.right
  have hl : i.L f x ∈ tube (b * i.size.t) L :=
    el _ i.pair.left.arg.property (i.mem hx)
  have hr := er _ i.pair.right.arg.property (i.mem hx)
  have eq : ∀ᶠ y in 𝓝 x,
      i.L (post f g) y = i.pair.left.eval g (i.L f y) ∧
      i.R (post f g) y = i.pair.right.eval g (i.R f y) :=
    (i.eventually_mem hx).mono fun _ hy =>
      ⟨(comp_model (hf i.use.left) (hg i.use.left) el).eq i.pair.left.arg.property hy,
       (comp_model (hf i.use.right) (hg i.use.right) er).eq i.pair.right.arg.property hy⟩
  have h := project i.c (error_chain i.pos herr (i.pairBound h hx) (tube_convex hc) hl hr eq)
  rw [mul_div_cancel₀ _ hp.ne'] at h
  exact ⟨hl, h.via (Eventually.of_forall fun _ =>
    congrArg (· - _) (map_sub (proj i.c) _ _).symm)⟩

/-! ### The increment estimate -/

variable {s : Scheme m} {j : Move m}

def argument (i : Shot m k l) (j : Move m) (f : Obs m) : E → Ec :=
  i.L (mark f (placement j))

/-- The increment equation up to arbitrarily small error at this radix,
given two stable waypoints satisfying the exact forward relation. -/
theorem Frame.increment (hj : Frame s k 1 K j σ b L) (hk : 1 ≤ k)
    (hf : Stable k 1 K f R) (hg : Stable k 1 K g S)
    (hn : f nominal = Equiv.refl _) (hn' : g nominal = Equiv.refl _)
    (he : Aligned s j f g) (hη : 0 < η) (l : ℕ) :
    ∀ᶠ i in sweep m k l, ∀ x ∈ K,
      argument i j f x ∈ tube (b * i.size.t) L ∧
      Err l x (argument i j f) (ofReal ∘ placement j) η ∧
      Err l x (push (placement j) (i.variation g - i.variation f))
        (proj i.c ∘ i.delta (primitive s j false) ∘ argument i j f) η := by
  have hm := hf.mark hk hj.chart
  have ha := across hk hm (hj.stable false) (primitive_nominal ..)
    (by rw [mark_nominal hn]; exact hj.enters) (half_pos hη) l
  rw [← he] at ha
  have h4 := half_pos (half_pos hη)
  have hs := hm.shifted hη l
  rw [mark_nominal hn] at hs
  filter_upwards [ha, hs, hf.marked hn hj.chart h4 l, hg.marked hn' hj.chart h4 l]
    with i ha hs hf hg x hx
  refine ⟨(ha x hx).1, (hs x hx).1, Err.halves ?_ (ha x hx).2⟩
  exact (((hg x hx).sub (hf x hx)).symm.mono (add_halves _).le).via
    (Eventually.of_forall fun _ => congrArg (· - _) (map_sub ..))

end

variable {s : Scheme m} {j : ℕ} {M R ρ r : ℝ}

/-! ### Large radix hypotheses -/

/-- Paying for some fixed constants, including the one (`degree`) for
shifting polynomial bounds in the unit ball. -/
structure High (j l : ℕ) (M : ℝ) : Prop where
  radix : 4 ≤ M
  degree : j + 1 ≤ M
  fac : l.factorial ≤ M
  lip : lipCoeff l 1 ≤ M

structure Large (d k l : ℕ) (M R : ℝ) : Prop extends High (k - 2) l M where
  order : 2 ≤ k
  region : R ≤ M
  mate : 2 ^ l * (‖mate d‖ * (R + 1)) ≤ M

theorem High.nonneg (h : High j l M) : 0 ≤ M := by est [h.radix]

/-! ### Taylor replacement -/

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Taylor polynomial in original coordinates. -/
def model (j : ℕ) (F : X → Y) (x y : X) := taylor j F x (-x + y)

variable {F : X → Y} {x : X}

theorem model_poly : IsPoly j (model j F x) :=
  (taylor_isPoly ..).translate _

theorem model_err (h : ContDiffAt ℝ j F x) : Err j x F (model j F x) 0 := by
  have h := cbound_sub_taylor_zero h
  rw [show (0 : X) = -x + x by rw [neg_add_cancel]] at h
  exact h.translate.congr (Eventually.of_forall fun y =>
    congrArg (· - _) (congrArg F (add_neg_cancel_left x y).symm))

theorem model_bound (h : CBound j F x r) : CBound j (model j F x) x r :=
  ((model_err h.contDiffAt).symm.left h).mono (zero_add _).le

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {z : Z} {f g : Z → X} {s : ℝ}

/-- Scaled Taylor estimate on the moving argument. -/
theorem moving (h : High j l M) (hj : j < l)
    (hs : s ∈ Ioc (0 : ℝ) 1) (hr : s ^ (j + 1) ≤ r)
    (hf : CBound l (fun y => f y - x) z s)
    (hF : ∀ y ∈ segment ℝ x (f z), CBound l F y 1) :
    Err l z (F ∘ f) (model j F x ∘ f) (M * r) := by
  have hrem := cscaled_sub_taylor_le hj hf.norm_le hs.2
    (by rw [add_sub_cancel]; exact hF)
  rw [one_mul] at hrem
  have hh := cScaled_one.mp (hrem.comp (f := fun y => f y - x) (cScaled_one.mpr hf) hs.1)
  refine (hh.mono (mul_le_mul h.fac hr (pow_nonneg hs.1.le _) h.nonneg)).congr ?_
  exact Eventually.of_forall fun y => by
    simp only [Pi.sub_apply, Function.comp_apply, model, add_sub_cancel, neg_add_eq_sub]

theorem poly_shift (h : High j l M) (hp : IsPoly j F) (hF : CBound j F x r)
    {y : X} (hy : y ∈ closedBall x 1) (u : ℕ) :
    CBound u F y (M * r) :=
  (hp.cBound_shift hF (by rwa [← dist_eq_norm]) u).mono
    (mul_le_mul_of_nonneg_right h.degree hF.nonneg)

theorem sub_center_of_sub (hf : CBound l (fun y => f y - x) z s) :
    CBound l (fun y => f y - f z) z s :=
  hf.sub_center.congr (Eventually.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm)

/-- Freeze the argument in a polynomial. -/
theorem freeze [CompleteSpace Y] (h : High j l M)
    (hf : CBound l (fun y => f y - x) z 1)
    (hg : CBound l (fun y => g y - x) z 1)
    (he : Err l z f g r) (hp : IsPoly j F) (hF : CBound j F x 1) :
    Err l z (F ∘ f) (F ∘ g) (M ^ 2 * r) := by
  have hs : segment ℝ (f z) (g z) ⊆ closedBall x 1 :=
    (convex_closedBall ..).segment_subset
      (by rw [mem_closedBall, dist_eq_norm]; exact hf.norm_le)
      (by rw [mem_closedBall, dist_eq_norm]; exact hg.norm_le)
  have hb (y) (hy : y ∈ segment ℝ (f z) (g z)) : CBound (l + 1) F y M :=
    (poly_shift h hp hF (hs hy) _).mono (mul_one _).le
  exact (CBound.comp_sub hb (sub_center_of_sub hf) (sub_center_of_sub hg) he.bound).mono
    (by est [h.lip, h.nonneg, he.bound.nonneg])

theorem poly_comp (h : High j l M)
    (hf : CBound l (fun y => f y - x) z 1) (hp : IsPoly j F) (hF : CBound j F x r) :
    CBound l (F ∘ f) z (M ^ 2 * r) := by
  have hm : f z ∈ closedBall x 1 := by
    rw [mem_closedBall, dist_eq_norm]; exact hf.norm_le
  have hc := cScaled_one.mp ((cScaled_one.mpr (poly_shift h hp hF hm l)).comp'
    (cScaled_one.mpr (sub_center_of_sub hf)) one_pos)
  exact hc.mono (by est [h.fac, h.nonneg, hF.nonneg])

/-- Full replacement. -/
theorem replace [CompleteSpace Y] (h : High j l M) (hj : j < l)
    (hs : s ∈ Ioc (0 : ℝ) 1) (hr : s ^ (j + 1) ≤ r)
    {F : Cplx X → Cplx Y} {f : Z → Cplx X}
    (hf : CBound l (fun y => f y - ofReal x) z s)
    (hF : ∀ y ∈ segment ℝ (ofReal x) (f z), CBound l F y 1)
    (hg : CBound l (fun y => g y - x) z 1)
    (he : Err l z f (ofReal ∘ g) r)
    {P : X → Y} {c : Bool}
    (hp : IsPoly j P)
    (hm : Err j x (proj c ∘ F ∘ ofReal) P r) :
    Err l z (proj c ∘ F ∘ f) (P ∘ g) (M ^ 3 * r) := by
  let T := model j F (ofReal x)
  let U := proj c ∘ T ∘ ofReal
  have ht : IsPoly j T := model_poly
  have hb := (hF _ (left_mem_segment ..)).of_le hj.le
  have hu : IsPoly j U := (ht.comp_clm ofRealL).clm (proj c)
  have hu0 : Err j x U (proj c ∘ F ∘ ofReal) 0 :=
    bound_restrict (project c (model_err hb.contDiffAt)).symm.bound
  have huv : Err j x U P r := (hu0.trans hm).mono (zero_add _).le
  have hg' : CBound l (fun y => ofReal (g y) - ofReal x) z 1 :=
    (bound_ofReal hg).congr (Eventually.of_forall fun _ => (ofReal_sub ..).symm)
  have h1 := project c (moving h hj hs hr hf hF)
  have h2 := project c (freeze h (hf.mono hs.2) hg' he ht (model_bound hb))
  have h3 : Err l z (U ∘ g) (P ∘ g) (M ^ 2 * r) :=
    poly_comp (f := g) (F := U - P) h hg (hu.sub hp) huv.bound
  exact ((h1.trans h2).trans h3).mono (by est [h.radix, hm.bound.nonneg])

end

/-! ### Lookups -/

/-- Symbolic replacement for secant of primitive (component). -/
def target (s : Scheme m) (Y : Samples m) : Move m → E → E
  | .read a _ => Y a.edge a.site
  | .inflate .. => s.charge Y • euler

namespace Shot

def gap (i : Shot m k l) (e : m.Edge) : E → E :=
  proj i.c ∘ i.delta (lookup e false) ∘ ofReal

/-- Sample accuracy at all sites. This predicate doesn't require the samples
to pass validity checks such as being Hamiltonian: those are for applying the
certificate tests, not for the estimates here. -/
structure Models (i : Shot m k l) (Y : Samples m) (r : ℝ) : Prop where
  poly (e : m.Edge) (x : E) : x ∈ e.K → IsPoly (k - 2) (Y e x)
  err (e : m.Edge) (x : E) : x ∈ e.K → Err (k - 2) x (i.gap e) (Y e x) r

variable {Y : Samples m} {i : Shot m k l}

theorem replace_read (h : High (k - 2) l M) (hj : k - 2 < l)
    (hρ : 0 < ρ) (hs : 2 * ρ ≤ 1) (hr : (2 * ρ) ^ ((k - 2) + 1) ≤ r)
    (hy : i.Models Y r) {a : Read m} {K : Set E} {x : E}
    (ha : ReadInfo k M ρ K a) (hx : x ∈ K) {f : E → Ec}
    (hf : f x ∈ tube i.size.t a.edge.K)
    (he : Err l x f (ofReal ∘ a.before) (min r ρ)) :
    Err l x (proj i.c ∘ i.delta (lookup a.edge false) ∘ f)
      (Y a.edge a.site ∘ a.before) (M ^ 3 * r) := by
  have hg := (ha.bound x hx).of_le (i.use.le.trans k.le_succ)
  have hf0 : Err l x (ofReal ∘ a.before) (fun _ => ofReal a.site) ρ :=
    (bound_ofReal hg).congr (Eventually.of_forall fun _ => (ofReal_sub ..).symm)
  have hf1 := ((he.mono (min_le_right ..)).trans hf0).mono (two_mul _).ge
  have hs1 : ρ ≤ 1 := by est [hs]
  refine replace h hj ⟨mul_pos zero_lt_two hρ, hs⟩ hr hf1.bound ?_ (hg.mono hs1)
    (he.mono (min_le_left ..)) (hy.poly _ _ ha.site) (hy.err _ _ ha.site)
  intro y hh
  exact i.lookup_bound _ _ _ ((tube_convex ha.convex).segment_subset
    (tube_real i.size.tpos ha.site) hf hh)

/-! ### Inflation -/

def gapScale (i : Shot m k l) (s : Scheme m) :=
  sec i.δ (i.pair.left.scale s) (i.pair.right.scale s)

open Scale

theorem gap_raw (i : Shot m k l) (e : m.Edge) (x : E) :
    i.gap e x = i.δ⁻¹ • i.pair.gap i.c e x :=
  map_smul (proj i.c) _ _

theorem gap_scale (i : Shot m k l) (hp : Placed s) :
    part i.c (i.gapScale s) =
      reading s (i.gap s.cal.q.edge s.cal.q.site, i.gap s.cal.p.edge s.cal.p.site) := by
  rw [gapScale, sec, map_smul, hp.diff i.use, gap_raw, gap_raw, ← map_smul]
  rfl

theorem gap_scale_est (i : Shot m k l) (hp : Placed s) :
    ‖i.gapScale s‖ ≤ cost s := by
  rw [gapScale, sec, norm_smul_of_nonneg (inv_pos.mpr i.pos).le]
  exact (inv_mul_le_iff₀ i.pos).mpr ((hp.compare i.use i.close i.pos).trans_eq (mul_comm ..))

theorem charge_est (hp : Placed s) (hy : i.Models Y r) :
    |part i.c (i.gapScale s) - (1 / 2) * s.charge Y| ≤ |s.cal.coeff| * r := by
  let v (a : Probe m) := Y a.edge a.site a.site
  have h : (1 / 2) * s.charge Y = reading s (v s.cal.q, v s.cal.p) := rfl
  rw [h, i.gap_scale hp, ← map_sub]
  exact bound_reading _ (hy.err _ _ hp.q).bound.norm_le (hy.err _ _ hp.p).bound.norm_le

theorem dilate (hp : Placed s) (hs : Safe s k i.size) (w : Ec) :
    i.delta (dilation s false) w = i.gapScale s • w := by
  rw [delta, gapScale, sec, sec, dilation_forward hp hs _ i.use.left,
    dilation_forward hp hs _ i.use.right, ← sub_smul, smul_assoc]

theorem replace_dilation (h : Large d k l M R)
    (hp : Placed s) (hc : |s.cal.coeff| ≤ M) (hs : Safe s k i.size)
    (hy : i.Models Y r) {φ : E → E} {x : E}
    (hb : CBound l φ x R) {f : E → Ec} (he : Err l x f (ofReal ∘ φ) r) :
    Err l x (proj i.c ∘ i.delta (dilation s false) ∘ f)
      ((s.charge Y • (euler : E → E)) ∘ φ) (M ^ 3 * r) := by
  let a := part i.c (i.gapScale s)
  let b := (1 / 2) * s.charge Y
  have hr := he.bound.nonneg
  have hc' : cost s ≤ M ^ 2 := by rw [cost]; est [hc, h.radix]
  have h1 : Err l x (proj i.c ∘ i.delta (dilation s false) ∘ f) (a • φ) (M ^ 2 * r) := by
    refine (bound_proj i.c (bound_csmul he.bound
      ((i.gap_scale_est hp).trans hc'))).congr (Eventually.of_forall fun y => ?_)
    change proj i.c (i.delta _ _) - a • φ y =
      proj i.c (i.gapScale s • (f y - ofReal (φ y)))
    rw [dilate hp hs, smul_sub, map_sub, part_smul_real]
  have hab : |a - b| ≤ M * r :=
    (charge_est hp hy).trans (mul_le_mul_of_nonneg_right hc hr)
  have h2 : Err l x (a • φ) (b • φ) (M ^ 2 * r) := by
    rw [Err, ← sub_smul]
    exact (hb.const_smul (a - b)).mono (by est [hab, h.region, hb.nonneg])
  rw [show (s.charge Y • (euler : E → E)) ∘ φ = b • φ from funext fun _ =>
    (smul_comm _ (1 / 2 : ℝ) _).trans (smul_smul ..)]
  exact (h1.trans h2).mono (by est [h.radix, hr])

end Shot

/-! ### Returning from placement coordinates -/

/-- Predicted increment from samples (in the forward direction). -/
def term (s : Scheme m) (Y : Samples m) (j : Move m) : E → E :=
  readField (placement j) (target s Y j)

/-- Coming back from placement coordinates via the inverse derivative. -/
theorem pull_pay (h : Large d k l M R)
    {φ : E ≃ E} {σ : ℝ} (hr : Ratio φ σ) (hi : |σ|⁻¹ ≤ M ^ 2)
    {x : E} (hb : CBound (l + 1) φ x (R + 1))
    {F G : E → E} {w : ℝ} (he : Err l x (push φ F) (G ∘ φ) w) :
    Err l x F (readField φ G) (M ^ 3 * w) := by
  have hc : 2 ^ l * (|σ|⁻¹ * (‖mate d‖ * (R + 1))) ≤ M ^ 3 := by
    est [hi, h.mate, h.radix]
  refine (((hb.backward hr).clm_apply he.bound).mono
    (mul_le_mul_of_nonneg_right hc he.bound.nonneg)).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.sub_apply, readField_apply, push, map_sub, Function.comp_apply,
    fderiv_leftInverse hr y (F y)]

variable {q : Problem d} {port : Door d} {θ N τ : ℝ}

/-- All hypotheses for replacement at this radix, fixed secant order l
and tolerance r. -/
structure Program (s : Scheme m) (q : Problem d) (port : Door d) (k l : ℕ) (M R θ N ρ τ r : ℝ) : Prop
    extends Tuned s q port k M R θ N ρ τ where
  large : Large d k l M R
  accuracy : (2 * ρ) ^ ((k - 2) + 1) ≤ r

namespace Program

variable {K : Set (PC d)} {f g : Obs m} {B C : Table m → ℝ} {j : Move m}
variable (h : Program s q port k l M R θ N ρ τ r)

include h

theorem rpos : 0 < r :=
  (pow_pos (mul_pos zero_lt_two h.positive) _).trans_le h.accuracy

theorem two : 2 * ρ ≤ 1 := by est [h.quarter]

theorem degree (i : Shot m k l) : k - 2 < l := by
  have hk := h.large.order
  have hl := i.use.ge
  omega

-- The stronger cost-aware package, specific to a move.
theorem payable (hK : IsCompact K) (hj : MoveInfo k M R ρ K j) :
    ∃ σ b L, Frame s k 1 K j σ b L ∧ |σ|⁻¹ ≤ M ^ 2 ∧
      (∀ x ∈ K, CBound (k + 1) (placement j) x (R + 1)) ∧
      ∀ (i : Shot m k l), Scale.Safe s k i.size →
        ∀ {Y}, i.Models Y r → ∀ {x : E}, x ∈ K → ∀ {g : E → Ec},
        g x ∈ tube (b * i.size.t) L → Err l x g (ofReal ∘ placement j) (min r ρ) →
        Err l x (proj i.c ∘ i.delta (primitive s j false) ∘ g)
          (target s Y j ∘ placement j) (M ^ 3 * r) := by
  have hs := h.setup hK
  cases j with
  | read a _ =>
    rw [MoveInfo] at hj
    refine ⟨_, _, _, hs.frame_read hj.chart (hj.enters h.quarter), ?_, ?_, ?_⟩
    · rw [abs_inv, inv_inv, abs_of_nonneg (sq_nonneg _)]
    · intro x hx
      have hv : Err (k + 1) x a.before (fun _ => a.site) 1 :=
        (hj.bound _ hx).mono (h.quarter.le.trans (by norm_num))
      have hb := h.norm_disk (h.subset_disk _ hj.site)
      rw [add_comm R]
      exact hv.left ((CBound.const _).mono hb)
    · intro i _ Y hy x hx g hg he
      rw [one_mul] at hg
      exact Shot.replace_read h.large.toHigh (h.degree i) h.positive h.two
        h.accuracy hy hj hx hg he
  | inflate φ v =>
    rw [MoveInfo] at hj
    obtain ⟨b, L, hf⟩ := hs.frame_inflate (q := v) hj.chart
    refine ⟨_, _, _, hf, ?_, fun x hx => (hj.bound x hx).mono (lt_add_one _).le, ?_⟩
    · rw [abs_one, inv_one]
      exact one_le_pow₀ h.one
    · intro i hs Y hy x hx g _ he
      exact Shot.replace_dilation h.large h.cal h.coeff_bound hs hy
        ((hj.bound _ hx).of_le (i.use.le.trans k.le_succ)) (he.mono (min_le_left ..))

theorem across_move (hj : MoveInfo k M R ρ K j)
    (hf : Stable k 1 K f B) (hg : Stable k 1 K g C)
    (hn : f nominal = Equiv.refl _) (hn' : g nominal = Equiv.refl _)
    (he : Aligned s j f g) :
    ∀ᶠ i in sweep m k l, ∀ {Y}, i.Models Y r → ∀ x ∈ K,
      Err l x (i.variation g - i.variation f) (term s Y j) (M ^ 7 * r) := by
  obtain ⟨σ, b, L, hj, hi, hb, hw⟩ := h.payable hf.compact hj
  filter_upwards [sweep_of m k l (h.cal.safe k),
    hj.increment h.order hf hg hn hn' he (lt_min h.rpos h.positive) l]
    with i hs hu Y hy x hx
  obtain ⟨hm, he, hd⟩ := hu x hx
  have hw := hd.trans (hw i hs hy hx hm he)
  have cost : min r ρ + M ^ 3 * r ≤ M ^ 4 * r := by est [h.rpos, h.radix]
  rw [show (7 : ℕ) = 3 + 4 by rfl, pow_add, mul_assoc]
  exact pull_pay h.large hj.chart.ratio hi
    ((hb x hx).of_le (Nat.succ_le_succ i.use.le)) (hw.mono cost)

end Program

/-! ### Telescoping the script -/

/-- Orient an additive contribution according to direction. -/
def signed {V : Type} [Neg V] (b : Bool) (x : V) : V := if b then -x else x

def action (s : Scheme m) (Y : Samples m) (j : Move m) :=
  signed (flag j) (term s Y j)

def answer (s : Scheme m) (Y : Samples m) (u : List (Move m)) :=
  (u.map (action s Y)).sum

section
variable (s : Scheme m) (Y : Samples m)

theorem answer_cons (j : Move m) (u) :
    answer s Y (j :: u) = action s Y j + answer s Y u := rfl

theorem answer_append (u v) :
    answer s Y (u ++ v) = answer s Y u + answer s Y v := by
  simp only [answer, List.map_append, List.sum_append]

theorem answer_extend (u) (j : Move m) :
    answer s Y (u ++ [j]) = answer s Y u + action s Y j := by
  rw [answer_append, answer_cons, show answer s Y [] = 0 from rfl, add_zero]

theorem action_reverse (j : Move m) : action s Y j.reverse = -action s Y j := by
  cases j with
  | read _ b | inflate _ b =>
    cases b
    · rfl
    · exact (neg_neg _).symm

theorem answer_undo (u : List (Move m)) : answer s Y (undo u) = -answer s Y u := by
  induction u with
  | nil => exact (neg_zero).symm
  | cons j u ih =>
    have e : undo (j :: u) = undo u ++ [j.reverse] := by
      rw [undo, List.reverse_cons, List.map_append]; rfl
    rw [e, answer_extend, action_reverse, ih, answer_cons, neg_add_rev]

theorem answer_insertions (u : List (Read m)) : answer s Y (insertions u) = tally Y u := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (a.term Y + ·) ih

theorem answer_correct (p : m.Phase) :
    answer s Y (s.correct p) = s.charge Y • euler + tally Y (s.chart p) := by
  rw [Scheme.correct, answer_cons, answer_insertions]
  exact congrArg (· + _) (readField_refl _)

theorem answer_insertions_pre (e : m.Edge) (u : List (Read m))
    (h : ∀ a ∈ u, Ratio a.before (M ^ 2)⁻¹) :
    answer s Y ((insertions u).map (Move.pre e.G)) = readField e.G (tally Y u) := by
  induction u with
  | nil => exact (map_zero (readField e.G)).symm
  | cons a u ih =>
    obtain ⟨ha, h⟩ := List.forall_mem_cons.mp h
    rw [tally_cons, map_add]
    exact congrArg₂ (· + ·)
      (readField_trans (chart_G e).ratio ha (Y a.edge a.site)) (ih h)

theorem answer_correct_pre (h : Tuned s q port k M R θ N ρ τ) (p : m.Phase) (e : m.Edge) :
    answer s Y ((s.correct p).map (Move.pre e.G)) =
      s.charge Y • readField e.G euler + readField e.G (tally Y (s.chart p)) := by
  rw [Scheme.correct, List.map_cons, answer_cons, answer_insertions_pre _ _ _ _
    (fun a ha => (h.at_source Subset.rfl p a ha).chart.ratio)]
  exact congrArg (· + _) (map_smul (readField e.G) (s.charge Y) euler)

private theorem response_aux {V : Type} [AddCommGroup V] (A B C D F : V) :
    A + B + C + -(D + F) = B + C - F - (D - A) := by
  rw [add_assoc A, neg_add_rev, add_assoc A, ← add_assoc (B + C),
    sub_eq_add_neg _ (D - A), neg_sub, sub_eq_add_neg A, add_left_comm (B + C - F), sub_eq_add_neg]

theorem answer_script (h : Tuned s q port k M R θ N ρ τ) (e : m.Edge) (b : Bool) :
    answer s Y (s.script e b) = signed b (s.response Y e) := by
  have hf : answer s Y (s.script e false) = s.response Y e := by
    simp only [Scheme.script, Bool.false_eq_true, ↓reduceIte]
    rw [answer_append, answer_append, answer_undo, answer_correct_pre _ _ h,
      answer_correct, answer_insertions, Scheme.response, smul_sub, response_aux]
  cases b
  · exact hf
  · exact (answer_undo s Y _).trans (congrArg Neg.neg hf)

end

private theorem Shot.empty (s : Scheme m) (i : Shot m k l) :
    i.variation (path s []) = 0 := by
  have h (p : Trial m) : p.eval (path s []) = extend (Equiv.refl E) :=
    Entire.id.fixed_eq (fun _ => rfl) p.arg
  funext y
  rw [variation, delta, h, h, sec, sub_self, smul_zero, map_zero]
  rfl

namespace Program

variable {K : Set (PC d)} {j : Move m} {u : List (Move m)}
variable (h : Program s q port k l M R θ N ρ τ r)
include h

theorem across_path (hK : IsCompact K)
    (hl : PathOK 1 K u) (hj : MoveInfo k M R ρ K j) :
    ∀ᶠ i in sweep m k l, ∀ {Y}, i.Models Y r → ∀ x ∈ K,
      Err l x (i.variation (path s (u ++ [j])) - i.variation (path s u))
        (action s Y j) (M ^ 7 * r) := by
  have hs := h.setup hK
  have hf := hs.path hl
  have hn := path_nominal s u
  have hg := hs.advance (hj.legal h.quarter) hf hn
  have hn' := path_nominal s (u ++ [j])
  rw [path_extend] at hn' ⊢
  cases hb : flag j with
  | false =>
    filter_upwards [h.across_move hj hf hg hn hn' (aligned_pos hb)] with i hi Y hy x hx
    rw [action, hb]
    exact hi hy x hx
  | true =>
    filter_upwards [h.across_move hj hg hf hn' hn (aligned_neg hb)] with i hi Y hy x hx
    rw [action, hb, ← neg_sub]
    exact (hi hy x hx).neg

theorem telescope (hK : IsCompact K) (hu : ∀ j ∈ u, MoveInfo k M R ρ K j) :
    ∀ᶠ i in sweep m k l, ∀ {Y}, i.Models Y r → ∀ x ∈ K,
      Err l x (i.variation (path s u)) (answer s Y u) (u.length * (M ^ 7 * r)) := by
  induction u using List.reverseRecOn with
  | nil =>
    refine Eventually.of_forall fun i Y _ x _ => ?_
    rw [List.length_nil, Nat.cast_zero, zero_mul, i.empty s]
    exact Err.refl
  | append_singleton u j ih =>
    obtain ⟨hu, hj⟩ := List.forall_mem_append.mp hu
    filter_upwards [ih hu, h.across_path hK (h.ok hu) (hj j List.mem_cons_self)]
      with i hu hj Y hy x hx
    have ha := (hu hy x hx).add (hj hy x hx)
    rw [add_sub_cancel] at ha
    rw [answer_extend, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    exact ha

end Program

/-! ### Linearization estimate -/

def Shot.result (i : Shot m k l) (s : Scheme m) (e : m.Edge) (b : Bool) :=
  i.variation (fun T => lookup e b (s.step T))

/-- Expression for the next-table difference for samples of sufficient accuracy,
for this shot. -/
def Linearizes (s : Scheme m) (M r : ℝ) (i : Shot m k l) :=
  ∀ (e : m.Edge) (b : Bool), ∀ {Y}, i.Models Y r → ∀ x ∈ e.K,
    Err l x (i.result s e b) (signed b (s.response Y e)) (M ^ 9 * r)

/-- Linearization estimate, for a fixed order `l` (which will be `k-1` or
`k`) and tolerance `r`. The input secant must have bound `δ`. Samples should
fit it with accuracy `r` after normalizing by `δ`, for forward entries, at
sites and through order `k-2`, on real space. For sufficiently small `ε`,
on the next secant the predicted response will be correct up to `M^9 * r`,
through order `l` throughout patches, even if evaluating the next secant
slightly off-axis (`Shot.z` shifts), still testing derivatives in real
directions. The estimate is componentwise. -/
theorem Program.linearizes (h : Program s q port k l M R θ N ρ τ r) :
    ∀ᶠ i in sweep m k l, Linearizes s M r i := by
  have := h.reg.finite_edge
  refine eventually_all.mpr fun e => eventually_all.mpr fun b => ?_
  filter_upwards [h.telescope (h.compact e) (h.script e b)] with _ hi Y hy x hx
  rw [Shot.result, ← Tuned.path_step h.toPlanned, ← answer_script _ _ h.toTuned]
  refine (hi hy x hx).mono ?_
  est [h.script_length e b, h.large.radix, h.rpos]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
