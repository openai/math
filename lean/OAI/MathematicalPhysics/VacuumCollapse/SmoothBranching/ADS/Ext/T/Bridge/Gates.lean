module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Season
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Setting the gate marks

The mark of one private system is a saturated monotone signal of pitch.
It is exact in the zoomed field (`Gate.sign`, clipped smoothly — just a
rescaled pitch displacement through a long transition). We need real
representatives with exact symmetries and support constraints. These will
persist through many years.

* `Gate.Clip` for monotone saturation; `Gate.polish` for smooth invariant realization.
* `Gate.Sound.enamel` turns scores into a gate array. The small and large
  saturation radii leave room to verify exact support guarantees.
* Actual gates and `alarm` (the offset excluding satellites).
  `Marks`: their assembly for the kitchen. This gives the solstice.
* `Glass`: now we check the reservoirs in the meal. In particular,
  we have the *actual* quiet-side vacuum, which also works through a
  nearby private sleeve. Thus `Fill.Full`.

## A smooth monotone clamp
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra
open scoped ContDiff

namespace Gate

namespace Clip
section
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

structure Steps (T : F → F) : Prop where
  low {x} : x ≤ 0 → T x = 0
  high {x} : 1 ≤ x → T x = 1
  mono : Monotone T

def lower (T : F → F) (q x : F) : F := -(q) + T (x+q)*(x+q)

/-- Restrict smoothly and monotonically to ±q. -/
def cut (T : F → F) (q x : F) : F :=
  lower T q x + (1-T (q-x))*(q-x)

namespace Steps

variable {T : F → F} (t : Steps T) {q x y : F}
include t

lemma lower_far (h : x ≤ -q) : lower T q x = -q := by
  rw [lower, t.low (by karith [h]), zero_mul, add_zero]

lemma lower_near (h : 1-q ≤ x) : lower T q x = x := by
  rw [lower, t.high (by karith [h])]
  ring

lemma lower_bound : -q ≤ lower T q x := by
  rcases le_or_gt x (-q) with h|h
  · exact (t.lower_far h).ge
  have s : 0 ≤ x+q := by karith [h]
  exact le_add_of_nonneg_right (mul_nonneg ((t.low le_rfl) ▸ t.mono s) s)

lemma lower_mono : Monotone (lower T q) := by
  intro x y h
  rcases le_or_gt x (-q) with g|g
  · rw [t.lower_far g]
    exact t.lower_bound
  have s : 0 ≤ x+q := by karith [g]
  have m : x+q ≤ y+q := by karith [h]
  exact add_le_add le_rfl (mul_le_mul (t.mono m) m s ((t.low le_rfl) ▸ t.mono (s.trans m)))

lemma left (h : x ≤ q-1) : cut T q x = lower T q x := by
  rw [cut, t.high (by karith [h]), sub_self, zero_mul, add_zero]

lemma right (h : 1-q ≤ x) : cut T q x = - lower T q (-x) := by
  rw [cut, t.lower_near h, lower, show -x+q=q-x by ring]
  ring

lemma inner (h : |x| ≤ q-1) : cut T q x = x :=
  (t.left (abs_le.mp h).2).trans (t.lower_near (by karith [(abs_le.mp h).1]))

variable (p : 1 ≤ q)
include p

lemma compose : cut T q x = -lower T q (-lower T q x) := by
  rcases le_or_gt 0 x with g|g
  · have s : 1-q ≤ x := by karith [p, g]
    rw [t.right s, t.lower_near s]
  have s := t.lower_mono (q := q) g.le
  rw [t.lower_near (x:=0) (by karith [p])] at s
  rw [t.left (by karith [p, g]), t.lower_near (x:= - lower T q x) (by karith [p, s]), neg_neg]

lemma cut_mono : Monotone (cut T q) := by
  intro x y h
  rw [t.compose p, t.compose p]
  exact neg_le_neg (t.lower_mono (neg_le_neg (t.lower_mono h)))

lemma far_left (h : x ≤ -q) : cut T q x = -q :=
  (t.left (by karith [p, h])).trans (t.lower_far h)

lemma far_right (h : q ≤ x) : cut T q x = q := by
  rw [t.right (by karith [p, h]), t.lower_far (by karith [h]), neg_neg]

lemma lower_cut_bound : -q ≤ cut T q x := by
  rcases le_or_gt x (-q) with g|g
  · exact (t.far_left p g).ge
  · exact (t.far_left p le_rfl).symm.trans_le (t.cut_mono p g.le)

lemma upper_cut_bound : cut T q x ≤ q := by
  rw [t.compose p, neg_le]
  exact t.lower_bound

lemma bound : |cut T q x| ≤ q :=
  abs_le.mpr ⟨t.lower_cut_bound p, t.upper_cut_bound p⟩

lemma inner' (h : |cut T q x| < q-1) : cut T q x = x := by
  obtain ⟨a, b⟩ := abs_lt.mp h
  exact t.inner (abs_le.mpr
    ⟨((t.cut_mono p).reflect_lt (by rwa [t.inner (x := -(q-1)) (by rw [abs_neg, abs_of_nonneg (by karith [p])])])).le,
    ((t.cut_mono p).reflect_lt (by rwa [t.inner (x := q-1) (by rw [abs_of_nonneg (by karith [p])])])).le⟩)

lemma detect (h : |y| < q-1) :
    (cut T q x ≤ y ↔ x ≤ y) ∧ (y ≤ cut T q x ↔ y ≤ x) := by
  have ym := t.inner h.le
  rcases eq_or_ne (cut T q x) y with e|e
  · rw [t.inner' p (by rwa [e])]
    simp
  exact ⟨⟨fun m => ((t.cut_mono p).reflect_lt (by rw [ym]; exact lt_of_le_of_ne m e)).le,
    fun m => (t.cut_mono p m).trans ym.le⟩,
    fun m => ((t.cut_mono p).reflect_lt (by rw [ym]; exact lt_of_le_of_ne m e.symm)).le,
    fun m => ym.ge.trans (t.cut_mono p m)⟩

lemma over {r} (s : q < r-1) : cut T q (cut T r x) = cut T q x := by
  have m : |q| < r-1 := by rwa [abs_of_nonneg (by karith [p])]
  have n : |-q| < r-1 := by rwa [abs_neg]
  have v : 1 ≤ r := by karith [p, s]
  rcases le_or_gt x (-q) with h|h
  · rw [t.far_left p ((t.detect v n).1.mpr h), t.far_left p h]
  rcases le_or_gt q x with g|g
  · rw [t.far_right p ((t.detect v m).2.mpr g), t.far_right p g]
  rw [t.inner (x:=x) ((abs_lt.mpr ⟨h, g⟩).trans s).le]

end Steps
end
lemma std : Steps Real.smoothTransition :=
  ⟨fun h => Real.smoothTransition.zero_of_nonpos h,
   fun h => Real.smoothTransition.one_of_one_le h, Real.smoothTransition.monotone⟩

abbrev soft := cut Real.smoothTransition

lemma cd (r) : ContDiff ℝ ∞ (soft r) := by
  have c : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold soft cut lower
  fun_prop

open Filter Topology in
lemma all {r} (h : 1 ≤ r) (n : ℕ) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (soft r) x‖ ≤ C := by
  obtain ⟨C, b⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    ((cd r).continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).continuousOn
  refine ⟨max C r, fun x => ?_⟩
  have hr : 0 ≤ r := by karith [h]
  rcases lt_or_ge x (-r) with g|g
  · have j : soft r =ᶠ[𝓝 x] fun _ => -r :=
      (ge_mem_nhds g).mono (fun _ => std.far_left h)
    rw [((j.iteratedFDeriv ℝ n).self_of_nhds)]
    exact le_max_of_le_right (by cases n <;> simp [iteratedFDeriv_succ_const, abs_of_nonneg hr, hr])
  rcases lt_or_ge r x with a|a
  · have j : soft r =ᶠ[𝓝 x] fun _ => r :=
      (le_mem_nhds a).mono (fun _ => std.far_right h)
    rw [((j.iteratedFDeriv ℝ n).self_of_nhds)]
    exact le_max_of_le_right (by cases n <;> simp [iteratedFDeriv_succ_const, abs_of_nonneg hr, hr])
  exact le_max_of_le_left (b x ⟨g, a⟩)

variable [Zoom]
abbrev softZ := cut K.smoothTransition

lemma zoom : Steps K.smoothTransition :=
  ⟨fun h => K.smoothTransition.zero_of_nonpos h,
    fun h => K.smoothTransition.one_of_one_le h, K.smoothTransition.monotone⟩

lemma rate {r} (h : 1 ≤ r) : RateZ (soft r) (Set.univ : Set K) 0 0 := by
  intro _ _ x _ n
  obtain ⟨C, b⟩ := all h n
  refine ⟨.of_forall ((cd r).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩
  simpa only [mul_zero, sub_zero, stepR_zero] using
    ((Budget.Bound.of_le (b := thin) (.of_forall (norm_nonneg _))
      (.of_forall (b x))).trans (.const C))

variable {q : K} {r : ℝ}

lemma model (a : Reads q r) : ModelsOn (softZ q) (soft r) Set.univ := by
  intro _ _ _ h
  have c := h.add a
  have d := a.sub h
  exact (a.neg.add (c.smoothTransition.mul c)).add ((Reads.one.sub d.smoothTransition).mul d)

lemma hol [TransferTheory] (a : Reads q r) (p : 1 ≤ r) (x) : Hol (softZ q) (disc 0 x) :=
  ((model a).mono (Set.subset_univ _)).hol_of_rate ((rate p).mono (Set.subset_univ _))

end Clip
end Gate
end

/-!
## Smooth realization with axial symmetry
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra
open scoped ContDiff Matrix

namespace Gate

structure Chiseled (g : V 4 → ℝ) : Prop extends PlainPitch g where
  cd : ContDiff ℝ ∞ g

section
open Ax
variable [FilterTheory] {g : V 4 → ℝ}

abbrev soften (T σ : ℝ) (g : V 4 → ℝ) := filterRaw T (fun _ => σ) g

lemma turn (c : Continuous g) (T σ : ℝ) {M : Mat 4 4}
    (a : Mᵀ * M = 1) (hg : ∀ x, g (M *ᵥ x) = g x) (x) :
    soften T σ g (M *ᵥ x) = soften T σ g x := by
  let e : V 4 ≃ₗ[ℝ] V 4 :=
    { toFun := fun y => M *ᵥ y
      invFun := fun y => Mᵀ *ᵥ y
      left_inv := fun y => by beta_reduce; rw [Matrix.mulVec_mulVec, a, Matrix.one_mulVec]
      right_inv := fun y => by beta_reduce; rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp a, Matrix.one_mulVec]
      map_add' := Matrix.mulVec_add M
      map_smul' := Matrix.mulVec_smul M }
  refine filterRaw_covariant T e LinearMap.id ?_ c c ?_
  · intro u
    simp only [sq]
    change (M *ᵥ u) ⬝ᵥ M *ᵥ u = u ⬝ᵥ u
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, a, Matrix.vecMul_one]
  · intro u _
    change g (M *ᵥ x + σ • M *ᵥ u) = g (x + σ • u)
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, hg]

lemma chisel {T σ : ℝ} (p : 0 < σ) (hg : PlainPitch g) :
    Chiseled (soften T σ g) := by
  have cd := filterRaw_contDiff T (σ := fun _ => σ) (fun _ => p) hg.continuous
  refine ⟨⟨cd.continuous, ?_, ?_, ?_⟩, cd⟩
  · intro t x
    refine filterRaw_covariant T (.refl ..) LinearMap.id (fun _ => rfl) hg.continuous hg.continuous ?_
    intro u _
    rw [shiftT_eq_add_smul, add_right_comm, ←shiftT_eq_add_smul, hg.time]
    rfl
  · intro z x
    rw [←rotM_mulVec]
    exact turn hg.continuous _ _ (by rw [transpose_rotM, ←rotM_add, neg_add_cancel, rotM_zero])
      (fun y => by rw [rotM_mulVec, hg.rot]) _
  · intro x
    rw [←revM_mulVec]
    exact turn hg.continuous _ _ (by rw [transpose_revM, revM_mul_self]) (fun y => by rw [revM_mulVec, hg.rev]) _

end

variable [Zoom]

/-- Radius-permitting smooth realization of an invariant score. -/
lemma polish [FilterTheory] {r : ℝ} {f : KV 4 → K} (s : Score f)
    (h : ∀ x, Hol f (disc r x)) :
    ∃ g : Hy (V 4 → ℝ), Ev (Chiseled g) ∧ ∀ x, DrawsAt f g x := by
  obtain ⟨g, p, m⟩ := s
  refine ⟨soften (stepR (-1)) (stepR (r+1)) g,
    p.mono (fun i => chisel (stepR_pos _) i), fun x => ?_⟩
  let σ : Hy (V 4) := fun _ => stepR (r+1)
  have t := p.mono fun i => i.continuous
  have u : ModelsOn f g (box (fun _ => r) x) := m.mono (Set.subset_univ _)
  have neg (c : ℝ) : Ev (c < stepR (-1)) :=
    (Reads.real c).ev_lt (.mon _) ((le_abs_self _).trans_lt
      (((Price.real c).high (by norm_num : (-1:ℝ)<0)).abs_lt_mon))
  refine (u.filtered (σ := σ) (by rw [box_const]; exact h _) t neg
    (fun _ => stepR_thin_strict_iff.mpr (lt_add_one _))).drawsAt
    (u.tame_filtered t (moderate_stepR _) (fun _ => stepR_thin_strict_iff.mpr (lt_add_one _))
      (.of_forall (fun _ => stepR_pos _)) (fun _ => not_flat_stepR _)) ?_
  rw [box_const]
  exact ⟨r, Set.Subset.rfl⟩

/-- Coax the realization to have constant low tail beyond the belt. -/
lemma outpost [FilterTheory] [AxK.Theory] {r : ℝ} {f : KV 4 → K} (s : Score f)
    (h : ∀ x, Hol f (disc r x))
    (tail : ∀ x, f x ≠ -8 → |AxK.srad x-3| ≤ 0.46) :
    ∃ g : Hy (V 4 → ℝ), (∀ x, DrawsAt f g x) ∧
      Ev (Chiseled g ∧ ∀ x, 0.49 ≤ |Ax.srad x-3| → g x = -8) := by
  obtain ⟨g, c, b⟩ := polish s h
  refine ⟨fun x => Hem.fabric x * (g x+8) - 8, ?_, ?_⟩
  · have e : f = fun x => Hem.fabricZ x * (f x + 8) - 8 := by
      funext x
      by_cases t : f x = -8
      · rw [t]; ring
      · rw [Hem.upZ x (tail x t)]
        ring
    rw [e]
    intro x
    exact ((Hem.fabricated.drawsAt Hem.fabric_rate.tame .univ).mul
      ((b x).add (.const (.ofNat 8)))).sub (.const (.ofNat 8))
  · filter_upwards [c] with _ c
    have d := (Hem.fabric_cd.mul (c.cd.add (contDiff_const (c:=8)))).sub (contDiff_const (c:=8))
    refine ⟨⟨⟨d.continuous, ?_, ?_, ?_⟩, d⟩, ?_⟩
    · intro t x
      rw [Hem.station, c.time]
    · intro z x
      rw [Hem.fabric, Hem.fabric, Ax.srad_rot, c.rot]
    · intro x
      rw [Hem.fabric, Hem.fabric, Ax.srad_rev, c.rev]
    · intro x h
      rw [Hem.down x h, zero_mul, zero_sub]

end Gate
end

/-!
## Gate arrays
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra
open scoped ContDiff

namespace Gate

structure Badge (p : V 4 → ℝ) : Prop extends Chiseled p where
  outer (x) : 1 ≤ |Ax.srad x - 3| → p x = p 0

namespace Badge
variable {p q : V 4 → ℝ}

lemma tail (h : Badge p) : Annual.Tail p :=
  ⟨h.cd, fun _ x => h.time _ x, h.outer⟩

lemma add (h : Badge p) (k : Badge q) : Badge (fun x => p x + q x) :=
  ⟨⟨⟨h.continuous.add k.continuous,
    fun _ _ => congrArg₂ _ (h.time ..) (k.time ..),
    fun _ _ => congrArg₂ _ (h.rot ..) (k.rot ..),
    fun _ => congrArg₂ _ (h.rev ..) (k.rev ..)⟩, h.cd.add k.cd⟩,
    fun _ m => congrArg₂ _ (h.outer _ m) (k.outer _ m)⟩

lemma const (c) : Badge (fun _ => c) :=
  ⟨⟨⟨continuous_const, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, contDiff_const⟩,
    fun _ _ => rfl⟩

end Badge

section
variable [Zoom]

structure Etch (w : ℝ) (f : KV 4 → K) (g : Hy (V 4 → ℝ)) : Prop where
  draws (x) : DrawsAt f g x
  price (x) : Price 0 (f x)
  hol (x) : Hol f (disc w x)
  badge : Ev (Badge g)

namespace Etch

variable {w : ℝ} {f p : KV 4 → K} {g q : Hy (V 4 → ℝ)}

lemma model (h : Etch w f g) : ModelsOn f g Set.univ :=
  fun x _ _ => (h.draws x).reads

lemma rate [TransferTheory] (h : Etch w f g) : RateZ g (Set.univ : Set (KV 4)) 0 w :=
  have t : TameZ g (Set.univ : Set (KV 4)) :=
    fun x _ => let ⟨_, u, _, b⟩ := h.draws x; @b x u.mem
  fun x _ _ r => (h.model.mono (Set.subset_univ _)).rate_of_hol
    (t.mono (Set.subset_univ _)) (h.hol x) (fun y _ => h.price y) mem_disc_self r

lemma add (h : Etch w f g) (k : Etch w p q) :
    Etch w (fun x => f x + p x) (fun x => g x + q x) :=
  ⟨fun x => (h.draws x).add (k.draws x), fun x => (h.price x).add (k.price x),
    fun x => (h.hol x).add (k.hol x), (h.badge.and k.badge).mono fun a => a.1.add a.2⟩

lemma const {a : K} {c : ℝ} (r : Reads a c) : Etch w (fun _ => a) (fun _ => c) :=
  ⟨fun _ => .const r, fun _ => r.uniq (.real c) ▸ Price.real _, fun _ => .const _, .of_forall (.const _)⟩

lemma sum {F : Center → KV 4 → K} {G : Center → Hy (V 4 → ℝ)}
    (h : ∀ i, Etch w (F i) (G i)) (s : Finset Center) :
    Etch w (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, G i x) := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const .zero
  | @insert i s a k => simp only [Finset.sum_insert a]; exact (h i).add k

end Etch
end

abbrev satellites := Finset.univ.erase (1:Center)

section
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Isolating gates at a point. -/
structure Solo (p : Center → R) : Prop where
  low (i) : -4 ≤ p i
  apart {i j} : -4 < p i → -4 < p j → i = j

def flare (p : Center → R) :=
  -4 + (∑ i ∈ satellites, (p i + 4)) + -0.02

namespace Solo
variable {p : Center → R}

lemma at_least (h : Solo p) {i} (s : i ≠ 1) : p i - 0.02 ≤ flare p :=
  have v := Finset.single_le_sum (f := fun j => p j + 4)
    (fun j _ => by karith [h.low j])
    (show i ∈ satellites from Finset.mem_erase.mpr ⟨s, Finset.mem_univ _⟩)
  by unfold flare; karith [v]

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma value {i} (s : i ≠ 1) (a : ∀ j ∈ satellites, j ≠ i → p j = -4) :
    flare p = p i - 0.02 := by
  rw [flare, Finset.sum_eq_single_of_mem i
    (Finset.mem_erase.mpr ⟨s, Finset.mem_univ _⟩)
    (fun j m t => by rw [a j m t, neg_add_cancel])]
  ring

omit [IsStrictOrderedRing R]
lemma local_eq (h : Solo p) {i} (s : i ≠ 1) (t : -4 < p i) :
    flare p = p i - 0.02 :=
  value s fun j _ u => (h.low j).eq_or_lt.elim Eq.symm (fun l => (u (h.apart l t)).elim)

lemma from_some (h : Solo p) : ∃ i, i ≠ 1 ∧ flare p = p i - 0.02 := by
  by_cases g : ∃ i, i ≠ 1 ∧ -4 < p i
  · obtain ⟨i, s, t⟩ := g
    exact ⟨i, s, h.local_eq s t⟩
  exact ⟨0, by decide, value (by decide) fun j m _ =>
    (h.low j).eq_or_lt.elim Eq.symm (fun l => (g ⟨j, (Finset.mem_erase.mp m).1, l⟩).elim)⟩

end Solo
end

structure Array (g : Center → V 4 → ℝ) : Prop where
  solo (x) : Solo (fun i => g i x)
  low (x i) : 0.1 ≤ |Ax.srad x-3| → g i x = -4

variable [Zoom]
lemma etched_flare {w} {f : Center → KV 4 → K} {g : Center → Hy (V 4 → ℝ)}
    (h : ∀ i, Etch w (f i) (g i)) :
    Etch w (fun x => flare (fun i => f i x)) (fun x => flare (fun i => g i x)) :=
  ((Etch.const (Reads.ofNat 4).neg).add
    (Etch.sum (fun i => (h i).add (.const (.ofNat 4))) _)).add (.const (Hem.decimal ..).neg)

open Clip

/-- A signal through a wider plateau than our intended gates:
the transition and separation should persist after moving to raw.
`f` is the signal clipped at level 8. -/
structure Sound (w : ℝ) (f : Center → KV 4 → K) : Prop where
  score (i) : Score (f i)
  hol (i x) : Hol (f i) (disc w x)
  also (i x) : Hol (fun y => softZ 4 (f i y)) (disc w x)
  tail (i x) : f i x ≠ -8 → |AxK.srad x-3| ≤ 0.01
  one {i j x} : -5 ≤ f i x → -5 ≤ f j x → i = j

namespace Sound

variable {w : ℝ} {f : Center → KV 4 → K}

lemma solo (s : Sound w f) (x) : Solo (fun i => softZ 4 (f i x)) where
  low _ := Clip.zoom.lower_cut_bound (by karith)
  apart := fun a b => s.one (x:=x) (le_of_not_gt fun h => a.ne'
      (Clip.zoom.far_left (by karith) (by karith [h])))
    (le_of_not_gt fun h => b.ne' (Clip.zoom.far_left (by karith) (by karith [h])))

variable [AxK.Theory]

omit [Zoom] [AxK.Theory] in
lemma trimmed {g : V 4 → ℝ} (c : Chiseled g) (t : ∀ x, 0.49 ≤ |Ax.srad x-3| → g x = -8) :
    Badge (fun x => soft 4 (g x)) := by
  have d := (cd 4).comp c.cd
  exact ⟨⟨⟨d.continuous, fun _ _ => congrArg _ (c.time ..),
    fun _ _ => congrArg _ (c.rot ..), fun _ => congrArg _ (c.rev ..)⟩, d⟩,
    fun _ m => congrArg _ ((t _ (by karith [m])).trans (t 0 (by norm_num [Ax.srad, sp])).symm)⟩

def spot (z : ℝ) (p : Center → ℝ) :=
  ∀ i, -4 ≤ p i → |z-3| < 0.1 ∧ ∀ j, -4 ≤ p j → i = j

omit [Zoom] [AxK.Theory] in
lemma arrange {g : Center → V 4 → ℝ}
    (c : ∀ i, Chiseled (g i) ∧ ∀ x, 0.49 ≤ |Ax.srad x-3| → g i x = -8)
    (s : ∀ x, ‖x‖ ≤ 10 → spot (Ax.srad x) (fun i => g i x)) :
    Array (fun i x => soft 4 (g i x)) := by
  have a (x) : spot (Ax.srad x) (fun i => g i x) := by
    rcases le_or_gt (Ax.srad x) 8 with t|t
    · obtain ⟨n, h⟩ := Annual.unit x t
      have b := s _ h
      simpa only [Annual.warp, Ax.srad_shiftT, show ∀ i u, g i (Ax.shiftT u x) = g i x from
        fun i _ => (c i).1.time ..] using b
    · intro i h
      have k := (c i).2 x (le_trans (by karith [t]) (le_abs_self _))
      exfalso
      karith [h, k]
  have z (u) (t : -4 < soft 4 u) : -4 ≤ u :=
    le_of_not_gt fun h => t.ne' (std.far_left (by karith) h.le)
  exact ⟨fun x => ⟨fun _ => std.lower_cut_bound (by karith),
    fun b k => (a x _ (z _ b)).2 _ (z _ k)⟩, fun x i h =>
      std.far_left (by karith) (le_of_not_gt fun v => (a x i v.le).1.not_ge h)⟩

lemma enamel [FilterTheory] (s : Sound w f) :
    ∃ g : Center → Hy (V 4 → ℝ),
      (∀ i, Etch w (fun x => softZ 4 (f i x)) (g i)) ∧ Ev (Array (fun i => g i)) := by
  choose g d c using fun i => outpost (s.score i) (s.hol i)
    (fun x k => (s.tail i x k).trans (by karith))
  refine ⟨fun i [_] x => soft 4 (g i x), fun i =>
    ⟨fun x => ((Clip.model (.ofNat 4)).drawsAt (Clip.rate (show (1:ℝ) ≤ 4 by karith)).tame .univ).comp (d i x),
      fun _ => (Price.ofNat 4).of_abs_le ((Clip.zoom.bound (by karith)).trans (le_abs_self _)),
      s.also i, (c i).mono fun p => trimmed p.1 p.2⟩, ?_⟩
  have u : Ev (∀ i, Chiseled (g i) ∧ ∀ x, 0.49 ≤ |Ax.srad x-3| → g i x = -8) :=
    Filter.eventually_all.mpr c
  refine (u.and
    (for_small (P := fun x => spot (Ax.srad x) (fun i => g i x)) ?_)).mono
      (fun p => arrange p.1 p.2)
  intro x y r
  have k (i) (h : Ev (-4 ≤ g i y)) : -5 ≤ f i x :=
    le_trans (by show (-5:K) ≤ -4; karith) ((Reads.ofNat 4).neg.le ((d i x).reads r) h)
  refine Filter.eventually_all.mpr fun i => ev_imp.mpr fun hi => ?_
  have b := s.tail i x (by intro t; karith [t, k i hi])
  exact (((AxK.model_srad (Set.mem_univ x) r).sub (.ofNat 3)).abs.ev_lt
    (Hem.decimal ..) (b.trans_lt (by karith))).and (Filter.eventually_all.mpr fun j =>
      ev_imp.mpr fun hj => .of_forall (s.one (k i hi) (k j hj)))

end Sound

end Gate
end

/-!
## Gate geometry from pitch
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra

section
variable [Zoom]

lemma Score.recode {f : KV 4 → K} (s : Score f)
    {F : K → K} {g : Hy (ℝ → ℝ)} (m : ModelsOn F g Set.univ) (c : Ev (Continuous g)) :
    Score (fun x => F (f x)) := by
  obtain ⟨h, t, d⟩ := s
  refine ⟨fun x => g (h x), ?_, fun x _ _ r => m (Set.mem_univ _) (d (Set.mem_univ x) r)⟩
  exact (c.and t).mono fun ⟨c, t⟩ => ⟨c.comp t.continuous, fun _ _ => congrArg _ (t.time ..),
    fun _ _ => congrArg _ (t.rot ..), fun _ => congrArg _ (t.rev ..)⟩

lemma Score.div {f : KV 4 → K} (s : Score f) {b : K} (h : b ≠ 0) :
    Score (fun x => f x / b) :=
  s.recode (g := fun x => x / rep b)
    (fun _ _ _ r => r.div (.rep _) h) (.of_forall (continuous_id.div_const _))

end

namespace Gate
open Clip
open Fill (tick)

variable [Request] [Design] [Block]

def beat := mon (s 475)*1000

lemma beat_pos : 0 < beat := mul_pos (mon_pos _) (by karith)

lemma beat_bill : ExactPrice (s 475) beat := by
  simpa only [beat, add_zero, map_ofNat] using
    (ExactPrice.mon (s 475)).mul (ExactPrice.real (by norm_num : (1000:ℝ)≠0))

variable [Forecast] [Ridge] [Loop] [Fleet]

def count (i : Center) (x : KV 4) := tickPhase (.disk i) x / beat

def sign (i : Center) (x : KV 4) := softZ 4 (count i x)
def basecoat (i : Center) (x : KV 4) := softZ 8 (count i x)
def alarm (x : KV 4) := flare (fun i => sign i x)

variable {x y : KV 4} {i : Center}

lemma ticks (i x) : count i x = tick (.disk i) x / 1000 := by
  rw [count, beat, ← div_div]
  rfl

lemma topcoat (i x) : softZ 4 (basecoat i x) = sign i x :=
  Clip.zoom.over (by karith) (by karith)

lemma score (i) : Score (basecoat i) :=
  ((tick_score _).div beat_pos.ne').recode (Clip.model (.ofNat 8)) (.of_forall (cd _).continuous)

lemma count_high (i) (h : y ∈ disc (s 476) x) : High 0 (count i y - count i x) := by
  rw [count, count, ← sub_div]
  exact ((tick_price _ (mem_disc.mp h).price).div beat_bill.low).high (by price [])

omit [Forecast] [Ridge] [Loop] [Fleet] in
lemma times_beat {z : K} (h : Price 0 z) : High 0 (z * beat) :=
  (h.mul beat_bill.price).high (by price [])

lemma count_tube (h : Price 0 (count i x)) : x ∈ (Fleet.naked (.disk i)).spine.tube :=
  high_tube (Fleet.good _).regular.toSizes (by
    simpa only [count, div_mul_cancel₀ _ beat_pos.ne'] using times_beat h)

lemma count_hol (h : Price 0 (count i x)) :
    Hol (count i) (disc (s 476) x) := by
  have p := (Fleet.good _).regular.pitch_reg.hol x (count_tube h)
  unfold count
  simp only [div_eq_mul_inv]
  exact (((p.sub (.const _)).mul (.const _)).mono (disc_anti (by price [])))

lemma hol [TransferTheory] (i x) {q : K} {r : ℝ} (e : Reads q r) (hr : 1 ≤ r)
    (p : 1 ≤ q) (h : q ≤ 8) :
    Hol (fun y => softZ q (count i y)) (disc (s 476) x) := by
  rcases le_or_gt (count i x) (-10) with g|g
  · exact (Hol.const (-q)).congr (fun y k => (Clip.zoom.far_left p (by
      karith [g, h, (abs_lt.mp (Annual.Opening.small (count_high i k))).2])).symm)
  rcases le_or_gt 10 (count i x) with a|a
  · exact (Hol.const q).congr (fun y k => (Clip.zoom.far_right p (by
      karith [a, h, (abs_lt.mp (Annual.Opening.small (count_high i k))).1])).symm)
  have b : Price 0 (count i x) :=
    (Price.ofNat 10).of_abs_le ((abs_lt.mpr ⟨g, a⟩).le.trans (le_abs_self _))
  exact (Clip.hol e hr (count i x)).comp (count_hol b)
    (fun _ k => mem_disc.mpr (count_high _ k))

lemma flavor (h : basecoat i x ≠ -8) : -8 < count i x :=
  lt_of_not_ge (fun t => h (Clip.zoom.far_left (by karith) t))

lemma outskirts (h : sign i x ≠ -4) : -4 < count i x :=
  lt_of_not_ge (fun t => h (Clip.zoom.far_left (by karith) t))

lemma audible {z : K} (t : |z| ≤ 2) :
    (sign i x ≤ z ↔ count i x ≤ z) ∧
    (z ≤ sign i x ↔ z ≤ count i x) :=
  Clip.zoom.detect (by karith) (t.trans_lt (by karith))

lemma vertical {y} (h : y ∈ Canals.stack x) (i) : sign i x ≤ sign i y :=
  Clip.zoom.cut_mono (by karith) (div_le_div_of_nonneg_right (by
    unfold tickPhase; rw [←disk_depth (Fleet.good _), ←disk_depth (Fleet.good _)]
    exact Bridge.vertical (Fleet.good _) h) beat_pos.le)

variable [GenericTheory]

lemma count_halo (h : -8 ≤ count i x) : Halo (diskB i) x := by
  have g := Fleet.good (.disk i)
  have a := (abs_lt.mp (high_lt g.regular.wide
    (times_beat (Price.ofNat 8).neg))).1
  apply halo_depth g
  rw [disk_depth g]
  change _ < -8*beat at a
  exact le_trans (by karith [a, g.regular.wide.pos]) ((le_div_iff₀ beat_pos).mp h)

lemma sign_halo (h : sign i x ≠ -4) : Halo (diskB i) x :=
  count_halo (by karith [outskirts h])

variable [Belt.Geometry] [Loop.Layout]

lemma solo (x) : Solo (fun i => sign i x) where
  low _ := Clip.zoom.lower_cut_bound (by karith)
  apart a b := (sign_halo a.ne').unique map_base (sign_halo b.ne')

lemma alarm_stack (h : y ∈ Canals.stack x) : alarm x ≤ alarm y :=
  let ⟨i, s, e⟩ := (solo x).from_some
  e.trans_le ((sub_le_sub (vertical h i) le_rfl).trans ((solo y).at_least s))

lemma sound [TransferTheory] : Sound (s 476) basecoat where
  score := score
  hol i x := hol i x (show Reads (8:K) 8 from .ofNat _) (by karith) (by karith) le_rfl
  also i x := by
    simp only [topcoat]
    exact hol i x (show Reads (4:K) 4 from .ofNat _) (by karith) (by karith) (by karith)
  tail i x h := ((count_halo (flavor h).le).close (disk_reg i)).1.trans (by karith)
  one a b := (count_halo (flavor (ne_of_gt (lt_of_lt_of_le (by karith) a))).le).unique
    map_base (count_halo (flavor (ne_of_gt (lt_of_lt_of_le (by karith) b))).le)

end Gate
end

/-!
## Posting the marks
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra Silo Gate Warrant

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Fleet]

/-- Specification on the flask and vista after actual choice of gates. -/
class Marks [Fill.Flask] [Vista] : Prop where
  gate (i) : Etch (s 476) (sign i) (Fill.gate i)
  array : Ev (Gate.Array (fun i => Fill.gate i))
  off [UIdx] : Vista.off = fun x => flare (fun i => Fill.gate i x)

namespace Gate
variable [GenericTheory] [AxK.Theory] [Belt.Geometry] [Loop.Layout] [FilterTheory] [TransferTheory]

lemma design :
    ∃ g : Center → Hy (V 4 → ℝ),
      (∀ i, Etch (s 476) (sign i) (g i)) ∧ Ev (Array (fun i => g i)) := by
  simpa only [topcoat] using sound.enamel

@[instance_reducible] def choice : Signposts :=
  ⟨design.choose, fun x => flare (fun i => design.choose i x)⟩

attribute [local instance] choice

theorem marks [Fill.Flask] [Vista] [Posted] : Marks := by
  constructor
  · intro i
    simp only [Posted.gate]
    exact design.choose_spec.1 i
  · simp only [Posted.gate]
    exact design.choose_spec.2
  · intro _
    simp only [Posted.off, Posted.gate]
    rfl

end Gate

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Bridge.Gate.choice
  SmoothBranching.ADS.Ext.T.Bridge.Gate.marks

variable [Fill.Flask] [Vista] [Marks]

namespace Marks

lemma flare_etch : Etch (s 476) alarm Vista.off := by
  simp only [Marks.off]
  exact etched_flare gate

lemma block_gate (i) : Fill.gateK i = sign i :=
  funext (fun _ => (gate i).model.shadowZ_eq (Set.mem_univ _))

lemma block_off : Bridge.off = alarm :=
  funext (fun _ => flare_etch.model.shadowZ_eq (Set.mem_univ _))

lemma sensor (i x) (y) (t : |y| ≤ 2) :
    (Fill.gateK i x ≤ y ↔ Fill.tick (.disk i) x ≤ y * 1000) ∧
    (y ≤ Fill.gateK i x ↔ y * 1000 ≤ Fill.tick (.disk i) x) := by
  rw [block_gate, (audible t).1, (audible t).2, ticks]
  exact ⟨div_le_iff₀ (by karith), le_div_iff₀ (by karith)⟩

variable [Fill.Table] [Pantry]

lemma clean : Ev Fill.Clean := by
  have g : Ev (∀ i, Badge (Fill.gate i)) := Filter.eventually_all.mpr fun i => (gate i).badge
  filter_upwards [g, flare_etch.badge, array, Filter.eventually_all.mpr Pantry.screws,
    Filter.eventually_all.mpr Pantry.clean] with _ g f a c b
  exact ⟨fun i => by karith [(c i).1], b,
    fun i => (g i).toPlainPitch, fun i => (g i).cd,
    fun i x h => le_of_not_gt (fun k => by karith [h, a.low x i k.le]),
    f.toPlainPitch, fun x => by
      rw [Marks.off]
      exact ⟨fun _ => (a.solo x).at_least, (a.solo x).from_some⟩⟩

theorem solstice [TransferTheory] : Solstice where
  clean := clean
  screws := Pantry.screws
  opening := Pantry.opening
  bed := Pantry.bed
  off := ⟨flare_etch.rate, flare_etch.badge.mono Badge.tail⟩
  gate i := ⟨(gate i).rate, (gate i).badge.mono Badge.tail⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Marks.solstice

end Marks

end

/-!
## Filling the flask
-/

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra Silo Gate
open Fill (Vac tick)
open Room.Station (Backdrop)

lemma vac_stitch {f : FieldM} {x} {l} (v : Vac l f x) (r : |Ax.srad x-3| ≤ 0.45) :
    Vac l (Hem.stitch f) x :=
  vac_congr v (((Ax.continuous_srad.sub continuous_const).abs.continuousAt.eventually
    (ge_mem_nhds (r.trans_lt (show _ < (0.46:ℝ) by norm_num)))).mono
      fun _ h => (Hem.center _ h).symm)

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Fleet]
variable {x : KV 4}

lemma Islands.loud (h : Islands (s 472.1) x) : ∃ i, sign i x = 4 :=
  let ⟨i, k⟩ := h
  have p : High (s 472.1) (4*beat) :=
    ((Price.ofNat 4).mul beat_bill.price).high (by price [])
  have a : 4 ≤ count i x := (le_div_iff₀ beat_pos).mpr
    ((abs_lt.mp p.abs_lt_mon).2.le.trans k)
  ⟨i, Clip.zoom.far_right (by karith) a⟩

namespace Glass

lemma tick_small (h : tick .main x ≤ 10) : tickPhase .main x < mon (s 579.57) := by
  rw [← tick_mul]
  have p : High (s 579.57) (10*mon (s 580)) :=
    ((Price.ofNat 10).mul (Price.mon _)).high (by price [])
  exact (mul_le_mul_of_nonneg_right h (mon_pos _).le).trans_lt (abs_lt.mp p.abs_lt_mon).2

variable [GenericTheory] [Loop.Layout] [Belt.Geometry]

/-- The quiet corner is free of quiet waste. -/
lemma corner (m : tick .main x ≤ 10) (d : tick (.disk 1) x ≤ 10) :
    ¬ Wick.waste false x := by
  rintro (b|k)
  · exact (tick_small m).not_ge b.2
  obtain ⟨i, z⟩ := k.loud
  by_cases e : i = 1
  · subst i
    have v := (audible (by norm_num : |(2:K)| ≤ 2)).2.mp (by rw [z]; exact le_of_lt (by karith))
    rw [ticks] at v
    karith [v, d]
  have g := Fleet.good .main
  have w := g.regular.wide
  have t : 1.25*(Fleet.naked .main).ann.wide < tickPhase .main x :=
    (sign_halo (by rw [z]; norm_num)).satellite_pitch map_base g.position e
  have p := (abs_lt.mp (high_lt w ((Price.mon (s 579.57)).high (by price [])))).2
  karith [p, t, tick_small m, w.pos]

/-- The disk sleeves are free of waste, even through both plates. -/
lemma fringe (i) (h : |sign i x| ≤ 1) :
    ¬ Wick.wide x ∧ ∀ b, ¬ Wick.waste b x := by
  have s : -4 < sign i x := by karith [(abs_le.mp h).1]
  have a : ¬ Wick.wide x := fun p =>
    (sign_halo s.ne').not_main_box map_base
      (find_area (map_base.reg _) (tube_area (Fleet.good _) (p.tube (by price []))))
  refine ⟨a, ?_⟩
  rintro _ (p|k)
  · exact a p.1
  obtain ⟨j, z⟩ := k.loud
  obtain rfl := (solo x).apart s (by rw [z]; karith)
  karith [(abs_le.mp h).2, z]

end Glass

variable [Radii.Spec] [RawFamily] [Freeze] [Respond] [Breakfast]

section
variable [KRespond] [Threshold] [SealTheory]

lemma vacuum (b) :
    Ev (∀ x, |Ax.srad x-3| ≤ 0.45 → (tray b).S x = 0 → Vac (cosmo b) (portion b) x) :=
  (Breakfast.main b).vac.mono fun k _ r z => vac_stitch (k _ r z) r

end

namespace Glass

variable [GenericTheory] [Loop.Layout] [Belt.Geometry] [Vista] [Fill.Flask] [Marks]

lemma strip (b : Bool) (i) {y : Hy (V 4)} (r : Reads x y) (h : Ev (|Fill.gate i y| < 0.01)) :
    Ev ((tray b).S y = 0 ∧ (tray b).H y = 0) :=
  have m := (Marks.gate i).model (Set.mem_univ x) r
  have k := fringe i ((m.abs.le (Hem.decimal ..) (h.mono (·.le))).trans (by karith))
  have a := Breakfast.main b
  (of_not_not (fun z => k.2 b (a.source ⟨_, r, ev_not.mpr z⟩))).and
    (of_not_not fun z => k.1 (a.gauge ⟨_, r, ev_not.mpr z⟩))

lemma shore (b) (i) :
    Ev (∀ x, |Fill.gate i x| < 0.01 →
      (tray b).S x = 0 ∧ (tray b).H x = 0 ∧ |Ax.srad x-3| ≤ 0.45) := by
  have p : Ev (∀ x, ‖x‖ ≤ 10 → |Fill.gate i x| < 0.01 → (tray b).S x = 0 ∧ (tray b).H x = 0) :=
    for_small fun _ _ r => ev_imp.mpr (strip b i r)
  have f := (Breakfast.main b).result
  filter_upwards [p, f.matches_s.source, f.matches_h.source, (Marks.gate i).badge, Marks.array]
    with _ p s h g a x k
  have r : |Ax.srad x - 3| ≤ 0.45 := le_of_not_gt fun z => by
    karith [(abs_lt.mp k).1, a.low x i (by karith [z])]
  obtain ⟨j, v⟩ := Annual.unit x (by karith [(abs_le.mp r).2])
  have y := p _ v (by rwa [Annual.warp, g.time])
  rw [Annual.warp, (s.toric x).time, h.time] at y
  exact ⟨y.1, y.2, r⟩

variable [Fill.Table] [Backdrop] [Dressed]

lemma gauge (i) : Ev (∀ x, |Fill.gate i x| < 0.01 → Backdrop.H x = 0) :=
  (shore true i).mono fun s x h => by rw [Dressed.gauge]; exact (s x h).2.1

variable [Threshold] [KRespond] [SealTheory]

lemma core : Ev (Fill.Reservoir 1 Fill.Table.q) := by
  have f := (Breakfast.main false).result.bench
  filter_upwards [f.safe, f.fine, shore false 1, vacuum false] with _ a k s v
  rw [Dressed.quiet]
  exact ⟨_, _, a, k, fun x h =>
    let ⟨u, r, z⟩ := s x h
    ⟨Hem.center _ (z.trans (by norm_num)), u, r, v _ z u⟩⟩

variable [AxK.Theory]

omit [Fill.Flask] [Marks] in
lemma region {y : Hy (V 4)} (r : Reads x y) (h : |AxK.srad x-3| ≤ 0.4)
    (p : tick .main x ≤ 10) (q : tick (.disk 1) x ≤ 10) :
    Ev (Vac (-3*m^2) Fill.Table.q y) := by
  have z : Ev ((tray false).S y = 0) :=
    of_not_not fun e => corner p q ((Breakfast.main false).source ⟨_, r, ev_not.mpr e⟩)
  filter_upwards [z, vacuum false,
    ((AxK.model_srad (Set.mem_univ x) r).sub (.ofNat 3)).abs.ev_lt (Hem.decimal ..)
      (h.trans_lt (by karith : (0.4:K) < 0.45))] with _ z v a
  rw [Dressed.quiet]
  exact v _ a.le z

theorem full [Kerr.BLTheory] [ArcTheory] [KerrK.Theory] [TransferTheory]
    [Solstice] [Solid] [Signature] [Screw.Theory] [Ridge.Valid] [Atlas.Geometry] :
    Fill.Full where
  holds := Solstice.fill
  venue := Bales.hot
  soft := Bales.soft
  sleeve := Bales.sleeve
  sensor _ _ _ h := Marks.sensor _ _ _ (h.trans (by karith))
  core := core
  region := region
  gauge i _ := gauge i

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Glass.full

end Glass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
