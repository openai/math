import OAI.Geometry.ExoticSphere.Annulus.ConfigurationPaths

/-!
Reduce comparison along arbitrary paths to linear motions preserving the order of the points or
exchanging two neighbors.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Annulus.ParallelCores.FramedConfigurations

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein Skein.TangleCategory Decomposition Skein.SignedDisk MeridianTrace Skein.FramedFamily
  Skein.EnhancedSewing AnnularWords Holonomy
open Skein.PhasedTangle

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG unitInterval Skein.CylinderMovie

open scoped ContDiff

abbrev PointFamily (n : ℕ) := Fin n → V

variable {n : ℕ}

def ValidPositions (x : PointFamily n) : Prop :=
  (∀ i, ‖x i‖ < 1) ∧ Injective x

lemma nb_validPositions {x : PointFamily n} (h : ValidPositions x) :
    ∀ᶠ a in 𝓝 x, ValidPositions a := by
  have c (i : Fin n) : Continuous (fun a : PointFamily n => a i) := continuous_apply i
  have ne (i j : Fin n) :
      ∀ᶠ a in 𝓝 x, a i = a j → i = j := by
    by_cases e : i = j
    · exact .of_forall fun _ _ => e
    exact ((isOpen_ne_fun (c i) (c j)).eventually_mem (h.2.ne e)).mono fun _ k w => (k w).elim
  have sm (i : Fin n) : ∀ᶠ a in 𝓝 x, ‖a i‖ < 1 :=
    (((c i).norm.continuousAt (x := x)).eventually (gt_mem_nhds (h.1 i)))
  exact (eventually_all.mpr sm).and
    ((eventually_all.mpr fun i => eventually_all.mpr (ne i)).mono fun _ e _ _ => e _ _)

variable {w : SignedWords} {a b : FramedConfigurations.FramedPoints w} {S : PhasedCategories}

lemma FramedPoints.validPositions (a : FramedConfigurations.FramedPoints w) :
    ValidPositions a.pos :=
  ⟨a.small, a.inj⟩

open scoped Classical in
def FramedPoints.set (a : FramedConfigurations.FramedPoints w) (x : PointFamily w.n) :
    FramedConfigurations.FramedPoints w :=
  if h : ValidPositions x then ⟨x, a.f, a.ok, h.1, h.2⟩ else a

lemma FramedPoints.set_pos (a : FramedConfigurations.FramedPoints w) {x} (h : ValidPositions x) :
    (a.set x).pos = x := by
  rw [FramedPoints.set, dite_eq_left h]

lemma FramedPoints.set_f (a : FramedConfigurations.FramedPoints w) (x) : (a.set x).f = a.f := by
  unfold FramedPoints.set; split <;> rfl

lemma FramedPoints.set_self (a : FramedConfigurations.FramedPoints w) : a.set a.pos = a :=
  ext (a.set_pos a.validPositions) (a.set_f _)

lemma SmoothFrames.set {k : ℕ} {P : OpenManifold k} {s : Set P.X}
    {a : P.X → FramedConfigurations.FramedPoints w} (h : SmoothFrames P s a)
    {x : P.X → PointFamily w.n} (f : ∀ p ∈ s, ValidPositions (x p))
    (sm : ∀ i p, p ∈ s → SmoothGermWithin P panel (fun q => x q i) s p) :
    SmoothFrames P s (fun p => (a p).set (x p)) := by
  constructor
  · intro i p hp
    refine (sm i p hp).congr ?_
    filter_upwards [self_mem_nhdsWithin] with _ hx
    rw [FramedPoints.set_pos _ (f _ hx)]
  · intro i p hp
    exact (h.f i p hp).congr (.of_forall fun _ => congrFun (FramedPoints.set_f _ _).symm i)

abbrev mix (x y : PointFamily n) (t : ℝ) : PointFamily n :=
  (1-t) • x + t • y

lemma mix_left (x y : PointFamily n) : mix x y 0 = x := by simp [mix]

lemma mix_right (x y : PointFamily n) : mix x y 1 = y := by simp [mix]

lemma mix_self (x : PointFamily n) (t) : mix x x t = x := by simp [mix, ← add_smul]

lemma smoothAt_mix {k : ℕ} {P : OpenManifold k} {s} {p : P.X}
    {x y : P.X → PointFamily n} {t : P.X → ℝ} {i}
    (tx : SmoothGermWithin P R t s p)
    (sx : SmoothGermWithin P panel (fun q => x q i) s p)
    (sy : SmoothGermWithin P panel (fun q => y q i) s p) :
    SmoothGermWithin P panel (fun q => mix (x q) (y q) (t q) i) s p :=
  ((((smoothAt_const (B := R) (1 : ℝ)).smoothGermWithin.sub tx).smul sx).add (tx.smul sy))

namespace FramedPath

def Linear (p : FramedPath a b) : Prop :=
  ∀ t ∈ unitIntervalSet, (p.curve t).pos = mix a.pos b.pos t

lemma exists_linearPath (a : FramedConfigurations.FramedPoints w) (x : PointFamily w.n)
    (h : ∀ t ∈ unitIntervalSet, ValidPositions (mix a.pos x t)) :
    ∃ b : FramedConfigurations.FramedPoints w, b.pos = x ∧ b.f = a.f ∧ ∃ p : FramedPath a b,
      p.Linear := by
  have e := a.set_pos (show ValidPositions x by simpa [mix_right] using h 1 one01)
  let f t := a.set (mix a.pos x t)
  refine ⟨_,e,a.set_f _,⟨f,by simp [f,FramedPoints.set_self],
    by simp [f],?_⟩,?_⟩
  · exact (SmoothFrames.const a).set h (fun i t ht => smoothAt_mix smoothAt_id.smoothGermWithin
      (smoothAt_const _).smoothGermWithin (smoothAt_const _).smoothGermWithin)

  · intro t ht
    rw [e]
    exact a.set_pos (h t ht)

lemma Linear.stays {p : FramedPath a b} (lin : p.Linear) {U} (cv : Convex ℝ U)
    (ha : a.pos ∈ U) (hb : b.pos ∈ U) : p.Stays (inside U) := by
  intro t ht
  unfold inside
  rw [lin t ht]
  exact cv ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

lemma straighten {U} (cv : Convex ℝ U) (fits : ∀ x ∈ U, ValidPositions x)
    {m : WireTransport S .bare} (l : FunctorialTransport m)
    (p : FramedPath a b) (hp : p.Stays (inside U)) :
    ∃ q : FramedPath a b, q.Linear ∧ p.transport m = q.transport m := by
  let goal := mix a.pos b.pos
  have v t (ht : t ∈ unitIntervalSet) : goal t ∈ U :=
    cv hp.left hp.right (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  let q : FramedPath a b :=
    ⟨fun t => (p.curve t).set (goal t),
      by rw [p.left]; simp [goal,FramedPoints.set_self],
      by rw [p.right]; simp [goal,FramedPoints.set_self],
      p.smoothFrames.set (fun _ ht => fits _ (v _ ht)) (fun _ _ _ =>
        smoothAt_mix smoothAt_id.smoothGermWithin (smoothAt_const _).smoothGermWithin (smoothAt_const _).smoothGermWithin)⟩
  refine ⟨q, fun t ht => FramedPoints.set_pos _ (fits _ (v _ ht)), ?_⟩
  let H (z : ℝ × ℝ) := (p.curve z.1).set (mix (p.curve z.1).pos (goal z.1) z.2)
  have wax := p.smoothFrames.change first
  have wh : SmoothFrames (R.prod R) unitSquareSet H :=
    wax.set (fun _ h => fits _ (cv (hp _ h.1) (v _ h.1)
        (sub_nonneg.mpr h.2.2) h.2.1 (sub_add_cancel _ _)))
      (fun i _ h => smoothAt_mix smoothAt_snd.smoothGermWithin (wax.pos i _ h)
        (smoothAt_mix smoothAt_fst.smoothGermWithin (smoothAt_const _).smoothGermWithin (smoothAt_const _).smoothGermWithin))
  exact match_square l p q wh
    (fun _ _ => by simp [H, FramedPoints.set_self])
    (fun _ _ => by simp [H, q])
    (fun _ _ => by simp only [H, p.left, goal, mix_left, mix_self, FramedPoints.set_self])
    (fun _ _ => by simp only [H, p.right, goal, mix_right, mix_self, FramedPoints.set_self])

end FramedPath

private def yz (b c : ℝ) : V := WithLp.toLp _ ![b, c]

private lemma sprinkled (x : PointFamily n) (U : Set (PointFamily n)) (nb : U ∈ 𝓝 x) :
    ∃ d ∈ U, Injective (y ∘ d) ∧ Injective (z ∘ d) := by
  let d (t : ℝ) (i : Fin n) := x i + t • (WithLp.toLp _ (fun _ => (i.val : ℝ)) : V)
  have ct : Continuous d := by unfold d; fun_prop
  have h : d ⁻¹' U ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (ct.continuousAt (by simpa [d] using nb))
  have ev (k : Fin 2) : ∀ᶠ t in 𝓝[>] 0, ∀ i j, d t i k = d t j k → i = j := by
    have c i : Continuous (fun t => d t i k) := by fun_prop
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : x i k = x j k
    · filter_upwards [self_mem_nhdsWithin] with t ht he
      change x i k + t * (i.val : ℝ) = x j k + t * (j.val : ℝ) at he
      rw [e] at he
      have h := mul_left_cancel₀ (ne_of_gt ht) (add_left_cancel he)
      exact Fin.ext (Nat.cast_injective h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun (c i) (c j)).mem_nhds
      (show d 0 i k ≠ d 0 j k by simpa [d]))] with t ht he using (ht he).elim
  obtain ⟨t, ⟨ht, h0⟩, h1⟩ := ((eventually_mem_set.mpr h).and (ev 0) |>.and (ev 1)).exists
  exact ⟨_, ht, fun _ _ => h0 _ _, fun _ _ => h1 _ _⟩

private lemma scatter (a : FramedConfigurations.FramedPoints w) {U} (nb : U ∈ 𝓝 a.pos) :
    ∃ b : FramedConfigurations.FramedPoints w, b.VerticallyFramed ∧ Injective (y ∘ b.pos) ∧
      Injective (z ∘ b.pos) ∧
      ∃ p : FramedPath a b, p.Stays (inside U) := by
  obtain ⟨r, rpos, h⟩ := Metric.mem_nhds_iff.mp (inter_mem nb (nb_validPositions a.validPositions))
  obtain ⟨x, hx, hy, hz⟩ := sprinkled _ _ (Metric.ball_mem_nhds a.pos rpos)
  have cv := convex_ball a.pos r
  have ha := Metric.mem_ball_self (x := a.pos) rpos
  obtain ⟨b, rfl, _, p, lin⟩ := FramedPath.exists_linearPath a x (fun _ ht =>
    (h (cv ha hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))).2)
  obtain ⟨c, black, q, hq⟩ := b.spin
  have e := hq 1
  rw [q.right] at e
  exact ⟨c, black, e.symm ▸ hy, e.symm ▸ hz, p.cat q, FramedPath.Stays.cat
    (fun _ ht => (h (lin.stays cv ha hx _ ht)).1)
    (fun t _ => (h (by rw [hq]; exact hx)).1)⟩

lemma order_y {x : Fin n → ℝ} (h : Injective x) :
    ∃ e : Equiv.Perm (Fin n), StrictMono (x ∘ e) := by
  classical
  let g := Equiv.ofInjective x h
  let f := Fintype.orderIsoFinOfCardEq (range x)
    ((Fintype.card_congr g.symm).trans (Fintype.card_fin _))
  refine ⟨f.toEquiv.trans g.symm, fun i j h => ?_⟩
  change g (g.symm (f i)) < g (g.symm (f j))
  simpa using f.strictMono h

lemma denseGenericPoints (w) : DenseGenericPoints w := by
  intro a U nb
  obtain ⟨b, black, hy, _, p, h⟩ := scatter a nb
  obtain ⟨e, inc⟩ := order_y hy
  exact ⟨b, ⟨e, inc, black⟩, p, h⟩

lemma normalize (a : FramedConfigurations.FramedPoints w) :
    ∃ b : FramedConfigurations.FramedPoints w, ∃ B : SortedChart b, B.e = .refl _ ∧
      Nonempty (FramedPath a b) := by
  obtain ⟨b, hb, _, hz, p, _⟩ := scatter a univ_mem
  let d (i : Fin w.n) := yz i.val (z (b.pos i))
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ‖t • d i‖ < 1 :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      ((continuous_id.smul continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds (show ‖(0 : ℝ) • d i‖ < 1 by simp)))
  obtain ⟨t, sm, (ht : 0 < t)⟩ := (small.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have seg (s) (hs : s ∈ unitIntervalSet) : ValidPositions (mix b.pos (t • d) s) := by
    refine ⟨fun i => mem_ball_zero_iff.mp (convex_ball (0 : V) 1
      (mem_ball_zero_iff.mpr (b.small i))
      (mem_ball_zero_iff.mpr (sm i))
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)),
      fun i j e => hz ?_⟩
    have k : 0 < 1 - s + s*t := by
      rcases hs.1.eq_or_lt with hs | h
      · rw [← hs]; norm_num
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2) (mul_pos h ht)
    have w := congrArg z e
    change (1-s)*z (b.pos i)+s*(t*z (b.pos i)) =
      (1-s)*z (b.pos j)+s*(t*z (b.pos j)) at w
    exact mul_left_cancel₀ k.ne' (by simpa [add_mul, mul_assoc] using w)
  obtain ⟨c, hpos, hf, q, _⟩ := FramedPath.exists_linearPath b _ seg
  have black : c.VerticallyFramed := by unfold FramedPoints.VerticallyFramed; rw [hf]; exact hb
  have inc : StrictMono (y ∘ c.pos) := by
    rw [hpos]
    intro i j e
    exact mul_lt_mul_of_pos_left (Nat.cast_lt (α := ℝ) |>.mpr (show i.val < j.val from e)) ht
  exact ⟨c, ⟨.refl _, inc, black⟩, rfl, ⟨p.cat q⟩⟩

section Patch

/-- Permute y-coordinates leaving z fixed. -/
def weave (e : Equiv.Perm (Fin n)) (x : PointFamily n) : PointFamily n :=
  fun i => yz (y (x (e i))) (z (x i))

lemma weave_id (x : PointFamily n) {e} (h : ∀ i, y (x (e i)) = y (x i)) :
    weave e x = x := by
  ext i k
  fin_cases k
  · exact h i
  rfl

lemma weave_trans (e g) (x : PointFamily n) :
    weave (e.trans g) x = weave e (weave g x) := rfl

lemma weave_ct (e : Equiv.Perm (Fin n)) : Continuous (weave e) := by
  have ct : Continuous (Function.uncurry yz) := by
    unfold yz Function.uncurry
    fun_prop
  exact continuous_pi fun i => ct.comp (show Continuous (fun x : PointFamily n => (y (x (e i)), z (x i))) by unfold y z; fun_prop)

structure ConvexNeighborhood (n : ℕ) where
  x : PointFamily n
  U : Set (PointFamily n)
  nb : U ∈ 𝓝 x
  cv : Convex ℝ U
  validPositions : ∀ a ∈ U, ValidPositions a
  keeps {a : PointFamily n} : a ∈ U → ∀ {i j}, y (x i) < y (x j) → y (a i) < y (a j)

namespace ConvexNeighborhood

lemma exists_convexNeighborhood (a : FramedConfigurations.FramedPoints w) :
    ∃ p : ConvexNeighborhood w.n, p.x = a.pos := by
  have c (i : Fin w.n) : Continuous (fun x : PointFamily w.n => y (x i)) := by unfold y; fun_prop
  have ev : ∀ᶠ x in 𝓝 a.pos, ∀ i j, y (a.pos i) < y (a.pos j) → y (x i) < y (x j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun e =>
      (isOpen_lt (c i) (c j)).eventually_mem e
  obtain ⟨r, pos, h⟩ := Metric.mem_nhds_iff.mp ((nb_validPositions a.validPositions).and ev)
  exact ⟨⟨_, _, Metric.ball_mem_nhds _ pos, convex_ball _ _,
    fun _ hx => (h hx).1, fun hx => (h hx).2 _ _⟩, rfl⟩

variable (p : ConvexNeighborhood n)

def safe : Set (PointFamily n) :=
  {a | ∀ e, (∀ i, y (p.x (e i)) = y (p.x i)) → weave e a ∈ p.U}

lemma nb_safe : p.safe ∈ 𝓝 p.x :=
  eventually_all.mpr fun e => eventually_all.mpr fun h =>
    (weave_ct e).continuousAt (by rw [weave_id _ h]; exact p.nb)

lemma safe_sub : p.safe ⊆ p.U := by
  intro a ha
  rw [← weave_id a (e := .refl _) (fun _ => rfl)]
  exact ha _ (fun _ => rfl)

lemma safe_swap {a b} (ha : a ∈ p.safe) (hb : b ∈ p.U)
    {i j} (aij : y (a i) < y (a j)) (bji : y (b j) < y (b i)) :
    weave (Equiv.swap i j) a ∈ p.safe := by
  have tie : y (p.x i) = y (p.x j) :=
    le_antisymm
      (not_lt.mp fun e => aij.not_gt (p.keeps (p.safe_sub ha) e))
      (not_lt.mp fun e => bji.not_gt (p.keeps hb e))
  have sw (k) : y (p.x (Equiv.swap i j k)) = y (p.x k) := by
    by_cases li : k = i
    · rw [li, Equiv.swap_apply_left, tie]
    by_cases lj : k = j
    · rw [lj, Equiv.swap_apply_right, tie]
    rw [Equiv.swap_apply_of_ne_of_ne li lj]
  intro e he
  rw [← weave_trans]
  exact ha _ fun _ => (sw _).trans (he _)

end ConvexNeighborhood
end Patch

section Steps

lemma swapped_lt {i j k l : Fin n} (adj : j.val = i.val+1) (h : k < l)
    (except : ¬ (k = i ∧ l = j)) :
    Equiv.swap i j k < Equiv.swap i j l := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma front_swap (e : Equiv.Perm (Fin n)) (i j k : Fin n) :
    Equiv.swap (e i) (e j) (e k) = e (Equiv.swap i j k) := by
  simp only [Equiv.swap_apply_def, e.injective.eq_iff]
  split_ifs <;> rfl

lemma SortedChart.find (A : SortedChart a) (B : SortedChart b) (hne : A.e ≠ B.e) :
    ∃ i j : Fin w.n, j.val = i.val+1 ∧ y (b.pos (A.e j)) < y (b.pos (A.e i)) := by
  have o : ¬ StrictMono (fun k => y (b.pos (A.e k))) := by
    intro h
    obtain ⟨_, eq⟩ := enum_unique (fun k => y (b.pos k)) h B.inc
      (A.e.surjective.range_eq.trans B.e.surjective.range_eq.symm)
    exact hne (DFunLike.coe_injective (eq_of_heq eq))
  have rinj : Injective (y ∘ b.pos) := by
    intro x z e
    obtain ⟨i, rfl⟩ := B.e.surjective x
    obtain ⟨j, rfl⟩ := B.e.surjective z
    rw [B.inc.injective e]
  exact drop_exists o (rinj.comp A.e.injective)
where
  drop_exists {n : ℕ} {r : Fin n → ℝ} (h : ¬ StrictMono r) (inj : Injective r) :
      ∃ i j : Fin n, j.val = i.val+1 ∧ r j < r i := by
    cases n with
    | zero => exact (h (fun i => Fin.elim0 i)).elim
    | succ n =>
      rw [Fin.strictMono_iff_lt_succ] at h
      push Not at h
      obtain ⟨k, h⟩ := h
      exact ⟨_, _, rfl, h.lt_of_ne (inj.ne (ne_of_gt (show k.val <
              k.val+1 from Nat.lt_succ_self _)))⟩

structure AdjacentSwap (A : SortedChart a) (B : SortedChart b) (i j : Fin w.n) : Prop where
  adj : j.val = i.val+1
  exchange : B.e = (Equiv.swap i j).trans A.e
  ordinate_swap (k) : y (b.pos (A.e k)) = y (a.pos (A.e (Equiv.swap i j k)))

lemma AdjacentSwap.lt {A : SortedChart a} {B : SortedChart b} {i j}
    (h : AdjacentSwap A B i j) : i < j := by have := h.adj; omega

def inversions (a b : FramedConfigurations.FramedPoints w) : Set (Fin w.n × Fin w.n) :=
  {k | y (a.pos k.1) < y (a.pos k.2) ∧ y (b.pos k.2) < y (b.pos k.1)}

lemma AdjacentSwap.less {c : FramedConfigurations.FramedPoints w} {A : SortedChart a}
    {C : SortedChart c} {i j}
    (h : AdjacentSwap A C i j)
    (ji : y (b.pos (A.e j)) < y (b.pos (A.e i))) :
    (inversions c b).ncard < (inversions a b).ncard := by
  refine ncard_lt_ncard ?_
  constructor
  · rintro ⟨k, l⟩
    obtain ⟨k, rfl⟩ := A.e.surjective k
    obtain ⟨l, rfl⟩ := A.e.surjective l
    rintro ⟨(kl : y (c.pos (A.e k)) < _), lb⟩
    refine ⟨A.inc ?_, lb⟩
    by_contra! le
    rcases le.eq_or_lt with rfl | lt
    · exact lt_irrefl _ kl
    rw [h.ordinate_swap, h.ordinate_swap] at kl
    refine kl.not_gt (A.inc (swapped_lt h.adj lt ?_))
    rintro ⟨rfl, rfl⟩
    exact ji.not_gt lb
  · intro sub
    have lt : y (c.pos (A.e i)) < y (c.pos (A.e j)) :=
      (sub (show (A.e i, A.e j) ∈ _ from ⟨A.inc h.lt, ji⟩)).1
    rw [h.ordinate_swap, h.ordinate_swap, Equiv.swap_apply_left, Equiv.swap_apply_right] at lt
    exact lt.not_gt (A.inc h.lt)

end Steps

namespace PathRule

open FramedPath
variable (t : PathRule S w)

/-- Enough to check straight paths (positions affine), with either fixed order or an adjacent
exchange of y-values. Frames at interior times are arbitrary. -/
def Simple (m : WireTransport S .bare) : Prop :=
  ∀ {a b : FramedConfigurations.FramedPoints w} (A : SortedChart a) (B : SortedChart b)
    (p : FramedPath a b),
    p.Linear → (A.e = B.e ∨ ∃ i j, AdjacentSwap A B i j) → t.good A B (p.transport m)

variable {m : WireTransport S .bare}

private lemma convexNeighborhood (l : FunctorialTransport m) (h : t.Simple m)
    (P : ConvexNeighborhood w.n)
    (A : SortedChart a) (B : SortedChart b) (p : FramedPath a b)
    (hp : p.Stays (inside P.U)) (ha : a.pos ∈ P.safe) :
    t.good A B (p.transport m) := by
  induction e : (inversions a b).ncard using Nat.strong_induction_on generalizing a with
  | _ _ ih =>
    by_cases ne : A.e = B.e
    · obtain ⟨q, hq, eq⟩ := straighten P.cv P.validPositions l p hp
      rw [eq]
      exact h _ _ q hq (.inl ne)
    obtain ⟨i, j, adj, ji⟩ := A.find B ne
    have lt : i < j := by omega
    let x := weave (Equiv.swap (A.e i) (A.e j)) a.pos
    have hx : x ∈ P.safe := P.safe_swap ha hp.right (A.inc lt) ji
    obtain ⟨c, hc, hf, q, hq⟩ := exists_linearPath a x (fun _ ht => P.validPositions _
      (P.cv hp.left (P.safe_sub hx)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)))
    have hSwap (k) : y (c.pos (A.e k)) = y (a.pos (A.e (Equiv.swap i j k))) := by
      rw [hc, ← front_swap]
      rfl
    let C : SortedChart c := {
      e := (Equiv.swap i j).trans A.e
      inc := by
        simp only [Equiv.trans_apply, hSwap, Equiv.swap_apply_self]
        exact A.inc
      vertical := by rw [hf]; exact A.vertical
    }
    have step : AdjacentSwap A C i j := ⟨adj, rfl, hSwap⟩
    have hs : c.pos ∈ P.safe := hc.symm ▸ hx
    have stay := hq.stays P.cv hp.left (P.safe_sub hs)
    have g := ih _ ((step.less ji).trans_eq e) C (q.reverse.cat p)
      (stay.reverse.cat hp) hs rfl
    have done := t.trans (h A C q hq (.inr ⟨_, _, step⟩)) g
    rwa [transport_cat l, Morita.cohomComp_assoc, rev_transport l, Morita.cohomComp_id] at done

/-- Any transitive test holds universally if it holds in the two simple cases. -/
theorem of_simple (l : FunctorialTransport m) (h : t.Simple m)
    (A : SortedChart a) (B : SortedChart b) (p : FramedPath a b) :
    t.good A B (p.transport m) := by
  refine t.all (denseGenericPoints w) l ?_ A B p
  intro x
  obtain ⟨P, e⟩ := ConvexNeighborhood.exists_convexNeighborhood x
  exact ⟨_, e ▸ P.nb_safe, fun A B p hp =>
    t.convexNeighborhood l h P A B p (fun _ ht => P.safe_sub (hp _ ht)) hp.left⟩

end PathRule
end Annulus.ParallelCores.FramedConfigurations

end

end OAI.Geometry.ExoticSphere
