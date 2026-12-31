module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Trace.TraceClose
public import OAI.NumberTheory.Langlands.Achievement
public import OAI.NumberTheory.Langlands.RepeatPull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Rebase
public import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.Grading
import OAI.NumberTheory.Langlands.BipSeq

/-!
# Movements on traced points

A pointed achievement as in P1's existence argument (a successful germ of
a segment) suffices if the germ can be traced: passing movement bounds to the
limit gives success.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Separation _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C]
  (S : LMS C) (γ H c ε : ℝ) {L m : ℕ}
  (s : Finset (MatIso (Words L m) (Words L m)))

def Pointed : Prop :=
  ∃ (A : Row C) (x : S (A.reps (Words L m))) (r : ℝ), 0 < r ∧
    shift 0 (-(r * H)) ≤ x ∧ x ≤ shift 0 (r * H) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Movements S γ c ε s (t*r) (interp 0 x t)

def Success : Prop :=
  ∃ (A : Row C) (x : S (A.reps (Words L m))),
    shift 0 (-H) ≤ x ∧ x ≤ shift 0 H ∧ Movements S γ c ε s 1 x

namespace Trace

variable {S} {G : LMS C} {T : Trace (fun _ => S) G}


variable {γ c ε s H}

omit [QLinear C] in
lemma Adheres.tile (I : Type) [Finite I] [Nonempty I] {J : Type} [Finite J] [Nonempty J]
    {A : Row C} {x : Step → ℝ → S (A.reps J)} {p : G (A.reps J)} (hx : T.Adheres x p) :
    T.Adheres (fun i t => S.tile I (x i t)) (G.tile I p) := by
  unfold LMS.tile LMS.rep
  apply Adheres.act
  apply Adheres.act
  exact hx.map (fun _ _ => S.mul 0) (G.mul 0) (by simp) (by simp)
    fun _ _ h => T.mul (T.zero _) h

lemma Adheres.displacements {I : Type} [Finite I] [Nonempty I]
    {A : Row C} {x : ℝ → S (A.reps I)} {p : G (A.reps I)}
    (hx : T.Adheres (fun _ => x) p) (g : MatIso I I) :
    Tendsto (fun z => dist (x z.2) (S.gate g (x z.2)) / z.2) T.lim (𝓝 (dist p (G.gate g p))) :=
  hx.metric (hx.act _)

lemma Adheres.movements
    {A : Row C} {x : ℝ → S (A.reps (Words L m))} {p : G (A.reps (Words L m))}
    (hx : T.Adheres (fun _ => x) p)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Movements S γ c ε s t (x t)) :
    Movements G γ c ε s 1 p := by
  have hm := T.small.eventually h
  constructor
  · rw [one_mul]
    unfold LMS.switchMove
    refine ge_of_tendsto ((hx.tile _).displacements _) ?_
    filter_upwards [hm, T.pos] with z h hz
    rw [le_div_iff₀' hz]
    exact h.switch
  · rw [one_pow, one_mul]
    have ht (i : Fin m) : Tendsto (fun z => S.slotMove (x z.2) i / z.2)
        T.lim (𝓝 (G.slotMove p i)) :=
      (hx.tile _).displacements _
    refine le_of_tendsto (tendsto_finsetSum _ (fun i _ => (ht i).pow 2)) ?_
    filter_upwards [hm, T.pos] with z h hz
    simp only [div_pow, ← Finset.sum_div, div_le_iff₀' (sq_pos_of_pos hz)]
    exact h.slots
  · intro g hg
    rw [one_mul]
    refine le_of_tendsto (hx.displacements _) ?_
    filter_upwards [hm, T.pos] with z h hz
    rw [div_le_iff₀' hz]
    exact h.motion g hg

def HasSegments (T : Trace (fun _ => S) G) : Prop :=
  ∀ {A} (x : S A) {b r : ℝ}, BT.shift 0 (-b) ≤ x → x ≤ BT.shift 0 b → 0 < r →
    ∃ p, T.Adheres (fun _ t => interp 0 x (t/r)) p

lemma success (h : T.HasSegments) (hp : Pointed S γ H c ε s) : Success G γ H c ε s := by
  obtain ⟨A, x, r, hr, hx, hx', hm⟩ := hp
  obtain ⟨p, hp⟩ := h x hx hx' hr
  have hj : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      BT.shift 0 (t*(-H)) ≤ interp 0 x (t/r) ∧ interp 0 x (t/r) ≤ BT.shift 0 (t*H) ∧
      Movements S γ c ε s t (interp 0 x (t/r)) := by
    let X := S (A.reps (Words L m))
    let := BTMetric.rankCC X
    filter_upwards [Ioc_mem_nhdsGT hr] with t ht
    have ht0 := div_nonneg ht.1.le hr.le
    have ht1 := (div_le_one hr).mpr ht.2
    have eq (a : ℝ) :
        interp (0 : X) (BT.shift 0 (r*a)) (t/r) = BT.shift 0 (t*a) := by
      simpa [← mul_assoc, hr.ne'] using BT.interp_shift_shift (0 : X) 0 ht0 ht1 0 (r*a)
    rw [← eq, ← eq, mul_neg]
    exact ⟨BT.interp_mono le_rfl hx _, BT.interp_mono le_rfl hx' _,
      by simpa [hr.ne'] using hm _ ht0 ht1⟩
  exact ⟨A, p, hp.shift_le (T.small.eventually (hj.mono fun _ => And.left)),
    hp.le_shift (T.small.eventually (hj.mono fun _ h => h.2.1)),
    hp.movements (hj.mono fun _ h => h.2.2)⟩

end Trace
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
end
end

/-!
# Transport movements through relabeling and basepoint change

In P1 existence we trace movements to a realized system using decorated
rows. This requires compatibility of the movements with pullback
(both to decorated rows and later from arithmetic rows). At the
decoration step the basepoint is changed along the way.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open LMS Separation

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]

/-- System equivalence allowing basepoint change. -/
structure Regauge (S T : LMS C) where
  go {A} : S A ≃o T A
  isom (A) : Isometry (go (A := A))
  move {A} (x : S A) (t) : go (shift x t) = shift (go x) t
  act {A B} (e : Row.Iso A B) (x : S A) : go (S.act e x) = T.act e (go x)
  sum {A B} (h : Row.Same A B) (x : S A) (y : S B) :
    go (S.sum h x y) = T.sum h (go x) (go y)
  mul {A B} (x : S A) (y : S B) : go (S.mul x y) = T.mul (go x) (go y)
  unit : go (0 : S 1) = 0

namespace Regauge

variable {S T : LMS C} {A : Row C} (r : Regauge S T)

def refl (S : LMS C) : Regauge S S where
  go := .refl _
  isom _ := isometry_id
  move _ _ := rfl
  act _ _ := rfl
  sum _ _ _ := rfl
  mul _ _ := rfl
  unit := rfl

lemma keeps_zero_reps (ha : r.go (0 : S A) = 0) (I : Type) [Finite I] [Nonempty I] :
    r.go (0 : S (A.reps I)) = 0 := by
  suffices ∀ {J : Type} (p : BiproData (fun _ : J => A.obj)) (hp : p.Repeat),
      r.go (0 : S ⟨_, _, hp.active⟩) = 0 from this _ (A.repData_repeat I)
  intro J p hp
  induction hp with
  | single => exact ha
  | reindex _ _ ih => exact ih
  | option hp ih =>
    let B : Row C := ⟨_, _, hp.active (A := A)⟩
    let h : A.Same B := rfl
    change r.go (0 : S h.sum) = 0
    rw [← S.sum_zero_zero, r.sum, ha]
    change r.go (0 : S B) = 0 at ih
    rw [ih, T.sum_zero_zero]

lemma rep (I : Type) [Finite I] [Nonempty I] (x : S A) :
    r.go (S.rep I x) = T.rep I (r.go x) := by
  unfold LMS.rep
  rw [r.act, r.mul, r.keeps_zero_reps r.unit]

end Regauge

namespace Regauge

open Langlands

variable {S : LMS C} {T : LMS D} {F : RowFun C D} (r : Regauge S (T.pull F))
  {A : Row C} (a : F.Over A)

/-- Composite transport using a frame. -/
def atFrame : S A ≃o T a.row := r.go.trans (a.run T)

lemma isometry : Isometry (r.atFrame a) :=
  Isometry.of_dist_eq (fun _ _ => (a.dist_run T _ _).trans ((r.isom _).dist_eq _ _))

lemma atFrame_shift (x : S A) (t : ℝ) :
    r.atFrame a (shift x t) = shift (r.atFrame a x) t := by
  change a.run T (r.go _) = _
  rw [r.move, a.run_shift]
  rfl

variable (I : Type) [Finite I] [Nonempty I] {J : Type} [Finite J] [Nonempty J]

lemma atFrame_rep (x : S A) :
    r.atFrame (a.reps I) (S.rep I x) = T.rep I (r.atFrame a x) := by
  change (a.reps I).run T (r.go _) = _
  rw [r.rep]
  exact a.run_rep ..

lemma atFrame_tile (x : S (A.reps J)) :
    r.atFrame (a.reps (I × J)) (S.tile I x) = T.tile I (A := a.row)
      (r.atFrame (a.reps J) x) := by
  change (a.reps _).run T (r.go (S.act _ _)) = _
  rw [r.act, r.rep]
  exact a.run_tile ..

variable [QLinear C] [QLinear D] {I}

lemma atFrame_gate (x : S (A.reps I)) (g : MatIso I J) :
    r.atFrame (a.reps J) (S.gate g x) = T.gate (A := a.row) g (r.atFrame (a.reps I) x) := by
  change (a.reps J).run T (r.go (S.act _ _)) = _
  rw [r.act]
  exact a.run_gate ..

lemma displacement (x : S (A.reps I)) (g : MatIso I I) :
    @dist (T (a.row.reps I)) _ (r.atFrame (a.reps I) x) (T.gate (A := a.row) g (r.atFrame (a.reps I) x)) =
      dist x (S.gate g x) := by
  rw [← atFrame_gate, (r.isometry _).dist_eq]

lemma displacement_tile (x : S (A.reps J)) (g : MatIso (I × J) (I × J)) :
    dist (T.tile I (A := a.row) (r.atFrame (a.reps J) x))
      (T.gate g (T.tile I (A := a.row) (r.atFrame (a.reps J) x))) =
    dist (S.tile I x) (S.gate g (S.tile I x)) := by
  rw [← atFrame_tile]
  exact r.displacement a _ _

variable {L m : ℕ} {γ c ε : ℝ} {s : Finset (MatIso (Words L m) (Words L m))}

set_option backward.isDefEq.respectTransparency.types false in
lemma movements_iff (x : S (A.reps (Words L m))) (t : ℝ) :
    Movements S γ c ε s t x ↔
      Movements T γ c ε s (A := a.row) t (r.atFrame (a.reps _) x) := by
  have aux (C : Ac.{0}) [Tensor C] [Rows C] [QLinear C] (S : LMS C) (A : Row C)
      (p : S (A.reps (Words L m))) :
      Movements S γ c ε s t p ↔ t * γ ≤ S.switchMove p ∧
        ∑ i, S.slotMove p i ^ 2 ≤ t^2 * c ∧ ∀ g ∈ s, dist p (S.gate g p) ≤ t * ε := by
    constructor <;> rintro ⟨u,v,w⟩ <;> exact ⟨u,v,w⟩
  rw [aux, aux]
  simp only [switchMove, slotMove, displacement_tile, displacement]


variable {H : ℝ}

lemma pointed_frame
    (y : T a.row) (hy : r.atFrame a 0 = y)
    (x : T (a.row.reps (Words L m))) (d : ℝ) (hd : 0 < d)
    (hx : let b := T.rep (Words L m) y
          shift b (-(d*H)) ≤ x ∧ x ≤ shift b (d*H) ∧
          ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Movements T γ c ε s (t*d) (interp b x t)) :
    Pointed S γ H c ε s := by
  let a' := a.reps (Words L m)
  obtain ⟨z, rfl⟩ := (r.atFrame a').surjective x
  have hz : r.atFrame a' 0 = T.rep (Words L m) y := by
    simpa [a', hy, LMS.rep, S.mul_zero_zero, S.act_zero] using
      r.atFrame_rep a (Words L m) 0
  refine ⟨A, z, d, hd, (r.atFrame a').le_iff_le.mp ?_, (r.atFrame a').le_iff_le.mp ?_,
    fun t ht ht' => (r.movements_iff a ..).mpr ?_⟩
  · rw [r.atFrame_shift, hz]
    exact hx.1
  · rw [r.atFrame_shift, hz]
    exact hx.2.1
  · rw [(r.isometry a').interp, hz]
    exact hx.2.2 t ht ht'

lemma success_pull (h : Success (T.pull F) γ H c ε s) : Success T γ H c ε s := by
  obtain ⟨A,x,hx,hx',hm⟩ := h
  let a := F.here A
  let e := (a.reps (Words L m)).run T
  refine ⟨a.row, e x, ?_, ?_, (movements_iff (refl _) a x _).mp hm⟩
  · simpa only [e, RowFun.Over.run_shift, RowFun.Over.run_zero] using e.le_iff_le.mpr hx
  · simpa only [e, RowFun.Over.run_shift, RowFun.Over.run_zero] using e.le_iff_le.mpr hx'

end Regauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
end
end

/-!
# Mesh approximation for traces of initial germs

Variant of SP §4.49 (for Paper 1 existence). Trace arbitrary segment germs
from tracing some elementary joins: maxima of shifts of zero and shifts of
points below zero. Quantitatively, a mesh-size δ approximation of the germ
has error linear in δ times the argument.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Mesh

open Set

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [Zero X]

/-- Interpolation is the supremum of such terms. -/
def piece (x : X) (u t : ℝ) := shift (0 ⊓ shift x (-u)) (t*u)

lemma piece_eq (x : X) (u t : ℝ) :
    piece x u t = shift 0 (t*u) ⊓ shift x (t*u - u) := by
  rw [piece, shift_inf, shift_shift]
  ring_nf

lemma low (x : X) {a : ℝ} (hx : shift 0 a ≤ x) (t : ℝ) :
    piece x a t = shift 0 (t*a) := by
  rw [piece, inf_eq_left.mpr (shift_le_iff.mp hx)]

lemma high (x : X) {b : ℝ} (hx : x ≤ shift 0 b) (t : ℝ) :
    piece x b t = shift x (t*b - b) := by
  rw [piece, inf_eq_right.mpr (le_shift_iff.mp hx), shift_shift]
  ring_nf

/-- Moving one step left need not cost distance δ; only `t*δ` is lost on the relevant side. -/
lemma step (x : X) {u v δ t : ℝ} (ht : 0 ≤ t) (hv : v ≤ u) (hu : u ≤ v + δ) :
    piece x u t ≤ shift (piece x v t) (t*δ) := by
  rw [piece, piece, shift_shift, ← mul_add]
  exact shift_mono (inf_le_inf_left _ (shift_mono_right _ (neg_le_neg hv)))
    (mul_le_mul_of_nonneg_left hu ht)

variable [MetricSpace X] [BTMetric X] [BT.Flat X]

lemma lub (x : X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    IsLUB (range fun u => piece x u t) (interp 0 x t) := by
  simp only [piece_eq]
  exact BT.isLUB_interp _ _ ht.1 ht.2

lemma mesh (x : X) {a b δ : ℝ} (hx : shift 0 a ≤ x) (hx' : x ≤ shift 0 b)
    (hδ : 0 < δ)
    (P : (ℝ → X) → Prop)
    (join : ∀ f g, P f → P g → P (f ⊔ g))
    (atom : ∀ (c : X), c ≤ 0 → ∀ u v, P (fun t => shift 0 (t*u) ⊔ shift c (t*v))) :
    ∃ f, P f ∧ ∀ t ∈ Icc (0:ℝ) 1,
      f t ≤ interp 0 x t ∧ interp 0 x t ≤ shift (f t) (t*δ) := by
  -- After n steps have an approximation from below covering parameters ≤ a+nδ.
  let s (n : ℕ) := a+n*δ
  let bot (t : ℝ) : X := shift 0 (t*a)
  have botP : P bot := by simpa [bot] using atom 0 le_rfl a a
  have bot_le (t : ℝ) (ht : t ∈ Icc 0 1) : bot t ≤ interp 0 x t :=
    (lub x ht).1 ⟨a, low x hx t⟩
  have claim (n : ℕ) :
      ∃ f, P f ∧ ∀ t ∈ Icc (0:ℝ) 1,
        f t ≤ interp 0 x t ∧ ∀ u ≤ s n, piece x u t ≤ shift (f t) (t*δ) := by
    induction n with
    | zero =>
      refine ⟨bot, botP, fun t ht => ⟨bot_le t ht, fun u hu => ?_⟩⟩
      simp [s] at hu
      rw [piece_eq]
      exact inf_le_left.trans ((shift_mono_right _ (mul_le_mul_of_nonneg_left hu ht.1)).trans
        (le_shift _ (mul_nonneg ht.1 hδ.le)))
    | succ n ih =>
      obtain ⟨f, hf, hf'⟩ := ih
      let g (t : ℝ) := bot t ⊔ piece x (s n) t
      refine ⟨f ⊔ g, join _ _ hf (atom _ inf_le_left a (s n)), fun t ht => ?_⟩
      refine ⟨sup_le (hf' t ht).1 (sup_le (bot_le t ht) ((lub x ht).1 ⟨s n, rfl⟩)),
        fun u hu => ?_⟩
      rcases le_total u (s n) with hlo|hhi
      · exact ((hf' t ht).2 u hlo).trans (shift_mono le_sup_left le_rfl)
      · have h : s (n+1) = s n + δ := by simp [s, add_mul, add_assoc]
        exact (step x ht.1 hhi (hu.trans_eq h)).trans
          (shift_mono (le_trans le_sup_right le_sup_right) le_rfl)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  have hb : b ≤ s n := by
    rw [div_lt_iff₀ hδ] at hn
    unfold s
    linarith
  obtain ⟨f, hf, hf'⟩ := claim n
  refine ⟨f, hf, fun t ht => ⟨(hf' t ht).1, (lub x ht).2 ?_⟩⟩
  rintro _ ⟨u, rfl⟩
  rcases le_total u b with hu|hu
  · exact (hf' t ht).2 u (hu.trans hb)
  · refine le_trans ?_ ((hf' t ht).2 b hb)
    beta_reduce
    rw [piece_eq, high x hx']
    exact inf_le_right.trans (shift_mono_right _ (by nlinarith [ht.2]))

end Mesh

open _root_.Filter

/-- If elementary prescription germs are traced, then every segment germ is
approximated arbitrarily well by traced points. -/
public lemma trace_mesh {C : Ac.{0}} [Tensor C] [Rows C] {S G : LMS C}
    (T : Trace (fun _ => S) G)
    (h : ∀ {A} (c : S A), c ≤ 0 → ∀ u v,
      ∃ p, T.gives (fun _ t => shift 0 (t*u) ⊔ shift c (t*v)) p) :
    T.HasSegments := by
  intro A x b r hx hx' hr
  have := BTMetric.rankCC (S A)
  refine T.converge (fun ε hε => ?_)
  let P (f : ℝ → S A) := ∃ p, T.gives (fun _ t => f (t/r)) p
  have join (f g : ℝ → S A) : P f → P g → P (f ⊔ g) := by
    rintro ⟨_,hf⟩ ⟨_,hg⟩
    exact ⟨_, T.sup hf hg⟩
  have atom (c : S A) (hc : c ≤ 0) (u v : ℝ) :
      P (fun t => shift 0 (t*u) ⊔ shift c (t*v)) := by
    simpa only [P, div_mul_eq_mul_div, mul_div_assoc] using h c hc (u/r) (v/r)
  obtain ⟨f, ⟨p, hp⟩, hf⟩ := Mesh.mesh x hx hx' (mul_pos hr hε) P join atom
  refine ⟨_, _, hp, ?_⟩
  filter_upwards [T.small.eventually (Ioc_mem_nhdsGT hr)] with z hz
  obtain ⟨hl, hu⟩ := hf (z.2/r) ⟨div_nonneg hz.1.le hr.le, (div_le_one hr).mpr hz.2⟩
  rw [← mul_assoc, div_mul_cancel₀ _ hr.ne'] at hu
  rw [Trace.sep, div_le_iff₀' hz.1]
  refine (BTMetric.dist_le_of_mem_Icc ⟨hl, hu⟩ ⟨le_rfl, hl.trans hu⟩).trans ?_
  rw [dist_comm, BTMetric.dist_shift_self, S.mass, Real.sqrt_one, one_mul,
    abs_of_pos (mul_pos hz.1 hε)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
end

/-!
# Decoration supplies elementary join germs

On the second factor, we want a join of a scalar ray with the shifted
lower point. Use an auxiliary row decorated with that lower point,
trace a sum with shifts, shear by an identity (permitted by the
order inequality), join, and project.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open LMS

variable {C : Ac.{0}} [Tensor C] [Rows C] (S : LMS C)

/-- A condition to trace elementary joins. The automorphism is used
to shear the sum. -/
def Rich : Prop :=
  ∀ {A} (c : S A), c ≤ 0 →
    ∃ (B : Row C) (h : B.Same A) (e : h.sum.Iso h.sum),
      ∀ u v : ℝ, let p := S.sum h (shift 0 v) (shift 0 u)
      S.act e p ⊔ p = S.sum h (shift 0 v) (shift c v ⊔ shift 0 u)

theorem rich_hasSegments {G : LMS C} (h : Rich S) (T : Trace (fun _ => S) G) :
    T.HasSegments := by
  apply trace_mesh
  intro A c hc u v
  obtain ⟨B, hs, e, he⟩ := h c hc
  have h1 := T.sum (T.shift (T.zero B) v) (T.shift (T.zero A) u) hs
  have h2 := T.sup (T.act h1 e) h1
  have h3 := T.proj hs.symm (T.act h2 (.sumComm hs))
  simp only [Pi.sup_apply, he, act_sumComm, proj_sum] at h3
  simp_rw [sup_comm (shift 0 _) (shift c _)]
  exact ⟨_, h3⟩

variable [DecorKit]

/-- The system of S itself rebased on decorated origins. -/
abbrev grounded : LMS (decor S).C :=
  rebase (Embedding.refl S)

theorem rich_grounded : Rich (grounded S) := by
  intro A c hc
  let X := (decor S).drop A
  let x : S X := Rebase.view (.refl S) c
  let y : S X := Decor.mark A
  let B := (decor S).pack (A := X) x
  have h : B.Same A := (decor S).same_drop_iff.mp .rfl
  let shear := Row.Iso.shear (.refl X) (aid _)
  let e : h.sum.Iso h.sum :=
    Decor.mkIso shear (by
      change S.act shear (S.sum .rfl x y) = _
      exact (S.stable_aid x y).mpr hc)
  refine ⟨B, h, e, fun u v => ?_⟩
  exact S.shear_sup_sum (shift x v) (shift y u)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
end
end

/-!
# Moving through decoration

Transport a successful germ to the decorated system, rebased so the germ
is at the origin.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac

variable {C : Ac.{0}} [Tensor C] [Rows C]

namespace Fabric

variable (F : Fabric C)

@[instance_reducible, expose] public
def rowForget : RowFun F.C C where
  toAF := F.forget
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := (TFun.id C).mul_nat (F.forget.map f) (F.forget.map g)
  assoc X Y Z := (TFun.id C).assoc (F.forget X) (F.forget Y) (F.forget Z)
  braid X Y := (TFun.id C).braid (F.forget X) (F.forget Y)
  lunit X := (TFun.id C).lunit (F.forget X)
  runit X := (TFun.id C).runit (F.forget X)
  grade := MonoidHom.id _
  active A := by
    change Rows.Active (C := C) A.grade (F.drop A).obj
    rw [← F.grade_drop]
    exact (F.drop A).active
  dim A := by
    change Rows.dim (C := C) A.grade (F.drop A).obj = _
    rw [← F.grade_drop]
    rfl

@[instance_reducible, expose] public
def frame (A : Row F.C) : F.rowForget.Over A :=
  ⟨F.drop A, ⟨.refl _, F.grade_drop A⟩⟩

lemma sumIso_hom {A B : Row F.C} (h : A.Same B) :
    (F.rowForget.sumIso h).hom = aid _ :=
  congrArg IsoA.inv (AF.id_bipIso (F.drop A).obj (F.drop B).obj)

variable {A B : Row F.C}

lemma frame_iso (e : A.Iso B) :
    (F.dropIso e).trans (F.frame B).iso = (F.frame A).iso.trans (F.rowForget.rowIso e) :=
  Row.Iso.ext (by
    change _ ≫ₐ aid _ = aid _ ≫ₐ _
    rw [Mor.seq_aid, Mor.aid_seq]
    rfl)

lemma frame_sum (h : A.Same B) :
    (F.frame h.sum).iso =
      ((F.frame A).iso.sum (F.frame B).iso (F.same h)).trans (F.rowForget.sumIso h) := by
  apply Row.Iso.ext
  change aid _ = bip.map (aid _) (aid _) ≫ₐ (F.rowForget.sumIso h).hom
  erw [F.sumIso_hom, Mor.seq_aid, bip.map_aid]

lemma frame_mul :
    (F.frame (A * B)).iso =
      ((F.frame A).iso.mul (F.frame B).iso).trans (F.rowForget.mulIso A B) := by
  apply Row.Iso.ext
  change aid _ = aid _ ⊗ₐ aid _ ≫ₐ aid _
  simp

end Fabric

section

open LMS

variable [DecorKit] (S : LMS C)

@[expose] public def back : Regauge (grounded S) (S.pull (decor S).rowForget) where
  go {A} := S.actIso (((decor S).frame A).iso)
  isom A := Isometry.of_dist_eq (S.dist_act _)
  move {A} := S.act_shift _
  act {A B} e x := by
    change S.act _ (S.act ((decor S).dropIso e) x) =
      S.act ((decor S).rowForget.rowIso e) (S.act _ x)
    erw [← S.act_trans, ← S.act_trans, Fabric.frame_iso]
  sum {A B} h x y := by
    change S.act _ (S.sum ((decor S).same h) x y) = _
    erw [Fabric.frame_sum, S.act_trans, S.act_sum]
    rfl
  mul {A B} x y := by
    change S.act _ (S.mul (A := (decor S).drop A) (B := (decor S).drop B) x y) = _
    erw [Fabric.frame_mul, S.act_trans, S.act_mul]
    rfl
  unit := S.act_zero _

open Separation

variable [QLinear C] {L m : ℕ} {γ H c ε : ℝ}
  {s : Finset (MatIso (Words L m) (Words L m))}

lemma pointed_grounded (h : Achievement S γ H c ε s) :
    Pointed (grounded S) γ H c ε s := by
  obtain ⟨A, x, y, r, hr, _, _, hx⟩ := h
  let F := decor S
  let B := F.pack (A := A) y
  exact (back S).pointed_frame (F.frame B) y (S.act_symm_act (F.frame B).iso y) x r hr hx

/-- Meso movements on any system tracing the decorated system. -/
public theorem success_grounded (h : Achievement S γ H c ε s)
    {G : LMS (decor S).C} (T : Trace (fun _ => grounded S) G) :
    Success G γ H c ε s :=
  Trace.success (rich_hasSegments _ (rich_grounded S) T) (pointed_grounded S h)

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
end
