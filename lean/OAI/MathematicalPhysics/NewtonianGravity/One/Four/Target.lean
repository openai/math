module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Four.Middle
public import OAI.MathematicalPhysics.NewtonianGravity.One.Four.Fold
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Geometry

/-!
# Launch targets for long gaps

Paper I X.5–9. In case of a long gap in the planar exclusion:
force a switch opening up **a triple**; define the test at launch
(when the triple is opening); give its consequences (delay, aim);
and see that we must pay at this test.

## What's opening is a triple

From a much smaller checkpoint to a switch we have good two-group
separation (after going sufficiently far from the checkpoint).
As in X.5, apply a virial argument to rule out that what's opening
at departure (the sibling cluster) is just a pair.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Four

open Set Ul
open scoped Gauge Superscripts

variable {m : Mass (Fin 4)}

namespace Trail.Switch
open Site
open scoped Layout

variable [World] {d : ℕ} {T : Trail m d} {s : Layout m}
  {a b : R} (g : T.Switch s a b)

lemma past {r : R} (far : T.P ≺₀ r) (rp : 0 < r) (le : r ≤ g.r) :
    ∃ x ∈ Icc T.lo a, un (T.X s x) = r ∧
      ∀ t ∈ Icc x a, r ≤ un (T.X s t) ∧ T.Split s.sib t := by
  have tiny : un (T.X s T.lo) ≤ r := by
    change T.R T.lo ≺₀ r at far
    trop [T.X_bound s T.lo, far, rp]
  obtain ⟨x, hx, eq, rest⟩ := ulast g.start.mem.1 (fun _ _ => .const r)
    (fun t ht => (T.deriv_X s (Icc_subset_Icc_right g.start.mem.2 ht)).continuous.un)
    tiny le
  refine ⟨x, hx, eq.symm, fun t ht => ?_⟩
  have big : r ≤ un (T.X s t) := by
    rcases ht.1.eq_or_lt with e | l
    · exact e ▸ eq.le
    exact (rest t ⟨l, ht.2⟩).le
  exact ⟨big, g.prior (Icc_subset_Icc_left hx.1 ht) (by trop [T.X_bound s t, far, rp, big])⟩

/-- A pair inside the split, ending with energy positive and huge,
must have had only a short time there. Compare work to virial
growth; by confinement the virial stays small. -/
lemma pair
    {x a v r M : R}
    (q p F : R → Ul (V d))
    (dq : ∀ t ∈ Icc x a, UDeriv q (p t) t)
    (dp : ∀ t ∈ Icc x a, UDeriv p
      ((-M / (un (q t))³) • q t + F t) t)
    (xa : x ≤ a)
    (mass : 0 < M ∧ M ≍₀ 1)
    (vp : 0 < v ∧ 1 ≺₀ v)
    (rp : 0 < r ∧ 1 ≺₀ r)
    (small : ∀ t ∈ Icc x a, 0 < un (q t) ∧ un (q t) ≺₀ r)
    (force : ∀ t ∈ Icc x a, un (F t) ≼₀ 1 / r²)
    (fast : un (p a) ≍₀ v)
    (large : 1 ≺₀ un (q a) * v²) :
    (a - x) * v ≺₀ r := by
  let e t := (un (p t))² / 2 - M / un (q t)
  let vir t := inn (q t) (p t)
  let vir' t := e t + (un (p t))² / 2 + inn (q t) (F t)
  have de t (ht : t ∈ Icc x a) : UDeriv e (inn (p t) (F t)) t := by
    have pos := (small t ht).1
    have dn := (dq t ht).un (un_pos_iff.mp pos)
    refine (((dp t ht).un_sq.div (.const 2) (by norm_num)).sub
      ((UDeriv.const M).div dn pos.ne')).congr ?_
    transfer [pos]
    intro h
    vector [h]
  have dv t (ht : t ∈ Icc x a) : UDeriv vir (vir' t) t := by
    refine ((dq t ht).inn (dp t ht)).congr ?_
    unfold vir' e
    transfer [(small t ht).1, inn_self (q t), inn_self (p t)]
    intro h q2 p2
    vector [h, q2, p2]
  have right := right_mem_Icc.mpr xa
  have hot : 0 < e a ∧ e a ≍₀ v² := by utrop [fast, large, small a right, vp, mass]
  have c := fun t ht => (de t ht).continuous
  have f := (Fence.le (fun _ _ => .const (e a / 4)) c).and
    (Fence.le c (fun _ _ => .const (4 * e a)))
  obtain ⟨z, hz, track, stop⟩ := f.stop_rev xa ⟨by trop [hot], by trop [hot]⟩
  have sz t (ht : t ∈ Icc z a) :
      vir t ≺₀ r * v ∧ v² + (un (p t))² ≼₀ vir' t := by
    have ti := Icc_subset_Icc_left hz.1 ht
    have ok : 0 < e t ∧ e t ≍₀ v² := by trop [track t ht, hot]
    constructor
    · utrop [ok, small t ti, vp, rp, mass]
    · unfold vir'; trop [ok, small t ti, force t ti, vp, rp]
  have diff : vir a - vir z ≺₀ r * v := by
    trop [(sz z (left_mem_Icc.mpr hz.2)).1, (sz a (right_mem_Icc.mpr hz.2)).1]
  have shift : e a - e z ≺₀ v² := by
    obtain ⟨t, ht, m⟩ := umvt_real_ratio e vir hz.2
    have ti := Icc_subset_Icc_left hz.1 ht
    trop [m (de t ti) (dv t ti), diff, (sz t ht).2, force t ti, rp, vp]
  obtain ⟨u, hu, m⟩ := umvt_real vir hz.2
  rw [← stop (by trop [shift, hot])]
  trop [m (dv u (Icc_subset_Icc_left hz.1 hu)), (sz u hu).2, diff, vp]

lemma external (m : Mass (Fin 4)) (hm : m.Pos) (S : Finset (Fin 4)) (out : Sᶜ.Nonempty)
    (q : Ul (Config (Fin 4) d)) (i : Fin 4) {r : R} (rp : 0 < r)
    (gap : ∀ k ∉ S, r ≼₀ un (q.at i - q.at k)) :
    un ((std (m.extAccel S) q).at i) ≼₀ 1 / r² := by
  obtain ⟨j, hj, g⟩ := Finset.exists_min_image Sᶜ (fun k => un (q.at i - q.at k)) out
  have h := gap j (Finset.mem_compl.mp hj)
  have p : 0 < un (q.at i - q.at j) := by trop [h, rp]
  have : un ((std (m.extAccel S) q).at i) ≤ std m.total / (un (q.at i - q.at j))² := by
    transfer [p, g]
    exact fun p g => hm.norm_extAccel_le p (fun k hk => g k (Finset.mem_compl.mpr hk))
  trop [this, p, h, rp]

/-- A long gap can only lead to a switch by opening up a triple. -/
lemma triple (gap : T.P ≺₀ g.r) : s.bin ≠ C := by
  intro ec
  obtain ⟨i, hi⟩ := s.exists_singleton (show A ≠ s.bin from ec ▸ A_ne_out)
  obtain ⟨j, hj⟩ := s.exists_singleton (show B ≠ s.bin from ec ▸ B_ne_out)
  have ne : i ≠ j := by
    have h : Disjoint (s.part A) (s.part B) := s.disj A_ne_B
    rwa [hi, hj, Finset.disjoint_singleton] at h
  have sib : s.sib = {i, j} := by rw [s.sib_eq, hi, hj, Finset.singleton_union]
  have Y (q : Ul (Config (Fin 4) d)) : s.uY q = q.at j - q.at i := by
    rw [Sites.uY, Sites.uedge, Sites.upos, Sites.upos, hj, hi, s.hm.uc_singleton, s.hm.uc_singleton]
  have rp := g.size.1
  obtain ⟨x, hx, ex, seg⟩ := g.past (r := g.r / 4) (by trop [gap]) (by trop [rp]) (by trop [rp])
  let f t := std (m.extAccel s.sib) (T.q t)
  have dur : (a - x) * g.v ≺₀ g.r := by
    refine pair (T.Y s) (T.y s) (M := std (m i + m j))
      (fun t => (f t).at j - (f t).at i)
      (fun t ht => T.deriv_Y s (seg t ht).2.mem) ?_ hx.2 ?_
      (by trop [g.size]) (by trop [g.size]) ?_ ?_ (g.traveler g.left)
      (by utrop [g.gap A_ne_B])
    · intro t ht
      refine ((T.deriv_v (seg t ht).2.mem).uY s).congr ?_
      unfold f Trail.Y
      rw [Y, Y, sib]
      transfer
      rw [m.accel_sub_pair ne, grav, div_eq_mul_inv, smul_smul]
    · have p : 0 < std (m i + m j) := by transfer; exact add_pos (s.hm _) (s.hm _)
      trop [p]
    · intro t ht
      have h := (seg t ht).2
      constructor
      · rw [Trail.Y, Y]
        exact un_pos_iff.mpr (sub_ne_zero.mpr (T.sep h.mem ne.symm))
      utrop [h.Y_tiny, T.mono h.mem g.start.mem ht.2, g.dep.groups.X_size, T.R_pos h.mem]
    · intro t ht
      obtain ⟨large, h⟩ := seg t ht
      have ext k (hk : k ∈ s.sib) : un ((f t).at k) ≼₀ 1 / g.r² := by
        apply external _ s.hm _ h.snd.nonempty _ k rp
        exact fun l hl => by trop [h.far hk hl, large, h.X_size, rp]
      trop [ext i (by simp [sib]), ext j (by simp [sib])]
  obtain ⟨u, hu, sample⟩ := umvt_id (T.X s) hx.2
  have small : un (T.w s a - T.w s u) ≺₀ 1 :=
    slight (fun t ht => (seg t (uIcc_subset_Icc hu (right_mem_Icc.mpr hx.2) ht)).2)
  utrop [sample (T.deriv_X s (seg u hu).2.mem), T.w_bound s a, dur, small, ex, g.size]

end Trail.Switch

/-!
## Target test

We will detect a sufficiently large gap by testing near the
launch of the traveler (as the sibling distance opens).
For transparency in the count use an **open target** requiring
past and future witnesses as well as data at the tagging time.
We also extract consequences in the mode language of `Fold`.

All of this in physical units. v is a bin for the
relative sibling speed. u is a bin for the speed of outer separation,
which will imply inner triple energy negative of order u².
-/

@[expose] public section
namespace Fold
variable (f : Fold m)

def small := (Trio.smallMap 1).comp f.group
def big := (f.trio.bigMap 1).comp f.group

/-- Confined configurations. -/
def hall (u : ℝ) : Set Z₄ := {z |
  1 < ‖f.outer z.1‖ ∧
  u < 2 * ‖f.outer z.2‖ ∧ ‖f.outer z.2‖ < 8 * u ∧
  ‖m.cm z.2‖ < 1 ∧
  ∀ i, ‖f.outer z.1‖ < 2 * ‖z.1 f.tip - z.1 (f.sel i)‖ ∧
    ‖z.1 f.tip - z.1 (f.sel i)‖ < 2 * ‖f.outer z.1‖}

/-- Launch conditions. -/
def gate (D P v : ℝ) : Set Z₄ := {z |
  D * P < ‖f.outer z.1‖ ∧
  0 < inner ℝ (f.outer z.1) (f.outer z.2) ∧
  ‖wedge (f.outer z.1) (f.outer z.2)‖ < D ∧
  D < ‖f.big z.1‖ * v² ∧ ‖f.big z.1‖ * v² < D³ ∧
  D * ‖f.small z.1‖ < ‖f.big z.1‖ ∧
  v < 2 * ‖f.big z.2‖ ∧ ‖f.big z.2‖ < 8 * v ∧
  0 < inner ℝ (f.big z.1) (f.big z.2)}

/-- Relate launch to two further states, at negative and positive times. -/
def ticket (D P v hi : ℝ) : Set (Z₄ × Z₄ × Z₄) := {p |
  p.1 ∈ f.gate D P v ∧
  ‖f.outer p.1.1‖ < 2 * (hi * (D * v)) ∧ hi * (D * v) < 2 * ‖f.outer p.1.1‖ ∧
  ‖f.outer p.2.1.1‖² < ‖f.outer p.1.1‖ * P ∧
  ‖wedge (f.outer p.1.1) (f.big p.2.2.2)‖ < D}

def target (D P v u : ℝ) : Set Z₄ := {z |
  ∃ lo hi, lo ≤ 0 ∧ 0 ≤ hi ∧
    (∀ t ∈ Icc lo hi, t ∈ (m.vf 2).times z ∧ (m.vf 2).flow t z ∈ f.hall u) ∧
    (z, (m.vf 2).flow lo z, (m.vf 2).flow hi z) ∈ f.ticket D P v hi}

lemma open_hall (u) : IsOpen (f.hall u) := by
  simp only [hall, ofPred_and, ofPred_forall]
  repeat' first | apply IsOpen.inter | apply isOpen_iInter_of_finite; intro i
  all_goals apply isOpen_lt <;> fun_prop

lemma open_gate (D P v) : IsOpen (f.gate D P v) := by
  simp only [gate, ofPred_and]
  repeat' apply IsOpen.inter
  all_goals apply isOpen_lt <;> fun_prop

lemma open_ticket (D P v hi) : IsOpen (f.ticket D P v hi) := by
  simp only [ticket, ofPred_and]
  apply IsOpen.inter ((f.open_gate ..).preimage continuous_fst)
  repeat' apply IsOpen.inter
  all_goals apply isOpen_lt <;> fun_prop

open scoped Topology in
private lemma safe_open {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (B : VF F) {S : Set F} (op : IsOpen S) {lo hi : ℝ} {z}
    (h : ∀ t ∈ Icc lo hi, t ∈ B.times z ∧ B.flow t z ∈ S) :
    ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc lo hi, t ∈ B.times y ∧ B.flow t y ∈ S := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  have k := h t ht
  exact (continuous_swap.continuousAt (x := (z, t))).eventually
    (Filter.inter_mem (B.domain_mem_nhds k.1) (B.continuousAt_flow k.1 (op.mem_nhds k.2)))

lemma open_target (D P v u) : IsOpen (f.target D P v u) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨lo, hi, l, r, j, h⟩
  have c := continuousAt_id.prodMk
    (((m.vf 2).continuousAt_flow_const (j lo ⟨le_rfl, l.trans r⟩).1).prodMk
      ((m.vf 2).continuousAt_flow_const (j hi ⟨l.trans r, le_rfl⟩).1))
  have safe := safe_open (m.vf 2) (f.open_hall u) j
  exact (safe.and (c.eventually ((f.open_ticket ..).eventually_mem h))).mono fun _ p =>
    ⟨lo, hi, l, r, p.1, p.2⟩

def test (m : Mass (Fin 4)) : Test (Fold m) 2 := fun f D P v u => {
  hit := fun _ => f.target D P v u ×ˢ Ioo (-(v³)) (v³)
  mono := monotone_const
  isOpen := fun _ => (f.open_target ..).prod isOpen_Ioo
}

variable [World]

/-! Same targets in the ultrapower. -/

@[ultra] def Hall (u : R) (z : Ul Z₄) :=
  1 < f.radius z ∧
  u < 2 * un (f.X z.snd) ∧ un (f.X z.snd) < 8 * u ∧
  un (m.uc Finset.univ z.snd) < 1 ∧
  ∀ i, f.radius z < 2 * un (f.edge z.fst i) ∧ un (f.edge z.fst i) < 2 * f.radius z

@[ultra] def Gate (D P v : R) (z : Ul Z₄) :=
  D * P < f.radius z ∧
  0 < inn (f.X z.fst) (f.X z.snd) ∧
  un (uwedge (f.X z.fst) (f.X z.snd)) < D ∧
  D < un (f.mode z).x * v² ∧ un (f.mode z).x * v² < D³ ∧
  D * (f.mode z).b < un (f.mode z).x ∧
  v < 2 * un (f.mode z).y ∧ un (f.mode z).y < 8 * v ∧
  0 < inn (f.mode z).x (f.mode z).y

@[ultra] def Ticket (D P v hi : R) (z past future : Ul Z₄) :=
  f.Gate D P v z ∧
  f.radius z < 2 * (hi * (D * v)) ∧ hi * (D * v) < 2 * f.radius z ∧
  (f.radius past)² < f.radius z * P ∧
  un (uwedge (f.X z.fst) (f.mode future).y) < D

@[ultra] def Hit (D P v u : R) (z : Ul Z₄) :=
  ∃ lo hi, lo ≤ 0 ∧ 0 ≤ hi ∧
    (∀ t ∈ Icc lo hi, t ∈ m.utimes z ∧ f.Hall u (m.uflow t z)) ∧
    f.Ticket D P v hi z (m.uflow lo z) (m.uflow hi z)

lemma mem {D P v u} {x : Ul (Space 2)} :
    x ∈ Probe.uhit (std (test m f) D P v u) 0 ↔
      f.Hit D P v u x.fst ∧ x.snd ∈ Ioo (-(v³)) (v³) := by
  transfer; apply Iff.rfl

private lemma arc (A : UArc m 2) {a s} (ha : a ∈ A.I) (hs : s ∈ A.I) :
    s - a ∈ m.utimes (A.z a) ∧ m.uflow (s - a) (A.z a) = A.z s := by
  transfer [A.ordinary, A.derivAt, ha, hs]
  intro o d ha hs
  exact VF.SolvesOn.flow_sub ⟨o, fun _ h => (d _ h).hasDerivWithinAt⟩
    ordConnected_Icc ha hs

lemma hit (A : UArc m 2) {l a r D P v u} (la : l ≤ a) (ar : a ≤ r)
    (sub : Icc l r ⊆ A.I)
    (hall0 : ∀ t ∈ Icc l r, f.Hall u (A.z t))
    (ticket0 : f.Ticket D P v (r - a) (A.z a) (A.z l) (A.z r)) :
    f.Hit D P v u (A.z a) := by
  have s {x} := arc (s := x) A (sub ⟨la, ar⟩)
  refine ⟨l - a, r - a, sub_nonpos.mpr la, sub_nonneg.mpr ar, ?_, ?_⟩
  · intro t ht
    have p : t + a ∈ Icc l r :=
      ⟨sub_le_iff_le_add.mp ht.1, le_sub_iff_add_le.mp ht.2⟩
    have h := s (sub p)
    rw [add_sub_cancel_right] at h
    exact ⟨h.1, h.2.symm ▸ hall0 _ p⟩
  · rw [(s (sub ⟨le_rfl, la.trans ar⟩)).2, (s (sub ⟨la.trans ar, le_rfl⟩)).2]
    exact ticket0

variable {f} {D P v u : R} {z : Ul Z₄}

lemma Hall.wide (g : f.Hall u z) : f.Wide u z := by
  obtain ⟨h, l, r, c, e⟩ := g
  exact ⟨by trop [h], fun i => by trop [h, e i], by trop [h], by trop [l, r], by trop [c]⟩

lemma Hall.rev (g : f.Hall u z) : f.Hall u (urev z) := by
  have n : f.X (-z.snd) = -f.X z.snd := by transfer; exact f.outer.map_neg _
  unfold Hall radius
  rw [urev_fst, urev_snd, n, m.uc_neg, un_neg, un_neg]
  exact g

/-- Launch seed in isolated triple lab space, facing backward. -/
@[ultra] def seed (f : Fold m) (z : Ul Z₄) := f.cast (urev z)

lemma same_cast {z'} (h : f.seed z = f.seed z') : f.cast z = f.cast z' := by
  transfer [h]
  simp only [reversePhase_fst, reversePhase_snd, ContinuousLinearMap.map_neg,
    Prod.mk.injEq, neg_inj]
  exact id

lemma same_mode {z'} (h : f.seed z = f.seed z') : f.mode z = f.mode z' := by
  unfold mode
  rw [← f.chart_cast, ← f.chart_cast z', same_cast h]

lemma rev_radius : f.radius (urev z) = f.radius z := by rw [radius, urev_fst]; rfl

private lemma rev_mode :
    (f.mode (urev z)).x = (f.mode z).x ∧
    (f.mode (urev z)).b = (f.mode z).b ∧
    (f.mode (urev z)).y = -(f.mode z).y := by
  transfer
  exact ⟨rfl, rfl, f.big.map_neg _⟩

/-! ### Through the gate: estimates to be used in `Result` -/

/-- Knobs and scale conditions entering the long-gap analysis. -/
def Scale (G : Gauge R) (D P v u : R) : Prop :=
  0 < D ∧ 1 ≺₀ D ∧ D ≼⟦G⟧ 1 ∧
  0 < P ∧ 1 ≺₀ P ∧
  0 < u ∧ 0 < v ∧ 1 ≺⟦G⟧ u ∧ u ≼₀ v

/-- A point in our target, for given parameters (also require bounded energy). -/
structure Guest (f : Fold m) (G : Gauge R) (D P v u : R) (z : Ul Z₄) : Prop where
  scale : Scale G D P v u
  hit : f.Hit D P v u z
  energy : m.uH z ≼₀ 1

attribute [scoped utrop] Scale Gate Ticket

namespace Guest
variable {G : Gauge R} (g : f.Guest G D P v u z)
include g

lemma gate : f.Gate D P v z := by
  obtain ⟨_, _, _, _, _, t⟩ := g.hit
  exact t.1

lemma wide : f.Wide u z := by
  obtain ⟨_, _, l, r, w, _⟩ := g.hit
  have h := (w 0 ⟨l, r⟩).2.wide
  rwa [m.uflow_zero] at h

/-- Witness reaching into the past, in reversed time. -/
lemma past :
    ∃ τ, f.Segment (urev z) u τ ∧
      (f.radius (m.uflow τ (urev z)))² < f.radius z * P := by
  obtain ⟨l, r, lo, hi, w, t⟩ := g.hit
  have rev s : m.uflow s (urev z) = urev (m.uflow (-s) z) := by
    transfer; exact m.flow_reversePhase ..
  have seg {s} (h : s ∈ Icc 0 (-l)) : -s ∈ Icc l r :=
    ⟨(neg_neg l).symm.le.trans (neg_le_neg h.2), (neg_nonpos.mpr h.1).trans hi⟩
  refine ⟨-l, ⟨by utrop [g.scale], by utrop [g.scale], ?_, neg_nonneg.mpr lo, ?_, ?_⟩, ?_⟩
  · have e : m.uH (urev z) = m.uH z := by transfer; exact m.H_reversePhase _
    rw [e]; exact g.energy
  · intro s h
    transfer [(w _ (seg h)).1]
    exact m.times_reversePhase.mpr
  · intro s h
    rw [rev]
    exact (w _ (seg h)).2.rev.wide
  · rw [rev, rev_radius, neg_neg]
    exact t.2.2.2.1

-- Used both forwards and in reversed time.
private lemma fast (w : Modes (f.trio.weights 1))
    (x : w.x = (f.mode z).x) (b : w.b = (f.mode z).b) (y : un w.y = un (f.mode z).y) :
    Fast w w.ρ v ∧ w.ρ ≼₀ D³ / v² := by
  let r := un w.x
  obtain ⟨vp, large, width, tiny, speed⟩ :
      0 < v ∧ 1 ≺₀ r * v² ∧ r ≼₀ D³ / v² ∧ w.b ≺₀ r ∧ un w.y ≍₀ v :=
    by utrop [g.gate, g.scale, congrArg un x, b, y]
  have far : Far w r :=
    ⟨by utrop [tiny], by utrop <Modes.x₁> [tiny], by utrop <Modes.x₂> [tiny]⟩
  exact ⟨⟨far.resize (by trop [far.diam, far.pos]) far.diam.symm, vp, speed,
    by trop [large, far.diam]⟩, far.diam.1.trans width⟩

/-- Speeding inward in reversed time. -/
lemma rev_launch : f.trio.Launch (f.seed z) u v D := by
  obtain ⟨τ, h, _⟩ := g.past
  have low := h.low 1 ⟨le_rfl, h.nonneg⟩
  rw [m.uflow_zero] at low
  have sign : inn (f.mode (urev z)).x (f.mode (urev z)).y ≤ 0 := by
    have neg (x y : E) : inn x (-y) = -inn x y := by transfer; rw [inner_neg_right]
    rw [rev_mode.1, rev_mode.2.2, neg]; utrop [g.gate]
  obtain ⟨speed, width⟩ := g.fast (f.mode (urev z)) rev_mode.1 rev_mode.2.1
    (by rw [rev_mode.2.2, un_neg])
  constructor <;> rw [seed, chart_cast]
  · exact low
  · exact speed
  · exact sign
  · exact width

/-- Charge the logarithm of the gap ratio to active time-fee area,
which depends only on the seed (common across radius shells). -/
lemma pay (full : f.trio.Full (f.seed z)) :
    ∃ C : Cloud (ℝ × ℝ),
      (∀ w ∈ C.set, 0 ≤ w.fst ∧ f.trio.Active (f.trio.path (f.seed z) w.fst) u D w.snd) ∧
      log (f.radius z / P) ≼₀ D ^ (6 : ℕ) * C.mass := by
  obtain ⟨τ, hA, past⟩ := g.past
  have big := g.gate.1
  have rr : f.radius (urev z) = f.radius z := rev_radius
  have end0 : f.radius (m.uflow τ (urev z)) ≺₀ f.radius (urev z) := by utrop [big, rr, g.scale, past]
  have hor i := hA.horizon i end0
  apply Delay.pay (τ := τ) (W := f.path (urev z)) (L := f.radius (urev z) * u²)
  constructor
  · transfer; trivial
  · transfer; trivial
  · utrop [g.scale]
  · utrop [g.scale]
  · utrop [big, g.scale]
  · utrop [big, g.scale]
  · utrop [rr, g.scale]
  · exact fun i => g.rev_launch.horizon i full hA.nonneg (hor i).pos (hor i).size
  · exact hor
  · intro i
    unfold Trio.atTime
    unfold Fold.path
    utrop [(hA.wide ⟨hA.nonneg, le_rfl⟩).diam i, big, g.scale, rr, past]
  · refine ⟨1, ?_⟩
    have eq : f.trio.chart 1 (f.path (urev z) 0) = f.trio.chart 1 (f.seed z) := by
      rw [Fold.zero, seed, chart_cast]
    simp only [Trio.atTime, Trio.zero, eq]
    obtain ⟨low, fast, _, width⟩ := g.rev_launch
    refine ⟨trivial, ?_, ?_⟩
    · constructor
      · trop [fast.tiny low, fast.fst]
      · trop [fast.tiny low, fast.snd]
    · utrop <Modes.size> [g.scale, fast.large, fast.y, fast.pos, width]

/-- Witness to the future, to be compared across a shell of comparable radius. -/
private lemma future {R₀} (pos : 0 < R₀) (rad : f.radius z ≍₀ R₀) :
    ∃ τ, ∃ B : Leg (fun t => f.mode (m.uflow t z)) τ,
      B.Forward u v (f.mode z).ρ (R₀ * v² / D) ∧
      un (uwedge (f.X z.fst) (f.mode (m.uflow τ z)).y) < D := by
  obtain ⟨l, r, lo, hi, w, t⟩ := g.hit
  have seg : f.Segment z u r :=
    ⟨by utrop [g.scale], by utrop [g.scale], g.energy, hi,
      fun _ h => (w _ ⟨lo.trans h.1, h.2⟩).1,
      fun _ h => (w _ ⟨lo.trans h.1, h.2⟩).2.wide⟩
  obtain ⟨speed, width⟩ := g.fast (f.mode z) rfl rfl rfl
  refine ⟨r, seg.leg 1, seg.forward speed (by utrop [g.gate]) (by utrop [g.scale])
    (by utrop [width, rad, g.gate.1, g.scale])
    (by utrop [g.scale, pos]) (by utrop [g.scale, pos, rad]) ?_,
    t.2.2.2.2⟩
  utrop [t.2.1, t.2.2.1, rad, pos, g.scale, g.wide.pos]

/-- Given the triple seed, within each shell we have a common aiming axis. -/
lemma aim :
    ∃ y : E, un y ≍₀ v ∧
      ∀ {z'}, f.Guest G D P v u z' → f.seed z' = f.seed z → f.radius z' ≍₀ f.radius z →
        un (uwedge (f.X z'.fst) y) ≼₀ D := by
  obtain ⟨_, B, h, _⟩ := g.future g.wide.pos (by rfl)
  refine ⟨_, (h.escape_at B.end_mem).y, ?_⟩
  intro z' g' same rad
  obtain ⟨τ', _, h', w⟩ := g'.future g.wide.pos rad
  rw [same_mode same] at h'
  have diff := Leg.aim h h' (by rw [m.uflow_zero, m.uflow_zero, same_mode same])
  rw [← sub_add_cancel (uwedge _ _) (uwedge _ (f.mode (m.uflow τ' z')).y), ← wedge_sub]
  utrop <radius> [diff, w, rad, g.scale]

end Guest
end Fold
end

/-!
## Hitting the target

Paper I X.5. The switch and its history in trail coordinates
certify a launch with exactly the witnesses of our open target.
We pay at the launch with bins for two speeds but **none for the
radius**, and in physical units.
-/

open Site
open scoped Layout Trail

namespace Fold

/-- Alignment of a fold with a layout whose siblings form a triple. -/
structure Align (f : Fold m) (s : Layout m) : Prop where
  fst : f.sel 0 = s.snd
  snd : f.sel 1 = s.fst
  tip : s.part C = {f.tip}
  binary : ∃ j, s.part j = {f.sel 2} ∧
    ((s.bin = A ∧ j = B) ∨ (s.bin = B ∧ j = A))

lemma align {s : Layout m} (h : s.bin ≠ C) : ∃ f, Align f s := by
  obtain ⟨t, ht⟩ := s.exists_singleton h.symm
  -- Remaining sibling site j.
  have other : ∀ k : Site Unit, k ≠ C → ∃ j, j ≠ k ∧
      ((k = A ∧ j = B) ∨ (k = B ∧ j = A)) ∧
      ∀ i : Site Unit, i = k ∨ i = j ∨ i = C := by
    intro k notC
    cases k using cases3
    · exact ⟨B, B_ne_A, .inl ⟨rfl, rfl⟩, fun i => by cases i using cases3 <;> decide⟩
    · exact ⟨A, A_ne_B, .inr ⟨rfl, rfl⟩, fun i => by cases i using cases3 <;> decide⟩
    · exact (notC rfl).elim
  obtain ⟨j, ne, kind, all⟩ := other _ h
  obtain ⟨c, hc⟩ := s.exists_singleton ne
  let p : Option I₃ → Fin 4 := fun o => o.elim t
    (fun i => if i = 0 then s.snd else if i = 1 then s.fst else c)
  have sur : Function.Surjective p := by
    intro x
    obtain ⟨i, hi⟩ := s.cover x
    rcases all i with rfl | rfl | rfl
    · rcases s.mem_bin.mp hi with rfl | rfl
      · exact ⟨some 1, rfl⟩
      · exact ⟨some 0, rfl⟩
    · rw [hc, Finset.mem_singleton] at hi
      exact hi ▸ ⟨some 2, rfl⟩
    · rw [ht, Finset.mem_singleton] at hi
      exact hi ▸ ⟨none, rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card p).mpr
    ⟨sur, by simp [I₃]⟩
  exact ⟨⟨Equiv.ofBijective p bij, s.hm⟩, rfl, rfl, ht, j, hc, kind⟩

namespace Align
variable {f : Fold m} {s : Layout m} (h : f.Align s)
include h

lemma mem (i) : f.sel i ∈ s.sib := by
  by_contra no
  have n := Finset.mem_compl.mpr no
  rw [s.complC, h.tip, Finset.mem_singleton] at n
  exact f.tip_ne i n.symm

lemma center (q : Q₄) : f.trio.m.cm (f.group q) = m.center s.sib q := by
  have wt : m.weight (s.part C) = f.massTip := by rw [h.tip, m.weight_singleton]; rfl
  have w : m.weight s.sib = f.massIn := by
    have e : m.total = m.weight s.sib + f.massTip := by
      rw [← wt, ← m.weight_union s.disjC, s.unionC]
    rw [f.total, add_comm] at e
    exact (add_right_cancel e).symm
  have e := s.hm.smul_center_union s.disjC q
  rw [s.unionC, w, wt, h.tip, s.hm.center_singleton] at e
  change m.total • m.cm q = _ at e
  rw [f.total, f.split_center, add_comm] at e
  exact smul_right_injective _ f.massIn_pos.ne' (add_right_cancel e)

lemma big_sub (q : Q₄) :
    f.big q = q (f.sel 2) - m.center (s.part s.bin) q := by
  have e := s.hm.center_sub_center_union (Finset.disjoint_singleton.mpr s.ne) q
  rw [Finset.singleton_union, s.hm.center_singleton, s.hm.center_singleton,
    m.weight_singleton, m.weight_singleton, add_comm] at e
  change q (f.sel 2) - q (f.sel 0) +
    (m (f.sel 1) / (m (f.sel 0) + m (f.sel 1))) •
    (q (f.sel 0) - q (f.sel 1)) = _
  rw [h.fst, h.snd, s.part_bin, ← e, sub_add_sub_cancel]

lemma sgn : (∀ q, f.big q = s.Y q) ∨ (∀ q, f.big q = -s.Y q) := by
  rcases h.binary with ⟨i, c, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩
  · left
    intro q
    rw [h.big_sub, b, Sites.Y_eq, Sites.pos, c, s.hm.center_singleton]
    rfl
  · right
    intro q
    rw [h.big_sub, b, Sites.Y_eq, neg_sub, Sites.pos, c, s.hm.center_singleton]
    rfl

variable [World]

lemma tipPos (q : Ul Q₄) : s.upos C q = q.at f.tip := by
  rw [Sites.upos, h.tip, s.hm.uc_singleton]

lemma outer (q : Ul Q₄) : f.X q = s.outer q := by
  rw [Layout.outer, h.tipPos]
  transfer; rw [f.outer_eq, h.center]

lemma binary_eq (z : Ul Z₄) : (f.mode z).b = un (s.ux z.fst) := by
  rw [Sites.ux, ← h.fst, ← h.snd]
  transfer; rfl

lemma signs (z : Ul Z₄) (X : E) :
    un (f.mode z).x = un (s.uY z.fst) ∧
    un (f.mode z).y = un (s.uY z.snd) ∧
    inn (f.mode z).x (f.mode z).y = inn (s.uY z.fst) (s.uY z.snd) ∧
    un (uwedge X (f.mode z).y) = un (uwedge X (s.uY z.snd)) := by
  rcases h.sgn with p | n
  · have a : (f.mode z).x = s.uY z.fst := by transfer; exact p _
    have b : (f.mode z).y = s.uY z.snd := by transfer; exact p _
    rw [a, b]; exact ⟨rfl, rfl, rfl, rfl⟩
  have a : (f.mode z).x = -s.uY z.fst := by transfer; exact n _
  have b : (f.mode z).y = -s.uY z.snd := by transfer; exact n _
  rw [a, b, un_neg, un_neg]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · transfer; exact inner_neg_neg ..
  · transfer; rw [ContinuousLinearMap.map_neg, norm_neg]

end Align
end Fold

namespace Trail.Switch
variable [World] {T : Trail m 2} {s : Layout m} {a b : R} (g : T.Switch s a b)
  {f : Fold m} (h : f.Align s)

lemma tight {x y : E} (near : un (y - x) ≺₀ un x) :
    un x < 2 * un y ∧ un y < 2 * un x := by
  have : |un y - un x| ≤ un (y - x) := by transfer; exact abs_norm_sub_norm_le ..
  obtain ⟨a, b⟩ := abs_lt.mp (show |un y - un x| < un x / 2 by trop [this, near])
  exact ⟨by linear_combination 2 * a, by linear_combination b + un_nonneg x / 2⟩

lemma pad {x y : E} {v : R}
    (l : v ≤ un x) (r : un x ≤ 4 * v)
    (near : un (y - x) ≺₀ un x) : v < 2 * un y ∧ un y < 8 * v := by
  obtain ⟨a, b⟩ := tight near
  exact ⟨l.trans_lt a, by linear_combination b + 2 * r⟩

include g h

lemma hall {u t}
    (bin : u ≤ un (T.w s a) ∧ un (T.w s a) ≤ 4 * u)
    (split : T.Split s.sib t) (slow : un (T.w s t - T.w s a) ≺₀ 1) :
    f.Hall u (T.z t) := by
  unfold Fold.Hall Fold.radius
  rw [h.outer, h.outer]
  change 1 < un (T.X s t) ∧ u < 2 * un (T.w s t) ∧ _
  have high : 1 ≺₀ un (T.w s a) := by utrop [g.dep.rate, T.fast g.start.mem]
  have pair := pad (y := T.w s t) bin.1 bin.2 (by trop [slow, high])
  refine ⟨by trop [split.X_size, T.lower split.mem], pair.1, pair.2, ?_, ?_⟩
  · have c : m.uc Finset.univ (T.z t).snd = 0 := (T.centered t split.mem).2
    rw [c, un_zero]; exact zero_lt_one
  · intro i
    apply tight
    rw [Fold.edge, ← h.tipPos, Layout.outer, sub_sub_sub_cancel_left, ← neg_sub, un_neg]
    utrop <Layout.outer, Sites.ubase> [split.fst.close (h.mem i), split.X_size]

lemma gate {t v}
    (gap : T.P ≺⟦T.G⟧ g.r)
    (e : g.Early t) (when0 : t - a ≍₀ T.D² / g.v³)
    (bin : v ≤ un (T.y s a) ∧ un (T.y s a) ≤ 4 * v) :
    f.Gate T.D T.P v (T.z t) := by
  obtain ⟨X, Y, pos, _⟩ := h.signs (T.z t) 0
  unfold Fold.Gate Fold.radius
  rw [h.outer, h.outer, X, Y, pos, h.binary_eq]
  have size := g.size
  have speed : v ≍₀ g.v := by trop [g.traveler g.left, bin]
  obtain ⟨l, r⟩ := pad bin.1 bin.2 (y := T.y s t)
    (by utrop [g.y_change e.mem, g.traveler g.left])
  obtain ⟨w, p⟩ := g.opened e.mem (by trop [when0, size])
  refine ⟨by utrop [gap, e.outer], ?_, by utrop [e.outer_spin],
    by utrop [when0, w, speed, size], by utrop [when0, w, speed, size],
    by utrop [w, when0, g.binary e.mem, size], l, r, p⟩
  -- Still pointing outward.
  have d (x y p q : E) : inn x p - inn y q = inn x (p - q) + inn (x - y) q := by transfer; vector
  specialize d (T.X s t) (T.X s a) (T.w s t) (T.w s a)
  utrop [d, e.drift, e.outer, e.w, g.dep.radial, g.dep.rate, g.dep.groups.X_size,
    T.fast g.start.mem, size]

/-- Occupying the target. -/
lemma tag {t v u}
    (gap : T.P ≺⟦T.G⟧ g.r)
    (e : g.Early t) (when0 : t - a ≍₀ T.D² / g.v³)
    (speed : v ≤ un (T.y s a) ∧ un (T.y s a) ≤ 4 * v)
    (bin : u ≤ un (T.w s a) ∧ un (T.w s a) ≤ 4 * u) :
    f.Hit T.D T.P v u (T.z t) := by
  have size := g.size
  obtain ⟨l, hl, left, past⟩ := g.past (r := sqrt (g.r * T.P) / T.D)
    (by trop [size, gap]) (by trop [size]) (by trop [size])
  let δ := un (T.X s t) / (T.D * v)
  let r := t + δ
  have hv : 0 < v ∧ v ≍₀ g.v := by trop [speed, g.traveler g.left, size]
  have tr : t ≤ r := le_add_of_nonneg_right (by utrop [hv])
  have mid : g.Middle r := by
    refine ⟨e.start.trans tr, ?_⟩
    rw [← sub_add_sub_cancel r t a, show r - t = δ from add_sub_cancel_left ..]
    utrop [hv, e.outer, size, sub_nonneg.mpr e.start, when0]
  refine f.hit T.toUArc (hl.2.trans e.start) tr
    (Icc_subset_Icc hl.1 (g.sub mid.early.mem).2) ?_ ?_
  · intro x hx
    rcases le_total x a with xa | ax
    · refine g.hall h bin (past x ⟨hx.1, xa⟩).2 (slight ?_)
      rw [uIcc_of_ge xa]
      exact fun y hy => (past y ⟨hx.1.trans hy.1, hy.2⟩).2
    · have ex := mid.early.mono ⟨ax, hx.2⟩
      exact g.hall h bin ex.split (by trop [ex.w, size])
  · have clock : (r - t) * (T.D * v) = un (T.X s t) := by
      rw [show r - t = δ from add_sub_cancel_left ..]
      exact div_mul_cancel₀ _ (by trop [hv])
    unfold Fold.Ticket Fold.radius
    rw [clock, h.outer, h.outer, (h.signs _ _).2.2.2]
    exact ⟨g.gate h gap e when0 speed, by utrop [e.outer, size], by utrop [e.outer, size],
      by utrop [left, e.outer, size], by utrop [mid.target ⟨e.start, tr⟩]⟩

omit h

/-- A long-gap switch must pay at launch. -/
public lemma launch (fund : Fund g (fun _ => 1) (Fold.test m)) (gap : T.P ≺⟦T.G⟧ g.r) :
    ∃ v u, Fold.Scale T.G T.D T.P v u ∧ ∃ f e j, e ≼₀ 1 ∧
      Rich m e j (tax T.D v u) (Probe.uhit (std (Fold.test m f) T.D T.P v u) 0) := by
  obtain ⟨f, h⟩ := Fold.align (g.triple (by trop [gap]))
  have size := g.size
  have t0 := g.traveler g.left
  have wide : 1 ≺⟦T.G⟧ un (T.w s a) ∧ un (T.w s a) ≼₀ g.v :=
    by utrop [g.dep.rate, T.fast g.start.mem, T.w_bound s a]
  obtain ⟨v, u, t, x, vx, uy, early, dt, tiny, paid⟩ :=
    fund (un (T.y s a)) (un (T.w s a)) (by trop [t0, size]) (by trop [wide])
      (T.D² / g.v³) (by trop [size]) (by trop [size])
  have vp : 0 < v ∧ v ≍₀ g.v := by trop [vx, t0, size]
  rw [usim_one, one_zpow, mul_one] at paid
  refine ⟨v, u, by utrop <Fold.Scale> [size, vp, uy, wide], f, _, _, ?_, paid f 0 ?_⟩
  · rw [T.H_eq (g.sub early.mem)]
    exact T.bounded
  · rw [Fold.mem, fst_pair, snd_pair]
    exact ⟨g.tag h gap early dt vx uy, by trop [tiny, vp], by trop [tiny, vp]⟩

end Trail.Switch
end OAI.MathematicalPhysics.NewtonianGravity.One.Four
