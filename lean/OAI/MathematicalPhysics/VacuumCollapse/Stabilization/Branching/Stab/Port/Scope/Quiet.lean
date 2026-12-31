module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Sweep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Tape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Quiet Hamiltonians along swept data

When deformation is quiet at the remote samples, the rescaled low
interpolation may use *fixed* arcs up to rapid error. Indeed the
Hamiltonians themselves change only by rapid errors, and then so
do the Hamilton fields by interpolation.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra Cal SmoothBranching.Geometry SmoothBranching.Bichar Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Port.Beat SmoothBranching.Generic
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped _root_.ContDiff

variable {θ : Turf} {e : Env} {n : ℕ} {b : Scope e n}

/-! ## Rapid doublets -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : E} {u v : Hy E} {y : F} {r s : Hy F}

lemma near_rapid (h : Near (𝓝 x) v) (g : ‖u-v‖ ≺[poly] 1) : Near (𝓝 x) u :=
  h.trans_dist (near_zero_iff.mpr (by simp only [dist_eq_norm]; exact g.norm_gap_symm.strict))

structure Doublet (x : E) (u v : Hy E) : Prop where
  near : Near (𝓝 x) v
  gap : ‖u-v‖ ≺[poly] 1

namespace Doublet

lemma left (h : Doublet x u v) : Near (𝓝 x) u := near_rapid h.near h.gap

lemma same (h : Near (𝓝 x) v) : Doublet x v v := ⟨h, by simp; ugrow []⟩

lemma pair (a : Doublet x u v) (b : Doublet y r s) :
    Doublet (x,y) (u,r) (v,s) :=
  ⟨a.near.prodMk b.near, by
    change (max ‖u-v‖ ‖r-s‖) ≺[poly] 1
    rcases ev_or.mp (.of_forall (le_total ‖u-v‖ ‖r-s‖)) with h|h
    · exact (Budget.Bound.of_ev_eq (h.mono max_eq_right)).trans_strict b.gap
    · exact (Budget.Bound.of_ev_eq (h.mono max_eq_left)).trans_strict a.gap⟩

end Doublet

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma tc_gap {f : Hy (E → F)} {g}
    (h : TC 1 f g x) (nx : Near (𝓝 x) v) (d : ‖u-v‖ ≺[poly] 1) :
    ‖f u - f v‖ ≺[poly] 1 :=
  (lip_of_halo_jet (fun _ e => (h.jetAt (near_rapid nx e)).mono_budget poly.base_le) d).trans_strict d

lemma Doublet.post {g : E → F} (h : Doublet x u v) (cd : ContDiffAt ℝ ∞ g x) :
    Doublet (g x) (g u) (g v) :=
  ⟨h.near.map cd.continuousAt,tc_gap (tc (k := 1) cd) h.near h.gap⟩

end

lemma pi_bound {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    {β : Budget} {x : Hy (ι → E)} {A : Hy ℝ} (h : ∀ i, ‖x i‖ ≲[β] A) :
    ‖x‖ ≲[β] A := by
  suffices ∀ s : Finset ι, (∑ i ∈ s, ‖x i‖) ≲[β] A from
    .norm_of_le (.of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      Finset.single_le_sum (fun j _ => norm_nonneg (x j)) (Finset.mem_univ i))) (this _)
  classical
  intro s
  induction s using Finset.induction with
  | empty => simp; ugrow []
  | insert _ _ n ih => simp only [Finset.sum_insert n]; exact (h _).add ih

lemma tape_bound {a : ℕ} (ha : 1 ≤ a) {g : Hy Met} {x : Hy (V 4)} {A : Hy ℝ}
    (j : JetAt poly a A g x) : ‖tape a g x‖ ≲[poly] A := by
  have slice : JetAt poly a A (fun y => g (x + tx 0 y)) 0 := by
    have j' := JetAt.comp_add_left (@x) (x := tx 0 0) (by simpa using j)
    have c := tc (x := (0:V 3)) (k := a) ((contDiffAt_const (c := 0)).tx contDiffAt_id)
    exact ((c.jetAt (.const _)).mono_budget poly.base_le).comp_left j' (.const a)
  have l : ‖(tape a g x).1‖ ≲[poly] A := by
    refine pi_bound fun i => (JetAt.pds (k := 0) i.val.toList (slice.of_le (.of_forall ?_))).val
    simpa using Taylor.mem_through.mp i.property
  have r : ‖(tape a g x).2‖ ≲[poly] A :=
    (JetAt.pd (k := 0) 0 (j.of_le (.of_forall ha))).val
  exact .norm_of_le (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _)))) (l.add r)

lemma tape_close {a : ℕ} (ha : 1 ≤ a) {g k : Hy Met} {x : Hy (V 4)}
    (cg : Ev (ContDiffAt ℝ a g x)) (ck : Ev (ContDiffAt ℝ a k x))
    (h : jnorm a (g-k) x ≺[poly] 1) :
    ‖tape a g x - tape a k x‖ ≺[poly] 1 := by
  have d : Ev (ContDiffAt ℝ a (g-k) x) := (cg.and ck).mono fun p => p.1.sub p.2
  refine (Budget.Bound.norm_ev_eq ?_).trans_strict
    ((tape_bound ha ⟨d,.rfl⟩).trans_strict h)
  filter_upwards [d,ck] with i diff c
  rw [sub_eq_iff_eq_add,← Tape.tape_add ha diff c]; simp

def launchPoint {a} (y : (Slot a × ℝ) × Phase) : V 4 :=
  tx y.1.2 (y.1.1.X y.2.1)

lemma launch_cd {a} {y : (Slot a × ℝ) × Phase} : ContDiffAt ℝ ∞ launchPoint y :=
  contDiffAt_fst.snd.tx (Slot.cd_X contDiffAt_fst.fst contDiffAt_snd.fst)

def net {a} (y : Slot a × Slot a × Mat 4 4 × Phase) :=
  ham (pull y.2.2.1 (y.1.Xjet y.2.1 y.2.2.2.1)) y.2.2.2.2

lemma pull_slice {a} {s u : Slot a} {G} (x) (ok : s.OK) (hg : Sliced G) :
    Sliced (pull G (s.Xjet u x)) :=
  ok.sliced u (t := 0) (g := fun _ => G) hg

lemma net_cd {a} {s u : Slot a} {G l} (ok : s.OK) (ne : l.2 ≠ 0) (hg : Sliced G) :
    ContDiffAt ℝ ∞ net (s,u,G,l) :=
  via ((contDiffAt_snd.snd.fst.pull (Slot.cd_Xjet contDiffAt_fst contDiffAt_snd.fst
    contDiffAt_snd.snd.snd.fst)).prodMk contDiffAt_snd.snd.snd.snd)
    (cd_ham (pull_slice _ ok hg) ne)

def boost (r : Rates) (D t : ℝ) (l : Phase) : Phase :=
  ((r.dilPhase t l).1, D • (r.dilPhase t l).2)

def tab {a} (g : Met) (r : Rates) (s : ℝ → Slot a) (t : ℝ) (l : Phase) :=
  net (s t,Frame.field g r t (s t),g (launchPoint ((s t,t),l)),l)

lemma tab_boost {a} {D} (h : 0 ≤ D) (g : Met) (r) (s : ℝ → Slot a) (t l) :
    tab g r s t (boost r D t l) =
      D * (movingH g r s t l + l.2 ⬝ᵥ (r.speed * l.1)) := by
  simp only [tab,net,boost,movingH,comovingHam,sub_add_cancel,ham_smul _ _ h]
  rfl

lemma tab_shift {a} (ha : 2 ≤ a) [InstantAPI] {g : Met} {s : ℝ → Slot a} {t d}
    (hg : Function.Periodic g (tx d 0)) (hs : Function.Periodic s d)
    (good : Good g (t-d) (s (t-d))) (r l) :
    tab g r s t l = tab g r s (t-d) l := by
  have e : s t = s (t-d) := by simpa using hs (t-d)
  have sh : shift (-d) g = g := by
    funext x
    rw [shift, ← hg (x + tx (-d) 0),add_assoc,← tx_add]
    simp
  have pt : g (launchPoint ((s (t-d), t),l)) = g (launchPoint ((s (t-d), t-d),l)) := by
    simpa [launchPoint,← tx_add] using hg (launchPoint ((s (t-d),t-d),l))
  have vel := field_shift ha (P := -d) (t := t) good r
  rw [sh] at vel
  rw [tab,tab,e,pt,vel]
  rfl

variable [SiteCore] [Tracks] [Cusp.Engine]

structure Evening (b : Scope e n) (v : V n) (T r : ℝ) (z : Sky)
    (f : Hy (Film e.θ)) (p : Hy Param) : Prop extends Ripe b v T f where
  screen : Canvas b T r z
  near : Near (𝓝 0) p
  fixed : Ev (f.rates = b.τ.rates)
  slot_gap (t : Hy ℝ) : ‖f.s p t - b.slots t‖ ≺[poly] 1
  red_gap {t} {u : Hy ℝ} : Near (𝓝 t) u →
    jnorm e.θ.a (f.g p - b.g) ((b.slots u).pt u) ≺[poly] 1
  seal_gap {y : Hy Sky} : Near (𝓝 z) y → ∀ s : Hy ℝ, Ev (s ≤ r) →
    ‖f.g p (flow b.g s y).1 - b.g (flow b.g s y).1‖ ≺[poly] 1

namespace Evening

variable {v : V n} {T r : ℝ} {z : Sky} {f : Hy (Film e.θ)} {p : Hy Param}
    (h : Evening b v T r z f p)
include h

variable {t : ℝ} {u : Hy ℝ}

lemma slot_pair (nu : Near (𝓝 t) u) : Doublet (b.slots t) (f.s p u) (b.slots u) :=
  ⟨nu.map h.spire.frame.continuous.continuousAt,h.slot_gap u⟩

lemma pt_pair (nu : Near (𝓝 t) u) :
    Doublet ((b.slots t).pt t) ((f.s p u).pt u) ((b.slots u).pt u) :=
  ((h.slot_pair nu).pair (.same nu)).post (Slot.cd_pt contDiffAt_fst contDiffAt_snd)

lemma met {x} (hx : x ∈ room) : TC (level e.θ) (f.g p) b.g x :=
  ((tendsCAt_const h.near).prodMk tendsCAt_id).andThen (h.g hx)

lemma good (nu : Near (𝓝 t) u) :
    Ev (Good (f.g p) u (f.s p u)) := by
  have m := h.pod.hut.tip_room t
  have zone := continuousAt_snd (p := ((0:Param),(b.slots t).pt t)) |>.eventually
    (room_open.eventually_mem m)
  have plot := plotAt_of_symm (gi := fun i => (@f i).g) (g := fun _ => b.g) (h.g m)
    (by exact_mod_cast show 2 ≤ level _ by unfold level; omega)
    (h.pod.hut.regular m).sliced
    (zone.mono fun _ y => (h.pod.hut.regular y).sliced.isSymm)
    ((tendsto_fst.eventually h.symm |>.and (tendsto_snd.eventually zone)).mono
      (fun _ g => g.1 _ _ g.2))
  have r := (h.near.prodMk (h.pt_pair nu).left).index_pair.ev plot.eventually_regular
  have c := (h.met m).of_le (Nat.cast_le.mpr (show e.θ.a+2 ≤ _ by unfold level; omega))
  filter_upwards [r,(h.slot_pair nu).left.ev (h.pod.hut.slot_ok t).eventually,
    c.ev_contDiffAt (h.pt_pair nu).left (fun h => by
      have := WithTop.coe_eq_coe.mp h; exact ENat.natCast_ne_top _ this)]
    with i reg ok cd
  exact ⟨ok,reg,cd⟩

variable [InstantAPI]

lemma get_tape (nu : Near (𝓝 t) u) :
    Doublet (tape e.θ.a b.g ((b.slots t).pt t))
      (tape e.θ.a (f.g p) ((f.s p u).pt u)) (tape e.θ.a b.g ((b.slots u).pt u)) := by
  have a := h.pt_pair nu
  have m := h.pod.hut.tip_room t
  have d : TC 1 (tape e.θ.a (f.g p)) (tape e.θ.a b.g) ((b.slots t).pt t) :=
    ((tendsCAt_const h.near).prodMk tendsCAt_id).andThen
      (tendsCAt_tape (gi := fun i => (@f i).g) (g := fun _ => b.g) (n := 1) h.pod.hut.two ((h.g m).of_le
        (Nat.cast_le.mpr (show 1 + e.θ.a ≤ _ by unfold level; omega))))
  refine ⟨a.near.map d.contDiffAt.continuousAt,
    (tc_gap d a.near a.gap).norm_gap_trans
      (tape_close (one_le_two.trans h.pod.hut.two) ?_ ?_ (h.red_gap nu))⟩
  · exact ((h.met m).of_le (Nat.cast_le.mpr (by unfold level; omega))).ev_contDiffAt
      a.near (fun g => ENat.natCast_ne_top _ (WithTop.coe_eq_coe.mp g))
  · exact .of_forall ((h.pod.hut.align.good u).cd.of_le (Nat.cast_le.mpr (by omega)))

omit h [Tracks] [Cusp.Engine] [SiteCore] in
lemma factory_eq {a : ℕ} (ha : 2 ≤ a) {g : Met} {s : Slot a} (good : Good g t s) (r) :
    factory (tape a g (s.pt t),r,s) = Frame.field g r t s :=
  factory_tape ha good.ok good.reg.sliced (good.cd.of_le (Nat.cast_le.mpr (by omega))) r

lemma field_pair (nu : Near (𝓝 t) u) :
    Doublet (Frame.field b.g b.τ.rates t (b.slots t))
      (Frame.field (f.g p) b.τ.rates u (f.s p u))
      (Frame.field b.g b.τ.rates u (b.slots u)) := by
  have a := (h.get_tape nu).pair ((Doublet.same (.const b.τ.rates)).pair (h.slot_pair nu))
  have ok : tapeOK (tape e.θ.a b.g ((b.slots t).pt t)) := by
    rw [tapeOK,fake_tape]
    exact (h.pod.hut.align.good t).reg.sliced
  have g := a.post (cd_factory h.pod.hut.two ok _ (h.pod.hut.slot_ok _))
  have eq (t : ℝ) : factory (tape e.θ.a b.g ((b.slots t).pt t),b.τ.rates,b.slots t) =
      Frame.field b.g b.τ.rates t (b.slots t) :=
    factory_eq h.pod.hut.two (h.pod.hut.align.good t) _
  simp_rw [eq] at g
  refine ⟨g.near,(Budget.Bound.norm_ev_eq ?_).trans_strict g.gap⟩
  exact (h.good nu).mono fun good => by rw [factory_eq h.pod.hut.two good]

lemma tab_gap {l} (hx : launchPoint ((b.slots t,t),l) ∈ room) (ne : l.2 ≠ 0)
    (nu : Near (𝓝 t) u) {m : Hy Phase} (nm : Near (𝓝 l) m)
    (tiny : ‖f.g p (launchPoint ((b.slots u,u),m)) - b.g (launchPoint ((b.slots u,u),m))‖ ≺[poly] 1) :
    ‖tab (f.g p) b.τ.rates (f.s p) u m - tab b.g b.τ.rates b.slots u m‖ ≺[poly] 1 := by
  have a := h.slot_pair nu
  have x := ((a.pair (.same nu)).pair (.same nm)).post launch_cd
  have met := h.met hx
  have q := tc_gap (met.of_le (one_le_two.trans
    (by exact_mod_cast show 2 ≤ level _ by unfold level; omega))) x.near x.gap
  have g : Doublet _ _ _ := ⟨x.near.map met.contDiffAt.continuousAt,q.norm_gap_trans tiny⟩
  exact ((a.pair ((h.field_pair nu).pair (g.pair (.same nm)))).post
    (net_cd (h.pod.hut.slot_ok _) ne (h.pod.hut.regular hx).sliced)).gap

lemma tab_return {l} (hx : launchPoint ((b.slots t,t),l) ∈ room) (ne : l.2 ≠ 0)
    {k : Hy ℤ} (nu : Near (𝓝 t) (u-k*b.P)) {m : Hy Phase} (nm : Near (𝓝 l) m)
    (tiny : ‖f.g p (launchPoint ((b.slots u,u),m)) - b.g (launchPoint ((b.slots u,u),m))‖ ≺[poly] 1) :
    ‖tab (f.g p) b.τ.rates (f.s p) u m - tab b.g b.τ.rates b.slots u m‖ ≺[poly] 1 := by
  have base := h.pod.basis.1
  refine (Budget.Bound.norm_ev_eq ?_).trans_strict (h.tab_gap hx ne nu nm ?_)
  · filter_upwards [h.good nu, h.periodic] with i g d
    obtain ⟨a,b'⟩ := d p k
    rw [tab_shift h.pod.hut.two a b' g,tab_shift h.pod.hut.two
      (base k).1 (base k).2 (h.pod.hut.align.good _)]
  · refine (Budget.Bound.norm_ev_eq ?_).trans_strict tiny
    filter_upwards [h.periodic] with i d
    have x : launchPoint ((b.slots (u-k*b.P),u-k*b.P),m) + tx (k*b.P) 0 =
        launchPoint ((b.slots u,u),m) := by
      have eq : b.slots u = b.slots (u-k*b.P) := by simpa using (base k).2 (u-k*b.P)
      rw [eq]; simp [launchPoint,← tx_add]
    rw [← x,(d p k).1,(base k).1]

end Evening

omit [Tracks] [SiteCore] [Cusp.Engine] in
lemma boost_far {r : Rates} {a} (h : r.Valid a) {l : Phase} (ne : 0 < l.2 0)
    {m : Hy Phase} (nm : Near (𝓝 l) m) {t : Hy ℝ} (far : Near atBot t) :
    ∃ q : V 3, q ≠ 0 ∧ Near (𝓝 ((0,q):Phase)) (boost r (Real.exp (r.κ*t)) t m) := by
  let q (i : Fin 3) := if r.speed i = r.κ then l.2 i else 0
  refine ⟨q, fun z => ne.ne' (by simpa [q] using congrFun z 0), ?_⟩
  have d (x : ℝ) (hx : 0 < x) : Near (𝓝 0) (Real.exp (t*x)) :=
    Real.tendsto_exp_atBot.comp (far.tendsto.atBot_mul_const hx)
  unfold boost Rates.dilPhase
  apply Tendsto.prodMk_nhds
  · refine tendsto_pi_nhds.mpr fun i => ?_
    simpa using! (d _ (h.speed_pos i)).tendsto.mul (tendsto_pi_nhds.mp nm.fst i)
  · refine tendsto_pi_nhds.mpr fun i => ?_
    change Near (𝓝 (q i)) (Real.exp (r.κ*t)*((Real.exp (t*r.speed i))⁻¹*m.2 i))
    simp only [← mul_assoc,← Real.exp_neg,← Real.exp_add,mul_comm r.κ,← sub_eq_add_neg,← mul_sub]
    have s := tendsto_pi_nhds.mp nm.snd i
    have le : r.speed i ≤ r.κ := by
      rw [← h.κ_mul_weight]
      exact mul_le_of_le_one_right h.κ_pos.le (h.weight_le_one i)
    rcases le.eq_or_lt with e|lt
    · simpa [q,e]
    · simpa [q,lt.ne] using! (d _ (sub_pos.mpr lt)).tendsto.mul s

/-! ## Hamilton comparisons -/

def hamErr (b : Scope e n) (f : Film e.θ) (p : Param) (T u : ℝ) (l : Phase) :=
  f.H T p (u,l) - energy T b.g b.τ.rates b.slots (u,l)

omit [Tracks] [SiteCore] [Cusp.Engine] in
lemma ham_eq {T u : ℝ} (f : Film θ) (d p l) :
    f.H T p (u,l) = Real.exp (d*time T u) * f.kernel d T (u,(p,0),l) := by
  simp only [Film.H_price f d,Film.kernel,fold]
  split
  · simp [Film.price,neg_mul,← mul_assoc]
    left
    rw [mul_right_comm (Real.exp _),← Real.exp_add]
    simp
  · rw [mul_zero]

omit [Tracks] [SiteCore] [Cusp.Engine] in
lemma split_boost {d κ T : ℝ} (hd : 0 < d) {x u : Hy ℝ}
    (nu : Near (𝓝 0) u) (pos : Ev (0 < u))
    (small : x ≲ Real.exp (d*time T u))
    (tiny : (Real.exp (κ*time T u)*u^2)*x ≺[poly] 1) :
    x ≺[poly] 1 := by
  have far : Near atBot (time T u) :=
    tendsto_time.comp (tendsto_nhdsWithin_iff.mpr ⟨nu,pos⟩)
  obtain ⟨n,h⟩ := exists_nat_gt (κ / d)
  have m : (Real.exp (d*time T u))^n ≲ Real.exp (κ*time T u) := by
    refine .of_le (.of_forall (pow_nonneg (Real.exp_pos _).le _)) ?_
    filter_upwards [far.ev (eventually_le_atBot 0)] with i neg
    rw [← Real.exp_nat_mul, ← mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ((div_lt_iff₀ hd).mp h).le neg)
  have f := toll (T := T) hd nu pos
  intro big
  have z := (big.trans (poly.of_bound small)).pow n
  simp only [one_pow] at z
  apply tiny
  ugrow [f,pos,small,m,tiny,z,big]

lemma Canvas.where_at {T r : ℝ} {z : Sky} (h : Canvas b T r z) {u : ℝ}
    (hu : u ∈ Icc 0 (tick T (z.t+r))) (pos : 0 < u) (D : ℝ) :
    let t := time T u
    let q := boost b.τ.rates D t (b.loop T z u)
    let x := launchPoint ((b.slots t,t),q)
    t-z.t ≤ r ∧ x = (flow b.g (t-z.t) z).1 ∧ x ∈ room ∧ (D = 1 → q.2 ≠ 0) := by
  intro t
  have le := time_le pos hu.2
  have ht : t ≤ z.t := le.trans h.past
  have eq : b.loop T z u = pass b.g b.τ.rates b.slots z t := by
    simpa only [t,tick_time] using! h.arc.eq ht
  rw [eq]
  have pt := target_pass (z := z) (t := t) h.spire.motion 0
  change launchPoint ((b.slots t,t),boost b.τ.rates D t (pass b.g b.τ.rates b.slots z t)) = _
    at pt
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rw [flow,show z.t + (t-z.t) = t by ring]; exact pt
  · rw [pt]
    exact h.spire.pod.hut.radius (h.spire.pod.past_heart h.recv ht).1
  · rintro rfl
    rw [boost, one_smul]
    exact phase_ne (pass_ne h.spire.motion (recv_lives h.recv ht))

omit [Tracks] [Cusp.Engine] [SiteCore] in
lemma tab_err (f : Film e.θ) (rates : f.rates = b.τ.rates) {u D}
    (pos : 0 < u) (hn : 0 ≤ D) (p T l) :
    let t := time T u
    let q := boost b.τ.rates D t l
    (D*u^2)*b.hamErr f p T u l =
      tab (f.g p) b.τ.rates (f.s p) t q - tab b.g b.τ.rates b.slots t q := by
  simp only [hamErr,Film.H,energy,fold,ite_eq_left pos,rates,
    tab_boost hn,Function.uncurry,smul_eq_mul,← mul_sub,add_sub_add_right_eq_sub]
  rw [← mul_assoc,mul_assoc D,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ pos.ne'),mul_one]

namespace Evening

variable {v : V n} {T r : ℝ} {z : Sky} {f : Hy (Film e.θ)} {p : Hy Param}
    (h : Evening b v T r z f p)
include h

attribute [local irreducible] hamErr tab

variable {u₀ : ℝ} {u : Hy ℝ}

lemma small (mu : u₀ ∈ Icc 0 (tick T z.t)) (nu : Near (𝓝 u₀) u)
    {l : Hy Phase} (nl : Near (𝓝 (b.loop T z u₀)) l) :
    b.hamErr f p T u l ≲ Real.exp (b.dimRate * time T u) := by
  have tc := h.tcKernel h.screen.recv h.screen.lt mu
  have n := nu.prodMk ((h.near.prodMk (.const (0:ℝ))).prodMk nl)
  have a := real_cost (tc.near n)
  have d := real_cost (n.map tc.contDiffAt.continuousAt)
  unfold hamErr
  change (f.H T p (u,l) - (b.still v).H T p (u,l)) ≲ _
  simp only [ham_eq _ b.dimRate, ← mul_sub]
  exact (Bound.mul .rfl (a.sub d)).trans (by simp; exact .rfl)

variable {y : Hy Sky} (ny : Near (𝓝 z) y)
    (mu : u₀ ∈ Icc 0 (tick T (z.t+r))) (nu : Near (𝓝 u₀) u)
    (hu : Ev (u ∈ Icc 0 (tick T (y.t+r))))
include ny mu nu hu

variable [InstantAPI]

lemma err_at :
    b.hamErr f p T u (b.loop T y u) ≺[poly] 1 := by
  have m := Icc_subset_Icc_right (tick_le h.screen.past h.screen.lt) mu
  let l := b.loop T z u₀
  have nl := (ny.prodMk nu).map (h.screen.arc.path m).continuousAt
  change Near (𝓝 l) (b.loop T y u) at nl
  by_cases pos : Ev (0 < u)
  swap
  · have eq : Ev (b.hamErr f p T u (b.loop T y u) = 0) :=
      (ev_not.mpr pos).mono fun g => by simp [hamErr,Film.H,energy,fold,g]
    ugrow [eq]
  have charge {t} {l} (hx : launchPoint ((b.slots t,t),l) ∈ room) (ne : l.2 ≠ 0)
      {k : Hy ℤ} (nt : Near (𝓝 t) (time T u-k*b.P)) (D : Hy ℝ) (hd : Ev (0 ≤ D))
      (nm : Near (𝓝 l) (boost b.τ.rates D (time T u) (b.loop T y u))) :
      (D*u^2)*b.hamErr f p T u (b.loop T y u) ≺[poly] 1 := by
    refine (Budget.Bound.of_abs_le ?_).trans_strict (h.tab_return hx ne nt nm ?_)
    · filter_upwards [h.fixed,pos,hd] with i r p d
      rw [tab_err _ r p d,Real.norm_eq_abs,abs_abs]
    · have g := ((ny.ev h.screen.localize).and (hu.and pos)).mono fun k =>
        k.1.where_at k.2.1 k.2.2 D
      refine (Budget.Bound.norm_ev_eq ?_).trans_strict (h.seal_gap ny _ (g.mono fun k => k.1))
      exact g.mono fun k => by rw [k.2.1]
  rcases mu.1.eq_or_lt with eq|p₀
  · subst u₀
    have far : Near atBot (time T u) :=
      tendsto_time.comp (tendsto_nhdsWithin_iff.mpr ⟨nu,pos⟩)
    obtain ⟨k,t,_,_,nt⟩ := year_far h.pod.pos far
    obtain ⟨q,ne,nm⟩ := boost_far h.pod.hut.rates_valid
      ((h.spire.arc h.screen.recv h.screen.lt).2.1) nl far
    have tip : launchPoint ((b.slots t,t),(0,q)) ∈ room := by
      simpa only [launchPoint,Slot.pt] using h.pod.hut.tip_room t
    exact split_boost (dimRate_pos h.pod) nu pos (h.small m nu nl)
      (charge tip ne nt _ (.of_forall (Real.exp_pos _).le) nm)
  · obtain ⟨_,_,hx,ne⟩ := h.screen.where_at mu p₀ 1
    have nt := nu.map (cd_time (T := T) (k := 1) p₀.ne').continuousAt
    have g := charge hx (ne rfl) (k := 0) (by simpa using nt) 1 (.of_forall zero_le_one)
      (by simpa [boost] using (nt.prodMk nl).map (Bell.cd_phase (contDiffAt_const (c := b.τ.rates))
        contDiffAt_fst contDiffAt_snd).continuousAt)
    ugrow [g,real_rev nu p₀.ne']

lemma err {l : Hy Phase} (nl : Near (𝓝 (b.loop T z u₀)) l) :
    b.hamErr f p T u l ≺[poly] 1 := by
  let a := u₀ / tick T (z.t+r)
  let c : Hy ℝ := u / tick T (y.t+r)
  let w : Hy Sky := Sky.ofPhase y.t l
  let y' : Hy Sky := b.rewind T r c w
  have st := ny.map cd_t.continuousAt
  have pos := tick_pos h.screen.cut_lt
  have ha : a ∈ unitSeg := ⟨div_nonneg mu.1 pos.le,(div_le_one pos).mpr mu.2⟩
  have nt := (cd_tick (k := 1) h.screen.cut_lt).continuousAt.tendsto.comp
    (st.tendsto.add_const r)
  have nc : Near (𝓝 (a,b.slide T r a z)) (c,w) := by
    rw [slide,moment,show _ * a = u₀ from mul_div_cancel₀ _ pos.ne']
    exact (nu.tendsto.div nt pos.ne').prodMk_nhds
      ((st.prodMk nl).map (Sky.cd_ofPhase (k := 1)).continuous.continuousAt)
  have n : Near (𝓝 z) y' := h.screen.left ha ▸ nc.map (h.screen.rewind_cd ha).continuousAt
  refine (Budget.Bound.of_ev_eq ?_).trans_strict (h.err_at n mu nu hu)
  filter_upwards [nc.ev (h.screen.right ha), nt.eventually (lt_mem_nhds pos)] with i right hp
  have m : moment T r c y'.t = u := mul_div_cancel₀ _ hp.ne'
  have eq : b.loop T y' u = l := by
    rw [← m,← slide_phase]
    exact (congrArg Sky.phase right).trans (Sky.phase_ofPhase ..)
  rw [eq]

end Evening

section
omit [Tracks] [Cusp.Engine] [SiteCore]
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    {x : E} {f g : Hy (E → F)} {y : Hy E}

lemma rapid_interp {j k : ℕ}
    (h : ∀ z : Hy E, Near (𝓝 x) z → ‖f z‖ ≺[poly] 1 ∧ JetAt poly k 1 f z)
    (lt : j < k) (ny : Near (𝓝 x) y) :
    jnorm j f y ≺[poly] 1 := by
  have hy : Ev (y ∈ Metric.ball y K⁻¹) := .of_forall (Metric.mem_ball_self (inv_pos.mpr K_pos))
  have le : 1 ≲[poly] K⁻¹ := by ugrow [K_poly,(Ev.of_forall K_pos)]
  have near (z : Hy E) (hz : Ev (z ∈ Metric.ball y K⁻¹)) : Near (𝓝 x) z :=
    ny.trans_dist (near_zero_iff.mpr <| (Bound.of_le (.of_forall dist_nonneg)
      (hz.mono fun g => dist_comm z y ▸ g.le)).trans_strict huge_inv)
  rcases ((InterpCone.of_ball hy).scale le).jnorm_little (.const k)
      (fun z hz => (h z (near z hz)).1.little)
      (fun z hz => (h z (near z hz)).2) (.of_forall lt) with a|a
  · ugrow [a]
  exact a

lemma deriv_pair {g₀ : E → F}
    (a : TC order f g₀ x) (b : TC order g g₀ x) (ny : Near (𝓝 x) y)
    (gap : ∀ z : Hy E, Near (𝓝 x) z → ‖f z - g z‖ ≺[poly] 1) :
    Doublet (fderiv ℝ g₀ x) (fderiv ℝ f y) (fderiv ℝ g y) := by
  refine ⟨(b.fderiv_right (m := 1) (by decide)).near ny,?_⟩
  have i : jnorm 1 (f-g) y ≺[poly] 1 :=
    rapid_interp (fun z nz => ⟨gap z nz, ((a.sub b).jetAt nz).mono_budget poly.base_le⟩)
      (by decide) ny
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans_strict i
  filter_upwards [a.ev_contDiffAt ny (by decide),b.ev_contDiffAt ny (by decide)] with i d e
  rw [← fderiv_sub (d.differentiableAt (by decide)) (e.differentiableAt (by decide))]
  exact (norm_le_jnorm 0 _ _).trans jnorm_fderiv_le

lemma vec_cd {q} : ContDiffAt ℝ ∞ hamVec q :=
  (contDiffAt_pi.mpr (fun _ => contDiffAt_id.clm_apply contDiffAt_const)).prodMk
    (contDiffAt_pi.mpr fun _ => (contDiffAt_id.clm_apply contDiffAt_const).neg)

end

abbrev baseH (b : Scope e n) (T : ℝ) :=
  energy T b.g b.τ.rates b.τ.frame

namespace Evening

variable {v : V n} {T r : ℝ} {z : Sky} {f : Hy (Film e.θ)} {p : Hy Param}
    (h : Evening b v T r z f p)
include h
variable {u₀ : ℝ} {u : Hy ℝ}
variable {y : Hy Sky} (ny : Near (𝓝 z) y)
    (mu : u₀ ∈ Icc 0 (tick T (z.t+r))) (nu : Near (𝓝 u₀) u)
    (hu : Ev (u ∈ Icc 0 (tick T (y.t+r))))
include ny mu nu hu

lemma X_gap [InstantAPI] {l : Hy Phase} (nl : Near (𝓝 (b.loop T z u₀)) l) :
    ‖X (f.H T p) (u,l) - X (b.baseH T) (u,l)‖ ≺[poly] 1 := by
  have tc := h.tcH h.screen.recv h.screen.lt
    (Icc_subset_Icc_right (tick_le h.screen.past h.screen.lt) mu)
  have g := (tendsCAt_const h.near).prodMk ((tendsCAt_const nu).prodMk
    (tendsCAt_id (x := b.loop T z u₀) (n := order)))
  have d := deriv_pair (g.andThen tc) (g.andThen tc.contDiffAt.tendsCAt) nl
    (fun _ nw => (Budget.Bound.of_abs_le (.of_forall (by
      intro; simp [hamErr]; exact le_rfl))).trans_strict (h.err ny mu nu hu nw))
  exact (d.post vec_cd).gap

end Evening

omit [Tracks] [Cusp.Engine] [SiteCore] in
lemma error_gronwall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g e : Hy (ℝ → E)} {s t : Hy ℝ} {d : ℝ}
    (len : Near (𝓝 d) (t-s)) (start : ‖f s‖ ≺[poly] 1)
    (h : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) →
      Ev (HasDerivAt f (g u + e u) u) ∧ ‖g u‖ ≲ ‖f u‖ ∧ ‖e u‖ ≺[poly] 1) :
    ‖f t‖ ≺[poly] 1 := by
  have a : Ev (∀ u ∈ uIcc s t, HasDerivAt f (g u + e u) u) :=
    ev_forall.mpr fun u => ev_imp.mpr fun m => (h u m).1
  obtain ⟨C,p,i⟩ := uniformizeBound (fun u => u ∈ uIcc s t) (fun u => ‖g u‖) (fun u => ‖f u‖)
    (fun u m => (h u m).2.1)
  obtain ⟨D,b,_,j⟩ := poly.uniform_little (p := fun u => u ∈ uIcc s t)
    (f := fun u => ‖e u‖) (g := fun _ => 1) (fun u m => (h u m).2.2.little)
  have m : Ev (‖f t‖ ≤ gronwallBound ‖f s‖ C D |t-s|) := by
    filter_upwards [a,i,j] with k d m n
    exact norm_le_gronwall (fun u e => (d u e).hasDerivWithinAt) le_rfl
      (fun u e => (norm_add_le ..).trans (add_le_add (by simpa using m u e)
        (by simpa using n u e)))
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) m).trans_strict ?_
  simp_rw [gronwallBound_of_K_ne_0 p.ne']
  ugrow [start,b,real_cost ((len.tendsto.abs.const_mul C).rexp)]

namespace Evening

variable {v : V n} {T r : ℝ} {z : Sky} {f : Hy (Film e.θ)} {p : Hy Param}
    (h : Evening b v T r z f p)
include h

variable {y : Hy Sky} (ny : Near (𝓝 z) y)
include ny

lemma cut_near : Near (𝓝 (flow b.g r z)) (flow b.g r y) :=
  ny.map h.screen.cut_cd.continuousAt

lemma start_close :
    ‖start f.rates (f.s p) (flow b.g r y) -
      start b.τ.rates b.slots (flow b.g r y)‖ ≺[poly] 1 := by
  have a := h.cut_near ny
  have b' := (Doublet.same (.const b.τ.rates)).pair
    ((h.slot_pair (a.map cd_t.continuousAt)).pair (.same a))
  have c := b'.post (head_cd (h.pod.hut.slot_ok _))
  refine (Budget.Bound.norm_ev_eq ?_).trans_strict c.gap
  filter_upwards [h.fixed] with i e
  rw [e]; rfl

lemma end_tick : Near (𝓝 (tick T (z.t+r))) (tick T (y.t+r)) :=
  (h.cut_near ny).map (h.spire.arc h.screen.cut h.screen.cut_lt).1.cd_tick.continuousAt

lemma walk_deriv {u : Hy ℝ} (mu : Ev (u ∈ Icc 0 (tick T (y.t+r)))) :
    Ev (HasDerivAt (f.walk T p (flow b.g r y))
      (X (f.H T p) (u,f.walk T p (flow b.g r y) u)) u) := by
  obtain ⟨_,m,nu⟩ := Spire.unit_near (h.end_tick ny) mu
  have l := h.tc_start.near (h.near.prodMk (h.cut_near ny))
  exact ((h.tc_travel h.screen.cut h.screen.cut_lt m).2
    (h.near.prodMk ((h.end_tick ny).prodMk (l.prodMk nu)))).mono
    (fun q => (odeC_good _).hasDerivAt q)

lemma start_err :
    ‖f.walk T p (flow b.g r y) (tick T (y.t+r)) - b.loop T y (tick T (y.t+r))‖ ≺[poly] 1 := by
  refine (Budget.Bound.norm_ev_eq ?_).trans_strict (h.start_close ny)
  filter_upwards [ny.ev h.screen.localize] with i s
  rw [← s.sameLoop (right_mem_Icc.mpr (tick_pos s.cut_lt).le)]
  rw [show y.t+r = (flow b.g r y).t from rfl]
  simp only [Film.walk,loop,orbit,Evolution.flow_self]
  rfl

omit h ny [Tracks] [SiteCore] [Cusp.Engine] in
lemma lip_tc {F : Hy (Phase → Phase)} {G x} (c : TC 1 F G x)
    {u v : Hy Phase} (a : Near (𝓝 x) u) (b : Near (𝓝 x) v) :
    ‖F u - F v‖ ≲ ‖u-v‖ := by
  refine Budget.bound_base.mp (lip_of_halo_jet
    (fun w e => c.jetAt (b.trans_dist (near_zero_iff.mpr ?_))) ?_)
  · simp only [dist_eq_norm]
    exact e.norm_gap_symm.strict
  · exact Budget.strict_base.mpr (near_zero_iff.mp (by simpa using! (a.tendsto.sub b).norm))

lemma walk_err [InstantAPI] {u : Hy ℝ} (mu : Ev (u ∈ Icc 0 (tick T (y.t+r)))) :
    ‖f.walk T p (flow b.g r y) u - b.loop T y u‖ ≺[poly] 1 := by
  let A : Hy (ℝ → Phase) := f.walk T p (flow b.g r y)
  let B : Hy (ℝ → Phase) := b.loop T y
  obtain ⟨_,_,nu⟩ := Spire.unit_near (h.end_tick ny) mu
  refine error_gronwall (f := A - B)
    (g := fun t => X (f.H T p) (t,A t) - X (f.H T p) (t,B t))
    (e := fun t => X (f.H T p) (t,B t) - X (b.baseH T) (t,B t))
    (nu.tendsto.sub (h.end_tick ny)) (h.start_err ny) ?_
  intro t mt
  have m : Ev (t ∈ Icc 0 (tick T (y.t+r))) := by
    filter_upwards [mt,mu] with i a b
    rw [uIcc_of_ge b.2] at a
    exact ⟨b.1.trans a.1,a.2⟩
  obtain ⟨t₀,m₀,n⟩ := Spire.unit_near (h.end_tick ny) m
  have l := Icc_subset_Icc_right (tick_le h.screen.past h.screen.lt) m₀
  have c := tc_X (h.tcH h.screen.recv h.screen.lt l)
  have nb := (ny.prodMk n).map (h.screen.arc.path l).continuousAt
  refine ⟨?_, lip_tc (((tendsCAt_const h.near).prodMk
    ((tendsCAt_const n).prodMk tendsCAt_id)).andThen (c.of_le (by decide))) ?_ nb,
    h.X_gap ny m₀ n m nb⟩
  · filter_upwards [m,ny.ev h.screen.localize,h.walk_deriv ny m] with i m s a
    rw [sub_add_sub_cancel]
    exact a.sub ((odeC_good _).hasDerivAt (s.arc.seg
      (Icc_subset_Icc_right (tick_le s.past s.lt) m)))
  · rw [← h.screen.sameLoop m₀]
    have a := (h.tc_walk h.screen.cut h.screen.cut_lt m₀).near
      ((h.near.prodMk (h.cut_near ny)).prodMk n)
    exact a

end Evening

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
