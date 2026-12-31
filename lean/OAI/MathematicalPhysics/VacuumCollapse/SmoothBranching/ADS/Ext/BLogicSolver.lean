module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Linear
public import Mathlib.Tactic.ScopedNS

/-!
# Proof of WKB solver theorem

See `API` and ADS bchirp.

We use **simultaneous** Picard iteration of all axes and all positive
degrees. At the same time the iteration is triangular: in a fixed degree
the nonlinearity doesn't see the change in that degree except through
its linearization at the background; this is because it must spend the
whole degree to see the change. Moreover the linearization preserves axes.
Thus an axis-by-axis linearized contraction rate is enough, despite the
very many different scales in the application.

We prove the estimates for the iterates, not just the fixed point, including
a quantitative convergence rate. This is convenient also for rendering
(realizing the construction by concrete formulas at each zoom).

The grammar checks needn't see the convergence proof. One can qualify
all the iterates directly by the raw projected update. In fact the through
waves are grammatical right from the first iterate and the grammar is
closed under the limits taken here.

No recovery or pitch specifics are used here; we assume exactly the checks
of the API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc Filter

/-! ## Single-coefficient contraction estimate -/

namespace Raw.Ops

variable [Zoom] {Θ : Type}

/-- WKB update at one coefficient of one axis. -/
def cell (o : Ops Θ) (s Y A : Profile Θ) := s + o.C Y - o.T A

variable {o : Ops Θ} {z : Zone Θ} {s Y A s' Y' A' : Profile Θ}

theorem IsLinear.cell_sub (l : o.IsLinear z)
    (h : z.saneY Y) (h' : z.saneY Y') (k : z.saneF A) (k' : z.saneF A') :
    o.cell (s - s') (Y - Y') (A - A') = o.cell s Y A - o.cell s' Y' A' := by
  simp only [cell, l.C_sub h h', l.T_sub k k']
  abel

namespace ContractsAt

variable {Λ : KC} {g : MF} {P wt : ℝ → Profile Θ → Prop} {c gain p q : ℝ}

variable (m : o.ContractsAt z Λ c gain P wt)
include m

theorem cell_of (hg : z.gw g) (h : z.saneY Y) (k : z.saneF A)
    (hp : wt p Y) (le : q ≤ p + gain) (hs : wt q s)
    (hA : wt q (o.T (A - lin Λ g Y))) :
    wt q (o.cell s Y A) := by
  rw [m.linear.T_sub k (m.sane hg h)] at hA
  have hc := m.add hs (m.sub (m.mono (m.contract hg h hp) le) hA)
  rw [sub_sub_sub_cancel_right, ← add_sub_assoc] at hc
  exact hc

theorem cell (hg : z.gw g) (h : z.saneY Y) (k : z.saneF A)
    (hp : wt p Y) (le : q ≤ p + gain) (hs : wt q s)
    (hA : P (q+c) (A - lin Λ g Y)) :
    wt q (o.cell s Y A) :=
  m.cell_of hg h k hp le hs (m.T (m.linear.subF k (m.sane hg h)) hA)

theorem cell_sub (hg : z.gw g) (h : z.saneY Y) (h' : z.saneY Y') (k : z.saneF A) (k' : z.saneF A')
    (hp : wt p (Y - Y')) (le : q ≤ p + gain) (hs : wt q (s - s'))
    (hA : P (q+c) (A - A' - lin Λ g (Y - Y'))) :
    wt q (o.cell s Y A - o.cell s' Y' A') := by
  rw [← m.linear.cell_sub h h' k k']
  exact m.cell hg (m.linear.subY h h') (m.linear.subF k k') hp le hs hA

end ContractsAt

/-- No kernel at one coefficient. -/
theorem Contracts.cell_eq {wt : ℝ → Profile Θ → Prop} {Λ : KC} {g : MF} {c gain p : ℝ}
    (m : o.Contracts z Λ c gain wt)
    (hg : z.gw g) (h : z.saneY Y) (h' : z.saneY Y') (k : z.saneF A) (k' : z.saneF A')
    (hp : Price p (Y - Y'))
    (fp : Y = o.cell s Y A) (fp' : Y' = o.cell s Y' A')
    (e : A - A' = lin Λ g (Y - Y')) :
    Y = Y' := by
  have grow (j : ℕ) : wt (p-c + j*gain) (Y - Y') := by
    induction j with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact m.of_pay (by rwa [sub_add_cancel])
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, fp, fp']
      apply m.cell_sub hg h h' k k' ih le_rfl
      · rw [sub_self]
        exact m.of_pay Price.zero
      · rw [e, sub_self]
        exact Price.zero
  refine eq_of_price fun q => ?_
  obtain ⟨j,hj⟩ := exists_nat_gt ((q - (p-c))/gain)
  exact (m.pay (grow j)).mono (by linarith only [(div_lt_iff₀ m.gain_pos).mp hj])

end Raw.Ops

namespace Logic

open Clocks

variable [Zoom] {α : Type} {ι : α → Type} {σ β : Type}
variable [Finite σ] [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]
variable {F : Frame σ β ι} {L : β → Loom ι} {g g' : β → Meter σ ι}
variable {s y s' y' : β → Threads σ ι}
variable {t : Tariff σ} {n : MI σ} {b : β}

/-! ## A single simultaneous step. -/

namespace Ready

variable (h : Ready F L g s) (hy : ThreadOK F y)
include h

theorem ok_dens (hn : n ∈ F.D) (hy : ThreadOK F y) :
    OK F.G n (fun b => dens (L b).Λ (stitch (g b) (y b)) n) :=
  h.works.master.ok_dens (fun b => (L b).Λ) h.works.lambda
    (h.works.fits_stitch h.ground hy) hn

theorem ok_quad (hn : n ∈ F.D) (hy : ThreadOK F y) :
    OK F.G n (fun b => quad (L b).Λ (stitch (g b) (y b)) n) :=
  h.works.master.ok_quad (fun b => (L b).Λ) h.works.lambda
    (h.works.fits_stitch h.ground hy) hn

include hy

theorem sane_dens (hn : n ∈ F.D) (b a) :
    (F.zone b a).saneF (proj a (dens (L b).Λ (stitch (g b) (y b)) n)) :=
  h.works.sane_proj hn (h.ok_dens hn hy) b a

variable [RawTheory]

theorem yok_turn (hn : n ∈ F.D) (a) :
    YOK F n a (fun b => (L b).turn (g b) (s b) (y b) a n) := by
  have e (b) := h.raw_turn_id hy hn b a
  rw [funext e]
  simp only [Loom.rawTurn_apply]
  exact h.works.yok_sub hn
    (h.works.yok_add hn (h.seed_ok.yok hn a) (h.works.C hn (hy.yok hn a)))
    (h.works.T_proj hn (h.ok_dens hn hy) a)

theorem turn_cell (hn : n ∈ F.D) (b a) :
    (L b).turn (g b) (s b) (y b) a n =
      ((L b).ops a).cell (s b a n) (y b a n) (proj a (dens (L b).Λ (stitch (g b) (y b)) n)) := by
  rw [h.raw_turn_id hy hn, Loom.rawTurn_apply]
  rfl

variable (hf : Funds F b t (g b) (s b)) (hy0 : Weighed F b t 0 (y b))
include hf hy0

omit [Finite σ] in
theorem ready_lit : Lit t F.w (stitch (g b) (y b)) :=
  h.works.lit_stitch h.ground hy hf.sub hf.paid hy0

variable [ArcTheory]

theorem turn_weight : Weighed F b t 0 ((L b).turn (g b) (s b) (y b)) := by
  intro n hn h0 a
  have hm := hf.sub hn
  rw [h.turn_cell hy hm]
  apply (h.works.contracts b a).cell (h.ground.gw b a) ((hy.yok hm a).sane b)
    (h.sane_dens hy hm b a) (hy0 hn h0 a) (le_add_of_nonneg_right h.works.gain_pos.le)
    (hf.weighed hn h0 a)
  rw [h.works.proj_id h.ground hy hm, add_sub_cancel_right]
  have price := (h.ready_lit hy hf hy0).quad_paid hf.valid.modest (h.works.lambda_price b) hn h0
  refine ((h.works.master.ok_uniform hm (h.ok_quad hm hy) b).proj_price price a).mono ?_
  linarith only [hf.valid.bound, hf.valid.width]

end Ready

variable [RawTheory]

namespace Ready

variable {d q : ℝ}
variable (h : Ready F L g s) (h' : Ready F L g' s')
variable (hy : ThreadOK F y) (hy' : ThreadOK F y')
variable (hf : Funds F b t (g b) (s b)) (hf' : Funds F b t (g' b) (s' b))
variable (hd : Price (d + 1000*F.w) (g b 0 - g' b 0)) (hg : Paid t d (g b - g' b))

include h h' hf hf' hd hg

omit [Finite σ] in
theorem pair_lit : Lit.Pair t F.w d (g b) (g' b) where
  left := h.works.lit h.ground hf.sub hf.paid
  right := h'.works.lit h'.ground hf'.sub hf'.paid
  head := hd.mono (by linarith only [hf.valid.width])
  paid := hg

variable (hy0 : Weighed F b t 0 (y b)) (hy0' : Weighed F b t 0 (y' b))
variable (hyy : Weighed F b t d (y b - y' b))
include hy hy' hy0 hy0' hyy

omit [Finite σ] in
theorem pair_stitch : Lit.Pair t F.w d (stitch (g b) (y b)) (stitch (g' b) (y' b)) where
  left := h.ready_lit hy hf hy0
  right := h'.ready_lit hy' hf' hy0'
  head := by
    rw [hy.stitch_zero, hy'.stitch_zero]
    exact (h.pair_lit h' hf hf' hd hg).head
  paid := hg.stitch_sub (h.works.paid hyy)

variable [ArcTheory]

omit [Finite σ] hf hg hy hy0 hyy in
private theorem change_base (hn : n ∈ t.D) (h0 : n ≠ 0) (a) :
    Price (t.p n + d + 500*F.w)
      (Raw.lin (L b).Λ (freeze (g b 0) 0) (y' b a n) -
        Raw.lin (L b).Λ (freeze (g' b 0) 0) (y' b a n)) := by
  have hu := h.works
  have hz := hu.down.zero
  have hlin := lin_pair (d := d + 1000*F.w) hu.width_pos.le (hu.lambda_price b)
    ((h.ground.uniform hu hz b).freeze 0) ((h'.ground.uniform hu hz b).freeze 0)
    (fun x => h.ground.star b (0,x)) (fun x => h'.ground.star b (0,x))
    ?_
    (hy'.uniform hu (hf'.sub hn) b a) (hy'.uniform hu (hf'.sub hn) b a)
    (PairPay.refl ((hu.paid hy0' a).price hn h0))
  · exact hlin.diff.mono (by linarith only [hu.width_pos])
  · apply Price.mono _ (show _ ≤ d+1000*F.w by linarith only [hu.width_pos])
    exact fun x => hd (0,x)

/-- WKB contraction estimate including perturbations of the data. -/
theorem turn_lip (hs : Weighed F b t q (s b - s' b)) (hq : q ≤ d + F.gain) :
    Weighed F b t q ((L b).turn (g b) (s b) (y b) - (L b).turn (g' b) (s' b) (y' b)) := by
  intro n hn h0 a
  have hm := hf.sub hn
  rw [Pi.sub_apply, Series.sub_apply, h.turn_cell hy hm, h'.turn_cell hy' hm]
  apply (h.works.contracts b a).cell_sub (h.ground.gw b a)
    ((hy.yok hm a).sane b) ((hy'.yok hm a).sane b)
    (h.sane_dens hy hm b a) (h'.sane_dens hy' hm b a)
    (hyy hn h0 a) (by linarith only [hq]) (hs hn h0 a)
  rw [h.works.proj_id h.ground hy hm, h.works.proj_id h'.ground hy' hm,
    (hy.uniform h.works hm b a).lin_sub (hy'.uniform h.works hm b a),
    add_sub_add_comm, add_sub_assoc, sub_sub_sub_cancel_left, ← proj_sub]
  apply Price.add
  · have hc := h.pair_stitch h' hy hy' hf hf' hd hg hy0 hy0' hyy
    have price := (hc.quad hf.valid.modest (h.works.lambda_price b)).diff hn h0
    apply UniformZ.proj_price
      ((h.works.master.ok_uniform hm (h.ok_quad hm hy) b).sub
        (h.works.master.ok_uniform hm (h'.ok_quad hm hy') b))
    exact price.mono (by linarith only [hq, hf.valid.width, hf.valid.bound, h.works.gain_le])
  · exact (h.change_base h' hy' hf' hd hy0' hn h0 a).mono
      (by linarith only [hq, hf.valid.width, h.works.gain_le])

end Ready

variable [ArcTheory]

/-! ## Iteration and convergence -/

namespace Ready

variable (h : Ready F L g s)
include h

theorem turn_ok (hy : ThreadOK F y) :
    ThreadOK F (fun b => (L b).turn (g b) (s b) (y b)) where
  zero _ _ := Loom.turn_zero ..
  yok hn := h.yok_turn hy hn
  bounded {n} hn := by
    by_cases h0 : n = 0
    · subst n
      simp only [Loom.turn_zero]
      exact ⟨0, fun _ _ => Price.zero⟩
    have hs : Set.Iic n ⊆ F.D := fun _ hm => h.works.down.mem hn hm
    obtain ⟨c,hf,hw⟩ := ((h.eventually_funded (MI.down_le n) hs (through_finite n) le_rfl).and
      (hy.eventually_weighed h.works hs (through_finite n) (10000*F.w) 0)).exists
    exact ⟨_, fun b a => (h.works.paid (h.turn_weight hy (hf b) (hw b)) a).price (le_refl n) h0⟩

theorem steps_ok (k) : ThreadOK F (fun b => (L b).trial (g b) (s b) k) := by
  induction k with
  | zero => simp only [Loom.trial_zero]; exact h.works.thread_zero
  | succ k ih => simp only [Loom.trial_succ]; exact h.turn_ok ih

section

variable (hf : Funds F b t (g b) (s b))
include hf

theorem trial_weight (k) : Weighed F b t 0 ((L b).trial (g b) (s b) k) := by
  induction k with
  | zero => rw [Loom.trial_zero]; exact h.works.weighed_zero
  | succ k ih => rw [Loom.trial_succ]; exact h.turn_weight (h.steps_ok _) hf ih

theorem turn_contract {d} (hy : ThreadOK F y) (hy' : ThreadOK F y')
    (hw : Weighed F b t 0 (y b)) (hw' : Weighed F b t 0 (y' b))
    (hyy : Weighed F b t d (y b - y' b)) :
    Weighed F b t (d + F.gain)
      ((L b).turn (g b) (s b) (y b) - (L b).turn (g b) (s b) (y' b)) :=
  h.turn_lip h hy hy' hf hf (by rw [sub_self]; exact Price.zero)
    (by rw [sub_self]; exact Paid.zero) hw hw' hyy
    (by rw [sub_self]; exact h.works.weighed_zero) le_rfl

theorem trial_diff {k i j : ℕ} (hi : k ≤ i) (hj : k ≤ j) :
    Weighed F b t (k*F.gain)
      ((L b).trial (g b) (s b) i - (L b).trial (g b) (s b) j) := by
  induction k generalizing i j with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact h.works.weighed_sub (h.trial_weight hf _) (h.trial_weight hf _)
  | succ k ih =>
    cases i; · omega
    cases j; · omega
    rw [Loom.trial_succ, Loom.trial_succ, Nat.cast_succ, add_mul, one_mul]
    exact h.turn_contract hf (h.steps_ok _) (h.steps_ok _)
      (h.trial_weight hf _) (h.trial_weight hf _) (ih (by omega) (by omega))

end

theorem trial_limit (hn : n ∈ F.D) (a) :
    Convs (fun k b => (L b).trial (g b) (s b) k a n)
      (fun b => (L b).solve (g b) (s b) a n) := by
  have hc : PriceCauchy (fun k b => (L b).trial (g b) (s b) k a n) := by
    intro p
    obtain ⟨t,ht,hf⟩ := h.exists_funds hn
    obtain ⟨k,hk⟩ := exists_nat_gt ((p-t.p n)/F.gain)
    refine ⟨k, fun i hi j hj b => ?_⟩
    by_cases h0 : n = 0
    · subst n
      simp only [Pi.sub_apply]
      rw [(h.steps_ok i).zero, (h.steps_ok j).zero, sub_self]
      exact Price.zero
    exact ((h.works.paid (h.trial_diff (hf b) hi hj) a) ht h0).mono
      (by linarith only [(div_lt_iff₀ h.works.gain_pos).mp hk])
  obtain ⟨v,hv⟩ := hc.complete
  have e : v = fun b => (L b).solve (g b) (s b) a n := by
    funext b
    rw [Loom.solve_apply]
    have hb : Convs (fun k => (L b).trial (g b) (s b) k a n) (v b) :=
      fun p => (hv p).mono (fun _ hk => hk b)
    exact hb.uniq (Loom.convs_profileLimit ⟨_,hb⟩)
  rwa [← e]

theorem trial_point (hn : n ∈ F.D) (b a) :
    Convs (fun k => (L b).trial (g b) (s b) k a n)
      ((L b).solve (g b) (s b) a n) :=
  fun p => (h.trial_limit hn a p).mono fun _ hk => hk b

theorem winner_ok : ThreadOK F (fun b => (L b).solve (g b) (s b)) :=
  h.works.thread_lim h.steps_ok fun _ hn => h.trial_limit hn

section

variable (hf : Funds F b t (g b) (s b))
include hf

theorem winner_weight : Weighed F b t 0 ((L b).solve (g b) (s b)) :=
  h.works.weighed_lim (.of_forall (h.trial_weight hf))
    fun _ hn => h.trial_point (hf.sub hn) b

theorem winner_diff (k : ℕ) :
    Weighed F b t (k*F.gain)
      ((L b).solve (g b) (s b) - (L b).trial (g b) (s b) k) := by
  apply h.works.weighed_lim
    ((eventually_ge_atTop k).mono (fun _ hi => h.trial_diff hf hi le_rfl))
  intro n hn a p
  filter_upwards [h.trial_point (hf.sub hn) b a p] with i hi
  simpa only [Pi.sub_apply, Series.sub_apply, sub_sub_sub_cancel_right] using hi

end

theorem winner_fp (hn : n ∈ F.D) (b a) :
    (L b).solve (g b) (s b) a n =
      (L b).turn (g b) (s b) ((L b).solve (g b) (s b)) a n := by
  by_cases h0 : n = 0
  · subst n
    rw [Loom.turn_zero]
    exact h.winner_ok.zero b a
  obtain ⟨t,ht,hf⟩ := h.exists_funds hn
  refine eq_of_price fun p => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt ((p-t.p n-F.gain)/F.gain)
  have hu := h.turn_contract (hf b) h.winner_ok (h.steps_ok k)
    (h.winner_weight (hf b)) (h.trial_weight (hf b) k) (h.winner_diff (hf b) k)
  rw [← Loom.trial_succ] at hu
  have hv := h.winner_diff (hf b) (k+1)
  rw [Nat.cast_succ, add_mul, one_mul] at hv
  exact (h.works.paid
    (h.works.weighed_sub_trans hv (h.works.weighed_sub_symm hu)) a ht h0).mono
    (by linarith only [(div_lt_iff₀ h.works.gain_pos).mp hk])

/-- Local uniqueness through a given degree. Notice the rival isn't even
required to be grammatical. -/
theorem winner_unique (hn : n ∈ F.D) (b) (u : Threads σ ι)
    (hsane : ∀ m ≤ n, ∀ a, (F.zone b a).saneY (u a m))
    (hreg : ∀ m ≤ n, ∀ a, UniformZ F.w (u a m))
    (hbound : ∀ m ≤ n, ∀ a, ∃ p, Price p (u a m))
    (hfp : ∀ m ≤ n, ∀ a, u a m = (L b).turn (g b) (s b) u a m) :
    ∀ a, u a n = (L b).solve (g b) (s b) a n := by
  let v : β → Threads σ ι := fun b => (L b).solve (g b) (s b)
  have hv : ThreadOK F v := h.winner_ok
  suffices ∀ m ≤ n, ∀ a, u a m = v b a m from this n le_rfl
  intro m
  induction m using MI.strong_induction with
  | step m ih =>
    intro hm a
    by_cases h0 : m = 0
    · subst m
      rw [hfp _ hm, Loom.turn_zero, hv.zero]
    have hd := h.works.down.mem hn hm
    let P := proj a (quad (L b).Λ (stitch (g b) (v b)) m)
    let R (z : GM ι) := Raw.lin (L b).Λ (freeze (g b 0) 0) z
    have pe : proj a (quad (L b).Λ (stitch (g b) u) m) = P := by
      unfold P
      congr 1
      exact quad_causal _ (fun i hi => stitch_congr rfl (ih i hi (hi.le.trans hm)))
    have cf := h.works.contracts b a
    have gw := h.ground.gw b a
    have hP : (F.zone b a).saneF P :=
      h.works.sane_proj hd (h.ok_quad hd hv) b a
    have k {z} (hz : (F.zone b a).saneY z) : (F.zone b a).saneF (P + R z) :=
      cf.linear.addF hP (cf.sane gw hz)
    have ku := hsane m hm a
    have kv := (hv.yok hd a).sane b
    obtain ⟨p,hp⟩ := hbound m hm a
    obtain ⟨q,hq⟩ := hv.bounded hd
    apply Raw.Ops.Contracts.cell_eq (s := s b a m) cf gw ku kv (k ku) (k kv)
      ((hp.mono (min_le_left p q)).sub ((hq b a).mono (min_le_right p q)))
    · refine (hfp m hm a).trans ?_
      rw [Loom.turn_of_ne _ _ _ _ _ h0, pe]
      rfl
    · refine (h.winner_fp hd b a).trans ?_
      rw [Loom.turn_of_ne _ _ _ _ _ h0]
      rfl
    · rw [add_sub_add_left_eq_sub]
      exact ((hreg m hm a).lin_sub (hv.uniform h.works hd b a) _ _).symm

omit [RawTheory] [ArcTheory] in
theorem ok_quad_ground (hn : n ∈ F.D) :
    OK F.G n (fun b => quad (L b).Λ (g b) n) :=
  h.works.master.ok_quad (fun b => (L b).Λ) h.works.lambda h.ground.fits hn

theorem winner_bound (hf : Funds F b t (g b) (s b)) :
    Bound F b (L b) (g b) (s b) t := by
  have hw := h.winner_weight hf
  have hc := h.ready_lit h.winner_ok hf hw
  have hc0 := h.works.lit h.ground hf.sub hf.paid
  have hm := hf.valid.modest
  have hp := h.works.lambda_price b
  refine {
    weighed := hw
    solve := h.works.paid hw
    error := fun k => h.works.paid (h.winner_diff hf k)
    fabric := hc.paid
    corr := ?_
    dens := hc.dens_paid hm hp
  }
  intro n hn h0
  have hd := hf.sub hn
  rw [Loom.corr_apply]
  exact Price.sub
    ((h.works.master.ok_uniform hd (h.ok_quad hd h.winner_ok) b).before_price
      (hc.quad_paid hm hp hn h0) _)
    ((h.works.master.ok_uniform hd (h.ok_quad_ground hd) b).before_price
      (hc0.quad_paid hm hp hn h0) _)

section

variable {d : ℝ} (h' : Ready F L g' s')
  (hf : Funds F b t (g b) (s b))
  (hf' : Funds F b t (g' b) (s' b))
  (hd : Price (d + 1000*F.w) (g b 0 - g' b 0))
  (hg : Paid t d (g b - g' b))
  (hs : Weighed F b t d (s b - s' b))

include h' hf hf' hd hg hs

theorem trial_lip (k) :
    Weighed F b t d ((L b).trial (g b) (s b) k - (L b).trial (g' b) (s' b) k) := by
  induction k with
  | zero =>
    rw [Loom.trial_zero, Loom.trial_zero, sub_self]
    exact h.works.weighed_zero
  | succ k ih =>
    rw [Loom.trial_succ, Loom.trial_succ]
    exact h.turn_lip h' (h.steps_ok k) (h'.steps_ok k) hf hf' hd hg
      (h.trial_weight hf k) (h'.trial_weight hf' k) ih hs
      (le_add_of_nonneg_right h.works.gain_pos.le)

theorem solve_weighed_lip :
    Weighed F b t d ((L b).solve (g b) (s b) - (L b).solve (g' b) (s' b)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (d/F.gain)
  have hj := ((div_lt_iff₀ h.works.gain_pos).mp hk).le
  exact h.works.weighed_sub_trans (h.works.weighed_mono (h.winner_diff hf k) hj)
    (h.works.weighed_sub_trans (h.trial_lip h' hf hf' hd hg hs k)
      (h.works.weighed_sub_symm (h.works.weighed_mono (h'.winner_diff hf' k) hj)))

theorem winner_lip : Delta F b (L b) (g b) (g' b) (s b) (s' b) t d := by
  have hw := h.solve_weighed_lip h' hf hf' hd hg hs
  have hc := h.pair_stitch h' h.winner_ok h'.winner_ok hf hf' hd hg
    (h.winner_weight hf) (h'.winner_weight hf') hw
  have hc0 := h.pair_lit h' hf hf' hd hg
  have hm := hf.valid.modest
  have hp := h.works.lambda_price b
  refine {
    weighed := hw
    solve := h.works.paid hw
    fabric := hc.paid
    corr := ?_
    dens := (hc.dens hm hp).diff.mono (by linarith only)
  }
  intro n hn h0
  have hd := hf.sub hn
  rw [Series.sub_apply, Loom.corr_apply, Loom.corr_apply, sub_sub_sub_comm,
    ← before_sub, ← before_sub]
  have m := h.works.master
  exact Price.sub
    (((m.ok_uniform hd (h.ok_quad hd h.winner_ok) b).sub
      (m.ok_uniform hd (h'.ok_quad hd h'.winner_ok) b)).before_price
      ((hc.quad hm hp).diff hn h0) _)
    (((m.ok_uniform hd (h.ok_quad_ground hd) b).sub
      (m.ok_uniform hd (h'.ok_quad_ground hd) b)).before_price
      ((hc0.quad hm hp).diff hn h0) _)

end

theorem correctness : Correct F L g s where
  solve_ok := h.winner_ok
  fabric_ok hn := (h.works.fits_stitch h.ground h.winner_ok).ok hn
  dens_ok hn := h.ok_dens hn h.winner_ok
  corr_ok hn := by
    simp only [Loom.corr_apply]
    exact h.works.master.ok_sub hn (h.works.master.ok_mean hn (h.ok_quad hn h.winner_ok))
      (h.works.master.ok_mean hn (h.ok_quad_ground hn))
  fp := h.winner_fp
  unique := h.winner_unique
  turn_eq hy _ hn := h.raw_turn_id hy hn
  effective hn b := by
    rw [Loom.corr_apply]
    exact h.works.effective_id h.ground h.winner_ok hn b
  trial_ok := h.steps_ok
  limit := h.trial_limit
  bound := h.winner_bound
  lip h' := h.winner_lip h'

end Ready

end Logic

theorem Logic.wkb [RawTheory] [ArcTheory] : Theory where
  correct h := h.correctness

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Logic.wkb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
