module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control.Fuel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control.Program
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Snapshots and the matching equation

Together with each force window we take a finite set of
destination stacks. Use the kickbacks at those stacks. To deal
with echoes we send kickbacks at head stacks back along a trail,
as pure words; this is a kind of finite backward solve on the
set of heads. On a wide window, we get the exact kickback-plus-echo
recurrence near the center, so we can close the match there. Narrow
windows will be good enough for producing the field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control

set_option autoImplicit false

public section
noncomputable section

open scoped Ultra.UPar

open Ultra Param Cal Weyl
open scoped Matrix.Norms.Elementwise

section

/-! ## Stack window -/

variable [Device]

/-- Stacks with edge in the wide window. In narrow mode,
use only kicks already due. -/
@[expose] def chosen (wide : Bool) : Hy (ℝ → Finset ℤ) :=
  fun c => ((spanPages true c).image cal.stackOfCycle).filter
    fun k => cal.stackCycle k ∈ spanPages true c ∧ (wide = false → due (src k) ≤ c)

open scoped Classical in
/-- Head stacks sending along the trail to j. -/
@[expose] def senders (wide : Bool) : Hy (ℝ → ℤ → Finset ℤ) :=
  fun c j => (chosen wide c).filter (fun k => Head k ∧ src j < k)

section
variable [UIdx] {c : ℝ} {j k : ℤ} {wide : Bool}

lemma mem_chosen :
    k ∈ chosen wide c ↔
      cal.stackCycle k ∈ spanPages true c ∧ (wide = false → due (src k) ≤ c) := by
  rw [chosen, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => Finset.mem_image.mpr ⟨_, h.1, cal.stackOfCycle_stackCycle k⟩

open scoped Classical in
lemma mem_senders :
    k ∈ senders wide c j ↔ k ∈ chosen wide c ∧ Head k ∧ src j < k :=
  Finset.mem_filter

end

variable {c a : Hy ℝ} {wide : Bool} {i j k : Hy ℤ} {R : Hy Fld}

section

variable [Scale]

omit [Device] in
lemma card_small {s t : Hy (Finset ℤ)}
    (h : Cost (E := ℝ) 0 t.card) (e : Ev (s ⊆ t)) :
    Cost (E := ℝ) 0 s.card :=
  h.of_le (e.mono fun e => by simp [Finset.card_le_card e])

variable [DeviceOK]

lemma card_chosen (wide : Bool) (hc : Alive c) :
    Cost (E := ℝ) 0 (chosen wide c).card :=
  (card_span true hc).of_le (.of_forall (by
    intro
    simp only [Real.norm_eq_abs, Nat.abs_cast, Nat.cast_le, chosen]
    exact (Finset.card_filter_le ..).trans Finset.card_image_le))

lemma card_senders (wide : Bool) (hc : Alive c) (j : Hy ℤ) :
    Cost (E := ℝ) 0 (senders wide c j).card :=
  card_small (card_chosen wide hc) (.of_forall fun e => (mem_senders.mp e).1)

lemma chosen_near (hc : Alive c) (n : NearTime c (edge k))
    (d : wide = false → Ev (due (src k) ≤ c)) :
    Ev (k ∈ chosen wide c) := by
  simp only [mem_chosen, ev_and]
  refine ⟨full_span hc n (by simp), ?_⟩
  cases wide
  · exact (d rfl).mono fun h _ => h
  · exact .of_forall (by simp)

lemma wide_near (hc : Alive c) (n : NearTime c (edge k)) :
    Ev (k ∈ chosen true c) :=
  chosen_near hc n (by simp)

lemma chosen_around (hc : Alive c) (e : Ev (k ∈ chosen wide c)) :
    Around c (edge k) :=
  around_span hc (e.mono fun e => (mem_chosen.mp e).1)

lemma chosen_alive (hc : Alive c) (e : Ev (k ∈ chosen wide c)) :
    AliveStack k :=
  edge_alive_iff.mp ((chosen_around hc e).alive hc)

lemma Supplied.due (h : Supplied wide c a R) (e : Ev (k ∈ chosen wide c)) :
    Supplied false (Control.due (src k)) a R := by
  have hk := chosen_alive h.alive e
  have g := (chosen_around h.alive e).trans (.of_near hk.ok (due_src_near hk))
  exact h.inherit (g.alive h.alive) (fun w => g.zone hk.ok (e.mono fun e => (mem_chosen.mp e).2 w))

end

/-! ## Trail and cue -/

variable [Playback] [Tables] [Program] [Gram.Solver]

@[expose] def trail (wide : Bool) : Hy (ℝ → ℤ → Fld →ₗ[ℝ] EndW) :=
  fun c j => ∑ k ∈ senders wide c j,
    (echo (focus c) (edge k) (edge j)).comp (kickback (src k))

@[expose] def cue (wide : Bool) : Hy (ℝ → Fld →ₗ[ℝ] Cue) :=
  fun c => LinearMap.pi (fun j =>
    if j ∈ chosen wide c then kickback (src j) - trail wide c j else 0)

@[expose] def snapshot (wide : Bool) : Hy (ℝ → Fld →ₗ[ℝ] Pair) :=
  fun c => (line (focus c)).comp (cue wide c) + bus wide c (focus c)

/-- Book for the wide snapshot. -/
@[expose] def ledger : Hy (ℝ → Fld → Book) :=
  fun c R => ⟨pass (focus c) (cue true c R), spanPages true c⟩

section

variable [UIdx] {c : ℝ} {i j k : ℤ} (R : Fld)

lemma trail_apply (wide : Bool) (c : ℝ) (j : ℤ) :
    trail wide c j R =
      ∑ k ∈ senders wide c j, echo (focus c) (edge k) (edge j) (kickback (src k) R) :=
  LinearMap.sum_apply ..

lemma cue_zero (e : j ∉ chosen wide c) : cue wide c R j = 0 := by
  simp [cue, e]

lemma cue_here (e : j ∈ chosen wide c) :
    cue wide c R j = kickback (src j) R - trail wide c j R := by
  simp [cue, e]

lemma snapshot_apply (wide : Bool) (c : ℝ) : snapshot wide c R =
    line (focus c) (cue wide c R) + bus wide c (focus c) R := rfl

lemma play_wide (c : ℝ) : play (focus c) R (ledger c R) = snapshot true c R := by
  rw [snapshot_apply, bus_apply]
  rfl

omit [Playback] [Tables] [Program] [Gram.Solver] in
lemma senders_parent (e : parent i ∈ chosen wide c) :
    senders wide c (parent i) = insert (parent i) (senders wide c (dest i)) := by
  ext k
  simp only [mem_senders, Finset.mem_insert, src_dest]
  constructor
  · rintro ⟨a, b, g⟩
    exact ((b.before i).mp g).imp_right (fun d => ⟨a, b, d⟩)
  · rintro (rfl|⟨a, b, g⟩)
    · exact ⟨e, parent_head _, ((parent_head i).before i).mpr (.inl rfl)⟩
    · exact ⟨a, b, (b.before i).mpr (.inr g)⟩

lemma cue_rec (e : parent i ∈ chosen wide c) (d : dest i ∈ chosen wide c) :
    cue wide c R (dest i) = returnEcho (focus c) i (cue wide c R) + kickback i R := by
  have m : parent i ∉ senders wide c (dest i) := by
    rw [mem_senders, src_dest]
    exact fun g => g.2.2.not_ge (parent_le _)
  rw [returnEcho_apply, cue_here R d, cue_here R e, trail_apply, trail_apply, map_sub,
    map_sum, senders_parent e, Finset.sum_insert m]
  simp only [echo_echo, origin, src_dest]
  abel

end

lemma chosen_nonzero (g : Ev (cue wide c R k ≠ 0)) :
    Ev (k ∈ chosen wide c) :=
  g.mono fun h => by_contra fun n => h (cue_zero _ n)

/-! ## Affordability -/

variable [Scale] [DeviceOK] [RatesOk]

omit [Tables] [Program] [Gram.Solver] in
lemma stamp_sender {z : Hy Plate} (hz : AlivePlate z)
    (hj : AliveStack j) (e : Ev (src j < k)) :
    Ev (stamp z (edge j) ≤ stamp z (edge k) + 1.05) := by
  have g : Ev (src j + 1 ≤ k) := e.mono fun e => e
  have d := due_src_early hz hj
  unfold due at d
  upar [d, stamp_edge_le hz g]

variable [FuelOk] [Meter] [TablesOk] [Tuned] [Gram.SolverOk]

namespace Supplied
variable (h : Supplied wide c a R)
include h

lemma kick (e : Ev (k ∈ chosen wide c)) :
    Pack rowDepth (a-11) (kickback (src k) R) :=
  kickback_pack (src_alive (chosen_alive h.alive e)) (h.due e)

lemma trail_pack (hj : AliveStack j) :
    Pack rowDepth (a-20) (trail wide c j R) := by
  simp only [trail_apply]
  refine Pack.sum_card (card_senders wide h.alive j) fun k e => ?_
  simp only [mem_senders, ev_and] at e
  have hz := focus_alive h.alive
  exact (pack_echo hz (h.kick e.1).cost (by upar [stamp_sender hz hj e.2.2])).wider

lemma funded : Funded (a-20) (cue wide c R) where
  alive g := chosen_alive h.alive (chosen_nonzero g)
  pack k := by
    by_cases e : Ev (k ∈ chosen wide c)
    · have := h.alive.ok.fact
      exact ((h.kick e).mono.sub (h.trail_pack (chosen_alive h.alive e))).of_eq
        (e.mono (cue_here _))
    · exact .of_zero ((ev_not.mpr e).mono (cue_zero _))

lemma snap [WakeOk] {t : Hy ℝ} (n : NearTime c t) :
    FullView t (a-100) (snapshot wide c R) := by
  have := h.alive.ok.fact
  have hz := focus_alive h.alive
  exact (h.funded.view hz (n.alive h.alive)).mono.add (h.view hz n).mono

end Supplied

/-! ## Wide match -/

lemma book_wide (hr : Force A R) (hc : Alive c) : BookOk c (ledger c R) := by
  have h := (Supplied.full hc hr true).funded
  have hz := focus_alive hc
  have := hc.ok.fact
  refine ⟨h.short _, fun p => ?_, ?_, fun _ n => full_span hc n (by simp)⟩
  · exact (h.tape hz p).cost.mono (by upar)
  · intro p e
    rcases ev_or.mp e with d|d
    · obtain ⟨k, pk, g⟩ := pass_witness d
      exact ((chosen_around hc (chosen_nonzero g)).trans
        (.of_near hc.ok (pages_near (h.alive g) pk))).book hc.ok
    · exact (around_span hc d).book hc.ok

variable [WakeOk]

lemma match_wide (hr : Force A R) (hc : Alive c)
    (hi : AliveStack i) (n : NearTime c (start i)) :
    Cost (900*A) (debt i (snapshot true c R) - recv0 i * cue true c R (dest i)) := by
  have := hc.ok.fact
  have p := ((Supplied.full hc hr true).funded.mono (by upar)).anchor hi
    (focus_alive hc) (adj_write hc n)
  refine (p.add (force_paid hr hc hi n)).of_eq ?_
  filter_upwards [wide_near hc ((n.trans (start_near hi).symm).trans ((parent_slot i).near hi)),
    wide_near hc (n.trans (origin_near hi))] with _ g d
  rw [cue_rec R g d, snapshot_apply, map_add, mul_add, add_sub_add_comm]

theorem wide_anchor [Servo] (hr : Force A R) (hc : Alive c)
    (agree : WindowJet c healthLo 0 (100*A) (sw R - (snapshot true c R).1)) :
    Anchor c R (ledger c R) (cue true c R) := by
  have := hc.ok.fact
  have h := Supplied.full hc hr true
  constructor
  · exact book_wide hr hc
  · exact fun k => (h.funded.pack k).depth
  · exact fun k => (h.funded.pack k).cost.mono (by upar)
  · exact .of_forall (pass_direct ..)
  · simp only [play_wide]
    exact fun _ n => (h.snap n).lower.read
  · simp only [play_wide]
    exact fun x hx n => (h.snap n).fld x hx (.of_forall rfl)
  · simpa only [play_wide]
  · intro i hi n
    simp only [play_wide, ← sub_sub, ← debt_apply]
    exact (match_wide hr hc hi n).mono (by upar)

end

/-! ## Comparing narrow to wide

The narrow window need not have incorporated all the kickbacks;
in particular the trail calculations may differ even at relevant
stacks. The omitted trail terms here simply form a common drift.
-/

variable [Device] [DeviceOK] [Playback] [Scale] [RatesOk]
  {t c s : Hy ℝ} {j k : Hy ℤ} {z : Hy Plate}

/-- An arbitrary cue that locally looks like a drift has negligible
field effect at this slice. -/
lemma quiet [WakeOk] {x : Hy Cue} {X : Hy EndW} (hx : Funded 0 x) (hX : Cost 0 X)
    (hz : AlivePlate z) (ht : Alive t)
    (localCue : ∀ j : Hy ℤ, AliveStack j → NearTime t (edge j) →
      Ev (stamp z (edge j) ≤ stamp z t + 0.8) →
        Pack rowDepth (1000*A) ((x - drift z t X) j)) :
    FldJet healthLo t (300*A) (line z x).1 := by
  have := ht.ok.fact
  suffices v : View healthLo (kReader+1) t (300*A) (line z (x - drift z t X)) by
    intro y hy e
    refine (v.fld y hy e).congr ?_
    filter_upwards [drift_silent hz t X] with _ d
    rw [map_sub, Prod.fst_sub, d, sub_zero]
  refine wake_split hz ht ?_ WakeOk.slope ?_
  · simp only [map_sub]
    exact short_sub (hx.short _) (drift_short _ _ _)
  intro p c d
  unfold toll at d
  by_cases e : Ev (p ∈ plaza t)
  · by_cases l : Ev (stamp z t + 0.7 ≤ stamp z (cal.time p))
    · exact versus_drift hx hz hX (by upar [d, l])
    have n := near_plaza e
    refine (pass_local hz (time_alive.mp (n.alive ht)) (a := 1000*A) ?_).cost.mono (by upar [d])
    intro j hj ej
    exact localCue j hj (n.trans (pages_near hj ej).symm)
      (by upar [stamp_pages hz hj ej, (ev_not.mpr l).mono lt_of_not_ge])
  · apply versus_drift hx hz hX
    rcases stamp_plaza hz (ev_not.mpr e) with g|g <;> upar [d, g]

open scoped Classical in
@[expose] def skipped : Hy (ℝ → ℝ → Finset ℤ) :=
  fun c s => (chosen true c).filter fun k => Head k ∧ s < due (src k)

omit [Playback] [DeviceOK] [RatesOk] [Scale] in
open scoped Classical in
lemma mem_skipped [UIdx] {c s : ℝ} {k : ℤ} :
    k ∈ skipped c s ↔ k ∈ chosen true c ∧ Head k ∧ s < due (src k) :=
  Finset.mem_filter

/-- Comparing at time t: wide center c, narrow center s. -/
structure Crossing (c t s : Hy ℝ) : Prop where
  hc : Alive c
  n : NearTime c t
  close : Lim (t-s)

namespace Crossing

variable (h : Crossing c t s)
include h

section
omit [Playback] [RatesOk]

lemma ht : Alive t := h.n.alive h.hc

omit [DeviceOK] in
lemma back : NearTime s t := NearTime.of_lim h.hc.ok h.close

lemma hs : Alive s := h.back.symm.alive h.ht

lemma hz : AlivePlate (focus c) := focus_alive h.hc

lemma hv : AlivePlate (focus s) := focus_alive h.hs

lemma adj : Ev (cal.Adj (focus c) (focus s)) :=
  focus_adj h.hc (h.n.trans h.back.symm)

end

lemma times :
    Ev (stamp (focus c) s ≤ stamp (focus c) t + 0.01 ∧
      stamp (focus c) t ≤ stamp (focus c) s + 0.01) := by
  have g := stamp_small h.hz h.close
  simp only [stamp_sub] at g
  upar [g]

lemma skipped_future (e : Ev (k ∈ skipped c s)) :
    Ev (stamp (focus c) t + 0.9 ≤ stamp (focus c) (edge k)) := by
  simp only [mem_skipped, ev_and] at e
  have hk := chosen_alive h.hc e.1
  upar [h.times, due_src_early h.hz hk, stamp_le h.hz (e.2.2.mono le_of_lt)]

/-- A sender already charged is also near. -/
lemma sender_near (hj : AliveStack j) (n : NearTime t (edge j))
    (hk : AliveStack k) (e : Ev (src j < k)) (d : Ev (due (src k) ≤ s)) :
    NearTime t (edge k) := by
  rw [stamp_near h.hz] at n ⊢
  unfold Lim at n
  refine sandwich (n.sub (Std.const 2).level_bound) (Std.const 2).level_bound ?_
  upar [h.times, due_src_early h.hz hk, stamp_le h.hz d, stamp_sender h.hz hj e]

lemma narrow_near (hj : AliveStack j) (n : NearTime t (edge j))
    (g : Ev (k ∈ senders false s j)) : NearTime t (edge k) := by
  simp only [mem_senders, ev_and] at g
  exact h.sender_near hj n (chosen_alive h.hs g.1) g.2.2
    (g.1.mono fun e => (mem_chosen.mp e).2 rfl)

section
variable (hj : AliveStack j) (n : NearTime t (edge j))
    (l : Ev (stamp (focus c) (edge j) ≤ stamp (focus c) t + 0.8))
include hj n l

lemma narrow_here :
    Ev (j ∈ chosen false s) :=
  chosen_near h.hs (h.back.trans n) fun _ =>
    le_of_stamp h.hz (by upar [h.times, l, due_src_early h.hz hj])

lemma partition :
    Ev (senders true c j = senders false s j ∪ skipped c s) := by
  suffices Ev (∀ k, k ∈ senders true c j ↔ k ∈ senders false s j ∨ k ∈ skipped c s) from
    this.mono fun g => Finset.ext fun k => (g k).trans Finset.mem_union.symm
  refine ev_forall.mpr fun k => ?_
  rw [ev_iff, ev_or]
  constructor
  · intro g
    simp only [mem_senders, ev_and] at g
    by_cases d : Ev (due (src k) ≤ s)
    · left
      have r := h.sender_near hj n (chosen_alive h.hc g.1) g.2.2 d
      simp only [mem_senders, ev_and]
      exact ⟨chosen_near h.hs (h.back.trans r) (fun _ => d), g.2⟩
    · right
      simp only [mem_skipped, ev_and]
      exact ⟨g.1, g.2.1, (ev_not.mpr d).mono lt_of_not_ge⟩
  · rintro (g|g)
    · have r := h.narrow_near hj n g
      simp only [mem_senders, ev_and] at g ⊢
      exact ⟨wide_near h.hc (h.n.trans r), g.2⟩
    · have a := h.skipped_future g
      simp only [mem_skipped, ev_and] at g
      simp only [mem_senders, ev_and]
      refine ⟨g.1, g.2.1, ?_⟩
      by_contra f
      have e : Ev (k ≤ j) := (ev_not.mpr f).mono fun f =>
        (le_of_not_gt f).trans (sub_le_self _ (Int.natCast_nonneg _))
      suffices Ev ((1 : ℝ) ≤ 0) from not_le_of_gt zero_lt_one (ev_const.mp this)
      upar [stamp_edge_le h.hz e, l, a]

end

end Crossing

variable [Tables] [Program] [Gram.Solver]

/-- Transport the omitted charges to a common origin. -/
@[expose] def skippedSum : Hy (ℝ → ℝ → ℝ → Fld → EndW) :=
  fun c t s R => ∑ k ∈ skipped c s, echo (focus c) (edge k) t (kickback (src k) R)

namespace Crossing
open scoped FilterAll

variable (h : Crossing c t s)
include h

lemma local_diff (R : Hy Fld)
    (hj : AliveStack j) (n : NearTime t (edge j))
    (l : Ev (stamp (focus c) (edge j) ≤ stamp (focus c) t + 0.8)) :
    Ev ((cue false s R - cue true c R - drift (focus c) t (skippedSum c t s R)) j =
      ∑ k ∈ senders false s j, (echo (focus c) (edge k) (edge j) (kickback (src k) R) -
        echo (focus s) (edge k) (edge j) (kickback (src k) R))) := by
  filter_upwards [h.narrow_here hj n l, wide_near h.hc (h.n.trans n), h.partition hj n l]
    with _ a b e
  have d : Disjoint (senders false s j) (skipped c s) :=
    Finset.disjoint_left.mpr fun _ u v =>
      (mem_skipped.mp v).2.2.not_ge ((mem_chosen.mp (mem_senders.mp u).1).2 rfl)
  rw [Pi.sub_apply, Pi.sub_apply, cue_here _ a, cue_here _ b, trail_apply, trail_apply, e,
    Finset.sum_union d, Finset.sum_sub_distrib, drift, skippedSum, map_sum]
  simp only [echo_echo]
  abel

variable [FuelOk] [Meter] [TablesOk] [Tuned] [Gram.SolverOk] {R : Hy Fld} (hr : Force A R)
include hr

lemma skipped_cost : Cost 0 (skippedSum c t s R) := by
  have := h.hc.ok.fact
  refine Cost.sum_card (card_small (card_chosen true h.hc)
    (.of_forall fun e => (mem_skipped.mp e).1)) fun k e => ?_
  have g := (Supplied.full h.hc hr true).kick (e.mono fun e => (mem_skipped.mp e).1)
  exact (pack_echo h.hz g.cost (by upar [h.skipped_future e])).cost

variable [WakeOk]

lemma quiet_cue :
    FldJet healthLo t (300*A) (line (focus c) (cue false s R - cue true c R)).1 := by
  have := h.hc.ok.fact
  have p := Supplied.full h.hs hr false
  have q := Supplied.full h.hc hr true
  refine quiet ((p.funded.sub q.funded).mono (by upar)) (h.skipped_cost hr) h.hz h.ht
    (fun j hj n l => ?_)
  refine Pack.of_eq ?_ (h.local_diff R hj n l)
  refine Pack.sum_card (card_senders false h.hs j) fun k e => ?_
  have g := p.kick (e.mono fun e => (mem_senders.mp e).1)
  refine Pack.wider (d := invHalf+1) ⟨?_, ?_⟩
  · exact filter_all _ => WOp.depth_sub_le ¡(depth_echo ..) ¡(depth_echo ..)
  · exact echo_close h.hz h.hv h.adj (g.cost.mono (by upar))
      ((h.narrow_near hj n e).symm.trans n)

theorem compare :
    FldJet healthLo t (100*A) ((snapshot false s R).1 - (snapshot true c R).1) := by
  have := h.hc.ok.fact
  have p := (Supplied.full h.hs hr false).funded.mono (b := 1) (by upar)
  have a := p.agree h.hz h.hv h.adj h.ht
  have b := bus_agree hr h.hc h.hs h.hz h.hv h.adj
    (wide := true) (wide' := false) ⟨h.n, by simp⟩ ⟨h.back, fun _ => .of_lim h.close⟩
  intro x hx e
  refine (((h.quiet_cue hr x hx e).mono_cost (by upar)).sub
    (((a.add b).fld x hx e).mono_cost (by upar))).congr ?_
  exact .of_forall (by
    intro
    simp only [snapshot_apply, map_sub, Prod.fst_add, Prod.fst_sub]
    refine Filter.Eventually.of_forall fun y => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    abel)

end Crossing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control
