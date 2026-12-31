module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Jump.Statement
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.LocalTheory
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SobolevComparison
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical
import OAI.Analysis.HeatKernel.BoundedUniformContinuity
import OAI.Analysis.Fourier.WeightedSobolev.JetBounds


open OAI.Analysis Calculus.JetBounds OAI.Analysis.Fourier.WeightedSobolev
open HeatKernel NormEstimates VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

namespace StableCascade.Jump

open Set _root_.MeasureTheory Filter
open scoped FastNormed FastVector FastLp FastSob

noncomputable section

variable {ν : ℝ}

/-! ## Existence -/

section
variable (hν : 0 < ν)
include hν

lemma plain_restart {f : Leb ⊤ R3} {s t d : ℝ} (hs : 0 ≤ s)
    (hl : s < BoundedMild.lifespan ν f) (hd : 0 ≤ d)
    (e : s + d = t) :
    (t < BoundedMild.lifespan ν f ↔ d < BoundedMild.lifespan ν (BoundedMild.solution ν f s)) ∧
      (t < BoundedMild.lifespan ν f → BoundedMild.solution ν f t =
        BoundedMild.solution ν (BoundedMild.solution ν f s) d) := by
  subst t
  exact ⟨BoundedMild.restart_lifespan hν hs hl, BoundedMild.restart hν hs hd⟩

/-- The history with no jumps, as a concrete datum for comparison proofs. -/
@[expose] public def plain (f : Leb ⊤ R3) : History ν where
  toSchedule := ⟨∅, 0, by simp, by simp⟩
  life := BoundedMild.lifespan ν f
  u := BoundedMild.solution ν f
  pos := BoundedMild.lifespan_pos hν f
  restart s t hs hl lt _ := by
    simp only [Pi.zero_apply, add_zero]
    exact plain_restart hν hs hl (sub_nonneg.mpr lt.le) (add_sub_cancel ..)

public lemma plain_start (f : Leb ⊤ R3) : (plain hν f).u 0 = f := BoundedMild.solution_zero hν f

/-- Insert a last jump. -/
lemma append (p : History ν) (b : Schedule) {a : ℝ} (hit : a ∈ b.times)
    (last : ∀ t ∈ b.times, t ≤ a)
    (sub : p.times ⊆ b.times) (keep : ∀ t < a, b.jump t = p.jump t) :
    ∃ q : History ν, q.toSchedule = b ∧ q.u 0 = p.u 0 := by
  by_cases reach : a < p.life
  case neg =>
    refine ⟨⟨b, p.life, p.u, p.pos, ?_⟩, rfl, rfl⟩
    intro s t hs hl lt clear
    rw [keep _ (lt_of_not_ge fun l => reach ((EReal.coe_le_coe l).trans_lt hl))]
    exact p.restart s t hs hl lt fun _ h m => clear _ h (sub m)
  -- Reached the jump: splice in an ordinary solution starting at a.
  let f := p.u a + b.jump a
  let u t := if t ≤ a then p.u t else BoundedMild.solution ν f (t - a)
  let T := BoundedMild.lifespan ν f - ↑(-a : ℝ)
  have endpt (t : ℝ) : t < T ↔ ↑(t - a : ℝ) < BoundedMild.lifespan ν f := by
    unfold T
    rw [EReal.lt_sub_iff_add_lt (by simp) (by simp),
      sub_eq_add_neg, EReal.coe_add]
  have aT : a < T := by rw [endpt, sub_self, EReal.coe_zero]; exact BoundedMild.lifespan_pos hν f
  have ha := b.nonneg _ hit
  refine ⟨⟨b, T, u, lt_of_le_of_lt (by exact_mod_cast ha) aT, ?_⟩, rfl, ite_eq_left ha⟩
  intro s t hs hl lt clear
  rcases lt_or_ge s a with h | h
  · -- Segment before jump: both solutions live through it.
    have before : t ≤ a := le_of_not_gt fun l => clear _ ⟨h, l⟩ hit
    have k := EReal.coe_le_coe before
    unfold u
    rw [iff_of_true (k.trans_lt aT) (k.trans_lt reach), ite_eq_left h.le,
      keep _ h, ite_eq_left before]
    exact p.restart s t hs ((EReal.coe_le_coe h.le).trans_lt reach) lt
      fun _ h m => clear _ h (sub m)
  · have out : u s + b.jump s = BoundedMild.solution ν f (s - a) := by
      unfold u
      rcases h.eq_or_lt with e | l
      · subst s; rw [ite_eq_left le_rfl, sub_self, BoundedMild.solution_zero hν]
      · rw [ite_eq_right l.not_ge, b.off _ (fun m => l.not_ge (last _ m)), add_zero]
    rw [endpt, out]
    unfold u
    rw [ite_eq_right (h.trans_lt lt).not_ge]
    exact plain_restart hν (sub_nonneg.mpr h) ((endpt _).mp hl)
      (sub_nonneg.mpr lt.le) (by abel)

/-- Piecewise evolution to the maximal lifespan,
unique (on lifespan) by `History.agree`. -/
public lemma exists_history (f : Leb ⊤ R3) (b : Schedule) :
    ∃ p : History ν, p.toSchedule = b ∧ p.u 0 = f := by
  induction h : b.times using Finset.induction_on_max generalizing b with
  | empty =>
    refine ⟨plain hν f, ?_, plain_start hν f⟩
    have hj : b.jump = 0 := funext fun _ => b.off _ (by simp [h])
    exact Schedule.mk.injEq .. |>.mpr ⟨h.symm, hj.symm⟩
  | insert a s low ih =>
    have sub : s ⊆ b.times := h.symm ▸ Finset.subset_insert _ _
    let c : Schedule := ⟨s, fun t => if t = a then 0 else b.jump t,
      fun _ m => b.nonneg _ (sub m), fun t ht => by
        split
        · rfl
        · rename_i l; exact b.off _ (by simp [h, l, ht])⟩
    obtain ⟨p, hp, e⟩ := ih c rfl
    rw [← e]
    refine append hν p b (a := a) (by simp [h]) ?_ (by rw [hp]; exact sub) ?_
    · rw [h]
      intro t ht
      exact (Finset.mem_insert.mp ht).elim (fun h => h.le) (fun m => (low _ m).le)
    · intro t l
      rw [hp]
      exact (ite_eq_right l.ne).symm

end

/-! ## Restarting across the subdivision -/

/-- Propagate across gaps in a finite set of times. Apply the step
rule only at consecutive keys (endpoints and intermediate marks). -/
public lemma stages (S : Finset ℝ) {a b : ℝ} (h : a ≤ b) (P : ℝ → Prop) (start : P a)
    (step : ∀ s t, a ≤ s → s < t → t ≤ b → (∀ r ∈ Ioo s t, r ∉ S) → P s → P t) :
    P b := by
  let keys := (insert a (insert b S)).filter (fun r => a ≤ r ∧ r ≤ b)
  suffices m : Monotone (fun r : keys => P r) from
    m (a := ⟨a, by simp [keys, h]⟩) (b := ⟨b, by simp [keys, h]⟩) h start
  let : LocallyFiniteOrder keys := Fintype.toLocallyFiniteOrder
  rw [monotone_iff_forall_covBy]
  intro s t near
  have l := (Finset.mem_filter.mp s.2).2.1
  have u := (Finset.mem_filter.mp t.2).2.2
  apply step s t l near.lt u
  intro r hr mem
  let x : keys := ⟨r, Finset.mem_filter.mpr ⟨by simp [mem], l.trans hr.1.le, hr.2.le.trans u⟩⟩
  exact near.2 (show s < x from hr.1) hr.2

namespace History

variable (p : History ν) {s t : ℝ}

public lemma before (st : s ≤ t) (h : t < p.life) : s < p.life :=
  (EReal.coe_le_coe st).trans_lt h

/-- An ordinary segment, through a possibly scheduled endpoint. -/
public structure Run (s t : ℝ) : Prop where
  start : 0 ≤ s
  lt : s < t
  end_lt : t < p.life
  clear : ∀ r ∈ Ioo s t, r ∉ p.times

section
variable {p} (h : p.Run s t)
include h

public lemma Run.part {r} (hr : r ∈ Ioc s t) : p.Run s r :=
  ⟨h.start, hr.1, p.before hr.2 h.end_lt, fun _ q => h.clear _ ⟨q.1, q.2.trans_le hr.2⟩⟩

public lemma Run.start_lt : s < p.life :=
  p.before h.lt.le h.end_lt

public lemma Run.piece :
    t - s ∈ BoundedMild.positiveTimes ν (p.out s) ∧
      p.u t = BoundedMild.solution ν (p.out s) (t - s) :=
  let k := p.restart s t h.start h.start_lt h.lt h.clear
  ⟨⟨sub_pos.mpr h.lt, k.1.mp h.end_lt⟩, k.2 h.end_lt⟩

public lemma Run.time : t - s ∈ BoundedMild.positiveTimes ν (p.out s) := h.piece.1

public lemma Run.play : p.vel t = BoundedMild.velocity ν (p.out s) (t - s) := by
  rw [vel, h.piece.2]
  rfl

end

open scoped Topology in
/-- There is a final unbroken segment, not even a jump scheduled at its start. -/
public lemma prev (ht : 0 < t) (hl : t < p.life) : ∃ s, p.Run s t ∧ s ∉ p.times := by
  have h : ∀ᶠ s in 𝓝[<] t, s ∉ p.times :=
    (nhdsLT_le_nhdsNE t).trans (nhdsNE_le_cofinite t) p.times.finite_toSet.compl_mem_cofinite
  obtain ⟨s, lt, clear⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (h.and ((eventually_ge_nhds ht).filter_mono nhdsWithin_le_nhds))
  have left := clear (left_mem_Ico.mpr lt)
  exact ⟨s, ⟨left.2, lt, hl, fun _ r => (clear ⟨r.1.le, r.2⟩).1⟩, left.1⟩

/-- With equal datum and earlier jumps the incoming states match even when
only one history's reachability is assumed. -/
public lemma agree (q : History ν) (start : p.u 0 = q.u 0) (jumps : EqOn p.jump q.jump (Ico 0 t))
    (ht : 0 ≤ t) (hl : t < p.life) :
    t < q.life ∧ p.u t = q.u t := by
  refine stages (p.times ∪ q.times) ht (fun t => t < q.life ∧ p.u t = q.u t) ⟨?_, start⟩ ?_
  · rw [EReal.coe_zero]; exact q.pos
  intro s r hs lt le clear adr
  have run : p.Run s r :=
    ⟨hs, lt, p.before le hl, fun _ h m => clear _ h (Finset.mem_union_left _ m)⟩
  obtain ⟨⟨-, h⟩, e⟩ := run.piece
  have Q := q.restart s r hs adr.1 lt (fun _ h m => clear _ h (Finset.mem_union_right _ m))
  rw [History.out, adr.2, jumps ⟨hs, lt.trans_le le⟩] at h e
  exact ⟨Q.1.mpr h, e.trans (Q.2 (Q.1.mpr h)).symm⟩

lemma chain {a b : ℝ} (ha : 0 ≤ a) (le : a ≤ b) (hl : b < p.life) (P : ℝ → Prop)
    (start : P a) (step : ∀ s t, a ≤ s → p.Run s t → t ≤ b → P s → P t) : P b :=
  stages p.times le P start (fun _ _ hs lt le clear =>
    step _ _ hs ⟨ha.trans hs, lt, p.before le hl, clear⟩ le)

lemma preserved (P : Leb ⊤ R3 → Prop) (add : ∀ f g, P f → P g → P (f + g))
    (evolve : ∀ s t, p.Run s t → P (p.out s) → P (p.u t))
    (start : P (p.u 0)) (jump : ∀ s, P (p.jump s)) (ht : 0 ≤ t) (hl : t < p.life) :
    P (p.u t) ∧ P (p.out t) := by
  suffices h : P (p.u t) from ⟨h, add _ _ h (jump _)⟩
  exact p.chain le_rfl ht hl (fun t => P (p.u t)) start fun _ _ _ run _ h =>
    evolve _ _ run (add _ _ h (jump _))

/-- Speed bound on every compact prefix. -/
public lemma bdd (hν : 0 < ν) (ht : 0 ≤ t) (hl : t < p.life) :
    ∃ B, ∀ r ∈ Icc 0 t, ‖p.u r‖ ≤ B := by
  refine p.chain le_rfl ht hl (fun t => ∃ B, ∀ r ∈ Icc 0 t, ‖p.u r‖ ≤ B) ?_ ?_
  · exact ⟨‖p.u 0‖, fun _ h => by rw [le_antisymm h.2 h.1]⟩
  rintro s r _ run _ ⟨B, b⟩
  obtain ⟨C, c⟩ := (BoundedMild.solves hν run.time.2).bdd
  refine ⟨max B C, fun u hu => ?_⟩
  rcases le_or_gt u s with l | l
  · exact le_max_of_le_left (b _ ⟨hu.1, l⟩)
  rw [(run.part ⟨l, hu.2⟩).piece.2]
  exact le_max_of_le_right (c ⟨sub_nonneg.mpr l.le, sub_le_sub_right hu.2 _⟩)

/-! ## Duhamel -/

@[expose] public def source (T r : ℝ) := BoundedMild.kernel ν T r (BoundedMild.flux r (p.u r))

/-- Jumps on `[a,t)` propagated linearly to target time `T`. -/
@[expose] public def impulses (T a t : ℝ) :=
  ∑ r ∈ p.times with a ≤ r ∧ r < t, BoundedMild.free ν (p.jump r) (T - r)

public lemma impulses_split {T a} (le : a ≤ s) (le' : s ≤ t) :
    p.impulses T a t = p.impulses T a s + p.impulses T s t := by
  rw [impulses, ← Finset.sum_filter_add_sum_filter_not _ (· < s), Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  · apply Finset.sum_congr _ (by intros; rfl)
    exact Finset.filter_congr fun _ _ =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le le'⟩, h.2⟩⟩
  · apply Finset.sum_congr _ (by intros; rfl)
    exact Finset.filter_congr fun _ _ =>
      ⟨fun h => ⟨not_lt.mp h.2, h.1.2⟩, fun h => ⟨⟨le.trans h.1, h.2⟩, h.1.not_gt⟩⟩

public lemma impulses_self (T s) : p.impulses T s s = 0 :=
  add_left_cancel ((p.impulses_split le_rfl le_rfl).symm.trans (add_zero _).symm)

public lemma Run.impulses {p : History ν} (h : p.Run s t) (T) :
    p.impulses T s t = BoundedMild.free ν (p.jump s) (T - s) :=
  Finset.sum_eq_single s (fun _ hr ne =>
    let ⟨m, lo, hi⟩ := Finset.mem_filter.mp hr
    (h.clear _ ⟨lo.lt_of_ne ne.symm, hi⟩ m).elim) (fun n => by
      rw [p.off _ (fun m => n (by simp [m, h.lt])), BoundedMild.free, map_zero])

variable (hν : 0 < ν)
include hν

/-- Propagate a segment identity to a later target time by the heat semigroup. -/
lemma propagate {T} (run : p.Run s t) (le : t ≤ T) :
    IntervalIntegrable (source p T) volume s t ∧
      BoundedMild.free ν (p.u t) (T - t) =
        BoundedMild.free ν (p.u s) (T - s) + p.impulses T s t + ∫ r in s..t, source p T r := by
  obtain ⟨pos, e⟩ := run.piece
  have lt := run.lt
  have seg := BoundedMild.solves hν pos.2
  have ht := right_mem_Icc.mpr pos.1.le
  let H : Leb ⊤ R3 →L[ℝ] Leb ⊤ R3 := heatLp ⊤ ⊤ (ν * (T - t))
  -- The Duhamel source integrand for the restarted piece:
  let f r := BoundedMild.kernel ν (t - s) r (BoundedMild.flux r (BoundedMild.solution ν (p.out s) r))
  have hi := (BoundedMild.integrable hν seg.toTraj ht).comp_sub_right s
  rw [zero_add, sub_add_cancel] at hi
  have semi := BoundedMild.canRestart (t := T) (f := p.out s) hν pos.1.le
  have time : t - s + (T - t) = T - s := by abel
  have d := sub_nonneg.mpr le
  -- Semigroup for the Oseen kernel at strictly positive delays.
  have ker (r) (hr : r ∈ Ioo s t) : H (f (r - s)) = source p T r := by
    have pa := (run.part ⟨hr.1, hr.2.le⟩).piece
    refine (semi.kernel _ _ d (sub_lt_sub_right hr.2 _) _).trans ?_
    rw [time, source, pa.2, BoundedMild.kernel, sub_sub_sub_cancel_right]
    rfl
  constructor
  · have i := (intervalIntegrable_iff_integrableOn_Ioo_of_le lt.le).mp hi
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le lt.le).mpr
      (IntegrableOn.congr_fun (H.integrable_comp i) (fun _ => ker _) measurableSet_Ioo)
  · change H (p.u t) = _
    rw [e, seg.eqn ht, Volterra.pic, map_add, ← Volterra.map_integral lt.le H hi ker]
    have split : BoundedMild.free ν (p.out s) (T - s) = _ :=
      map_add (heatLp ⊤ ⊤ _) (p.u s) (p.jump s)
    rw [run.impulses]
    refine congrArg₂ (· + ·) ((semi.free _ d).trans (by rw [time]; exact split)) (congrArg H ?_)
    change _ = ∫ x in s..t, f (x - s)
    rw [intervalIntegral.integral_comp_sub_right, sub_self]; rfl

/-- The free evolution, including impulses in the half-open interval. -/
@[expose] public def launch (a t : ℝ) := BoundedMild.free ν (p.u a) (t - a) + p.impulses t a t

/-- Duhamel over an arbitrary interval, including the jumps
(strictly before the target time). As usual Bochner integral in L∞. -/
public lemma mild {a T : ℝ} (ha : 0 ≤ a) (le : a ≤ T) (hl : T < p.life) :
    IntervalIntegrable (p.source T) volume a T ∧
    p.u T = p.launch a T + ∫ r in a..T, p.source T r := by
  rw [launch]
  let y r := BoundedMild.free ν (p.u r) (T - r)
  rw [show p.u T = y T by unfold y; rw [sub_self, BoundedMild.free_zero]]
  refine p.chain ha le hl (fun t =>
    IntervalIntegrable (source p T) volume a t ∧
    y t = y a + impulses p T a t + ∫ r in a..t, source p T r) ?_ ?_
  · simp [impulses_self]
  · rintro s t hs run le ⟨i, ys⟩
    obtain ⟨j, e⟩ := p.propagate hν run le
    refine ⟨i.trans j, e.trans ?_⟩
    change y s + _ + _ = _
    rw [ys, p.impulses_split hs run.lt.le, ← intervalIntegral.integral_add_adjacent_intervals i j]
    abel

/-! ## Representatives, regularity, traces -/

/-- Incoming velocity represents the L∞ state (also smooth, by positive
elapsed time in the last piece). -/
public lemma vel_ae (ht : 0 < t) (hl : t < p.life) :
    p.vel t =ᵐ[volume] p.u t := by
  obtain ⟨_, run, _⟩ := p.prev ht hl
  rw [run.play, run.piece.2]
  exact BoundedMild.velocity_ae hν run.time

/-- Preserving solenoidality along a history, both states. -/
public lemma sol (hp : p.Sol) (ht : 0 ≤ t) (hl : t < p.life) :
    Solenoidal (p.u t) ∧ Solenoidal (p.out t) :=
  preserved p (fun u => Solenoidal u)
    (fun f g hf hg => (hf.add hg).congr (Lp.coeFn_add f g).symm)
    (fun _ _ run hf => by
      rw [run.piece.2]
      exact BoundedMild.solenoidal_solution hν hf run.time.1.le run.time.2)
    hp.1 hp.2 ht hl

/-- With an H³ out-state, the restart property for this time even
holds for strong solutions. -/
public lemma strong (hs : 0 ≤ s) (hl : s < p.life) (lt : s < t)
    (clear : ∀ r ∈ Ioo s t, r ∉ p.times) (v : Sobolev 3 R3) (hv : p.out s = v.toLp ⊤) :
    (t < p.life ↔ ↑(t - s : ℝ) < SobolevSolution.lifespan ν 1 v) ∧
    (t < p.life → p.u t = (SobolevSolution.solution ν 1 v (t - s)).toLp ⊤) := by
  have good := SobolevSolution.good_polynomial (by decide : 2 ≤ 3)
  have r := p.restart s t hs hl lt clear
  unfold History.out at hv
  rw [hv, BoundedMild.lifespan_toLp good hν] at r
  exact ⟨r.1, fun h => (r.2 h).trans
    (BoundedMild.solution_toLp good hν (sub_nonneg.mpr lt.le) (r.1.mp h))⟩

@[expose] public def Regular (f : Leb ⊤ R3) : Prop :=
  ∃ v : Sobolev 3 R3, f = v.toLp ⊤

/-- If the datum and jumps are in H³, so are the states. -/
public lemma regular (start : Regular (p.u 0)) (jumps : ∀ s, Regular (p.jump s))
    (ht : 0 ≤ t) (hl : t < p.life) :
    Regular (p.u t) ∧ Regular (p.out t) := by
  refine preserved p Regular ?_ ?_ start jumps ht hl
  · rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, (map_add _ v w).symm⟩
  · rintro s t h ⟨v, hv⟩
    exact ⟨_, (p.strong hν h.start h.start_lt h.lt h.clear v hv).2 h.end_lt⟩

section
variable {p} (h : p.Run s t)
include h

public lemma Run.bc (k : ℕ) : BoundedContDiff k (p.vel t) := by
  rw [h.play]
  exact BoundedMild.bc_slice hν h.time k

end

omit hν in
public lemma vel_le (t : ℝ) (x) : ‖p.vel t x‖ ≤ ‖p.u t‖ :=
  norm_contRep_apply_le ..

/-- Uniform control holds pointwise for the representatives. -/
public lemma vel_gap (q : History ν) (ht : 0 < t) (hp : t < p.life) (hq : t < q.life) (x) :
    ‖p.vel t x - q.vel t x‖ ≤ ‖p.u t - q.u t‖ :=
  norm_le_lpTop ((Lp.coeFn_sub ..).trans ((p.vel_ae hν ht hp).symm.sub (q.vel_ae hν ht hq).symm))
    ((contRep _).continuous.sub (contRep _).continuous) x

end History

/-! ## Jump budget and outgoing traces -/

namespace History

variable {p : History ν} {k : ℕ} {δ : ℝ}

public lemma Budget.raise (h : p.Budget k δ) {D} (le : δ ≤ D) : p.Budget k D := by
  obtain ⟨rep, c, jets, total⟩ := h
  exact ⟨rep, c, jets, total.trans le⟩

public lemma Budget.cost_le (h : p.Budget k δ) : p.cost ≤ δ := by
  obtain ⟨rep, c, jets, total⟩ := h
  refine le_trans (Finset.sum_le_sum fun t _ => ?_) total
  refine norm_lpTop_le ((jets t) 0 (mem_univ _)).nonneg ?_
  filter_upwards [rep t] with x hx
  rw [← hx]
  exact ((jets t) x (mem_univ _)).norm_le

public lemma cost_at (p : History ν) (t : ℝ) : ‖p.jump t‖ ≤ p.cost := by
  by_cases ht : t ∈ p.times
  · exact Finset.single_le_sum (f := fun s => ‖p.jump s‖) (fun _ _ => norm_nonneg _) ht
  · rw [p.off t ht, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- At positive times both velocities represent the states. -/
public lemma Budget.outgoing (h : p.Budget k δ) (hν : 0 < ν)
    {t : ℝ} (ht : 0 < t) (hl : t < p.life) :
    p.velOut t = p.vel t + contRep (p.jump t) ∧ p.velOut t =ᵐ[volume] p.out t := by
  have hu := p.vel_ae hν ht hl
  have ae : p.out t =ᵐ[volume] p.vel t + contRep (p.jump t) :=
    (Lp.coeFn_add ..).trans (hu.symm.add (h.1 t).symm)
  have eq : p.velOut t = _ := coe_contRep_eq ae ((contRep _).continuous.add (contRep _).continuous)
  exact ⟨eq, eq.symm ▸ ae.symm⟩

/-- A small total Sobolev budget suffices. -/
public lemma hartleySpace_budget (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d > 0, ∀ (p : History ν) (b : ℝ → Sobolev (k + 2) R3), (∀ t, p.jump t = (b t).toLp ⊤) →
      ∑ t ∈ p.times, ‖b t‖ ≤ d → p.Budget k δ := by
  have hi : 2 ≤ (Weight.polynomial (k + 2)).order := Nat.le_add_left ..
  obtain ⟨C, hc, bd⟩ := HartleySpace.jetOn_bound R3 (k := k) (w := .polynomial (k + 2)) le_rfl
  refine ⟨δ / C, div_pos hδ hc, fun p b h cost => ?_⟩
  have ae t : p.jump t =ᵐ[volume] b t := (h t).symm ▸ HartleySpace.toLp_ae hi le_top (b t)
  have eq t := coe_contRep_eq (ae t) (HartleySpace.continuous hi _)
  refine ⟨fun t => ?_, fun t => C * ‖b t‖, fun t => ?_, ?_⟩
  · rw [eq]
    exact (ae t).symm
  · rw [eq]
    exact bd _
  · rw [← Finset.mul_sum]
    exact (le_div_iff₀' hc).mp cost

public lemma plain_eligible (hν : 0 < ν) {a f : Leb ⊤ R3} (hf : Solenoidal f) (lt : ‖f - a‖ < δ) :
    (plain hν f).Eligible a k δ := by
  refine ⟨⟨(plain_start hν f).symm ▸ hf,
    fun _ => Solenoidal.zero.congr (Lp.coeFn_zero ..).symm⟩, by rwa [plain_start], ?_⟩
  obtain ⟨d, hd, bd⟩ := hartleySpace_budget (ν := ν) k ((norm_nonneg _).trans_lt lt)
  exact bd _ (fun _ => 0) (fun _ => (map_zero _).symm) ((Finset.sum_empty).le.trans hd.le)

open scoped Topology

lemma right_solution (hν : 0 < ν)
    {f : Leb ⊤ R3} {g : BUC 0 R3 R3} (hf : f =ᵐ[volume] g) :
    Tendsto (BoundedMild.solution ν f) (𝓝[>] 0) (𝓝 f) := by
  suffices lim : Tendsto (BoundedMild.free ν f) (𝓝[>] 0) (𝓝 f) by
    simpa only [zero_add, sub_add_cancel] using (BoundedMild.tendsto_solution_sub_free hν f).add lim
  let v t := heatBUC 0 0 (ν * t) g
  have c : ContinuousOn v (Ici 0) :=
    (continuousOn_heatBUC 1 g).comp (continuousOn_const.mul continuousOn_id)
      (fun _ ht => KernelOperators.sector_ofReal (mul_nonneg hν.le ht))
  have h : Tendsto v (𝓝[>] 0) (𝓝 g) :=
    (show v 0 = g by simp [v, heatBUC_zero]) ▸
      (c 0 self_mem_Ici).mono Ioi_subset_Ici_self
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ (tendsto_iff_dist_tendsto_zero.mp h))
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [dist_eq_norm]
  refine norm_lpTop_le dist_nonneg ?_
  have pos : 0 < RCLike.re (ν * t) := mul_pos hν ht
  have ae : BoundedMild.free ν f t =ᵐ[volume] v t := by
    unfold v
    rw [BoundedMild.free, coe_heatBUC _ pos, ← heat_congr pos hf]
    exact heatLp_ae le_rfl pos f
  filter_upwards [(Lp.coeFn_sub ..).trans (ae.sub hf)] with x hx
  rw [hx, Pi.sub_apply, ← dist_eq_norm]
  exact BUC.dist_apply_le ..

/-- Even L∞ right trace for the next segment at each positive
reached time, under a budget (order at least 1). Indeed both
the incoming velocity and the jump are then uniformly continuous. -/
public lemma Budget.right
    (h : p.Budget k δ) (hk : 1 ≤ k) (hν : 0 < ν)
    {s : ℝ} (hs : 0 < s) (hl : s < p.life) :
    Tendsto (BoundedMild.solution ν (p.out s)) (𝓝[>] 0) (𝓝 (p.out s)) := by
  obtain ⟨_, run, _⟩ := p.prev hs hl
  obtain ⟨_, jet⟩ := run.bc hν 1
  obtain ⟨eq, ae⟩ := h.outgoing hν hs hl
  have bc : BoundedContDiff 1 (p.velOut s) := by
    rw [eq]
    obtain ⟨b, jb, _⟩ := h.2
    exact ⟨_, jet.add ((jb s).order hk)⟩
  exact right_solution (g := BUC.ofBC bc) hν ae.symm

end History
end
end StableCascade.Jump

end OAI.MathematicalPhysics.NavierStokes
