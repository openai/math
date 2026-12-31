module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Tape.Solve
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Laws

/-!
# Interpreting schedules

Tape comparisons, playback algebra, and the analytic actions on
states (or discs of states) that we use for the small-clock
peeling argument.

## Comparing solutions on sub-tapes

Using uniqueness, we can restrict to a span (in particular
a single slot), and reverse.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Filter
open scoped FastCol FastMatrix FastNormed Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

section Restrict

namespace Tape

open scoped Asymptotic.Hyper

variable {e : EvalParams} {big : Bool} {T S : Tape} {F G : Force}
variable {w w' : State} {u v : 𝓡}

/-- Effective vector field (clock included). -/
def vector (T : Tape) (e : EvalParams) (F : Force) (u : 𝓡)
    (q : Slot) (x : State) : State :=
  (u * T.gain q.1) • (T.scene q).rhs x F e

/-- Reading one tape along another: rename slots by `k`, reparametrize
local time by `τ`. Also pick checkpoint times; an active slot's two
ends must match its checkpoints (up to junction identification).
This calculus is shared with triangular iterated integrals. -/
structure Link (T S : Tape) (grid : Hyper ℕ → Slot) (k : Hyper ℕ → Hyper ℕ)
    (τ : 𝓡 → 𝓡) (d : 𝓡) : Prop where
  mapsGrid : MapsTo grid (Iic T.n) S.times
  index : MapsTo k (Iio T.n) (Iio S.n)
  time : MapsTo τ collar collar
  niGrid : NearlyInternalOn grid (Iic T.n)
  ni : NearlyInternalOn (fun q => (k q.1, τ q.2)) T.slots
  deriv (t) : HasDerivAt τ d t
  boundary {X : Type} {f : Slot → X} :
    (∀ j < S.n, f (j, 1) = f (j + 1, 0)) → ∀ {i}, i < T.n →
      f (k i, τ 0) = f (grid i) ∧ f (k i, τ 1) = f (grid (i + 1))

theorem Link.span {a} (hlen : a + T.n ≤ S.n) :
    Link T S (fun i => (a + i, 0)) (fun i => a + i) id 1 := by
  have h {i} (hi : i < T.n) := (add_lt_add_right hi a).trans_le hlen
  refine ⟨fun _ hi => ⟨(add_le_add_right hi _).trans hlen, zero_collar⟩,
    fun _ => h, mapsTo_id _, NearlyInternalOn.prod (by ni_hyper) (.const _),
    NearlyInternalOn.prod
      (by ni_hyper; exact NearlyInternalOn.id.fst) NearlyInternalOn.id.snd, hasDerivAt_id, ?_⟩
  intro X f join i hi
  rw [← add_assoc]
  exact ⟨rfl, join _ (h hi)⟩

omit [Scale] in
theorem pred_sub_lt {n i : Hyper ℕ} (hi : i < n) : n - 1 - i < n := by
  transfer j [hi]
  omega

theorem Link.reverse (len : T.n = S.n) :
    Link T S (fun i => (S.n - i, 0)) (fun i => S.n - 1 - i) (fun t => 1 - t) (-1) := by
  have ends {n i : Hyper ℕ} (hi : i < n) :
      n - 1 - i + 1 = n - i ∧ n - 1 - i = n - (i + 1) := by transfer j [hi]; omega
  refine ⟨fun i _ => ⟨show S.n - i ≤ S.n from tsub_le_self, zero_collar⟩,
    fun _ hi => pred_sub_lt (hi.trans_le len.le), fun _ => collar_sub,
    NearlyInternalOn.prod (by ni_hyper) (.const _),
    NearlyInternalOn.prod
      (by ni_hyper; exact NearlyInternalOn.id.fst) ((NearlyInternalOn.const 1).sub NearlyInternalOn.id.snd),
    fun t => (hasDerivAt_id' t).const_sub _, ?_⟩
  intro X f join i hi
  have hi' := hi.trans_le len.le
  rw [sub_zero, sub_self, join _ (pred_sub_lt hi'), (ends hi').1, (ends hi').2]
  exact ⟨rfl, rfl⟩

variable [NearlyInternal.ColKernelTheory]

private theorem Run.link (h : T.Run e big F w u) (h' : S.Run e big G w' v)
    {grid k τ d} (l : Link T S grid k τ d)
    (h0 : S.solve e G w' v (grid 0) = w)
    (hv : ∀ i < T.n, ∀ t ∈ collar, ∀ x : State, x.Good e big →
      T.vector e F u (i, t) x = d • S.vector e G v (k i, τ t) x) :
    T.finish e F w u = S.solve e G w' v (grid T.n) ∧
      ∀ i < T.n, ∀ t ∈ collar, T.solve e F w u (i, t) = S.solve e G w' v (k i, τ t) := by
  let y := S.solve e G w' v
  let φ (q : Slot) := if q.1 < T.n then (k q.1, τ q.2) else grid T.n
  let f := y ∘ φ
  have hn : NearlyInternalOn φ T.times :=
    (NearlyInternalOn.cut_lt NearlyInternalOn.id.fst (NearlyInternalOn.const T.n)).ni_ite
      (.prod Model.Germ.hyper .mv)
      (l.ni.mono (fun _ hq => ⟨hq.2, hq.1.2⟩)) (.const _)
  have hm : MapsTo φ T.times S.times := by
    intro q hq
    unfold φ
    split
    · exact S.slots_subset_times ⟨l.index (by assumption), l.time hq.2⟩
    · exact l.mapsGrid (mem_Iic.mpr le_rfl)
  have hp : T.ValidPath e big f :=
    ⟨fun hq => h'.valid.good (hm hq), h'.valid.ni.comp hn hm⟩
  have hb {i} (hi : i < T.n) := l.boundary (f := y) (fun _ => h'.trace.join) hi
  have slot {i} (hi : i < T.n) (t) : f (i, t) = y (k i, τ t) := congrArg y (ite_eq_left hi)
  have last t : f (T.n, t) = y (grid T.n) := congrArg y (ite_eq_right (lt_irrefl T.n))
  have left {i} (hi : i ≤ T.n) : f (i, 0) = y (grid i) := by
    rcases hi.lt_or_eq with hi | rfl
    · exact (slot hi _).trans (hb hi).1
    · exact last _
  have he : EqOn (T.solve e F w u) f T.times := by
    refine (h.unique hp ⟨(left zero_le).trans h0, fun hi => ?_, fun _ => ?_,
      fun {i t} hi ht b p => ?_⟩).symm
    · rw [slot hi, left (Hyper.hsucc_le hi), (hb hi).2]
    · rw [last, last]
    · change HasDerivAt _ (T.vector e F u (i, t) (f (i, t)) b p) _
      rw [hv i hi t ht _ (hp.slot (q := (i, t)) ⟨hi, ht⟩)]
      simp only [slot hi]
      exact (h'.trace.deriv (l.index hi) (l.time ht) b p).scomp t (l.deriv t)
  exact ⟨(he T.end_mem).trans (last 0),
    fun _ hi t ht => (he (mem_times.mpr ⟨hi.le, ht⟩)).trans (slot hi t)⟩

/-- Correspondence with an interval of slots. -/
theorem Run.span (h : T.Run e big F w u) (h' : S.Run e big G w' v)
    (a : Hyper ℕ) (hle : a + T.n ≤ S.n)
    (h0 : S.solve e G w' v (a, 0) = w)
    (hv : ∀ i < T.n, ∀ t ∈ collar, ∀ x : State, x.Good e big →
      T.vector e F u (i, t) x = S.vector e G v (a + i, t) x) :
    T.finish e F w u = S.solve e G w' v (a + T.n, 0) ∧
      ∀ i < T.n, ∀ t ∈ collar, T.solve e F w u (i, t) = S.solve e G w' v (a + i, t) := by
  -- Avoid elaborating with expected type (expensive unification).
  have hs := h.link h' (Link.span hle) (by rw [add_zero, h0])
    (fun i hi t ht x hx => (hv i hi t ht x hx).trans (one_smul ..).symm)
  exact hs

theorem Run.stationary (h : T.Run e big F w u)
    (hv : ∀ q ∈ T.slots, T.vector e F u q w = 0)
    {q} (hq : q ∈ T.times) : T.solve e F w u q = w := by
  have hf : T.ValidPath e big (fun _ => w) := ⟨fun _ => h.init, .const h.init.ok⟩
  refine (h.unique hf ?_ hq).symm
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun {i t} hi ht b p => ?_⟩
  change HasDerivAt _ (T.vector e F u (i, t) w b p) _
  rw [hv _ (mem_slots.mpr ⟨hi, ht⟩)]
  exact hasDerivAt_const ..

theorem Run.same (h : T.Run e big F w u) (h' : S.Run e big G w v)
    (hn : T.n = S.n)
    (hv : ∀ q ∈ T.slots, ∀ x : State, x.Good e big →
      T.vector e F u q x = S.vector e G v q x) :
    T.finish e F w u = S.finish e G w v ∧
      EqOn (T.solve e F w u) (S.solve e G w v) T.slots := by
  have eq := h.span h' 0 (by rw [zero_add, hn]) h'.trace.zero
    (fun i hi t ht => by rw [zero_add]; exact hv _ (mem_slots.mpr ⟨hi, ht⟩))
  simp only [zero_add] at eq
  exact ⟨by rw [eq.1, hn, finish], fun _ hq => eq.2 _ hq.1 _ hq.2⟩

/-- Running forward then with reversed slots returns to the starting point. -/
theorem Run.finish_reverse (h : T.Run e big F w u)
    (h' : S.Run e big G (T.finish e F w u) v)
    (hn : S.n = T.n)
    (hv : ∀ i < T.n, ∀ t ∈ collar, ∀ x : State, x.Good e big →
      S.vector e G v (i, t) x = - T.vector e F u (T.n - 1 - i, 1 - t) x) :
    S.finish e G (T.finish e F w u) v = w := by
  rw [(h'.link h (Link.reverse hn) (by rw [tsub_zero]; rfl)
    (fun i hi t ht x hx => by rw [neg_one_smul, hv i (hi.trans_le hn.le) t ht x hx])).1,
    hn, tsub_self, h.trace.zero]

theorem Run.slot_eq (h : T.Run e big F w u) (h' : S.Run e big G w' v)
    {i j} (hi : i < T.n) (hj : j < S.n)
    (h0 : T.solve e F w u (i, 0) = S.solve e G w' v (j, 0))
    (hv : ∀ t ∈ collar, ∀ x : State, x.Good e big →
      T.vector e F u (i, t) x = S.vector e G v (j, t) x)
    {t} (ht : t ∈ collar) :
    T.solve e F w u (i, t) = S.solve e G w' v (j, t) := by
  let σ (q : Slot) := (i, q.2)
  let R : Tape := ⟨1, fun q => T.scene (σ q), fun _ => T.gain i⟩
  have hs : MapsTo σ R.slots T.slots := fun _ h => ⟨hi, h.2⟩
  have g : R.Run e big F (T.solve e F w u (i, 0)) u :=
    { h with
      tape := ⟨Hyper.small_one, fun hq => h.tape.scene (hs hq),
        h.tape.ni_scene.comp ((NearlyInternalOn.const i).prod NearlyInternalOn.id.snd) hs,
        .const _, fun _ => h.tape.bound hi⟩
      physical := fun hb _ hq => h.physical hb _ (hs hq)
      init := h.valid.slot ⟨hi, zero_collar⟩ }
  have z {k} (hk : k < R.n) : k = 0 := by
    change k < 1 at hk; transfer p [hk]; omega
  simpa only [add_zero] using
    ((g.span h i (Hyper.hsucc_le hi) rfl
      (fun _ hk => by rw [z hk, add_zero]; intros; rfl)).2 0 zero_lt_one t ht).symm.trans
    ((g.span h' j (Hyper.hsucc_le hj) h0.symm
      (fun _ hk => by rw [z hk, add_zero]; exact hv)).2 0 zero_lt_one t ht)

end Tape

end Restrict

/-!
## Playback on schedules

Schedules give admissible tapes, and concatenation, formal inversion
and dilation act on solutions as expected.
-/

section Read

namespace Reader

open Asymptotic.Hyper

variable {e : EvalParams} {α : Type} {r : Reader α}

variable {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀] {s : Set ι}

theorem ni_evtTime {v : ι → Excursion.Event α} {t : ι → 𝓡}
    (hv : NearlyInternalOn v s) (ht : NearlyInternalOn t s) :
    NearlyInternalOn (fun i => evtTime (v i) (t i)) s := by
  have hd : NearlyInternalOn (fun i => (v i).dur) s := by ni_hyper; exact hv
  exact (NearlyInternalOn.cut_lt hd (NearlyInternalOn.const 0)).ni_ite .mv
    ((NearlyInternalOn.const _).sub (ht.mono (fun _ hi => hi.1))) (ht.mono (fun _ hi => hi.1))

variable [Inhabited α]

section
variable {A : ι → Excursion.Schedule α} (hA : NearlyInternalOn A s)
include hA

lemma ni_dispatch {q : ι → Slot} (hq : NearlyInternalOn q s) :
    NearlyInternalOn
      (fun i => (((A i).get (q i).1).atom, evtTime ((A i).get (q i).1) (q i).2)) s := by
  have hv : NearlyInternalOn (fun i => (A i).get (q i).1) s := by ni_hyper; exact hA; exact hq.fst
  exact NearlyInternalOn.prod (by ni_hyper; exact hA; exact hq.fst) (ni_evtTime hv hq.snd)

lemma ni_gain {q : ι → Hyper ℕ} (hq : NearlyInternalOn q s)
    (hd : ∀ i ∈ s, ((A i).get (q i)).dur.Slow) :
    NearlyInternalOn (fun i => ((A i).get (q i)).dur.col) s :=
  NearlyInternalOn.hcol (by ni_hyper; exact hA; exact hq) (fun _ hi => (hd _ hi).moderate)

end

lemma NIFam.ni_tape {r : ι → Reader α} (hr : NIFam e r s)
    {A : ι → Excursion.Schedule α} (hA : NearlyInternalOn A s)
    (hf : ∀ i ∈ s, (r i).Fits (A i)) :
    Tape.NIFam e (fun i => (r i).tape (A i)) s where
  n := show NearlyInternalOn (fun i => (A i).length) s from by ni_hyper; exact hA
  scene := Scene.NIFam.comp hr
    (NearlyInternalOn.id.fst.prod (ni_dispatch
      (hA.comp NearlyInternalOn.id.fst (fun _ h => h.1)) NearlyInternalOn.id.snd))
    (fun _ h => ⟨h.1, (hf _ h.1).atom (Hyper.get_mem h.2.1), evtTime_mem _ h.2.2⟩)
  gain := ni_gain (hA.comp NearlyInternalOn.id.fst (fun _ h => h.1)) NearlyInternalOn.id.snd
    (fun _ h => (hf _ h.1).dur (Hyper.get_mem h.2))

variable {A B : Excursion.Schedule α}

section

variable {X : Type} [AddCommGroup X] [Module 𝓡 X] {allow : Hyper α → Prop}

/-- Driver in slot coordinates. Signed speed multiplies a rate evaluated
at the atom and its local time; for negative duration local time is reversed. -/
def drive (k : Hyper α → 𝓡 → X) (u : 𝓡) (a : Excursion.Event α) (t : 𝓡) : X :=
  (u * a.dur.col) • k a.atom (evtTime a t)

lemma drive_back (ha : Excursion.ScheduleFits allow A) {i} (hi : i < A.length)
    (k : Hyper α → 𝓡 → X) (u t : 𝓡) :
    drive k u (A.back.get i) t = -drive k u (A.get (A.length - 1 - i)) (1 - t) := by
  let j := A.length - 1 - i
  have hj : j < A.length := Tape.pred_sub_lt hi
  have hget :
      (A.back.get i).atom = (A.get j).atom ∧
      (A.back.get i).dur = -(A.get j).dur := by
    unfold j at hj ⊢
    transfer k [hi, hj]
    simp [Excursion.Word.back, List.getD, List.getElem_reverse, hi, hj, Excursion.Evt.flip]
  rw [drive, drive, hget.1, hget.2, (ha.dur (Hyper.get_mem hj)).moderate.col_neg,
    mul_neg, neg_smul]
  by_cases hd : (A.get j).dur = 0
  · simp [show A.length - 1 - i = j from rfl, hd]
  have ht : evtTime (A.back.get i) t = evtTime (A.get j) (1 - t) := by
    rcases lt_or_gt_of_ne hd with h | h <;> simp [evtTime, hget.2, h, not_lt.mpr h.le]
  rw [ht]

lemma drive_dil (ha : Excursion.ScheduleFits allow A) {d : Hyper ℝ} (hd : 0 < d) (hs : d.Slow)
    {i} (hi : i < A.length) (k : Hyper α → 𝓡 → X) (u t : 𝓡) :
    drive k u ((A.dil d).get i) t = drive k (d.col * u) (A.get i) t := by
  have hget :
      ((A.dil d).get i).atom = (A.get i).atom ∧
      ((A.dil d).get i).dur = d * (A.get i).dur := by
    transfer k [hi]
    simp [Excursion.Word.dil, List.getD, hi, Excursion.Evt.scale]
  have ht : evtTime ((A.dil d).get i) t = evtTime (A.get i) t := by
    simp [evtTime, hget.2, mul_neg_iff, hd, not_lt.mpr hd.le]
  rw [drive, drive, hget.1, hget.2, ht,
    hs.moderate.col_mul (ha.dur (Hyper.get_mem hi)).moderate, ← mul_assoc, mul_comm u]

end

lemma OK.tape_ok (hr : r.OK e) (ha : r.Fits A) : (r.tape A).OK e where
  small := ha.length
  scene hq := hr.ok (ha.atom (Hyper.get_mem hq.1)) _ (evtTime_mem _ hq.2)
  ni_scene := hr.ni.comp (ni_dispatch (NearlyInternalOn.const A) NearlyInternalOn.id)
    (fun _ hq => ⟨ha.atom (Hyper.get_mem hq.1), evtTime_mem _ hq.2⟩)
  ni_gain := ni_gain (NearlyInternalOn.const A) NearlyInternalOn.id
    (fun _ hi => ha.dur (Hyper.get_mem hi))
  bound hi := (ha.dur (Hyper.get_mem hi)).norm_col

variable {big : Bool} {F : Force} {w : State} {u : 𝓡}

lemma Safe.tape_phys (hr : r.Safe e big) (hb : big = true) (ha : r.Fits A) :
    (r.tape A).Physical e :=
  fun _ hq => hr.physical hb (ha.atom (Hyper.get_mem hq.1)) _ (evtTime_mem _ hq.2)

theorem vector_eq (i t x) :
    (r.tape A).vector e F u (i, t) x =
      drive (fun a s => (r.scene a s).rhs x F e) u (A.get i) t := rfl

@[local simp]
theorem tape_n : (r.tape A).n = A.length := rfl

/-- Hypotheses granting composition, inversion and rescaling. -/
structure PlayLaws (e : EvalParams) (big : Bool) (r : Reader α)
    (F : Force) (w : State) (u : 𝓡) : Prop where
  reader : r.Safe e big
  force : F.OK e
  init : w.Good e big
  clock : ‖u‖ ≤ e.radius big

omit [Inhabited α] in
theorem Safe.play (hr : r.Safe e big) (hF : F.OK e) (hw : w.Good e big)
    (hu : ‖u‖ ≤ e.radius big) : PlayLaws e big r F w u :=
  ⟨hr, hF, hw, hu⟩

namespace PlayLaws

variable (hp : PlayLaws e big r F w u)
include hp

theorem run (ha : r.Fits A) : (r.tape A).Run e big F w u :=
  ⟨hp.reader.ok.tape_ok ha, (hp.reader.tape_phys · ha), hp.force, hp.init, hp.clock⟩

variable [NearlyInternal.ColKernelTheory]

theorem solve_append_start (ha : r.Fits A) (hb : r.Fits B) :
    (r.tape (A ++ B)).solve e F w u (A.length, 0) = (r.tape A).finish e F w u := by
  have h := hp.run (ScheduleFits.append ha hb)
  simpa using ((hp.run ha).span h 0 (by simp) h.trace.zero
    (fun i hi t _ x _ => by rw [zero_add, vector_eq, vector_eq, Hyper.get_append_inl hi])).1.symm

lemma append (ha : r.Fits A) (hb : r.Fits B) :
    (r.tape (A ++ B)).finish e F w u =
      (r.tape B).finish e F ((r.tape A).finish e F w u) u := by
  have h := (hp.run hb).withInit (hp.run ha).finish_good
  rw [(h.span (hp.run (ScheduleFits.append ha hb)) A.length (by simp)
    (hp.solve_append_start ha hb)
    (fun i _ t _ x _ => by rw [vector_eq, vector_eq, Hyper.get_append_inr])).1]
  simp [Tape.finish]

lemma back (ha : r.Fits A) :
    (r.tape A.back).finish e F ((r.tape A).finish e F w u) u = w := by
  have h := hp.run ha
  refine h.finish_reverse ((hp.run (ScheduleFits.back ha)).withInit h.finish_good) (by simp) ?_
  intro i hi t _ x _
  rw [tape_n] at *
  rw [vector_eq, vector_eq, drive_back ha hi]

lemma dil (ha : r.Fits A) {d : Hyper ℝ} (hd : 0 < d) (hs : d.Slow) :
    (r.tape (A.dil d)).finish e F w u = (r.tape A).finish e F w (d.col * u) := by
  have hdu : ‖d.col * u‖ ≤ e.radius big :=
    um_mul_left hs.norm_col hp.clock
  refine ((hp.run (ScheduleFits.dil ha hs)).same { hp.run ha with clock := hdu } (by simp) ?_).1
  rintro ⟨i, t⟩ hq x _
  have hi : i < A.length := by simpa using (Tape.mem_slots.mp hq).1
  rw [vector_eq, vector_eq, drive_dil ha hd hs hi]

end PlayLaws
end Reader

end Read

/-!
## Tiny-clock actions

The schedule solver gives analytic actions, on states and
(pointwise) on discs of states.
-/

namespace Reader

variable {e : EvalParams}

private lemma norm_obs {z : 𝓡} (h : ‖z‖ ≤ e.R) : ‖normalizer e * z‖ ≤ 1 :=
  (obs_le e).mpr (by simpa)

namespace TestDisk

/-- NI of a disc test from pointwise NI. -/
theorem ni {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀] {s : Set ι}
    {w : ι → 𝓡 → State}
    (hw : ∀ i ∈ s, State.Disk e (w i))
    (h : ∀ z, ‖z‖ < 1 → ∀ j : Test, NearlyInternalOn (fun i => j.eval (w i z)) s) (k : TestDisk) :
    NearlyInternalOn (fun i => k.eval (w i)) s := by
  have ht (j) : NearlyInternalOn (fun i => (tangent j).eval (w i)) s := by
    simp only [eval_tangent]
    exact BDisc.ni_dcoeff (fun _ hi => (hw _ hi).test j) (fun _ hz => h _ hz j) 1
  have h0 := h 0 (by simp)
  cases k with
  | zero j => exact h0 j
  | tangent j => exact ht j
  | high j z hz =>
    exact ((h _ hz j).sub (h0 j)).sub ((NearlyInternalOn.const z).mul (ht j))

theorem bdisc {w : 𝓡 → 𝓡 → State}
    (hw : ∀ i, ‖i‖ < 1 → State.Disk e (w i))
    (h : ∀ z, ‖z‖ < 1 → State.Disk e (fun i => w i z)) (k : TestDisk) :
    BDisc (fun i => k.eval (w i)) e.R := by
  refine Disc.bdisc ?_ (fun _ hi => k.bound (hw _ hi))
  have ht (j) : Disc (fun i => (tangent j).eval (w i)) := by
    simp only [eval_tangent]
    exact (BDisc.param_dcoeff
      (fun _ hz => (h _ hz).test j) (fun _ hi => (hw _ hi).test j) 1).disc
  have h0 (j) := ((h 0 (by simp)).test j).disc
  cases k with
  | zero j => exact h0 j
  | tangent j => exact ht j
  | high j z hz =>
    exact (((h _ hz).test j).disc.sub (h0 j)).sub ((Disc.const z).mul (ht j))

end TestDisk

variable {α : Type}

private lemma bdisc_obs {f : 𝓡 → 𝓡} (h : BDisc f e.R) :
    BDisc (fun z => normalizer e * f z) 1 :=
  ((Disc.const _).mul h.disc).bdisc fun _ hz => norm_obs (h.norm_le hz)

variable [Inhabited α] [NearlyInternal.ColKernelTheory]

theorem NIFam.ni_action {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀] {s : Set ι}
    {r : ι → Reader α} (hr : NIFam e r s) (ho : ∀ i ∈ s, (r i).OK e)
    {U : ι → Excursion.Schedule α} (nu : NearlyInternalOn U s) (fit : ∀ i ∈ s, (r i).Fits (U i))
    {F : Force} (hF : F.OK e) {w : State} (hw : w.OK e) {u : 𝓡} (hu : ‖u‖ < 1) :
    State.NIFam (fun i => ((r i).action e F).sig (U i) u w) s :=
  Tape.RunNI.ni_finish (big := false)
    ⟨fun hi => ((ho _ hi).tape_ok (fit _ hi)).tiny hF hw hu.le,
      hr.ni_tape nu fit, .const hF, .const hw, NearlyInternalOn.const _⟩

variable {r : Reader α} (hr : r.OK e) {A : Excursion.Schedule α}
include hr

theorem OK.sig_disk {F : 𝓡 → Force} (hF : Force.Disk e F)
    (ha : r.Fits A) {u} (hu : BDisc u 1) {w} (hw : State.Disk e w) :
    State.Disk e (fun z => (r.action e (F z)).sig A (u z) (w z)) := by
  exact Tape.disk (fun _ hz => (hr.tape_ok ha).tiny (hF.ok hz) (hw.ok hz) (hu.norm_le hz))
    hF.plot hw.plot ((Disc.const _).mul hu.disc) (Tape.end_mem _)

section

variable {F : Force} (hF : F.OK e) {u : 𝓡} {w : State}
include hF

private lemma ni_action (hu : ‖u‖ < 1) (hw : w.OK e) :
    State.NIFam (fun A => (r.action e F).sig A u w) {A | r.Fits A} :=
  (NIFam.const hr).ni_action (fun _ _ => hr) NearlyInternalOn.id (fun _ ha => ha) hF hw hu

omit [Inhabited α] [NearlyInternal.ColKernelTheory] in
private lemma play (hu : ‖u‖ < 1) (hw : w.OK e) :
    PlayLaws e false r F w (e.clock * u) :=
  hr.safe.play hF hw.good (e.tiny_clock hu.le)

theorem OK.action_laws : (r.action e F).Laws where
  atlas := ⟨{
    plot := State.Disk e
    const h := State.OK.disk_const h
    maps h := fun _ => h.ok
    disc h j := bdisc_obs (h.test j)
    act ha hu := hr.sig_disk hF.disk_const ha hu.disc }⟩
  ni _ _ hu hw j := (NearlyInternalOn.const _).mul ((ni_action hr hF hu hw).test j)
  lip _ _ _ _ _ ha hu hw hv h := (action_near ..).mpr
    (((play hr hF hu hw).run ha).lip hv ((action_near ..).mp h) (Tape.end_mem _))
  nil _ _ hu hw := (action_agrees ..).mpr (by
    have h := ((play hr hF hu hw).run ScheduleFits.nil)
    simp only [action, Tape.finish]
    rw [show (r.tape Hyper.nil).n = 0 from Hyper.length_nil]
    exact h.trace.zero)
  zero _ _ ha hw := (action_agrees ..).mpr
    (((play hr hF (u := 0) (by simp) hw).run ha).stationary
      (fun _ _ => by simp [Tape.vector]) (Tape.end_mem _))
  append _ _ _ _ ha hb hu hw := (action_agrees ..).mpr ((play hr hF hu hw).append ha hb)
  back _ _ _ ha hu hw := (action_agrees ..).mpr ((play hr hF hu hw).back ha)
  dil _ _ _ ha hu hw d hd hs := (action_agrees ..).mpr (by
    simp only [action]
    rw [(play hr hF hu hw).dil ha hd hs, mul_left_comm d.col])

end

section

variable {F : 𝓡 → Force} (hF : Force.Disk e F)
include hF

private lemma disk_maps (ha : r.Fits A) {u : 𝓡} (hu : ‖u‖ < 1) {w} (hw : State.Disk e w) :
    State.Disk e ((r.diskAction e F).sig A u w) :=
  hr.sig_disk hF ha ((BDisc.const u).weaken hu.le) hw

theorem OK.diskAction_laws : (r.diskAction e F).Laws where
  atlas := ⟨{
    plot w := (∀ t, ‖t‖ < 1 → State.Disk e (w t)) ∧
      ∀ z, ‖z‖ < 1 → State.Disk e (fun t => w t z)
    const h := ⟨fun _ _ => h, fun _ hz => (State.Disk.ok h hz).disk_const⟩
    maps h t ht := h.1 t ht
    disc h k := bdisc_obs (k.bdisc h.1 h.2)
    act ha hu h :=
      ⟨fun _ ht => disk_maps hr hF ha (hu.maps ht) (h.1 _ ht),
        fun _ hz => hr.sig_disk (hF.ok hz).disk_const ha hu.disc (h.2 _ hz)⟩ }⟩
  ni _ _ hu hw k := (NearlyInternalOn.const _).mul (k.ni
    (fun _ ha => disk_maps hr hF ha hu hw)
    (fun _ hz => (ni_action hr (hF.ok hz) hu (State.Disk.ok hw hz)).test))
  lip _ _ _ _ _ ha hu hw hv h :=
    (diskAction_near r F (disk_maps hr hF ha hu hw) (disk_maps hr hF ha hu hv)).mpr
      (fun _ hz => ((play hr (hF.ok hz) hu (State.Disk.ok hw hz)).run ha).lip
        (State.Disk.ok hv hz) ((diskAction_near r F hw hv).mp h _ hz) (Tape.end_mem _))
  nil _ _ hu hw := (diskAction_agrees ..).mpr fun _ hz => eq_of_action_agrees
    ((hr.action_laws (hF.ok hz)).nil hu (State.Disk.ok hw hz))
  zero _ _ ha hw := (diskAction_agrees ..).mpr fun _ hz => eq_of_action_agrees
    ((hr.action_laws (hF.ok hz)).zero ha (State.Disk.ok hw hz))
  append _ _ _ _ ha hb hu hw := (diskAction_agrees ..).mpr fun _ hz => eq_of_action_agrees
    ((hr.action_laws (hF.ok hz)).append ha hb hu (State.Disk.ok hw hz))
  back _ _ _ ha hu hw := (diskAction_agrees ..).mpr fun _ hz => eq_of_action_agrees
    ((hr.action_laws (hF.ok hz)).back ha hu (State.Disk.ok hw hz))
  dil _ _ _ ha hu hw _ hd hs := (diskAction_agrees ..).mpr fun _ hz => eq_of_action_agrees
    ((hr.action_laws (hF.ok hz)).dil ha hu (State.Disk.ok hw hz) hd hs)

end

end Reader

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
