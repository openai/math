module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Loading
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Read
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.DepthRateTheorem
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.PolarMotion

/-!
# Correction by peeling

This file also records basic run lemmas (for inputs satisfying
`Fit`), the splice identity giving the endpoint match, and
some elementary bookkeeping for the Skein.

Peeling gives the desired planarity of the correction only for tiny
clocks. Use extrapolation, as provided by small curl throughout the
tension disc.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

public section

/-! ## Estimates while running a page -/

section
variable {e : EvalParams} {δ : ℝ} {s s' : Spool} {T : Tape}
  {u : 𝓡} {q : Slot} {f : 𝓡 → Spool}

lemma EvalParams.one_radius (e : EvalParams) : 1 ≤ e.radius true :=
  one_le_pow₀ e.one_lt.le

namespace Spool

lemma ext (hw : s.w = s'.w) (hF : s.F = s'.F) : s = s' := by
  cases s; cases s'; exact congrArg₂ mk hw hF

lemma during_end (s : Spool) (T : Tape) (e : EvalParams) (u : 𝓡) :
    s.during T e u (T.n, 0) = s.run T e u := rfl

namespace Fit

variable (h : s.Fit e δ)
include h

lemma good : s.w.Good e true :=
  h.state.good_big h.smallCurl

lemma runSetup (ht : T.OK e) (hp : T.Physical e) (hu : ‖u‖ ≤ 1) :
    T.Run e true s.F s.w u :=
  ⟨ht, fun _ => hp, h.force, h.good, hu.trans e.one_radius⟩

variable [NearlyInternal.ColKernelTheory]

lemma during (ht : T.OK e) (hp : T.Physical e) (hu : ‖u‖ ≤ 1)
    (hq : q ∈ T.times) : (s.during T e u q).Fit e δ := by
  have k := h.runSetup ht hp hu
  have a (b p) : e.L ^ 3 * e.R * ‖s.F.a b p‖ ≤ e.L⁻¹ ^ 48 * δ ^ 2 := by
    trop [h.tiny b p, e.R_pos, e.one_lt, h.floor]
  have b (b p) : e.L ^ 3 * e.R ^ 2 * ‖s.F.a b p‖ ≤ e.L⁻¹ ^ 48 * δ := by
    trop [h.tiny b p, e.R_pos, e.one_lt, h.floor]
  unfold Spool.during
  exact { h with
    state := (k.valid.good hq).ok
    x := fun i p => um_pass
      ((k.change_x hq a h.N i p).trans (by trop [e.one_lt, h.pos])) (h.x i p)
    dx := fun i p => um_pass
      ((k.change_dx hq b h.curl i p).trans (by trop [e.one_lt, h.pos])) (h.dx i p)
    N := fun i p => um_pass ((k.change_N hq i p).trans (a i p)) (h.N i p)
    curl := fun i p => um_pass (k.change_curl b hq i p) (h.curl i p)
    supp_N := fun i => InTube.of_zero fun p hp => by
      simpa only [(h.supp_a i).eq_zero hp, (h.supp_N i).eq_zero hp,
        sub_zero, norm_zero, mul_zero, norm_le_zero_iff] using k.change_N hq i p }

lemma run (ht : T.OK e) (hp : T.Physical e) (hu : ‖u‖ ≤ 1) :
    (s.run T e u).Fit e δ :=
  h.during ht hp hu T.end_mem

end Fit

lemma Plot.during [NearlyInternal.ColKernelTheory] (h : Plot f) (hf : ∀ z, ‖z‖ < 1 → (f z).Fit e δ)
    (ht : T.OK e) (hp : T.Physical e) (hu : ‖u‖ ≤ 1)
    (hq : q ∈ T.times) :
    Plot (fun z => (f z).during T e u q) :=
  ⟨(Tape.disk (fun _ hz => (hf _ hz).runSetup ht hp hu) h.2 h.1 (.const u) hq).plot, h.2⟩

lemma Plot.run [NearlyInternal.ColKernelTheory] (h : Plot f) (hf : ∀ z, ‖z‖ < 1 → (f z).Fit e δ)
    (ht : T.OK e) (hp : T.Physical e) (hu : ‖u‖ ≤ 1) :
    Plot (fun z => (f z).run T e u) :=
  h.during hf ht hp hu T.end_mem

lemma Launch.state (h : Launch e δ f) : State.Disk e (fun z => (f z).w) :=
  ⟨fun hz => (h.fit hz).state, h.plot.1⟩

lemma Launch.force (h : Launch e δ f) : Force.Disk e (fun z => (f z).F) :=
  ⟨fun hz => (h.fit hz).force, h.plot.2⟩

end Spool

/-! ## Page API -/

/-- Undo the second part of a correction run, backwards then forwards. -/
lemma Reader.PlayLaws.splice [NearlyInternal.ColKernelTheory] {α : Type} [Inhabited α] {r : Reader α}
    {big : Bool} {F : Force} {w : State} (h : r.PlayLaws e big F w u)
    {A B : Excursion.Schedule α} (ha : r.Fits A) (hb : r.Fits B) :
    (r.tape B).finish e F ((r.tape (A ++ B.back)).finish e F w u) u =
      (r.tape A).finish e F w u := by
  rw [h.append ha (ScheduleFits.back hb)]
  have k := h.reader.play h.force (h.run ha).finish_good h.clock
  have j := k.back (ScheduleFits.back hb)
  rw [Asymptotic.Hyper.back_back] at j
  exact j

namespace Page

variable {e' : EvalParams} {P Q : Page} {p : Pass} {A : Excursion.Schedule Excursion.Spot}

lemma Above.correction (ha : P.Above e e' p Q) (h : P.OK e) :
    P.reader.Fits P.correction :=
  ScheduleFits.append h.short (ScheduleFits.back (ScheduleFits.append ha.graft ha.join))

namespace OK

variable (h : P.OK e)
include h

lemma play (hs : s.Fit e δ) (hu : ‖u‖ ≤ 1) :
    P.reader.PlayLaws e true s.F s.w u :=
  h.safe.play hs.force hs.good (hu.trans e.one_radius)

variable [NearlyInternal.ColKernelTheory]

lemma fit (hs : s.Fit e δ) (hu : ‖u‖ ≤ 1) (ha : P.reader.Fits A) :
    (s.run (P.reader.tape A) e u).Fit e δ :=
  hs.run (h.ok.tape_ok ha) (h.tape_phys rfl ha) hu

lemma correct (hs : s.Fit e δ) (hu : ‖u‖ ≤ 1) (hc : P.reader.Fits P.correction) :
    (P.correct s e u).Fit e δ :=
  h.fit hs hu hc

lemma latch (hs : s.Fit e δ) (hu : ‖u‖ ≤ 1) (ha : P.Above e e' p Q) :
    (P.latch s e u).Fit e δ :=
  h.fit (h.correct hs hu (ha.correction h)) hu ha.graft

/-- Running the joining tape from the latch gives the original mark. -/
lemma latch_join (hs : s.Fit e δ) (hu : ‖u‖ ≤ 1) (ha : P.Above e e' p Q) :
    (P.latch s e u).run (P.reader.tape P.join) e u = P.mark s e u := by
  have moved := (h.play (h.correct hs hu (ha.correction h)) hu).append ha.graft ha.join
  exact Spool.ext (moved.symm.trans
    ((h.play hs hu).splice h.short (ScheduleFits.append ha.graft ha.join))) rfl

lemma plot_correct (hf : Spool.Plot f) (hs : ∀ z, ‖z‖ < 1 → (f z).Fit e δ)
    (hu : ‖u‖ ≤ 1) (hc : P.reader.Fits P.correction) :
    Spool.Plot (fun z => P.correct (f z) e u) :=
  hf.run hs (h.ok.tape_ok hc) (h.tape_phys rfl hc) hu

end OK

end Page

end

/-! ## Chain basics -/

namespace Skein

variable (r : Skein) {lo : ℕ}

lemma delta_self : r.delta r.top = 1 := by
  rw [delta, Nat.sub_self, pow_zero]

lemma squeeze_self : r.squeeze r.top = 1 := by
  rw [squeeze, Nat.sub_self, pow_zero]

lemma delta_step (h : lo < r.top) :
    r.delta lo = r.delta (lo + 1) * r.pass.factor⁻¹ := by
  rw [delta, delta, show r.top - lo = r.top - (lo + 1) + 1 by omega, pow_succ]

lemma squeeze_step (h : lo < r.top) :
    r.squeeze lo = r.squeeze (lo + 1) * r.pass.squeeze := by
  rw [squeeze, squeeze, show r.top - lo = r.top - (lo + 1) + 1 by omega, pow_succ]

variable (e : ℕ → EvalParams)

namespace OK

variable {r e} (h : r.OK e)
include h

lemma L_eq (hl : lo ≤ r.top) : (e lo).L = (e r.top).L := by
  induction hl using Nat.decreasingInduction with
  | self => rfl
  | of_succ lo hl ih => exact (h.above hl).L_eq.trans ih

lemma correction {i} (hi : i < r.top) :
    (r.page (i + 1)).reader.Fits (r.page (i + 1)).correction :=
  (h.above hi).correction (h.page hi)

end OK

end Skein

end

/-! ## Extrapolation for peeling -/

namespace ClockProof

variable {A : ℝ} {u : 𝓡} {e : EvalParams}

/-- Extrapolate from tiny clocks: if a family of clock functions is controlled analytic
on the full disc, membership in a given `Shade` continues to any clock of norm at most one. -/
lemma shade {I : Type} {I₀ : ℕ → Type} [Model I I₀] (S : Shade I) {g : 𝓡 → I → 𝓡}
    (hu : ‖u‖ ≤ 1)
    (hg : ∀ c : 𝓡, ‖c‖ = e.radius true → ∀ i, BDisc (fun x => g (c * x) i) A)
    (h : ∀ x : 𝓡, ‖x‖ < 1 → S.fit (g (e.clock * x)) 0) :
    S.fit (g u) 0 := by
  -- Choose a single clock disc containing both u and the tiny disc.
  obtain ⟨c, hc⟩ := NormSurj.exists_eq (K := 𝓡) (e.radius_pos true)
  have h1 : 1 < ‖c‖ := hc.symm ▸ (show 1 < e.L ^ 2 from one_lt_pow₀ e.one_lt (by decide))
  have hp := zero_lt_one.trans h1
  have ne := norm_pos_iff.mp hp
  have tiny : ‖e.clock‖ ≤ 1 := by
    rw [e.norm_clock]
    exact pow_le_one₀ (inv_pos.mpr e.R_pos).le (inv_le_one_of_one_le₀ e.R_gt.le)
  let a := e.clock / c
  have small : ‖a‖ ≤ 1 := by
    dsimp only [a]; rw [norm_div]
    exact (div_le_one hp).mpr (tiny.trans h1.le)
  have hz : ‖u / c‖ < 1 := by rw [norm_div]; exact (div_lt_one hp).mpr (hu.trans_lt h1)

  rw [← mul_div_cancel₀ u ne]
  refine S.of_dcoeff (hg c hc) (fun n => ?_) hz
  -- Get coefficients from the tiny disc by scaling.
  have k := S.fit_dcoeff (fun i => (hg c hc i).scale small)
    (fun x hx => by
      rw [← mul_assoc, show c * a = _ from mul_div_cancel₀ _ ne]
      exact h x hx) n
  have nz : a ^ n ≠ 0 := pow_ne_zero n (div_ne_zero e.clock_ne ne)
  refine S.congr (S.const_mul (a ^ n)⁻¹ k) fun i => ?_
  rw [dcoeff_scale_any (f := fun x => g (c * x) i) (a := a), smul_eq_mul, inv_mul_cancel_left₀ nz]

/-- The same, for equality of values to a constant. -/
lemma eq {g : 𝓡 → 𝓡} {w : 𝓡}
    (hu : ‖u‖ ≤ 1)
    (hg : ∀ c : 𝓡, ‖c‖ = e.radius true → BDisc (fun x => g (c * x)) A)
    (h : ∀ x : 𝓡, ‖x‖ < 1 → g (e.clock * x) = w) :
    g u = w :=
  shade (A := max A ‖w‖) (e := e) (g := fun x b => cond b (g x) w)
    (Shade.equal true false) hu
    (fun c hc => fun
      | false => ((BDisc.const w).weaken (le_max_right ..))
      | true => ((hg c hc).weaken (le_max_left ..))) h

lemma radius {c x : 𝓡} (hc : ‖c‖ = e.radius true) (hx : ‖x‖ < 1) :
    ‖c * x‖ ≤ e.radius true := by
  rw [norm_mul, ← hc]
  exact mul_le_of_le_one_right (norm_nonneg _) hx.le

variable [NearlyInternal.ColKernelTheory] {T : Tape} {s : Spool} {f : 𝓡 → Spool} {δ : ℝ}
  (ht : T.OK e) (hp : T.Physical e)

include ht hp

lemma clock (hs : s.w.Good e true) (hf : s.F.OK e)
    {c : 𝓡} (hc : ‖c‖ = e.radius true) :
    State.Disk e (fun x => (s.run T e (c * x)).w) :=
  Tape.disk (big := true) (fun _ hx => ⟨ht, fun _ => hp, hf, hs, radius hc hx⟩)
    (.const _) (.const _) ((Disc.const _).mul Disc.id) T.end_mem

lemma laced (hu : ‖u‖ ≤ 1) (hs : s.Fit e δ) {U}
    (h : ∀ x, ‖x‖ < 1 → (s.run T e (e.clock * x)).w.Laced U) :
    (s.run T e u).w.Laced U := by
  have test b (j : AsymptoticVector3 → Reader.Test)
      (tiny : ∀ x, ‖x‖ < 1 → (U b).has (fun p => (j p).eval (s.run T e (e.clock * x)).w)) :
      (U b).has (fun p => (j p).eval (s.run T e u).w) :=
    shade (U b).shade (g := fun v p => (j p).eval (s.run T e v).w)
      hu (fun _ hc p => (clock ht hp hs.good hs.force hc).test (j p)) tiny
  exact ⟨fun b i => test b (fun p => ⟨b, p, .x, i⟩) (fun x hx => (h x hx).x b i),
    fun b i => test b (fun p => ⟨b, p, .n, i⟩) (fun x hx => (h x hx).N b i)⟩

/-- The correction's tangent as a function of clock is itself controlled
analytic (use separate analyticity), so equality continues. -/
lemma tangent (hu : ‖u‖ ≤ 1) (hf : Spool.Launch e δ f)
    (j : Reader.Test) {w : 𝓡}
    (h : ∀ x : 𝓡, ‖x‖ < 1 →
      deriv (fun z => j.eval ((f z).run T e (e.clock * x)).w) 0 = w) :
    deriv (fun z => j.eval ((f z).run T e u).w) 0 = w := by
  exact ClockProof.eq (g := fun v => deriv (fun z => j.eval ((f z).run T e v).w) 0) hu
    (fun c hc => Reader.TestDisk.bdisc
      (fun _ hx => Tape.disk (big := true)
        (fun _ hz => ⟨ht, fun _ => hp, (hf.fit hz).force, (hf.fit hz).good, radius hc hx⟩)
        hf.plot.2 hf.plot.1 (.const _) T.end_mem)
      (fun _ hz => clock ht hp (hf.fit hz).good (hf.fit hz).force hc)
      (.tangent j)) h

end ClockProof

open ClockProof

variable {e : EvalParams} {u : 𝓡}

/-- Continue a terminal-state identity using good solution bounds. -/
public lemma Tape.OK.finish_of_tiny [NearlyInternal.ColKernelTheory]
    {T : Tape} {w w' : State} {F : Force}
    (ht : T.OK e) (hp : T.Physical e) (hw : w.Good e true) (hf : F.OK e)
    (h : ∀ x : 𝓡, ‖x‖ < 1 → T.finish e F w (e.clock * x) = w')
    (hu : ‖u‖ ≤ 1) :
    T.finish e F w u = w' := by
  exact Reader.Test.eval_ext fun j => ClockProof.eq (e := e) (A := e.R)
    (g := fun v => j.eval (T.finish e F w v)) hu
    (fun _ hc => (clock (s := ⟨w, F⟩) ht hp hw hf hc).test j)
    (fun x hx => congrArg j.eval (h x hx))

lemma force_guard_leaf {L : Bool → Leaf}
    {F : Force} (hF : F.OK e)
    (hW : ∀ b, (L b).On (F.W b))
    (hd : ∀ b, (L b).On (F.d b))
    (hz : ∀ b p, F.W b p 2 = 0) :
    F.Guard (fun b => Polar.makeThread (L b)) where
  horizontal := hz
  den b {M} hM hiso := by
    intro p
    have mat : Disc (fun t => M ((L b).fly t p)) :=
      (hM.disc_eval p (Polar.disp_disc (L b) p)).disc
    refine (rad_bdisc one_pos (mat.mulVec (hW b p)) (hd b p) (fun t _ => ?_)).disc
    rw [hiso _ _ (hz b _)]
    exact hF.guard b _

public lemma Page.peels_of_correction [NearlyInternal.ColKernelTheory] {P : Page}
    (corr : P.reader.Correction e P.correction) : P.Peels e := by
  intro h hc δ v f hu hf
  obtain ⟨L, hU, hL⟩ := hf.leaf
  let T b := Polar.makeThread (L b)
  have ho : ‖(0 : 𝓡)‖ < 1 := by simp
  have k := corr _ _ hf.state hf.force hf.planar.zero hf.stress T
    (force_guard_leaf (hf.force.ok ho) (hL _ ho).W (hL _ ho).d (hf.fit ho).transverse)
    (fun z hz =>
      ⟨fun b i p => ((hL z hz).state b p).fst.apply i,
       fun b i p => ((hL z hz).state b p).snd.apply i⟩)
    (fun z hz =>
      ⟨fun b i p => ((hL z hz).W b p).apply i,
       (hL z hz).a, (hL z hz).d⟩)

  have ht := h.ok.tape_ok hc
  have hpt := h.tape_phys rfl hc
  have hi : (f 0).Fit e δ := hf.fit ho
  have h0 : P.correct (f 0) e v = f 0 :=
    Spool.ext (ht.finish_of_tiny hpt hi.good hi.force
      (fun x hx => Reader.Test.eval_ext fun j => (k x hx).2 (.zero j) trivial) hu) rfl
  have planar : Spool.Planar (fun z => P.correct (f z) e v) := {
    x := by rw [h0]; exact hf.planar.x
    zero := by rw [h0]; exact hf.planar.zero
    tangent := fun j hj => (tangent ht hpt hu hf j
      (fun x hx => (k x hx).2 (.tangent j) hj)).trans (hf.planar.tangent j hj) }
  refine ⟨⟨h.plot_correct hf.plot (fun _ => hf.fit) hu hc,
    fun hz => h.correct (hf.fit hz) hu hc,
    hf.stress, planar, L, hU, fun z hz => ?_⟩, h0⟩
  have la : ((f z).run (P.reader.tape P.correction) e v).w.Laced T :=
    laced ht hpt hu (hf.fit hz) (fun x hx => (k x hx).1 z hz)
  have hl := hL z hz

  refine ⟨fun b p => ?_, hl.a, hl.W, hl.d⟩
  apply Disc.prodMk
  · exact Disc.pi (fun i => la.x b i p)
  exact Disc.pi (fun i => la.N b i p)

end VorticityPreparation.LaunchDepth

end OAI.MathematicalPhysics.NavierStokes
