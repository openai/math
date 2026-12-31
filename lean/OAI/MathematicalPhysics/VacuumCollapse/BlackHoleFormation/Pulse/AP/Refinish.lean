module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram.RamStage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.ThinBox
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Moll

/-!
# Smooth approximation of AP solutions

With a smooth corner and smooth scri data, we can approximate a
sufficiently regular solution by smooth ones with unchanged scri
germ, in fact unchanged through a whole strip.

Approximate the incoming ψ₄ datum smoothly, leaving it unchanged
near the corner (using the corner solution as extension there).
Apply ordinary stability, then smooth persistence for each
individual problem. This last step can involve changing extensions;
we ask for convergence only after pulling back by the second power.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Refinish

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Ram

/-- Full reference, with smooth data at scri and the corner. -/
public structure Seed (n : ℕ) (δ : ℝ) (P : Problem) (B : Box) (s corner : Pt → State) : Prop where
  good : B.Good
  zero : B.bot = 0
  pos : 0 < δ
  inv : IsInv P.l
  lapse : ∀ p ∈ (B.grow δ).set, fderiv ℝ P.l p dw = 0
  equiv : IsEquiv P.bot
  scri : ∀ p ∈ (B.grow δ).base, ScriAt P.e P.l P.bot p
  smooth : ∀ p ∈ B.set, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ P.l q
  bottom : ∀ p ∈ B.base, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ P.bot q
  sol : P.Solves n (B.grow δ) s
  fence : P.Fenced B s
  stub_sol : P.Solves n (stub B δ) corner
  local_smooth : ∀ q : Q, q ≠ 0 → ∀ᶠ p in 𝓝 ((B.lo, (0 : ℝ)), q), ContDiffAt ℝ ∞ corner p

/-- Smooth approximation with agreement through a common strip.
After pulling back, we get strong calculus control in the interior
and at scri between the end faces. -/
public structure Result (k : ℕ) (P : Problem) (B : Box) (s : Pt → State)
    (u : ℕ → Pt → State) : Prop where
  late : ∃ b > 0, ∀ᶠ i in atTop,
    IsEquiv (u i) ∧ ∀ p ∈ B.set,
      FullAt P.e P.l (u i) p ∧
      (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (u i) q) ∧
      (p.w ≤ b → u i p = s p)
  tends : ∀ p : Pt, p.power 2 ∈ B.set → p.v ∈ Ioo B.lo B.hi → (p.power 2).w < B.top p.v →
    TendsCAt k atTop (fun i => u i ∘ Pt.power 2) (s ∘ Pt.power 2) p

public lemma cast_le (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

variable {B : Box} {P : Problem} {δ : ℝ} {s corner : Pt → State} {n : ℕ} {p : Pt}

namespace Seed

variable (h : Seed n δ P B s corner)
include h

lemma root (hp : p ∈ B.set) : 0 ≤ p.w := (congrFun h.zero _).ge.trans hp.2.1.1

lemma sub : P.Solves n B s := h.sol.ungrow h.pos.le

/-- Uniformize smoothness through the compact footprint of the corner. -/
lemma uniform :
    ∃ d ∈ Ioc 0 δ, ∀ p ∈ B.axis, p.w ≤ d → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ corner q := by
  obtain ⟨V, near, all⟩ := uniform_spin
    (P := fun _ _ p => ContDiffAt ℝ ∞ corner p) (l := pure ())
    (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_singleton (x := (B.lo, (0 : ℝ)))) (by
      rintro ⟨y, x, q⟩ ⟨_, hx, hq⟩
      obtain rfl : x = (B.lo, (0 : ℝ)) := hx
      filter_upwards [tendsto_snd.snd_nhds.eventually (h.local_smooth q hq),
        tendsto_snd.snd_nhds.snd_nhds.eventually (eventually_ne_nhds hq)] with z c nz r hr
      have g := contDiffAt_joint_turn
        (c.fun_comp (z.2) (f := Prod.snd) contDiffAt_snd)
        (.of_forall fun _ => h.stub_sol.equiv.radialSpin) nz hr
      exact g.fun_comp _ (contDiffAt_const.prodMk contDiffAt_id))
  rw [nhdsSet_singleton] at near all
  have f : ∀ᶠ w in 𝓝 (0 : ℝ), V ∈ 𝓝 (B.lo, w) :=
    (continuousAt_const.prodMk continuousAt_id).eventually (eventually_eventually_nhds.mpr near)
  obtain ⟨d, hd, sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (f.and (gt_mem_nhds h.pos)))
  change 0 < d at hd
  refine ⟨d, ⟨hd, (sub (right_mem_Icc.mpr hd.le)).2.le⟩, ?_⟩
  intro p hp hw
  have m : V ∈ 𝓝 p.1 := by
    have m := (sub (show p.w ∈ Icc 0 d from ⟨h.root hp.1, hw⟩)).1
    rw [← hp.2] at m
    exact m
  obtain ⟨_, use⟩ := all.exists
  filter_upwards [continuousAt_fst.eventually m, continuousAt_snd.eventually_ne hp.1.2.2]
    with _ fst snd using use _ ⟨fst, snd⟩

end Seed

namespace Blend

/-- Replace the incoming datum by reading ψ₄ on a blend of the
corner and a model v. The reference also uses this extension. -/
def problem (P : Problem) (corner : Pt → State) (d : ℝ) (v : Pt → State) : Problem :=
  { P with left := fun p => State.ψL 4 (mix (p.w / d) (corner p) (v p)) }

variable {d : ℝ} (h : Seed n δ P B s corner) (hd : d ∈ Ioc 0 δ)
include h hd

lemma low (v : Pt → State) (time : p.v = B.lo) (w : p.w ∈ Icc 0 (d / 2)) (q : p.u ≠ 0) :
    (problem P corner d v).left p = P.left p := by
  have lo : p.w / d ≤ 1 / 2 := (div_le_iff₀ hd.1).mpr (by rw [one_div_mul_eq_div]; exact w.2)
  have hp : p ∈ (stub B δ).set :=
    ⟨⟨time.ge, time.le.trans (le_add_of_nonneg_right h.pos.le)⟩,
      Icc_subset_Icc le_rfl ((half_le_self hd.1.le).trans hd.2) w, q⟩
  simp only [problem, mix.low lo]
  exact (h.stub_sol.onSet _ hp).left time

lemma works {v} (spin : IsEquiv v) :
    (problem P corner d v).Works ∞ (B.grow δ) δ where
  inv := h.inv
  lapse := h.lapse
  equiv := h.equiv
  scri _ := h.scri
  thick ne := (ne h.zero).elim
  spin a b := by
    let x (p : Pt) := mix (p.w / d) (corner p) (v p)
    have e : IsEquiv x := mix.spin (fun _ _ _ _ => rfl) h.stub_sol.equiv spin
    intro c q nz hq
    change (x (Pt.turn c ((a, b), q))).ψ 4 = _ * (x ((a, b), q)).ψ 4
    rw [e _ hq _ nz]
    exact State.turn_ψ ..
  corner _ := by
    refine ⟨corner, fun x hx => ?_⟩
    have w : x.w = 0 := hx.2.2.trans (congrFun h.zero _)
    have c := h.local_smooth _ hx.2.1.2.2
    rw [← show x.v = B.lo from hx.1.2, ← w] at c
    have v₀ : x.v < B.lo + δ := hx.1.2.trans_lt (lt_add_of_pos_right _ h.pos)
    filter_upwards [c, continuousAt_fst.fst.eventually (gt_mem_nhds v₀),
      continuousAt_fst.snd.eventually (gt_mem_nhds (w.trans_lt (half_pos hd.1)))]
      with p cp vp wp
    refine ⟨cp, fun m => ?_⟩
    have pw : 0 ≤ p.w := (congrFun h.zero _).ge.trans m.2.1
    have pv := wp.le.trans ((half_le_self hd.1.le).trans hd.2)
    have b := h.stub_sol.onSet p ⟨⟨m.1, vp.le⟩, ⟨pw, pv⟩, m.2.2⟩
    exact ⟨b.full, fun t => (b.left t).trans (low h hd v t ⟨pw, wp.le⟩ m.2.2).symm,
      fun w => b.bot (w.trans (congrFun h.zero _))⟩

lemma reference :
    Problem.Reference n {(0 : ℝ)} B (fun _ => problem P corner d s) (fun _ => s) where
  cd _ hp := (h.sub.cd _ hp.2).fun_comp _ contDiffAt_snd
  fence _ _ := ⟨h.fence.top, h.fence.bot⟩
  margin := by
    refine ⟨δ, h.pos, .of_forall fun _ =>
      ⟨(works h hd h.sub.equiv).of_le (cast_le n),
        ⟨h.sub.equiv, h.sol.cd, ?_⟩, fun ne => (ne h.zero).elim⟩⟩
    intro p hp
    have e := h.sol.onSet p hp
    refine ⟨e.full, fun t => ?_, e.bot⟩
    simp only [problem, mix.map]
    symm
    refine mix.eq (fun lo => ?_) (fun _ => rfl)
    have pw : 0 ≤ p.w := (congrFun h.zero _).ge.trans hp.2.1.1
    have w := ((div_le_one hd.1).mp lo).trans hd.2
    exact (h.stub_sol.onSet p ⟨⟨t.ge, t.le.trans (le_add_of_nonneg_right h.pos.le)⟩,
      ⟨pw, w⟩, hp.2.2⟩ |>.left t).trans (e.left t).symm

variable (near : ∀ p ∈ B.axis, p.w ≤ d → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ corner q)
include near

lemma smooth {v} (reg : ∀ p : Pt, p.u ≠ 0 → ContDiffAt ℝ ∞ v p) :
    (problem P corner d v).Smooth B where
  l := h.smooth
  bot := h.bottom
  left p hp := by
    have c : ∀ᶠ q in 𝓝 p, q.w / d ≤ 1 → ContDiffAt ℝ ∞ corner q := by
      rcases le_or_gt (p.w / d) 1 with lo | hi
      · exact (near p hp ((div_le_one hd.1).mp lo)).mono fun _ h _ => h
      · exact ((continuousAt_fst.snd.div_const d).eventually (lt_mem_nhds hi)).mono
          fun _ hi lo => (hi.not_ge lo).elim
    filter_upwards [c, continuousAt_snd.eventually_ne hp.1.2.2] with q hc nz
    exact (State.ψL 4).contDiff.contDiffAt.fun_comp q
      (mix.cd (x := fun p => p.w / d) (contDiffAt_fst.snd.div_const _) hc (fun _ => reg q nz))

lemma converges {v : ℕ → Pt → State} (t : StrongNear n atTop v s B.set) :
    Problem.Converges n atTop {(0 : ℝ)} B
      (fun i _ => problem P corner d (v i)) (fun _ => problem P corner d s) where
  e _ _ := .of_forall fun _ => contDiffAt_const.tendsCAt
  l _ hp := (continuousAt_snd.eventually (h.smooth _ hp.2)).mono fun x c =>
    ((c.of_le (cast_le _)).fun_comp x contDiffAt_snd).tendsCAt
  bot _ hp := (continuousAt_snd.eventually (h.bottom _ hp.2)).mono fun x c =>
    ((c.of_le (cast_le _)).fun_comp x contDiffAt_snd).tendsCAt
  left x hp := by
    have b := mix.strong (n := n) (z := x.2)
      (x := fun p => p.w / d) (f := fun _ => corner) (a := corner)
      (.of_forall fun _ => contDiffAt_fst.snd.div_const d)
      (fun lo => (near _ hp.2 ((div_le_one hd.1).mp lo)).mono fun _ c =>
        (c.of_le (cast_le _)).tendsCAt)
      (fun _ => t _ hp.2.1)
    filter_upwards [continuousAt_snd.eventually b] with y t
    exact contDiffAt_snd.tendsCAt.andThen (t.clm (State.ψL 4))

end Blend

/-! ### The approximation sequence -/

/-- One successful smooth solution and a finite regularity extension.
We keep the scale d used in constructing data since it determines
through how wide a strip we have exact agreement. -/
structure Attempt (P : Problem) (B : Box) (corner : Pt → State) (d : ℝ)
    (v e u : Pt → State) : Prop where
  sol : (Blend.problem P corner d v).Solves ∞ B u
  smooth : ∀ p ∈ B.set, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ u q
  eq : EqOn u e B.set

variable (h : Seed n δ P B s corner) {j m : ℕ}
include h

lemma attempts (can : Problem.CanSolve j n) (smooth : Problem.CanSmooth m) (mj : m ≤ j) :
    ∃ d ∈ Ioc 0 δ, ∃ v e u : ℕ → Pt → State,
      (∀ p ∈ B.set, TendsCAt j atTop e s p) ∧
      ∀ᶠ i in atTop, Attempt P B corner d (v i) (e i) (u i) := by
  obtain ⟨d, hd, near⟩ := h.uniform
  obtain ⟨v, sp, reg, t⟩ := Prep.smoothApprox h.good.tidy h.sub.equiv h.sub.cd
  have w i := Blend.works h hd (sp i)
  obtain ⟨e, t', r, hr, sol⟩ := can isCompact_singleton h.good (Blend.reference h hd)
    (Blend.converges h hd near t)
    ⟨δ, h.pos, .of_forall fun z => (w z.1).of_le (cast_le n)⟩
  obtain ⟨c, hc, clear⟩ := (eventually_mem_nhdsWithin.and
    (clear_margin (s := fun _ => s) (u := e) isCompact_singleton h.good h.inv
      (sol.mono fun _ a => a.equiv) (fun _ _ => h.fence.top)
      (fun x hx => ⟨(h.smooth _ hx.2.1).self_of_nhds.continuousAt,
        (h.sub.onSet _ hx.2.1).full.good, (t' x ⟨hx.1, hx.2.1⟩).self_of_nhds.tendsto⟩))).exists
  change 0 < c at hc
  have a : ∀ᶠ i in atTop, ∃ u, Attempt P B corner d (v i) (e i 0) u := by
    rw [nhdsSet_singleton] at sol clear
    filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually (sol.and clear)]
      with i hi
    obtain ⟨u, g, b, hb, sol', eq⟩ := smooth h.good h.zero (Blend.smooth h hd near (reg i))
      (s := e i 0) ⟨hi.2.clear hc.le, fun ne => (ne h.zero).elim⟩
      ⟨min δ r, lt_min h.pos hr, (w i).shrink (min_le_left ..),
        (hi.1.shrink (min_le_right ..)).of_le (by exact_mod_cast mj)⟩
    exact ⟨u, sol'.ungrow hb.le, g, eq.mono (B.subset_grow hb.le)⟩
  obtain ⟨u, hu⟩ := a.choice
  refine ⟨d, hd, v, fun i => e i 0, u, fun p hp => ?_, hu⟩
  exact (contDiffAt_const.prodMk contDiffAt_id).tendsCAt.andThen
    (t' (0, p) ⟨rfl, hp⟩).self_of_nhds

variable [GoursatAPI]

/-- Uniqueness on a thinner box, chosen independently of the attempt. -/
lemma agreement (hn : 2 ≤ n) {d : ℝ} (hd : d ∈ Ioc 0 δ) :
    ∃ b > 0, ∀ {v e u}, Attempt P B corner d v e u →
      ∀ p ∈ B.set, p.w ≤ b → u p = s p := by
  obtain ⟨r, hr, t⟩ := h.good.top_lower h.zero
  obtain ⟨f, c, hc, g, _, w, fast⟩ := ThinBox.exists_top (K := {(0 : ℝ)}) (B := B.baseBox)
    (l := fun _ => P.l) (s := fun _ => s) isCompact_singleton h.good.time h.zero h.zero
    (.of_forall fun _ => ⟨h.inv, h.sub.equiv⟩)
    (by
      intro z hz
      rw [h.good.baseBox_set] at hz
      exact ⟨(h.smooth _ hz.2.1).self_of_nhds.continuousAt.comp
          (f := Prod.snd) continuousAt_snd,
        (h.sub.cd _ hz.2.1).continuousAt.comp (f := Prod.snd) continuousAt_snd,
        (h.sub.onSet _ hz.2.1).full.good⟩)
    (lt_min hr (half_pos hd.1))
  let C := { B with top := f }
  have width (v) (hv : v ∈ Icc B.lo B.hi) : f v ≤ r ∧ f v ≤ d / 2 :=
    le_min_iff.mp ((le_add_of_nonneg_right hc.1.le).trans
      (w v (Icc_subset_Icc le_rfl (le_add_of_nonneg_right hc.1.le) hv)).le)
  have sub : C.set ⊆ B.set := fun _ hp =>
    ⟨hp.1, Icc_subset_Icc le_rfl ((width _ hp.1).1.trans (t _ hp.1)) hp.2.1, hp.2.2⟩
  obtain ⟨b, hb, low⟩ := g.top_lower h.zero
  refine ⟨b, hb, ?_⟩
  intro v e u a
  have one := (h.sub.of_le (show (2 : ℕ∞ω) ≤ n by exact_mod_cast hn)).mono
    (C := C) rfl rfl sub
  have two : P.Solves 2 C u := by
    refine ⟨a.sol.equiv, fun _ hp => (a.sol.cd _ (sub hp)).of_le (by decide), ?_⟩
    intro p hp
    have g := a.sol.onSet _ (sub hp)
    exact ⟨g.full, fun v' => (g.left v').trans (Blend.low h hd v v'
      ⟨h.root (sub hp), hp.2.1.2.trans (width _ hp.1).2⟩ hp.2.2), g.bot⟩
  have eq := GoursatAPI.unique (P := P) g
    (fun _ hp => (h.smooth _ (sub hp)).self_of_nhds.of_le (by decide))
    (fun p hp _ => (fast.self_of_nhdsSet 0 rfl _ (C.subset_grow hc.1.le hp)).le) one two
  exact fun _ hp lo => (eq ⟨hp.1, ⟨hp.2.1.1, lo.trans (low _ hp.1)⟩, hp.2.2⟩).symm

omit h in
public theorem approximate (k : ℕ) :
    ∃ n, k + 2 ≤ n ∧ ∀ {δ P B s corner}, Seed n δ P B s corner →
      ∃ u, Result k P B s u := by
  obtain ⟨m, _, smooth⟩ := GoursatAPI.smooth
  obtain ⟨n, hn, can⟩ := GoursatAPI.exists_order (max m k)
  refine ⟨n, by omega, ?_⟩
  intro δ P B s corner h
  obtain ⟨d, hd, _, e, u, t, a⟩ := attempts h can smooth (le_max_left ..)
  obtain ⟨b, hb, r⟩ := agreement h (by omega) hd
  refine ⟨u, ⟨b, hb, a.mono fun _ i => ⟨i.sol.equiv, fun _ hp =>
    ⟨(i.sol.onSet _ hp).full, i.smooth _ hp, r i _ hp⟩⟩⟩, ?_⟩
  intro p hp v w
  have cd : ContDiffAt ℝ k (Pt.power 2) p :=
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.pow _)).prodMk contDiffAt_snd
  refine (cd.tendsCAt.andThen ((t _ hp).of_le (by exact_mod_cast le_max_right m k))).congr
    ?_ .rfl
  have near : ∀ᶠ q in 𝓝 p, q.power 2 ∈ B.set := by
    have cv := cd.fst.fst.continuousAt
    have top := (h.good.tidy.cont_top hp.1).tendsto.comp cv.tendsto
    filter_upwards [cv.eventually (Icc_mem_nhds v.1 v.2),
      cd.fst.snd.continuousAt.tendsto.eventually_lt top w,
      cd.snd.continuousAt.eventually_ne hp.2.2] with q v w nz
    exact ⟨v, ⟨(congrFun h.zero _).le.trans (sq_nonneg _), w.le⟩, nz⟩
  filter_upwards [tendsto_fst.eventually a, tendsto_snd.eventually near]
    with z i m using (i.eq m).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Refinish
