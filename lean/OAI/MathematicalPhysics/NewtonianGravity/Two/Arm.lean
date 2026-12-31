module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Arm.RegularSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Density.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.ExitSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Spec

import OAI.MathematicalPhysics.NewtonianGravity.Two.OddZero.Odd
import OAI.MathematicalPhysics.NewtonianGravity.Two.Join
import OAI.MathematicalPhysics.NewtonianGravity.Reverse
import OAI.MathematicalPhysics.NewtonianGravity.Two.Ramp
import OAI.MathematicalPhysics.NewtonianGravity.Fixed
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Arm

/-!
## Interface

At a main port with the parabolic holonomy result, the Euler arm is regular.
Assuming also a series of repeated turns, get

* the limiting two-factor-with-rotations family available to the density argument;
* and terminal access for both walls (zero and positive speeds).
-/

@[expose] public section

open Euler Loss Triple

structure Ready (S : Station) : Prop where
  good : S.Good
  wall : S.main.split ≠ .C
  para : S.main.ParaAt S.m S.h
  rich : Hol.Rich (Hol.dock S.main S.m S.h)

structure Output (S : Station) (σs : ℕ → ℝ) (θ : ℝ → Pair) : Prop where
  turns : ∃ A B, Density.Turns S σs A B θ
  exit (K : Set ℝ) : IsCompact K → K ⊆ Set.Ioi 0 → S.UniformExit K σs

def Spec : Prop :=
  Base.Spec → FrameSpec → ArmCutSpec → Gate.DirectSpec → ∀ (S : Station), Ready S →
    Regular S ∧ ∀ σs θ, SmallSpin σs → Turn.Phases θ → Turn.Series S.m S.h σs θ →
      Output S σs θ

end

open Euler Filter Triple
open scoped Topology ContDiff FastNormed Pair FrameCache PortCache

section

open Loss
open scoped Matrix.Norms.Operator

variable {m : Wedge} {h a : ℝ} {H : Harbor} {p : ℝ → ℝ} {z : ℝ → Pair}

/-- Time reversal, still aligned. -/
lemma Reach.past (ha : ArmCutSpec) (hf : m.frame.Good)
    (hp : Reach m h H .future a p z) :
    Reach m h H .past a p (fun c => ((z c).1, -(z c).2)) := by
  have e (w : Pair) : ((-0 : ℝ), Port.rev 2 (0, w)) = (0, 0, w.1, -w.2) :=
    Prod.ext (neg_zero) (Prod.ext (map_zero (Center.rev 2)) rfl)
  refine ⟨hp.amp, hp.smooth.fst.prodMk hp.smooth.snd.neg, ?_, ?_⟩
  · filter_upwards [hp.safe] with c hc
    rw [← e]; exact H.safe_rev hc
  · filter_upwards [hp.passage] with ρ hρ
    obtain ⟨t, ht⟩ := hρ
    refine ⟨fun c => -t c, ?_⟩
    filter_upwards [ht, hp.safe] with c hc hs
    obtain ⟨htc, hpos, hsmall, hpass⟩ := hc
    refine ⟨htc.neg, ?_, hsmall, ?_⟩
    · simpa [Side.time] using hpos
    · have hsli := hf.slice_rev .future (ha.on_cut .future hsmall)
      have eq : armCuts.armAt .past m ρ h (p c) =
          (armCuts.armAt .future m ρ h (p c)).rev :=
        ha.rev .future hsmall.2
      have hend := H.shore_rev hs .future
      change H.shore 2 .past _ _ (-0, _) = _ at hend
      change m.frame.slice .past _ _ (-0, _) = _ at hsli
      rw [e] at hend
      rw [neg_zero] at hsli
      rw [eq, hsli, hend]
      exact (pass_rev_iff (H.slice hs .future).pos).mpr hpass

variable {S : Station}

/-- An aligned collinear passage, parametrized by both bindings. -/
structure Bridge (S : Station) (φ ψ t : Pair → ℝ) : Prop where
  inlet : CAt ∞ φ 0
  outlet : CAt ∞ ψ 0
  pass : ∀ᶠ q in 𝓝 0,
    S.main.safe 2 S.m S.h (0, 0, q.2, ψ q) ∧ ContinuousAt t q ∧ 0 < t q ∧
      Pass S.m S.h
        (S.main.shore 2 .past S.m S.h (0, 0, q.1, φ q))
        (S.main.shore 2 .future S.m S.h (0, 0, q.2, ψ q)) (t q)

open Hol in
lemma bridge (h : Ready S) : ∃ φ ψ t, Bridge S φ ψ t := by
  obtain ⟨_, ⟨f, hf, _⟩, -⟩ := h.rich.unbounded 0
  obtain ⟨F, δ, hd⟩ := hf
  have hsm : CAt ∞ f 0 := hd.smooth_graph
  let g (q : Pair) := onCol (inlet f q)
  have hg : CAt ∞ g 0 :=
    (ContDiff.cAt onCol.contDiff).comp 0 (cAt_fst.prodMk hsm.fst.fst)
  refine ⟨_, _, fun q => (δ (g q)).1, hsm.fst.fst, hsm.fst.snd, ?_⟩
  filter_upwards [hg.ev, hg.continuousAt.eventually hd.flow, hd.matches_graph, hd.yaw] with q
    hg ⟨_, hy, hc, hp, hpos⟩ ⟨hm, _⟩ hyaw
  have he : keepSpin F (g q) = (0, 0, outlet f q) := Prod.ext rfl hm
  rw [he] at hy hp
  have hd : δ (g q) = ((δ (g q)).1, 0) := Prod.ext rfl hyaw
  rw [hd] at hp
  exact ⟨hy, (hc.comp hg.continuousAt).fst, hpos, hop_zero_iff.mp hp⟩

open Wind

/-- Smoothness of the nominal-binding law in the gap variable. -/
lemma cAt_wb {p η : Pair} {δ : ℝ} (h : Safe p η δ) : CAt ∞ (wb p η) δ := by
  unfold CAt
  filter_upwards [h.eventually tendsto_const_nhds tendsto_const_nhds tendsto_id] with δ h
  exact contDiffAt_wb contDiffAt_const contDiffAt_const contDiffAt_id h

/-- Turn an odd crossing into a regular solution by introducing a wind;
`g` is the phase gap. -/
lemma solve {f : ℝ → ℝ} {g : Pair → ℝ} {p : Pair} {P : Pair → Prop}
    (hp : Pos p) (hf : OddZero f a) (hg : CAt ∞ g (0, a)) (hP : ∀ᶠ q in 𝓝 (0, a), P q) :
    ∃ (η : Pair) (x : ℝ → ℝ), IsMesh η ∧ CAt ∞ x 0 ∧
      ∀ᶠ c in 𝓝 0, P (c, x c) ∧ Matches p η (f (x c)) (g (c, x c)) := by
  have eg := hg.continuousAt
  have h₀ : ∀ᶠ v : Pair × ℝ in 𝓝 (0, a),
      (∀ᶠ q in 𝓝 (0, v.2), P q) ∧ CAt ∞ f v.2 ∧ CAt ∞ g (0, v.2) ∧
        Safe p v.1 (g (0, v.2)) := by
    have ht : Tendsto (fun v : Pair × ℝ => ((0 : ℝ), v.2)) (𝓝 (0, a)) (𝓝 (0, a)) :=
      tendsto_const_nhds.prodMk_nhds continuousAt_snd
    exact (ht.eventually hP.eventually_nhds).and
      ((continuousAt_snd.eventually hf.cAt.eventually).and
        ((ht.eventually hg.eventually).and
          ((hp.safe_zero _).eventually tendsto_const_nhds continuousAt_fst (eg.tendsto.comp ht))))
  have hs := hg.fun_comp a (CAt.const.prodMk CAt.id)
  obtain ⟨n, hn, t, ⟨hP', hf', hg', hs⟩, he, hd⟩ :=
    ((eventually_gt_atTop 0).and (hf.wind hs.contDiffAt hp h₀)).exists
  have hsm : CAt ∞ (fun q : Pair => f q.2 - wb p (mesh n) (g q)) (0, t) :=
    (hf'.fun_comp ((0 : ℝ), t) cAt_snd).sub ((cAt_wb hs).fun_comp _ hg')
  obtain ⟨x, rfl, hx, hxe, -⟩ := hsm.exists_implicit (by decide) (sub_eq_zero.mpr he)
    (fderiv_isInvertible_real hd)
  refine ⟨_, x, isMesh_mesh hn, hx, ?_⟩
  have ht := continuousAt_id.prodMk_nhds hx.continuousAt
  exact (ht.eventually hP').and
    (((hs.eventually tendsto_const_nhds tendsto_const_nhds
      (hg'.continuousAt.tendsto.comp ht)).and hxe).mono
      fun _ h => ⟨sub_eq_zero.mp h.2, h.1⟩)

lemma reaches {ℓ : ℝ} (hd : Gate.OnArm m h H ℓ a z) :
    ∀ᶠ b in 𝓝 a, Reach m h H .future b id z := by
  filter_upwards [hd.smooth.eventually_nhds, hd.safe.eventually_nhds, hd.passage] with b hsm hs hp
  exact ⟨CAt.id, hsm, hs, hp⟩

lemma exists_wall {s : Split} (hs : s ≠ .C) : ∃ D : Euler.Wall, s = D.split := by
  cases s
  · exact ⟨.B, rfl⟩
  · exact ⟨.A, rfl⟩
  · exact absurd rfl hs

lemma Ready.regular (h : Ready S) (hf : FrameSpec) (ha : ArmCutSpec) (hd : Gate.DirectSpec) :
    Regular S := by
  obtain ⟨D, hD⟩ := exists_wall h.wall
  obtain ⟨a, z, _, hz⟩ := hd.direct h.good.pos h.good.neg D hD h.para
  obtain ⟨φ, ψ, t, hb⟩ := bridge h
  -- Solve for the ejection amplitude `p` as a function of the target
  -- binding `c`. The bridging passage uses binding pair `r (c, p c)`.
  have ho : OddZero (fun b => (z b).1) a := by simpa only [sub_zero] using hz.crossing
  let r (q : Pair) := ((z q.2).1, q.1)
  have hz' : CAt ∞ (fun q : Pair => z q.2) (0, a) :=
    (show CAt ∞ z a from hz.smooth).fun_comp _ cAt_snd
  have hr : CAt ∞ r (0, a) := hz'.fst.prodMk cAt_fst
  have hr₀ : r (0, a) = 0 := Prod.ext hz.center rfl
  have hj : CAt ∞ φ (r (0, a)) := hr₀.symm ▸ hb.inlet
  have ht : Tendsto r (𝓝 (0, a)) (𝓝 0) := hr₀ ▸ hr.continuousAt.tendsto
  obtain ⟨η, p, hη, hp, hsol⟩ := solve h.good.par_pos ho
    ((hj.fun_comp _ hr).sub hz'.snd)
    ((continuousAt_snd.eventually (reaches hz)).and
      (ht.eventually (hb.outlet.eventually.and hb.pass)))
  let q (c : ℝ) := r (c, p c)
  let v (c : ℝ) := (c, ψ (q c))
  -- The new arm, continuing direct ejection by wind and bridge.
  suffices hg : Reach S.m S.h S.main .future 0 p v by
    intro s
    cases s
    · exact ⟨_, _, hg, Eventually.of_forall fun _ => rfl⟩
    · exact ⟨_, _, hg.past ha (hf.frame h.good.pos), Eventually.of_forall fun _ => rfl⟩
  obtain ⟨⟨hz₀, hψ, _⟩, -⟩ := hsol.self_of_nhds
  change Reach _ _ _ _ (p 0) _ _ at hz₀
  change CAt ∞ ψ (q 0) at hψ
  have hzp := hz₀.smooth.fun_comp _ hp
  have hq : CAt ∞ q 0 := hzp.fst.prodMk CAt.id
  refine ⟨hp, CAt.id.prodMk (hψ.fun_comp _ hq), hsol.mono fun _ h => h.1.2.2.1, ?_⟩
  filter_upwards [hz₀.passage] with ρ hρ
  obtain ⟨t₀, ht₀⟩ := hρ
  let leg (c : ℝ) : Vars (Port 2) := (S.m, S.h, 0, 0, z (p c))
  refine ⟨fun c => t₀ (p c) + S.main.duration 2 (leg c) + t (q c), ?_⟩
  filter_upwards [hp.ev, hq.ev, hzp.ev, hp.continuousAt.eventually ht₀, hsol]
    with c hp hq hzp ht hsol
  obtain ⟨hc, hpos, hsm, hpass⟩ := ht
  obtain ⟨⟨hz, -, -, hbt, hbpos, hbpass⟩, hw⟩ := hsol
  have hl : ContinuousAt leg c :=
    continuousAt_const.prodMk (continuousAt_const.prodMk (continuousAt_const.prodMk
      (continuousAt_const.prodMk hzp.continuousAt)))
  have hs := hz.safe.self_of_nhds
  change Matches _ _ _ (φ (q c) - (z (p c)).2) at hw
  have hwt := h.good.seam.continuousAt hs (hw.pos hη)
  have hwpos := h.good.seam.duration_pos hs (hw.pos hη)
  have hwpass := h.good.seam.wind_connects hs (hw.connects hη 0)
  refine ⟨?_, add_pos (add_pos hpos hwpos) hbpos, hsm,
    (hpass.trans hwpass h.good.pos).trans hbpass h.good.pos⟩
  exact ((hc.comp hp.continuousAt).add (hwt.comp (f := leg) hl)).add
    (hbt.comp (f := q) hq.continuousAt)

end

section

open Density Turn

/-! ### Affine factors -/

def Iso (g : Frm) : Prop := g.2.1.IsInvertible ∧ g.2.2.IsInvertible

def back (g : Frm) : Frm :=
  (-(g.2.1.inverse g.1), g.2.1.inverse, g.2.2.inverse)

lemma Iso.after {g h} (hg : Iso g) (hh : Iso h) : Iso (g.after h) :=
  ⟨hg.1.comp hh.1, hg.2.comp hh.2⟩

lemma Iso.back (g : Frm) (hg : Iso g) (x : Center 3) :
    g.action ((Arm.back g).action x) = x := by
  simp only [Frm.action, Arm.back, map_add, map_neg, hg.1.self_apply_inverse,
    hg.2.self_apply_inverse, add_neg_cancel_left, Prod.mk.eta]

lemma Iso.smooth_back {g} (hg : Iso g) : ContDiffAt ℝ ∞ Arm.back g := by
  have e := hg.1.contDiffAt_map_inverse (n := ∞) |>.comp g contDiffAt_snd.fst
  have n := hg.2.contDiffAt_map_inverse (n := ∞) |>.comp g contDiffAt_snd.snd
  exact (e.clm_apply contDiffAt_fst).neg.prodMk (e.prodMk n)

lemma invertible_of_bij {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E →L[ℝ] E} (h : Function.Bijective f) : f.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2), rfl⟩

/-! ### Convergence of port data -/

/-- Filter at a parameter, including the sequential index. -/
abbrev along (q : Param) : Filter (ℕ × Param) := atTop ×ˢ 𝓝 q

/-- Physical spin for the family. -/
abbrev spin (σ : ℕ → ℝ) (z : ℕ × Param) := σ z.1 * z.2.1

/-- Data of endpoints in physical units, from data in scaled units. -/
abbrev physical (σ : ℕ → ℝ) (w : ℕ → Param → Port 3) (z : ℕ × Param) :=
  portScale (σ z.1) (w z.1 z.2)

lemma discrete_cont {E : Type*} [TopologicalSpace E] (f : ℕ → E) (z : ℕ × Param) :
    ContinuousAt (fun u => f u.1) z :=
  continuous_of_discreteTopology.continuousAt.comp continuousAt_fst

lemma seq_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Param} {w : ℕ → Param → E} {W : Param → E}
    (h : CConv ∞ atTop q w W) :
    ∀ᶠ z in along q, ContinuousAt (fun t => w t.1 t.2) z := by
  filter_upwards [h.eventually_contDiffAt] with z hz
  refine (hz.continuousAt.comp continuousAt_snd).congr ?_
  have he : ∀ᶠ n in 𝓝 z.1, n = z.1 := by simp [nhds_discrete]
  exact (continuousAt_fst.eventually he).mono fun t ht => by rw [← ht]; rfl

/-- Extension of a collinear passage, as an attachment rule for endpoints of
turns given in scaled variables. The resulting frame factor `g` (acting on
the internal bend parameter) includes the cut frame. -/
structure Extends (m : Wedge) (h : ℝ) (H : Harbor) (P : Profile) (s : Side)
    (a : ℝ) (p : ℝ → ℝ) (z : ℝ → Pair) (g : Pair → Frm) : Prop where
  smooth : CAt ∞ g (1, a)
  iso : ∀ᶠ r in 𝓝 (1, a), Iso (g r)
  path {σ : ℕ → ℝ} (hσ : SmallSpin σ) {q : Param} (hq : q.1 = 1)
      {b : Param → ℝ} (hb : Tendsto b (𝓝 q) (𝓝 a)) (hb₀ : b q = a)
      {w : ℕ → Param → Port 3} {x : Param → Center 3}
      (hw : CConv ∞ atTop q w (fun r => P.endpoint s r.1 (x r) (p (b r)))) :
    ∃ v, CConv ∞ atTop q v (fun r => ((g (r.1, b r)).action (x r), z (b r))) ∧
      ∃ δ, ∀ᶠ t in along q,
        H.safe 3 m h (spin σ t, physical σ v t) ∧ ContinuousAt δ t ∧
        Hop m h (P.cut s (spin σ t, physical σ w t))
          (H.shore 3 s m h (spin σ t, physical σ v t)) (δ t) ∧
        0 < s.time (δ t).1

variable {m : Wedge} {h : ℝ} {H : Harbor}

lemma turn_action (f : BendFrame) (x : Center 3) :
    Turn.action f x = Frm.action f x := Prod.ext (add_comm ..) rfl

/-- Preparing one arm. Continue outward over the scaled cut, on either side. -/
lemma Reach.attach (ha : ArmCutSpec) (hH : H.Cartanic)
    {s : Side} {a : ℝ} {p : ℝ → ℝ} {z : ℝ → Pair} (hr : Reach m h H s a p z)
    {L : ℝ} (hL : |p a| < L) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ P : Profile, P.Good m h ρ L → ∃ g, Extends m h H P s a p z g := by
  filter_upwards [hr.passage] with ρ ht P hP
  obtain ⟨t, ht⟩ := ht
  -- The collinear passage is a seed for ramp continuation.
  let w c := P.arm s (p c)
  have hcut {c} (hc : armCuts.SmallAt m ρ h (p c)) :
      armCuts.armAt s m ρ h (p c) = (0, w c) :=
    Prod.ext (ha.center_zero s hc.2) (hP.arm_eq s _).symm
  obtain ⟨htc, hpos, hsmall, hpass⟩ := ht.self_of_nhds
  have hs := hr.safe.self_of_nhds
  rw [hcut hsmall] at hpass
  obtain ⟨R, hR⟩ := (hP.twin s hL).ramp (hH.twin hs s) hpass
  have hw : CAt ∞ w a := by
    simp only [w, hP.arm_eq s]
    exact ((AnalyticAt.cAt (ha.analyticAt s hsmall)).fun_comp a hr.amp).snd
  change R.Valid _ _ _ _ _ _ _ _ (w a) _ _ at hR
  -- The centered planar edge of this ramp continues our passage germ.
  have match_edge : ∀ᶠ c in 𝓝 a, R.f (0, 0, w c) = (0, z c) := by
    have hv : Tendsto (fun c => ((0 : ℝ), (0 : Pair), w c)) (𝓝 a) (𝓝 (0, 0, w a)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hw.continuousAt)
    have hy := hR.smooth.continuousAt.tendsto.comp hv
    rw [hR.value] at hy
    have he := (hR.smooth_fee.continuousAt.tendsto.comp hv).sub
      (htc.tendsto.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ))))
    rw [hR.fee_value, sub_self] at he
    refine ((H.slice hs s).unique tendsto_const_nhds hy
      (tendsto_const_nhds.prodMk_nhds hr.smooth.continuousAt) he
      (hv.eventually hR.planar) ?_).1
    filter_upwards [ht] with c hc
    simpa only [hcut hc.2.2.1] using hc.2.2.2.hop
  -- Bend action of the ramp, composed with the turn frame.
  let out (r : Pair) : Frm := (r.1 • R.bias (w r.2), R.lin (w r.2), R.lin (w r.2))
  let g (r : Pair) := (out r).after (P.frame s (r.1, p r.2))
  have hpres : CAt ∞ (fun r : Pair => (r.1, p r.2)) (1, a) :=
    cAt_fst.prodMk (hr.amp.fun_comp (1, a) cAt_snd)
  refine ⟨g, ?_, ?_, ?_⟩
  · have hw' := hw.fun_comp ((1 : ℝ), a) cAt_snd
    have hl := hR.smooth_lin.fun_comp (1, a) hw'
    have hb := hR.smooth_bias.fun_comp (1, a) hw'
    have ho : CAt ∞ out (1, a) := (cAt_fst.smul hb).prodMk (hl.prodMk hl)
    have hf : CAt ∞ (P.frame s) (1, p a) := (hP.good s hL).mono fun _ h => h.1
    exact (ContDiff.cAt Frm.smooth_after).comp _
      (ho.prodMk (hf.fun_comp (f := fun r : Pair => (r.1, p r.2)) (1, a) hpres))
  · filter_upwards [hpres.continuousAt.eventually (hP.good s hL),
      (hw.continuousAt.tendsto.comp (continuousAt_snd (p := ((1 : ℝ), a)))).eventually
        hR.invertible] with r hf hl
    exact Iso.after (g := out r) ⟨hl, hl⟩
      ⟨invertible_of_bij hf.2.1, invertible_of_bij hf.2.2⟩
  · intro σ hσ q hq b hb hb₀ W x hW
    -- Feed convergent scaled cut data `W` to this ramp.
    let I n (r : Param) : ScaleArgs := (σ n, r.1, W n r)
    let X (r : Param) := Turn.action (P.frame s (r.1, p (b r))) (x r)
    let i (r : Param) : ScaleArgs := (0, r.1, X r, w (b r))
    have hi : CConv ∞ atTop q I i :=
      (cConv_const hσ.tendsto).prodMk (cConv_id.fst.prodMk hW)
    obtain ⟨-, he', hsm, hsm', hh⟩ :=
      hR.scaled.self_of_nhds 1 one_ne_zero (X q)
    have hiq : i q = (0, 1, X q, w a) := by simp only [i, hb₀, hq]
    rw [← hiq] at he' hsm hsm' hh
    let v n r := R.g (I n r)
    have hv : CConv ∞ atTop q v (fun r => ((g (r.1, b r)).action (x r), z (b r))) := by
      refine (hi.comp_left hsm.ev).congr (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [hb.eventually match_edge,
        (hw.continuousAt.tendsto.comp hb).eventually hR.scaled,
        continuousAt_fst.eventually_ne (show q.1 ≠ 0 by rw [hq]; exact one_ne_zero)]
        with r hm he hu
      have he := (he _ hu (X r)).1
      simp only [Function.comp_apply, hm] at he
      dsimp only [g, i]
      rw [he, Frm.after_action, ← turn_action, ← turn_action]
      rfl
    -- Scaled fee gives the time/yaw; near the collinear seed the sign is fixed.
    refine ⟨v, hv, fun t => R.scaledFee (I t.1 t.2), ?_⟩
    have hv' := ((cConv_const hσ.tendsto).prodMk (cConv_id.fst.prodMk hv)).tendsto
    rw [hb₀, hq] at hv'
    have hfee := hi.comp_left hsm'.ev
    have hsfee := hfee.tendsto
    rw [he', hR.fee_value] at hsfee
    have hc : Continuous s.time := by cases s; exact continuous_id; exact continuous_id.neg
    filter_upwards [hv'.eventually (hH.safe_scaled hs _ one_ne_zero _), seq_cont hfee,
      hi.tendsto.eventually hh,
      (hc.continuousAt.tendsto.comp (continuousAt_fst.tendsto.comp hsfee)).eventually
        (lt_mem_nhds hpos)] with t hsafe hc hh hp
    exact ⟨hsafe (hσ.pos _).ne', hc, hh (hσ.pos _).ne', hp⟩

/-! ### Using both arms -/

/-- Turn passages, with smooth convergence of the port data. -/
structure Model (S : Station) (H : Harbor) (σ : ℕ → ℝ) (q : Param)
    (X Y : Param → Port 3) (x y : ℕ → Param → Port 3) : Prop where
  inlet : CConv ∞ atTop q x X
  outlet : CConv ∞ atTop q y Y
  path : PortPath H S.main (fun _ => S.m) (fun _ => S.h) (spin σ)
    (physical σ x) (physical σ y) (along q)

/-- Combining the (collinear) arms with a repetition series. The
limiting inlet center is the free center parameter. -/
lemma attach (ha : ArmCutSpec) {S : Station} (hm : S.m.Pos)
    (hH : H.Cartanic) (hK : S.main.Cartanic)
    {p p' : ℝ → ℝ} {z z' : ℝ → Pair} {a : ℝ}
    (hr : Reach S.m S.h H .past a p z)
    (hr' : Reach S.m S.h S.main .future 0 p' z')
    {σ : ℕ → ℝ} {θ : ℝ → Pair} (hσ : SmallSpin σ) (ht : Series S.m S.h σ θ) :
    ∃ A B : Shape, CAt ∞ A (1, a, 0) ∧ CAt ∞ B (1, a, 0) ∧
      ∀ (k : ℕ) (u : Center 3), ∃ x y, Model S H σ (1, u, a, 0)
        (fun q => (q.2.1, z q.2.2.1))
        (fun q => ((repeatTurn A B θ k (q.1, q.2.2)).action q.2.1, z' q.2.2.2))
        x y := by
  -- Choose common cut.
  obtain ⟨L, hL⟩ := exists_gt (max |p a| |p' 0|)
  obtain ⟨hl, hl'⟩ := max_lt_iff.mp hL
  obtain ⟨ρ, ⟨P, hP, hk⟩, hr₁, hr₂⟩ := ((ht L ((abs_nonneg _).trans_lt hl)).and
    ((hr.attach ha hH hl).and (hr'.attach ha hK hl'))).exists
  obtain ⟨g, hg⟩ := hr₁ P hP
  obtain ⟨g', hg'⟩ := hr₂ P hP
  let B : Shape := fun r => back (g (r.1, r.2.1))
  let A : Shape := fun r => g' (r.1, r.2.2)
  have hinv : CAt ∞ (fun r => back (g r)) (1, a) := by
    unfold CAt
    filter_upwards [hg.smooth.ev, hg.iso] with r hr hi using hi.smooth_back.comp _ hr
  have hB : CAt ∞ B (1, a, 0) :=
    hinv.fun_comp (f := fun r : ℝ × Pair => (r.1, r.2.1)) (1, a, 0) (cAt_fst.prodMk cAt_snd.fst)
  have hA : CAt ∞ A (1, a, 0) :=
    hg'.smooth.fun_comp (f := fun r : ℝ × Pair => (r.1, r.2.2)) (1, a, 0)
      (cAt_fst.prodMk cAt_snd.snd)
  refine ⟨A, B, hA, hB, ?_⟩
  intro k u
  -- Parametrize the turn by the two arm parameters and desired limiting
  -- inlet center. Convert first to the internal bend parameter.
  let q : Param := (1, u, a, 0)
  let b (r : Param) := r.2.2.1
  let b' (r : Param) := r.2.2.2
  let bend (r : Param) := (B (r.1, r.2.2)).action r.2.1
  let bend' (r : Param) := rotate ((k:ℝ) • θ r.1) (bend r)
  let R (r : Param) : Param := (r.1, bend r, p (b r), p' (b' r))
  have hb : CAt ∞ b q := cAt_snd.snd.fst
  have hb' : CAt ∞ b' q := cAt_snd.snd.snd
  have hd : CAt ∞ bend q := by
    have hb := hB.fun_comp (f := fun r : Param => (r.1, r.2.2)) q (cAt_fst.prodMk cAt_snd.snd)
    exact (ContDiff.cAt Frm.smooth_action).comp _ (hb.prodMk cAt_snd.fst)
  have hR : CConv ∞ atTop q (fun _ : ℕ => R) R :=
    cConv_fixed (cAt_fst.prodMk (hd.prodMk ((hr.amp.fun_comp (f := b) q hb).prodMk
      (hr'.amp.fun_comp (f := b') q hb'))))
  obtain ⟨w, w', hw, hw', hf⟩ := hk k (bend q) hl hl'
  obtain ⟨x, hx, δ, hδ⟩ := hg.path hσ (q := q) rfl (x := bend) hb.continuousAt rfl (hR.post hw)
  obtain ⟨y, hy, δ', hδ'⟩ :=
    hg'.path hσ (q := q) rfl (x := bend') hb'.continuousAt rfl (hR.post hw')
  refine ⟨x, y, ?_, ?_, ?_⟩
  · apply hx.congr (Eventually.of_forall fun _ => rfl)
    filter_upwards [(continuousAt_fst.prodMk_nhds hb.continuousAt).eventually hg.iso] with r hi
    exact Prod.ext (hi.back _ _).symm rfl
  · apply hy.congr (Eventually.of_forall fun _ => rfl)
    have e (v) (x) : (rotations v).action x = rotate v x :=
      Prod.ext (zero_add _) rfl
    exact Eventually.of_forall fun r => by
      simp only [repeatTurn, Frm.after_action, e]
      rfl
  · refine ⟨?_, (hδ.and hδ').mono fun _ h => ⟨h.1.1, h.2.1⟩, ?_⟩
    · filter_upwards [seq_cont hx, seq_cont hy] with t hx hy
      have hc := discrete_cont σ t
      exact ⟨continuousAt_const, continuousAt_const, hc.mul continuousAt_snd.fst,
        (hc.smul hx.fst).prodMk hx.snd, (hc.smul hy.fst).prodMk hy.snd⟩
    · obtain ⟨d, hd⟩ := hf.comp hR.tendsto_nhds
        ((seq_cont hR).mono fun _ h => continuousAt_fst.prodMk h)
      refine ⟨fun t => -(δ t) + d t + δ' t, ?_⟩
      filter_upwards [hδ, hd, hδ'] with t h h₁ h₂
      have hdim : 3 = 2 ∨ 3 = 3 := .inr rfl
      exact ⟨(h.2.1.neg.add h₁.1).add h₂.2.1,
        ((h.2.2.1.symm hm hdim).trans h₁.2.1 hm hdim).trans h₂.2.2.1 hm hdim,
        add_pos (add_pos h.2.2.2 h₁.2.2) h₂.2.2.2⟩

/-! ### Adjusting parameters to hit exact center and bindings -/

lemma inverse_near_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {q : E} {f : ℕ → E → E}
    (hf : CConv ∞ atTop q f id) :
    ∃ g, CConv ∞ atTop q g id ∧
      ∀ᶠ t in atTop ×ˢ 𝓝 q, f t.1 (g t.1 t.2) = t.2 := by
  have hi : CConv ∞ atTop (q, q) (fun _ : ℕ => id) id := cConv_id
  have h := ((hi.snd.post hf).sub hi.fst).implicit_graph (q := id)
    (by decide) continuousAt_id (Eventually.of_forall fun _ => sub_self _)
    (by simp [fderiv_sub_const]; exact ⟨.refl .., rfl⟩)
  exact ⟨_, h.conv, h.solves.mono fun _ h => sub_eq_zero.mp h⟩

variable {S : Station} {σ : ℕ → ℝ} {q : Param}
  {X Y : Param → Port 3} {x y : ℕ → Param → Port 3}

/-- Hit the limiting inlet center and outlet binding exactly.
If `exactIn` also hit the inlet binding. -/
lemma Model.solve (h : Model S H σ q X Y x y) (exactIn : Prop)
    (hl : ∀ᶠ r in 𝓝 q,
      (X r).1 = r.2.1 ∧ (Y r).2.1 = r.2.2.2 ∧ (exactIn → (X r).2.1 = r.2.2.1)) :
    ∃ x y, Model S H σ q X Y x y ∧
      ∀ᶠ t in along q,
        (x t.1 t.2).1 = t.2.2.1 ∧ (y t.1 t.2).2.1 = t.2.2.2.2 ∧
        (exactIn → (x t.1 t.2).2.1 = t.2.2.2.1) := by
  classical
  let b n (r : Param) := if exactIn then (x n r).2.1 else r.2.2.1
  let f n (r : Param) := (r.1, (x n r).1, b n r, (y n r).2.1)
  have i : CConv ∞ atTop q (fun _ : ℕ => id) (fun r => r) := cConv_id
  have hb : CConv ∞ atTop q b (fun r => r.2.2.1) := by
    by_cases e : exactIn
    · exact h.inlet.snd.fst.congr (Eventually.of_forall fun _ => ite_eq_left e)
        (hl.mono fun _ h => (h.2.2 e).symm)
    · exact i.snd.snd.fst.congr (Eventually.of_forall fun _ => ite_eq_right e) .rfl
  have hf : CConv ∞ atTop q f id := by
    refine (i.fst.prodMk (h.inlet.fst.prodMk (hb.prodMk h.outlet.snd.fst))).congr
      (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [hl] with r hr
    exact Prod.ext rfl (Prod.ext hr.1.symm (Prod.ext rfl hr.2.1.symm))
  obtain ⟨g, hg, hg'⟩ := inverse_near_id hf
  refine ⟨fun n r => x n (g n r), fun n r => y n (g n r),
    ⟨hg.post h.inlet, hg.post h.outlet, ?_⟩, ?_⟩
  · refine (h.path.comp hg.tendsto_nhds
      ((seq_cont hg).mono fun _ h => continuousAt_fst.prodMk h)).congr
      .rfl .rfl ?_ .rfl .rfl
    exact hg'.mono fun t he => congrArg (σ t.1 * ·) (congrArg Prod.fst he).symm
  · filter_upwards [hg'] with t he
    exact ⟨congrArg (·.2.1) he, congrArg (·.2.2.2) he,
      fun e => (ite_eq_left e).symm.trans (congrArg (·.2.2.1) he)⟩

/-! ### Passage with regular arms -/

lemma to_scaled (hσ : SmallSpin σ) {F : ℕ → ℝ → Cross 3}
    (hf : ∀ᶠ t in along q, ContDiffAt ℝ ∞ (fun r : Param => F t.1 r.1 r.2) t.2)
    (hp : PortPath S.main S.main (fun _ => S.m) (fun _ => S.h) (spin σ)
      (fun t => portScale (σ t.1) ((F t.1 t.2.1).src t.2.2))
      (fun t => portScale (σ t.1) ((F t.1 t.2.1).dst t.2.2)) (along q)) :
    ∃ U ∈ 𝓝 q, ∀ᶠ n in atTop, (S.setup (σ n) 0).Scaled (F n) (𝓟 U) := by
  obtain ⟨δ, hδ⟩ := hp.flow
  obtain ⟨N, hN, U, hU, hu⟩ := eventually_prod_iff.mp (hf.and (hp.cont.and (hp.safe.and hδ)))
  refine ⟨_, hU, hN.mono fun n hn => ?_⟩
  have hi (r : Param) : ContinuousAt (fun z => (n, z)) r :=
    continuousAt_const.prodMk continuousAt_id
  refine ⟨(hσ.pos n).ne', Eventually.of_forall fun _ =>
    ⟨contDiffAt_const, contDiffAt_const, contDiffAt_const.mul contDiffAt_id⟩,
    fun _ hr => (hu hn hr).1, fun r hr => ?_, fun _ hr => (hu hn hr).2.2.1,
    fun r => δ (n, r), fun r hr => ?_⟩
  · obtain ⟨-, -, hj, hx, hy⟩ := (hu hn hr).2.1
    exact ⟨continuousAt_const, continuousAt_const, hj.comp (hi _), hx.comp (hi _), hy.comp (hi _)⟩
  · have h := (hu hn hr).2.2.2
    exact ⟨h.1.comp (hi _), h.2⟩

lemma Regular.turns (hr : Regular S) (ha : ArmCutSpec) (hm : S.m.Pos)
    (hc : S.main.Cartanic) (hσ : SmallSpin σ)
    {θ : ℝ → Pair} (hθ : Phases θ) (ht : Series S.m S.h σ θ) :
    ∃ A B, Turns S σ A B θ := by
  obtain ⟨p, z, hr₁, hz⟩ := hr .past
  obtain ⟨p', z', hr₂, hz'⟩ := hr .future
  obtain ⟨A, B, hA, hB, h⟩ := attach ha hm hc hc hr₁ hr₂ hσ ht
  refine ⟨A, B, hA, hB, hθ, fun k => ⟨?_, fun u => ?_⟩⟩
  · -- smoothness of the shape
    let E (r : ℝ × Pair) := rotations ((k:ℝ) • θ r.1)
    have hr : ContDiff ℝ ∞ rotations :=
      contDiff_const.prodMk ((Pair.contDiff_rot.comp contDiff_fst).prodMk
        (Pair.contDiff_rot.comp contDiff_snd))
    have he : CAt ∞ E (1, 0) :=
      (ContDiff.cAt hr).comp _ (CAt.const.smul
        ((show CAt ∞ θ 1 from hθ.smooth).fun_comp (f := Prod.fst) ((1, 0) : ℝ × Pair) cAt_fst))
    exact ((ContDiff.cAt Frm.smooth_after).comp _ (((ContDiff.cAt Frm.smooth_after).comp _
      (hA.prodMk he)).prodMk hB)).ev
  · obtain ⟨_, _, hm⟩ := h k u
    obtain ⟨x, y, hxy, he⟩ := hm.solve True (by
      filter_upwards [continuousAt_snd.snd.fst.eventually hz,
        continuousAt_snd.snd.snd.eventually hz'] with _ ha hd using ⟨rfl, hd, fun _ => ha⟩)
    let F (v : ℝ) (r : Port 3) : Port 3 :=
      ((repeatTurn A B θ k (v, r.2)).action r.1, (z r.2.1).2, (z' r.2.2).2)
    let G n (v : ℝ) (r : Port 3) : Port 3 :=
      ((y n (v, r)).1, (x n (v, r)).2.2, (y n (v, r)).2.2)
    have hg : CConv ∞ atTop (1, u, 0) (fun n r => G n r.1 r.2) (fun r => F r.1 r.2) :=
      hxy.outlet.fst.prodMk (hxy.inlet.snd.snd.prodMk hxy.outlet.snd.snd)
    refine ⟨F, G, Eventually.of_forall fun _ => rfl, hg, to_scaled hσ hg.eventually_contDiffAt
      (hxy.path.congr_ports ?_ ?_)⟩
    · exact he.mono fun t ht => congrArg (portScale (σ t.1))
        (Prod.ext ht.1.symm (Prod.ext (ht.2.2 trivial).symm rfl))
    · exact he.mono fun t ht => congrArg (portScale (σ t.1))
        (Prod.ext rfl (Prod.ext ht.2.1.symm rfl))

end

section

/-- Family with one binding free, and an appended factor ready to join.
Center bound `R` at the two-factor output. -/
structure Pairing (S : Station) (H : Harbor) (j α R : ℝ)
    (X Y : Port 3 → Port 3) (F : Cross 3) (q : Port 3) : Prop where
  path : PortPath H S.main (fun _ => S.m) (fun _ => S.h) (fun _ => j)
    (portScale α ∘ X) (portScale α ∘ Y) (𝓝 q)
  inlet : CAt ∞ X q
  outlet : CAt ∞ Y q
  center : ∀ᶠ r in 𝓝 q, (X r).1 = r.1
  binding : ∀ᶠ r in 𝓝 q, (Y r).2.1 = r.2.2
  factor : F.Passes S.main S.main S.m S.h j α (𝓝 ((Y q).1, q.2.2, 0))
  bound : ‖(F ((Y q).1, q.2.2, 0)).1‖ < R

/-- An actual (receiving) crossed passage from the given terminal data. -/
def Success (S : Station) (H : Harbor) (j α R : ℝ) (x : Center 3) (b : ℝ) : Prop :=
  ∃ F, Cross.Passes H S.main S.m S.h j α F (𝓝 (x, b, 0)) ∧ ‖(F (x, b, 0)).1‖ < R

namespace Pairing

variable {S : Station} {H : Harbor} {j α R a b : ℝ}
    {X Y : Port 3 → Port 3} {F : Cross 3} {q : Port 3} {x : Center 3}

lemma eventually (h : Pairing S H j α R X Y F q) :
    ∀ᶠ r in 𝓝 q, Pairing S H j α R X Y F r := by
  have ht := h.outlet.continuousAt.fst.prodMk_nhds
    (continuousAt_snd.snd.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ))))
  filter_upwards [h.path.eventually, h.inlet.eventually, h.outlet.eventually,
    h.center.eventually_nhds, h.binding.eventually_nhds,
    ht.eventually h.factor.eventually,
    (h.factor.diff.continuousAt.fst.norm.tendsto.comp ht).eventually (gt_mem_nhds h.bound)]
    with r hp hx hy hc hb hf hnorm using ⟨hp, hx, hy, hc, hb, hf, hnorm⟩

/-- Nonzero binding differential with respect to the two longitudinal
parameters at fixed inlet center (Exit:rank). -/
lemma rank (h : Pairing S H j α R X Y F (x, a, 0))
    (hne : deriv (fun t => (X (x, t, 0)).2) a ≠ 0) :
    fderiv ℝ (fun t => (X (x, t)).2.1) (a, 0) ≠ 0 := by
  let q : Pair := (a, 0)
  let src (t : Pair) := (X (x, t)).2
  let i (t : Pair) : Port 3 := (α • x, src t)
  let o (t : Pair) := portScale α (Y (x, t))
  have he : Tendsto (Prod.mk x) (𝓝 q) (𝓝 (x, q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hp : PortPath H S.main (fun _ => S.m) (fun _ => S.h) (fun _ => j) i o (𝓝 q) := by
    refine (h.path.comp he (Eventually.of_forall fun _ => continuousAt_const.prodMk
      continuousAt_id)).congr_ports ?_ .rfl
    exact (he.eventually h.center).mono fun _ ht => Prod.ext (congrArg (α • ·) ht.symm) rfl
  obtain ⟨hsi, hso⟩ := hp.safe.self_of_nhds
  have hs : DifferentiableAt ℝ src q :=
    (h.inlet.differentiableAt (by decide)).snd.comp q
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hdi : DifferentiableAt ℝ i q := (differentiableAt_const _).prodMk hs
  obtain ⟨hdo, -, hk⟩ := hp.flow.tangent hdi hp.cont.self_of_nhds.2.2.2.2
    (H.slice hsi _) (S.main.slice hso _)
  have hn : fderiv ℝ src q (1, 0) ≠ 0 := by
    rw [← (hs.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a 0))).deriv]
    exact hne
  -- A kernel vector for the inlet pair is also killed at the outlet;
  -- thus its second component (main binding variation) vanishes.
  have hi : Function.Injective (fderiv ℝ src q) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u, v⟩ hv
    have hvi : fderiv ℝ i q (u, v) = 0 := by
      rw [((hasFDerivAt_const (α • x) q).prodMk hs.hasFDerivAt).fderiv]
      exact Prod.ext rfl hv
    have hb : (fun t => (o t).2.1) =ᶠ[𝓝 q] Prod.snd :=
      he.eventually h.binding
    have hb' := hdo.hasFDerivAt.snd.fst
    have ev : v = (fderiv ℝ o q (u, v)).2.1 := by
      change (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) = _
      rw [← fderiv_snd (p := q), ← hb.fderiv_eq, hb'.fderiv]
      rfl
    rw [(hk _).mpr hvi] at ev
    change v = 0 at ev
    subst v
    have : ((u, 0) : Pair) = u • ((1, 0) : Pair) := by simp
    rw [this, map_smul] at hv
    rw [(smul_eq_zero.mp hv).resolve_right hn]
    rfl
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective
    (f := (fderiv ℝ src q).toLinearMap) hi (1, 0)
  change fderiv ℝ src q v = _ at hv
  change fderiv ℝ (fun t => (src t).1) q ≠ 0
  rw [fderiv.fst hs]
  intro he
  have : (1 : ℝ) = 0 := calc
    _ = (fderiv ℝ src q v).1 := (congrArg Prod.fst hv).symm
    _ = 0 := DFunLike.congr_fun he v
  exact one_ne_zero this

open Wind

/-- Make a constrained crossing regular by a wind; extra parameters. -/
lemma solve_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {P : Pair → Prop} {p : Pair} {f g : E × Pair → ℝ} {w : E}
    (hp : Pos p) (hP : ∀ᶠ t in 𝓝 (a, 0), P t)
    (hf : CAt ∞ f (w, a, 0)) (hg : CAt ∞ g (w, a, 0))
    (ho : OddZero (fun t => f (w, t, 0)) a)
    (hne : fderiv ℝ (fun t => f (w, t)) (a, 0) ≠ 0) :
    ∃ (η : Pair) (v : E → Pair), IsMesh η ∧ CAt ∞ v w ∧ P (v w) ∧
      ∀ᶠ t in 𝓝 w, f (t, v t) = 0 ∧ Matches p η (v t).2 (g (t, v t)) := by
  have ht : Tendsto (fun v : Pair × Pair => (w, v.2)) (𝓝 (0, a, 0)) (𝓝 (w, a, 0)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  obtain ⟨n, hn, z, ⟨hz, ⟨hf', hg'⟩, hs⟩, h0, he, hi⟩ :=
    ((eventually_gt_atTop 0).and (ho.wind_pair (f := fun t => f (w, t)) (g := fun t => g (w, t))
      (hf.fun_comp (a, 0) (CAt.const.prodMk CAt.id)) hne
      (hg.fun_comp (a, 0) (CAt.const.prodMk CAt.id)) hp
      ((continuousAt_snd.eventually hP).and ((ht.eventually (hf.eventually.and hg.eventually)).and
        ((hp.safe_zero _).eventually tendsto_const_nhds continuousAt_fst
          (hg.continuousAt.tendsto.comp ht)))))).exists
  change Safe _ (mesh n) (g (w, z)) at hs
  have hc : CAt ∞ (fun t => (f t, t.2.2 - wb p (mesh n) (g t))) (w, z) :=
    hf'.prodMk (cAt_snd.snd.sub ((cAt_wb hs).fun_comp _ hg'))
  obtain ⟨v, rfl, hv, hve, -⟩ := hc.exists_implicit (by decide)
    (Prod.ext h0 (sub_eq_zero.mpr he)) (invertible_of_bij hi)
  refine ⟨_, v, isMesh_mesh hn, hv, hz, ?_⟩
  change CAt ∞ g (w, v w) at hg'
  filter_upwards [hve, hs.eventually tendsto_const_nhds tendsto_const_nhds
    (hg'.continuousAt.tendsto.comp (continuousAt_id.prodMk_nhds hv.continuousAt))]
    with t he hs
  exact ⟨congrArg Prod.fst he, sub_eq_zero.mp (congrArg Prod.snd he), hs⟩

lemma success (h : Pairing S H j α R X Y F (x, a, 0))
    (hS : S.Good) (ho : OddZero (fun t => (X (x, t, 0)).2.1 - b) a)
    (hne : deriv (fun t => (X (x, t, 0)).2) a ≠ 0) : Success S H j α R x b := by
  -- Exterior parameters `w`, plus two variables for the pairing
  -- (including binding at the join). Maps into the pairing and into
  -- the appended factor:
  let w : Port 3 := (x, b, 0)
  let P (t : Port 3 × Pair) : Port 3 := (t.1.1, t.2)
  let Q t : Port 3 := ((Y (P t)).1, t.2.2, t.1.2.2)
  have hP : CAt ∞ P (w, a, 0) := cAt_fst.fst.prodMk cAt_snd
  have hY := h.outlet.fun_comp (f := P) (w, a, 0) hP
  have hQ : CAt ∞ Q (w, a, 0) := hY.fst.prodMk (cAt_snd.snd.prodMk cAt_fst.snd.snd)
  -- Constraint at inlet binding, and required phase increment.
  let f t := (X (P t)).2.1 - t.1.2.1
  let g t := (F (Q t)).2.1 - (Y (P t)).2.2
  have hf : CAt ∞ f (w, a, 0) :=
    (h.inlet.fun_comp (f := P) (w, a, 0) hP).snd.fst.sub cAt_fst.snd.fst
  have hg : CAt ∞ g (w, a, 0) :=
    ((show CAt ∞ F (Q (w, a, 0)) from h.factor.smooth).fun_comp _ hQ).snd.fst.sub hY.snd.snd
  have hd : fderiv ℝ (fun t => f (w, t)) (a, 0) ≠ 0 := by
    unfold f
    rw [fderiv_sub_const]
    exact h.rank hne
  obtain ⟨η, v, hη, hv, hv₀, hmatch⟩ := solve_pair hS.par_pos
    ((continuousAt_const.prodMk continuousAt_id).eventually h.eventually)
    hf hg ho hd
  -- Solve_pair selected a nearby point when exterior parameters are w;
  -- `hv₀` is the pairing there. Parametrize the new passages.
  let i t := P (t, v t)
  let k t := Q (t, v t)
  let G (t : Port 3) : Port 3 :=
    ((F (k t)).1, (X (i t)).2.2, (F (k t)).2.2)
  change Pairing _ _ _ _ _ _ _ _ (i w) at hv₀
  have hF := hv₀.factor
  change F.Passes _ _ _ _ _ _ (𝓝 (k w)) at hF
  have hi : CAt ∞ i w := cAt_fst.prodMk hv
  have hk : CAt ∞ k w :=
    (hv₀.outlet.fun_comp _ hi).fst.prodMk (hv.snd.prodMk cAt_snd.snd)
  have hFk := (show CAt ∞ F (k w) from hF.smooth).fun_comp _ hk
  have hG : CAt ∞ G w :=
    hFk.fst.prodMk ((hv₀.inlet.fun_comp _ hi).snd.snd.prodMk hFk.snd.snd)

  have link : ∀ᶠ t in 𝓝 w, Connects S.par (Y (i t)) (F.src (k t)) := by
    filter_upwards [hmatch, hi.continuousAt.eventually hv₀.binding] with t hm he
    have he : Y (i t) = ((Y (i t)).1, (v t).2, (Y (i t)).2.2) := Prod.ext rfl (Prod.ext he rfl)
    rw [he]
    have hm : Matches S.par η (v t).2 ((F (k t)).2.1 - (Y (i t)).2.2) := hm.2
    exact hm.connects hη _
  have hp := (hv₀.path.comp hi.continuousAt (hi.ev.mono fun _ h => h.continuousAt)).join
    (hF.path.comp hk.continuousAt (hk.ev.mono fun _ h => h.continuousAt))
    hS.seam (link.mono fun _ h => h.scale α)
  refine ⟨G, ⟨hF.ne, hG.ev, hp.congr_ports ?_ .rfl⟩, hv₀.bound⟩
  filter_upwards [hmatch, hi.continuousAt.eventually hv₀.center] with t hm he
  have hb : (X (i t)).2.1 = t.2.1 := sub_eq_zero.mp hm.1
  have hx : X (i t) = Cross.src G t := Prod.ext he (Prod.ext hb rfl)
  exact congrArg (portScale α) hx.symm

end Pairing

/-! ### Persistence along the sequence

First, all the pairings work on a uniform patch, with a common bound on the
resulting center. Then apply the unfolding argument after using smooth
convergence to get a crossing. The wind may depend on all the parameters. -/

open Turn

variable {S : Station} {H : Harbor} {σ : ℕ → ℝ} {a b : ℝ}
  {X Y : Param → Port 3} {x y : ℕ → Param → Port 3} {f : Density.Shape}

lemma Model.pairings (h : Model S H σ (1, 0, a, 0) X Y x y)
    (he : ∀ᶠ t in along (1, 0, a, 0),
      (x t.1 t.2).1 = t.2.2.1 ∧ (y t.1 t.2).2.1 = t.2.2.2.2)
    (hav : Density.Available S σ f) :
    ∃ R, ∀ᶠ t in along (1, 0, a, 0), ∃ F,
      Pairing S H (spin σ t) (σ t.1) R
        (fun p => x t.1 (t.2.1, p)) (fun p => y t.1 (t.2.1, p)) F t.2.2 := by
  let ξ : Center 3 := (Y (1, 0, a, 0)).1
  obtain ⟨G, g, -, hg, U, hU, hu⟩ := hav.approx ξ
  obtain ⟨R, hR⟩ := exists_gt ‖(G 1 (ξ, 0)).1‖
  let k (t : ℕ × Param) : Param := (t.2.1, (y t.1 t.2).1, t.2.2.2.2, 0)
  have hk : Tendsto k (along (1, 0, a, 0)) (𝓝 (1, ξ, 0)) := by
    have hs : Tendsto Prod.snd (along (1, 0, a, 0)) (𝓝 (1, 0, a, 0)) := tendsto_snd
    exact (continuousAt_fst.tendsto.comp hs).prodMk_nhds
      ((continuousAt_fst.tendsto.comp h.outlet.tendsto).prodMk_nhds
        ((continuousAt_snd.snd.snd.tendsto.comp hs).prodMk_nhds tendsto_const_nhds))
  have hbound : ∀ᶠ t in along (1, 0, a, 0), ‖(g t.1 (k t).1 (k t).2).1‖ < R :=
    (continuousAt_fst.norm.tendsto.comp
      (hg.tendsto.comp (tendsto_fst.prodMk hk))).eventually (gt_mem_nhds hR)
  refine ⟨R, ?_⟩
  filter_upwards [hk.eventually (eventually_eventually_nhds.mpr hU), tendsto_fst.eventually hu,
    hbound, OpenFilter.eventually_nhds (he.and (h.inlet.eventually_contDiffAt.and
      h.outlet.eventually_contDiffAt)), h.path.eventually] with t hk hu hb hl hp
  let i (p : Port 3) := (t.1, t.2.1, p)
  have hi : Continuous i := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hit : Tendsto i (𝓝 t.2.2) (𝓝 t) := hi.continuousAt
  have hev := hit.eventually hl
  refine ⟨g t.1 t.2.1,
    hp.comp hit (Eventually.of_forall fun _ => hi.continuousAt), ?_, ?_,
    hev.mono fun _ h => h.1.1, hev.mono fun _ h => h.1.2, ?_, hb⟩
  · exact hev.mono fun p h => h.2.1.comp (f := Prod.mk t.2.1) p
      (contDiffAt_const.prodMk contDiffAt_id)
  · exact hev.mono fun p h => h.2.2.comp (f := Prod.mk t.2.1) p
      (contDiffAt_const.prodMk contDiffAt_id)
  · exact (Cross.Realizes.mono hu (le_principal_iff.mpr hk)).passes

/-- Free data for seeking the crossing: sequence index and spin multiplier,
terminal center and scalar. -/
abbrev Request := (ℕ × ℝ) × Center 3 × ℝ

abbrev requests (b : ℝ) : Filter Request :=
  (atTop ×ˢ 𝓝 1) ×ˢ (𝓝 0 ×ˢ 𝓝 b)

/-- Receiving successfully for all nearby requests; one bound on resulting centers. -/
def Local (S : Station) (H : Harbor) (σ : ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ R, ∀ᶠ d in requests b, Success S H (σ d.1.1 * d.1.2) (σ d.1.1) R d.2.1 d.2.2

lemma Model.receiving (h : Model S H σ (1, 0, a, 0) X Y x y)
    (hl : ∀ᶠ r in 𝓝 (1, 0, a, 0), (X r).1 = r.2.1 ∧ (Y r).2.1 = r.2.2.2)
    (hS : S.Good) (hav : Density.Available S σ f)
    (ho : OddZero (fun t => (X (1, 0, t, 0)).2.1 - b) a)
    (hne : deriv (fun t => (X (1, 0, t, 0)).2) a ≠ 0) :
    Local S H σ b := by
  obtain ⟨x, y, h, he⟩ := h.solve False (hl.mono fun _ h => ⟨h.1, h.2, False.elim⟩)
  obtain ⟨R, hR⟩ := h.pairings (he.mono fun _ h => ⟨h.1, h.2.1⟩) hav
  -- Smooth convergence of the inlet pair as the auxiliary parameter varies.
  let r (d : Request) (t : ℝ) : Param := (d.1.2, d.2.1, t, 0)
  have hr : CConv ∞ (requests b) a r (fun t => (1, 0, t, 0)) :=
    (cConv_const tendsto_fst.snd).prodMk
      ((cConv_const tendsto_snd.fst).prodMk (cConv_id.prodMk cConv_zero))
  have hz : CConv ∞ (requests b) a (fun d t => (x d.1.1 (r d t)).2)
      (fun t => (X (1, 0, t, 0)).2) :=
    (hr.post (h.inlet.reindex tendsto_fst.fst)).snd
  have hd : ∀ᶠ v in requests b ×ˢ 𝓝 a, deriv (fun t => (x v.1.1.1 (r v.1 t)).2) v.2 ≠ 0 :=
    (((hz.fderiv (k' := 0) (by decide)).clm_apply (cConv_const (b := 1)
      tendsto_const_nhds)).tendsto.eventually (eventually_ne_nhds hne))
  have ht : Tendsto (fun v => (v.1.1.1, r v.1 v.2)) (requests b ×ˢ 𝓝 a)
      (along (1, 0, a, 0)) := tendsto_fst.fst.fst.prodMk hr.tendsto
  obtain ⟨_, hp, _, hs, he⟩ := eventually_prod_iff.mp ((ht.eventually hR).and hd)
  refine ⟨R, ?_⟩
  filter_upwards [hp, ho.persist (hz.fst.sub (cConv_const tendsto_snd.snd)) hs] with d hp ho
  obtain ⟨t, ht, ho⟩ := ho
  obtain ⟨⟨F, hp⟩, hd⟩ := he hp ht
  exact hp.success hS ho hd

/-! ### Applying to the ejection arm -/

open Euler

/-- Nonzero pair slope on an arm parametrized by the ejection amplitude. -/
lemma Reach.deriv_ne {m : Wedge} {h : ℝ} {s : Side} {z : ℝ → Pair}
    (hr : Reach m h H s a id z) (hf : m.frame.Good) (ha : ArmCutSpec) : deriv z a ≠ 0 := by
  obtain ⟨ρ, t, ht⟩ := hr.passage.exists
  obtain ⟨hc, -, hs, -⟩ := ht.self_of_nhds
  change armCuts.SmallAt _ _ _ a at hs
  have hk := (hf.sliceAt s (ha.on_cut s hs)).tangent
    (ha.analyticAt s hs).differentiableAt
    (continuousAt_const.prodMk hr.smooth.continuousAt)
    (hc.prodMk continuousAt_const)
    (H.slice hr.safe.self_of_nhds s) (ht.mono fun _ h => h.2.2.2.hop)
  intro he
  apply ha.deriv_ne s hs
  apply (hk.2.2 1).mp
  change deriv (fun c => ((0 : Center 2), z c)) a = _
  rw [((hasDerivAt_const _ _).prodMk
    (hr.smooth.differentiableAt (by decide)).hasDerivAt).deriv, he]
  rfl

lemma Ready.receiving (h : Ready S) (hf : FrameSpec) (ha : ArmCutSpec) (hr : Regular S)
    (hσ : SmallSpin σ) {θ : ℝ → Pair} (ht : Series S.m S.h σ θ)
    (hav : Density.Available S σ f) (hc : H.Cartanic)
    {z : ℝ → Pair} (hz : Loss.Gate.OnArm S.m S.h H b a z) :
    Local S H σ b := by
  have hg := hf.frame h.good.pos
  have h₁ := (reaches hz).self_of_nhds.past ha hg
  obtain ⟨_, _, h₂, hb⟩ := hr .future
  obtain ⟨_, _, -, -, hm⟩ := attach ha h.good.pos hc h.para.cartanic h₁ h₂ hσ ht
  obtain ⟨_, _, hm⟩ := hm 0 0
  apply hm.receiving _ h.good hav hz.crossing (h₁.deriv_ne hg ha)
  exact (continuousAt_snd.snd.snd.eventually hb).mono fun _ h => ⟨rfl, h⟩

/-! ### Uniform terminal access -/

lemma access {τ u R R₀ c : ℝ} (hτ : 0 < τ) (hR : R₀ ≤ R)
    (h : ∀ x, ‖x‖ < c → Success S H (τ * u) τ R₀ x b) :
    (S.setup τ R).Access u H b (c * τ) := by
  have recv (x) (hx : ‖x‖ < c * τ) : (S.setup τ R).Receives u H b x := by
    have hx' : ‖τ⁻¹ • x‖ < c := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ), inv_mul_eq_div]
      exact (div_lt_iff₀ hτ).mpr hx
    obtain ⟨F, hf, hx⟩ := h _ hx'
    refine ⟨F.rescale τ, hf.rescale (one_mul τ)
      ((contDiff_portScale (n := 0)).continuous.continuousAt
        (x := (x, b, 0))), ?_⟩
    change ‖τ • (F (τ⁻¹ • x, b, 0)).1‖ < R * τ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ, mul_comm]
    exact mul_lt_mul_of_pos_right (hx.trans_le hR) hτ
  intro x hx
  refine ⟨recv x hx, ?_⟩
  obtain ⟨F, hf, hy⟩ := recv (Center.back 3 x) (by rwa [Center.norm_back])
  obtain ⟨G, hg, he, -⟩ := hf.reverse
  refine ⟨Center.back 3 (F (Center.back 3 x, b, 0)).1, by rwa [Center.norm_back], G, hg, ?_⟩
  exact (congrArg Prod.fst he.self_of_nhds).trans (Center.back_back _)

/-- Variables for the uniform statement. -/
abbrev Window := ℝ × ℝ × ℕ × ℝ

abbrev wide : Filter Window :=
  atTop ×ˢ 𝓝[>] 0 ×ˢ atTop ×ˢ 𝓝 1

abbrev HasAccess (S : Station) (σ : ℕ → ℝ) (H : Harbor) (b : ℝ) (v : Window) :=
  (S.setup (σ v.2.2.1) v.1).Access v.2.2.2 H b (v.2.1 * σ v.2.2.1)

lemma Local.uniform (h : Local S H σ b) (hσ : SmallSpin σ) :
    ∀ᶠ z in 𝓝 b ×ˢ wide, HasAccess S σ H z.1 z.2 := by
  obtain ⟨R, h⟩ := h
  obtain ⟨_, hp, _, hq, h⟩ := eventually_prod_iff.mp h
  obtain ⟨_, hx, _, hb, hq⟩ := eventually_prod_iff.mp hq
  obtain ⟨δ, hδ, hx⟩ := Metric.eventually_nhds_iff.mp hx
  filter_upwards [tendsto_fst.eventually hb,
    tendsto_snd.fst.eventually (eventually_ge_atTop R),
    tendsto_snd.snd.fst.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)),
    tendsto_snd.snd.snd.eventually hp] with z hb hR hc hp
  refine access (hσ.pos _) hR fun x hx' => h hp (hq (hx ?_) hb)
  rw [dist_zero_right]
  exact hx'.trans hc

lemma uniform_compact {K : Set ℝ} {P : ℝ → Window → Prop} (hk : IsCompact K)
    (h : ∀ w ∈ K, ∀ᶠ z in 𝓝 w ×ˢ wide, P z.1 z.2) :
    ∀ᶠ v in wide, ∀ w ∈ K, P w v := by
  have h' : ∀ᶠ z in 𝓝ˢ K ×ˢ wide, P z.1 z.2 :=
    hk.mem_nhdsSet_prod_of_forall h
  obtain ⟨_, ha, _, hb, h⟩ := eventually_prod_iff.mp h'
  exact hb.mono fun _ hv _ hw => h (subset_of_mem_nhdsSet ha hw) hv

theorem spec_aux : Spec := by
  intro hb hf ha hd S hs
  have hr := hs.regular hf ha hd
  refine ⟨hr, ?_⟩
  intro σ θ hσ hθ ht
  have turn := hr.turns ha hs.good.pos hs.para.cartanic hσ hθ ht
  refine ⟨turn, ?_⟩
  intro K hk hk'
  obtain ⟨_, _, turn⟩ := turn
  have hav := turn.avail 0
  have para : ∀ᶠ v in wide, ∀ s, s ≠ .C →
      ∃ H : Harbor, H.split = s ∧ H.IsPara ∧ HasAccess S σ H 0 v := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun hs' => ?_
    obtain ⟨D, rfl⟩ := exists_wall hs'
    obtain ⟨H, hD, hH⟩ := hb.para D.split hs.good.pos hs.good.neg
    obtain ⟨_, _, -, hz⟩ := hd.direct hs.good.pos hs.good.neg D hD hH
    have hu := (hs.receiving hf ha hr hσ ht hav hH.cartanic hz).uniform hσ
    exact hu.curry.self_of_nhds.mono fun _ h => ⟨H, hD, hH.toIsPara, h⟩
  have wave : ∀ᶠ v in wide, ∀ s, s ≠ .C → ∀ w ∈ K,
      ∃ H : Harbor, H.split = s ∧ H.IsWave ∧
        HasAccess S σ H (binaryAction s S.m S.h w) v := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun hs' =>
      uniform_compact hk fun w hw => ?_
    obtain ⟨D, rfl⟩ := exists_wall hs'
    have hw : 0 < w := hk' hw
    have he : 0 < w ^ 2 - 2 * S.h :=
      sub_pos.mpr ((mul_neg_of_pos_of_neg zero_lt_two hs.good.neg).trans (sq_pos_of_pos hw))
    obtain ⟨H, hD, hH⟩ := hb.wave D.split hs.good.pos hw he
    obtain ⟨_, _, -, hz⟩ := hd.wave hs.good.pos hs.good.neg hw D hD hH
    have hu := (hs.receiving hf ha hr hσ ht hav hH.cartanic hz).uniform hσ
    have hc : ContinuousAt (binaryAction D.split S.m S.h) w :=
      continuousAt_const.div
        (((continuousAt_id.pow _).sub continuousAt_const).sqrt) (Real.sqrt_pos.mpr he).ne'
    exact (((hc.tendsto.comp tendsto_fst).prodMk tendsto_snd).eventually hu).mono
      fun _ h => ⟨H, hD, hH.toIsWave, h⟩
  filter_upwards [(para.and wave).curry] with R hR
  obtain ⟨c, hc, h⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
    hR.curry).exists
  exact ⟨c, hc, h.mono fun _ h => ⟨h.1, h.2⟩⟩

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Arm

public theorem OAI.MathematicalPhysics.NewtonianGravity.Two.Arm.spec :
    OAI.MathematicalPhysics.NewtonianGravity.Two.Arm.Spec :=
    OAI.MathematicalPhysics.NewtonianGravity.Two.Arm.spec_aux
