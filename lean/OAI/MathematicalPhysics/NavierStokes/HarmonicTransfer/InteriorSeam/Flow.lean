module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Spool
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ferries
import OAI.Analysis.AsymptoticField.Material
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Flow.FlowDerivativeBounds

/-!
# Material labels after unrolling

Paper II §A16. Here we *derive* material coordinates from Eulerian strip
solutions with stable trajectories. The output coordinates give a regular
chart on the entire strip, including its collars; on each time slice they are
a bijection in space. The determinant identity is the one used for volume
preservation when composing with the map to physical space.

For regular dependence and uniqueness we introduce a clamp allowed to vary
with parameters. We also parametrize each requested interval of times by the
unit interval. For the cap estimate, we keep the unit interval but forget the
clamp; we use flow jet propagation.
-/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.InteriorSeam
open Set Function Analysis.AsymptoticField
open scoped Topology

variable [Scale]

/-- Traffic on a band with stability and no flow through the ends. -/
structure Navigable (W : Window) (b : Band) (f : Film) (C : ℝ) : Prop where
  traf : Traffic W b.dom f C
  hc : 0 ≤ C
  hd : ∀ t ∈ W.I, ‖t - W.start‖ ≤ Real.exp C
  ferry : ∀ w ∈ W.base, b.Ferries W.I (f.velocity w.2) (Real.exp C)
  collar : ∀ s ∈ W.strip b.dom, s.2 2 ∈ b.rims → f.v s 2 = 0

/-- Endpoint solution operator from one fixed anchor. -/
def EndpointFor (W : Window) (b : Band) (f : Film) (a : 𝓡) (F : Spot → AsymptoticVector3) : Prop :=
  ∀ s ∈ W.strip b.dom, ∀ p, CTraj (f.velocity s.1.2) p (uIcc a s.1.1) →
    MapsTo p (uIcc a s.1.1) b.space → p a = s.2 → F s = p s.1.1

/-- Material chart anchored at `W.start`. -/
structure IsChart (W : Window) (b : Band) (f : Film) (C : ℝ) (F : Spot → AsymptoticVector3) : Prop
    extends Navigable W b f C where
  reg : RegularOn F (W.strip b.dom)
  unique : EndpointFor W b f W.start F

variable {W : Window} {b : Band} {f : Film} {C : ℝ} {a : 𝓡}

/-- Time reparameterization, keeping the other inputs fixed. -/
private abbrev atTime (s : Spot) (t : 𝓡) : Spot := ((t, s.1.2), s.2)

private lemma into (ha : a ∈ W.I) {s : Spot} (hs : s ∈ W.strip b.dom)
    {t} (ht : t ∈ uIcc a s.1.1) : atTime s t ∈ W.strip b.dom :=
  ⟨⟨W.ord.uIcc_subset ha hs.1.1 ht, hs.1.2⟩, hs.2⟩

private abbrev clock (a t : 𝓡) (s : Spot) := a + t * (s.1.1 - a)

private lemma cw {s : Spot} {t} (ht : t ∈ uIcc (0 : 𝓡) 1) :
    clock a t s ∈ uIcc a s.1.1 := by
  simpa using affine_uIcc (c := a) (d := s.1.1 - a) ht

namespace Navigable

variable (h : Navigable W b f C)
include h

private lemma duct {w} (hw : w ∈ W.base) : b.Duct W.I (uncurry (f.velocity w.2)) :=
  Film.duct h.traf.reg h.collar (fun _ hs => (h.traf.jet _ hs).fst.norm) hw.2

private lemma sail (ha : a ∈ W.I) :
    ∃ F, RegularOn F (W.strip b.dom) ∧ EndpointFor W b f a F := by
  obtain ⟨g, hg⟩ := b.exists_baffle
  -- Clamp away from the path of interest to have an unrestricted spatial domain.
  let v (s : Spot) t y := f.velocity s.1.2 t (Band.narrow g (s.2, y))
  have openS := W.open_strip b.isOpen_dom
  let P : ParamODE Spot AsymptoticVector3 := {
    S := W.strip b.dom
    star := .of_isOpen openS
    unique := openS.uniqueDiffOn
    a := 0
    b := 1
    ne := zero_ne_one
    v := fun s => timeChange (v s) a (s.1.1 - a)
    reg := by
      let σ (z : 𝓡 × Spot × AsymptoticVector3) : Spot :=
        ((clock a z.1 z.2.1, z.2.1.1.2), Band.narrow g (z.2.1.2, z.2.2))
      unfold v timeChange Film.velocity Film.v
      apply RegularOn.smul (by fun_prop)
      refine h.traf.reg.fst.comp (f := σ) ?_ ?_
      · exact .prod (by unfold clock; fun_prop)
          (hg.narrow_regular.comp (by fun_prop) (mapsTo_univ ..))
      · rintro ⟨t, s, y⟩ ⟨ht, hs, _⟩
        exact ⟨(into ha hs (cw ht)).1, hg.narrow_mem hs.2 _⟩
  }
  let F (s : Spot) := P.endpoint (s, s.2)
  have key (s) (hs : s ∈ W.strip b.dom)
      (p) (hp : CTraj (f.velocity s.1.2) p (uIcc a s.1.1))
      (hm : MapsTo p (uIcc a s.1.1) b.space) (he : p a = s.2) :
      (s, s.2) ∈ P.dom ∧ F s = p s.1.1 := by
    -- The path doesn't see the clamp: if outside, it hasn't moved in level.
    have eq (t) (ht : t ∈ uIcc a s.1.1) : v s t =ᶠ[𝓝 (p t)] f.velocity s.1.2 t := by
      refine (hg.narrow_eq ?_).fun_comp (f.velocity s.1.2 t)
      rcases Band.rimsOr (hm ht) with r | mid
      · have sub := uIcc_subset_uIcc_left ht
        have k := (h.duct hs.1).freeze ha (into ha hs ht).1.1
          (hp.mono sub) (hm.mono_left sub) (.inr r)
        rw [he] at k
        exact .inr k.symm
      exact .inl (Ioo_subset_Icc_self mid)
    have hp' := hp.congr_field (fun t ht => (eq t ht).eq_of_nhds)
    have ls := (h.ferry _ hs.1 _ ha _ hs.1.1 _ hp hm).congr
      (w := clin (v s) p) (fun t ht => by unfold clin; rw [(eq t ht).fderiv_eq])
    let q t := p (clock a t s)
    have q0 : q 0 = s.2 := by simpa [q, clock]
    have st : StableFlow (v s) a s.1.1 s.2 := ⟨_, hp', he, _, ls⟩
    have mem : (s, s.2) ∈ P.dom :=
      ⟨hs, show StableFlow (timeChange _ _ _) 0 1 _ from .time_change (by simpa)⟩
    refine ⟨mem, ?_⟩
    have e : q 1 = F s := (P.good mem).unique _ right_mem_uIcc q hp'.toUnit q0
    simpa [q, clock] using e.symm
  refine ⟨F, P.endpoint_reg.comp (.prod .id RegularOn.id.snd) ?_,
    fun s hs p hp hm he => (key s hs p hp hm he).2⟩
  intro s hs
  obtain ⟨p, he, hp, hm⟩ := (h.duct hs.1).walk ha hs.1.1 hs.2
  exact (key s hs p hp hm he).1

end Navigable

theorem Traffic.exists_chart (h : Traffic W b.dom f C) (hc : 0 ≤ C)
    (hd : ∀ t ∈ W.I, ‖t - W.start‖ ≤ Real.exp C)
    (hf : ∀ w ∈ W.base, b.Ferries W.I (f.velocity w.2) (Real.exp C))
    (hr : ∀ s ∈ W.strip b.dom, s.2 2 ∈ b.rims → f.v s 2 = 0) :
    ∃ F, IsChart W b f C F :=
  have k : Navigable W b f C := ⟨h, hc, hd, hf, hr⟩
  let ⟨F, r, u⟩ := k.sail W.start_mem
  ⟨F, k, r, u⟩

namespace IsChart

variable {F : Spot → AsymptoticVector3} (h : IsChart W b f C F) {s : Spot}
include h

private abbrev path (F : Spot → AsymptoticVector3) (s : Spot) (t : 𝓡) := F (atTime s t)

private lemma run (hs : s ∈ W.strip b.dom) :
    path F s W.start = s.2 ∧
    CTraj (f.velocity s.1.2) (path F s) (uIcc W.start s.1.1) ∧
    MapsTo (path F s) (uIcc W.start s.1.1) b.space := by
  obtain ⟨p, he, hp, hm⟩ := (h.duct hs.1).walk W.start_mem hs.1.1 hs.2
  have eq : EqOn (path F s) p (uIcc W.start s.1.1) := fun _ ht =>
    have sub := uIcc_subset_uIcc_left ht
    h.unique _ (into W.start_mem hs ht) p (hp.mono sub) (hm.mono_left sub) he
  exact ⟨(eq left_mem_uIcc).trans he, hp.congr eq, fun _ ht => eq ht ▸ hm ht⟩

lemma mem (s) (hs : s ∈ W.strip b.dom) : (s.1, F s) ∈ W.strip b.dom :=
  ⟨hs.1, (h.run hs).2.2 right_mem_uIcc⟩

lemma start (s) (hs : s ∈ W.strip b.dom) (he : s.1.1 = W.start) : F s = s.2 :=
  show path F s s.1.1 = s.2 from he.symm ▸ (h.run hs).1

lemma freeze (s) (hs : s ∈ W.strip b.dom) (r : s.2 2 ∈ b.rims ∨ F s 2 ∈ b.rims) :
    F s 2 = s.2 2 := by
  obtain ⟨he, hp, hm⟩ := h.run hs
  have e := (h.duct hs.1).freeze W.start_mem hs.1.1 hp hm
  rw [he] at e
  exact (e r).symm

lemma bij (w) (hw : w ∈ W.base) :
    BijOn (fun x => F (w, x)) b.space b.space := by
  obtain ⟨G, -, n⟩ := h.sail hw.1
  have back (x) (hx : x ∈ b.space) : G ((W.start, w.2), F (w, x)) = x := by
    obtain ⟨he, hp, hm⟩ := h.run (s := (w, x)) ⟨hw, hx⟩
    rw [uIcc_comm] at hp hm
    exact (n ((W.start, w.2), F (w, x)) ⟨⟨W.start_mem, hw.2⟩, hm left_mem_uIcc⟩
      _ hp hm rfl).trans he
  refine ⟨fun x hx => (h.mem (w, x) ⟨hw, hx⟩).2,
    fun x hx y hy e => ?_, fun x hx => ?_⟩
  · rw [← back x hx, ← back y hy, show F (w, x) = _ from e]
  · obtain ⟨p, he, hp, hm⟩ := (h.duct hw).walk hw.1 W.start_mem hx
    rw [uIcc_comm] at hp hm
    exact ⟨_, hm left_mem_uIcc,
      (h.unique (w, p W.start) ⟨hw, hm left_mem_uIcc⟩ _ hp hm rfl).trans he⟩

theorem same_level_or_mid (hs : s ∈ W.strip b.dom) :
    F s 2 = s.2 2 ∨ (s.2 2 ∈ Ioo b.lo b.hi ∧ F s 2 ∈ Ioo b.lo b.hi) := by
  rcases Band.rimsOr hs.2 with a | a
  · exact .inl (h.freeze s hs (.inl a))
  rcases Band.rimsOr (h.mem s hs).2 with r | r
  · exact .inl (h.freeze s hs (.inr r))
  exact .inr ⟨a, r⟩

theorem core (hs : s ∈ W.strip b.dom) :
    F s 2 ∈ Icc b.lo b.hi ↔ s.2 2 ∈ Icc b.lo b.hi := by
  rcases h.same_level_or_mid hs with e | ⟨a, r⟩
  · rw [e]
  exact iff_of_true (Ioo_subset_Icc_self r) (Ioo_subset_Icc_self a)

/-- One-step shift or any deck translation. -/
theorem shift (d : AsymptoticVector3) (hd : d 2 = 0)
    (hp : ∀ s ∈ W.strip b.dom, f.v (s.1, s.2 + d) = f.v s)
    (hs : s ∈ W.strip b.dom) :
    F (s.1, s.2 + d) = F s + d := by
  have inb {x} (hx : x ∈ b.space) : x + d ∈ b.space := by
    change x 2 + d 2 ∈ b.dom
    rw [hd, add_zero]
    exact hx
  obtain ⟨he, traj, stay⟩ := h.run hs
  refine h.unique (s.1, s.2 + d) ⟨hs.1, inb hs.2⟩ (fun t => path F s t + d)
    ⟨traj.ni.add (.const _), fun t ht => ?_⟩ (fun _ ht => inb (stay ht))
    (congrArg (· + d) he)
  change HasDerivWithinAt _ (f.v ((atTime s t).1, path F s t + d)) _ t
  rw [hp _ (h.mem _ (into W.start_mem hs ht))]
  exact (traj.deriv t ht).add_const _

omit h in
private lemma step (s : Spot) (t : 𝓡) :
    HasRegularDerivAlongAt t 1 (atTime s) ((1, 0), 0) :=
  .prod (.prod .id (.const _)) (.const _)

lemma dirDerivWithin_time (s) (hs : s ∈ W.strip b.dom) :
    dirDerivWithin univ ((1, 0), 0) F s = f.v (s.1, F s) := by
  have der := ((step s s.1.1).after F
    (h.reg.regAt ((W.open_strip b.isOpen_dom).mem_nhds hs))).hasDerivAt
  have choose : ∃ u ∈ W.I, W.start ≠ u ∧ s.1.1 ∈ uIcc W.start u := by
    rcases eq_or_ne W.start s.1.1 with e | ne
    · have nh : {s.1.1}ᶜ ∩ W.I ∈ 𝓝[≠] s.1.1 := inter_mem_nhdsWithin _ (W.open_I.mem_nhds hs.1.1)
      obtain ⟨u, hne, hu⟩ := Filter.nonempty_of_mem nh
      rw [e]
      exact ⟨u, hu, Ne.symm hne, left_mem_uIcc⟩
    exact ⟨_, hs.1.1, ne, right_mem_uIcc⟩
  obtain ⟨u, hu, ne, ht⟩ := choose
  have traj := (h.run (s := ((u, s.1.2), s.2)) ⟨⟨hu, hs.1.2⟩, hs.2⟩).2.1
  exact (col_uniqueDiffOn_uIcc ne _ ht).eq_deriv _ der.hasDerivWithinAt (traj.deriv _ ht)

/-- Jacobian conservation with the transported density. -/
lemma mass (s) (hs : s ∈ W.strip b.dom) :
    (jacobianWithin univ (fun x => F (s.1, x)) s.2).det * f.m (s.1, F s) = f.m (W.initial s) := by
  let D (u : Spot) := (jacobianWithin univ (fun x => F (u.1, x)) u.2).det
  let q t : Spot := ((t, s.1.2), path F s t)
  let tr t := cdiv univ (f.velocity s.1.2 t) (path F s t)
  let I := uIcc W.start s.1.1
  have sub : MapsTo (atTime s) I (W.strip b.dom) := fun _ => into W.start_mem hs
  have mq : MapsTo q I (W.strip b.dom) := fun _ ht => h.mem _ (sub ht)
  have o := W.open_strip b.isOpen_dom
  have rd : RegularOn D (W.strip b.dom) := (h.reg.jacobianWithin_slice o).det
  have rv : RegularOn f.v (W.strip b.dom) := h.traf.reg.fst
  have rm : RegularOn f.m (W.strip b.dom) := h.traf.reg.snd.fst.fst
  have d₀ : D (atTime s W.start) = 1 := by
    have e : (fun x => F ((W.start, s.1.2), x)) =ᶠ[𝓝 s.2] id := by
      filter_upwards [b.open_space.mem_nhds hs.2] with x hx
      exact h.start _ ⟨⟨W.start_mem, hs.1.2⟩, hx⟩ rfl
    exact (congrArg Matrix.det
      ((jacobianWithin_congr e).trans (jacobianWithin_id _))).trans Matrix.det_one
  have q₀ : q W.start = W.initial s := Prod.ext rfl (h.run hs).1
  rw [← q₀, ← one_mul (f.m (q W.start)), ← d₀]
  refine Ferry.volume (tr := tr)
    (rd.ni.comp (f := atTime s) ((NearlyInternalOn.id.prod (.const _)).prod (.const _)) sub)
    (rm.ni.comp ((NearlyInternalOn.id.prod (.const _)).prod (h.run hs).2.1.ni) mq) ?_ ?_
  · intro t ht
    have ns := o.mem_nhds (sub ht)
    refine (((step s t).after D (rd.regAt ns)).hasDerivAt.hasDerivWithinAt).congr_deriv ?_
    refine (Material.change_det (P := curry F) (d := (1, 0)) (h.reg.regAt ns) (.const 0)
      (rv.regAt (o.mem_nhds (mq ht))).holdLeft ?_).trans ?_
    · filter_upwards [b.open_space.mem_nhds hs.2] with x hx
      exact h.dirDerivWithin_time _ ⟨(sub ht).1, hx⟩
    · rw [cdiv_const, sub_zero]; rfl
  · intro t ht
    have nq := o.mem_nhds (mq ht)
    have dq : HasRegularDerivAlongAt t 1 q ((1, 0), f.v (q t)) := by
      exact .prod (step s t).fst ((h.dirDerivWithin_time _ (sub ht)) ▸
        (step s t).after F (h.reg.regAt (o.mem_nhds (sub ht))))
    have e : tr t = ∑ i, dirDerivWithin univ (axis i) f.v (q t) i :=
      Finset.sum_congr rfl fun i _ => congrFun
        ((rv.regAt nq).dirDerivWithin_right (asymptoticUnitVec i)) i
    refine ((dq.after _ (rm.regAt nq)).hasDerivAt.hasDerivWithinAt).congr_deriv ?_
    rw [neg_mul, mul_comm, e]
    exact eq_neg_of_add_eq_zero_left (h.traf.continuity _ (mq ht))

open Metric Real

/-- Joint cap. Use unit-time propagation in the spot itself as parameter
(in particular the end time). After this time change the joint conclusion
requires no further equation in time. -/
lemma jet (s) (hs : s ∈ W.strip b.dom) :
    JetBound {d | ‖d‖ ≤ exp (-1000 * C)} (fun x => F x - x.2) s (exp (1000 * C)) := by
  -- Parameter s varies end time as well as initial label and external parameter.
  -- The affine clock ensures y 1 = F.
  let y t s := path F s (clock W.start t s)
  let v t (z : Spot × AsymptoticVector3) :=
    timeChange (f.velocity z.1.1.2) W.start (z.1.1.1 - W.start) t z.2
  let R := exp (-1000 * C)
  let B := exp (-20 * C)
  let H := exp (-C)
  -- Field bound at width H. Ask for path jet width R in s, bound B on
  -- positive derivatives. Nonlinear forcing in propagation uses either a
  -- first parameter derivative of the field (R ≤ ε² H), or at least two
  -- differentiations (each with max(R,B) ≤ ε H). So we save ε² overall.
  let ε := exp (-16 * C)
  let D := {d : Spot | ‖d‖ ≤ R}
  have hc := h.hc
  have rb : R ≤ B := exp_le_exp.mpr (by linarith only [hc])
  have cheap : B ≤ exp (1000 * C) := exp_le_exp.mpr (by linarith only [hc])
  have ep : 0 < ε := exp_pos _
  have e1 : ε ≤ 1 := exp_le_one_iff.mpr (by linarith only [hc])
  have high : B ≤ ε * H := by unfold B ε H; rw [← exp_add, exp_le_exp]; linarith only [hc]
  have low : R ≤ ε ^ 2 * H := by
    unfold R ε H
    rw [sq, ← exp_add, ← exp_add, exp_le_exp]
    linarith only [hc]

  have field (t) (ht : t ∈ uIcc (0 : 𝓡) 1) :
      JetBound {d | ‖d‖ ≤ H} (v t) (s, y t s) (exp C * exp C) := by
    let L (z : Spot × AsymptoticVector3) : Spot := ((clock W.start t z.1, z.1.1.2), z.2)
    have j := CJetOffset.id_box (s, y t s) (show 0 ≤ H by positivity)
    have d := j.fst.fst.fst.sub_const W.start
    have duration := (d.mono (show H ≤ exp C from
      exp_le_exp.mpr (neg_le_self hc))).cjet (h.hd _ hs.1.1)
    have since := ((d.const_mul t).mono (mul_le_of_le_one_left d.nonneg
      ((dc_norm_step ht).trans_eq norm_one))).const_add W.start
    have input := (since.prod_same j.fst.fst.snd).prod_same j.snd
    have jv := (h.traf.jet _ (h.mem _ (into W.start_mem hs (cw ht)))).fst
    exact duration.smul (jv.comp_offset (f := L) input)

  obtain ⟨start, traj, stay⟩ := h.run hs
  have d0 : 0 ∈ D := norm_zero.trans_le (exp_pos _).le
  have coord : PositiveOrderJetBound D Prod.snd s (closedBall 0 R) :=
    (PositiveOrderJetBound.refl s d0).snd_set (fun z hz => mem_closedBall_zero_iff.mpr
      ((norm_snd_le z).trans hz))
  have endpoint : PositiveOrderJetBound D F s (closedBall 0 B) := by
    rw [show F = y 1 from funext fun z => by simp [y, path, atTime, clock]]
    have stable : LinStable (clin (fun t x => v t (s, x)) (fun t => y t s)) 0 1 (exp C) := by
      dsimp only [v, y, clock]
      rw [clin_timeChange]
      exact (h.ferry _ hs.1 _ W.start_mem _ hs.1.1 _ traj stay).toUnit
    refine CFlowJetTheory.propagate (A := ε ^ 2 * (exp C * exp C)) (v := v) (B₀ := R)
      (W.open_strip b.isOpen_dom) hs ?_ (fun _ hq => (h.run hq).2.1.toUnit.deriv)
      d0 (by positivity) stable ?_ (fun _ ht => (field _ ht).reg) ?_ ?_ ?_ ?_
    · exact h.reg.comp (f := fun z : 𝓡 × Spot => atTime z.2 (clock W.start z.1 z.2))
        (by unfold atTime clock; fun_prop) fun _ hz => into W.start_mem hz.2 (cw hz.1)
    · refine coord.congr ?_
      filter_upwards [(W.open_strip b.isOpen_dom).mem_nhds hs] with q hq
      simpa [y, clock] using (h.run hq).1
    · intro t ht d hd
      simpa only [pow_one, cds_singleton] using
        (field _ ht).shrink_pow (pow_pos ep 2) (pow_le_one₀ ep.le e1)
          [(d, 0)] (List.forall_mem_singleton.mpr (max_le (le_trans hd low)
            (norm_zero.trans_le ((exp_pos _).le.trans low)))) 1 le_rfl
    · intro t ht ds len dirs
      exact (field _ ht).shrink_pow ep e1 ds (fun d hd => (max_le
        (le_trans (dirs d hd).1 rb) (mem_closedBall_zero_iff.mp (dirs d hd).2)).trans high) 2 len
    · unfold R B; rw [← exp_add, exp_le_exp]; linarith only [hc]
    · unfold ε B
      simp only [sub_zero, norm_one, one_mul, sq, ← exp_add, exp_le_exp]
      linarith only [hc]

  refine (endpoint.sub coord ?_).cjet ?_
  · exact fun _ hx _ hz => (um_sub (mem_closedBall_zero_iff.mp hx)
      ((mem_closedBall_zero_iff.mp hz).trans rb)).trans cheap
  · change ‖path F s s.1.1 - s.2‖ ≤ _
    conv_lhs => arg 1; arg 2; rw [← start]
    refine (traj.ni.norm_sub_le' traj.deriv (A := exp C) ?_).trans ?_
    · exact fun _ ht => (h.traf.jet _ (h.mem _ (into W.start_mem hs ht))).fst.norm
    · apply (mul_le_mul_of_nonneg_right (h.hd _ hs.1.1) (exp_pos C).le).trans
      rw [← exp_add, exp_le_exp]
      linarith only [hc]

end IsChart
end HarmonicTransfer.InteriorSeam

end

end OAI.MathematicalPhysics.NavierStokes
