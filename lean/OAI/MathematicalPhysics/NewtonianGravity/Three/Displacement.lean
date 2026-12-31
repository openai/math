module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.GaugeBasic
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Eval
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
import OAI.MathematicalPhysics.NewtonianGravity.CoreNC

/-!
# Gauges: canonicity, displacement estimates and port transport

For §CK.2. We prove properties needed of our gauge transformations
for the coordinates at the hatch.

## Canonicity of gauges

For nonzero coupling, decode a gauge on any parameter leaf in ordinary
box coordinates. Locally it is analytic; preserves the box form; and
preserves angular momentum. For a single gauge flow, this amounts to
following an ordinary Hamiltonian flow there. We get angular momentum
via rotational invariance of the Hamiltonian; for this local argument,
the twin condition for symmetry will suffice.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Set Symp Topology
section
open scoped FastNormed FastBox FastCore
set_option maxSynthPendingDepth 3

variable {D : Dim}

namespace NBScale

/-- Local transport of a packed leaf between two boxes. -/
@[expose] def Canonical (s : NBScale D) (σ : D.NB → ℝ)
    (r : D.NBPar) (b c : D.Box) (f : D.NPhase → D.NPhase) : Prop :=
  let lam := (s.phys r).lam
  let k := s.boxPack σ r
  D.J lam c.1 = D.J lam b.1 ∧
    ∃ F : D.Box → D.Box, F b = c ∧ AnalyticAt ℝ F b ∧
      Preserves (D.boxForm lam) (D.boxForm lam) (fderiv ℝ F b) ∧
      f ∘ k =ᶠ[𝓝 b] k ∘ F

variable {s : NBScale D} {σ : D.NB → ℝ} {r : D.NBPar}
    {b c d : D.Box} {f g : D.NPhase → D.NPhase}

theorem Canonical.refl : Canonical s σ r b b id := by
  refine ⟨rfl, id, rfl, analyticAt_id, ?_, .refl _ _⟩
  rw [fderiv_id]
  exact preserves_id _

theorem Canonical.comp (hg : Canonical s σ r c d g) (hf : Canonical s σ r b c f) :
    Canonical s σ r b d (g ∘ f) := by
  obtain ⟨jf, F, rfl, af, pf, ef⟩ := hf
  obtain ⟨jg, G, rfl, ag, pg, eg⟩ := hg
  refine ⟨jg.trans jf, G ∘ F, rfl, ag.comp af, ?_, ?_⟩
  · rw [fderiv_comp _ ag.differentiableAt af.differentiableAt]
    exact pg.comp pf
  · exact (ef.fun_comp g).trans (eg.comp_tendsto af.continuousAt.tendsto)

theorem Canonical.congr (hf : Canonical s σ r b c f)
    (he : f ∘ s.boxPack σ r =ᶠ[𝓝 b] g ∘ s.boxPack σ r) :
    Canonical s σ r b c g := by
  obtain ⟨j, F, hc, af, pf, ef⟩ := hf
  exact ⟨j, F, hc, af, pf, he.symm.trans ef⟩

theorem PhaseGood.pack_tendsto {x} (h : s.PhaseGood σ x) :
    Tendsto (s.boxPack σ (s.par x.1)) (𝓝 (s.box σ x)) (𝓝 x) := by
  have ht := h.analytic_boxPack.continuousAt.tendsto
  rwa [h.boxPack_box] at ht

end NBScale

namespace Cal.Model

private def hamVF {E : Type} [FastBox E] (β : Bil E) (H : E → ℝ) : VF E where
  dom := {x | AnalyticAt ℝ H x}
  isOpen := isOpen_analyticAt ℝ H
  vec := ham (fun _ => β) H
  contDiff x hx :=
    let h := show AnalyticAt ℝ H x from hx
    ((β.inverse.analyticAt _).comp h.fderiv).contDiffAt.contDiffWithinAt

private theorem hamVF_deriv {E : Type} [FastBox E] {β : Bil E} {H : E → ℝ} {x}
    (hb : IsSymp β) (hx : x ∈ (hamVF β H).dom) :
    HasFDerivAt H (β ((hamVF β H).vec x)) x := by
  change HasFDerivAt _ (β (β.inverse _)) _
  rw [hb.apply_inverse]
  exact (show AnalyticAt ℝ H x from hx).differentiableAt.hasFDerivAt

private def RotInvariant (F : D.Box → ℝ) (b : D.Box) : Prop :=
  ∀ᶠ y in 𝓝 b, ∀ g : D.Symmetry, g.Diag → g.factor = 1 → y = g.box b → F y = F b

private theorem angular_zero {lam} {F : D.Box → ℝ} {b v}
    (hd : HasFDerivAt F (D.boxForm lam v) b)
    (hi : RotInvariant F b) :
    fderiv ℝ (D.J lam) b.1 v.1 = 0 := by
  have hk : HasFDerivAt (fun y => (y, b.2)) (ContinuousLinearMap.inl ℝ D.Base D.Z) b.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hb := HasFDerivAt.comp b.1 hd hk
  have he : (D.boxForm lam v).comp (ContinuousLinearMap.inl ℝ D.Base D.Z) =
      D.baseForm lam v.1 := by
    apply ContinuousLinearMap.ext
    intro a
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      Dim.boxForm, prodForm_apply, map_zero, add_zero]
  rw [he] at hb
  refine D.fderiv_J_eq_zero hb ?_
  filter_upwards [hk.continuousAt.eventually hi] with y h g hg hg1 hy
  refine h g hg hg1 (Prod.ext hy.symm ?_)
  change b.2 = g.factor • b.2
  rw [hg1, one_smul]

section
variable {s : NBScale D} {σ : D.NB → ℝ} {H : D.NPhase → ℝ}
    {x : D.NPhase} {p : ℝ → D.NPhase} {r : D.NBPar}

private def boxVF (s : NBScale D) (σ : D.NB → ℝ) (H : D.NPhase → ℝ)
    (r : D.NBPar) : VF D.Box :=
  hamVF (D.boxForm (s.phys r).lam) (H ∘ s.boxPack σ r)

private theorem PhasePath.ode (h : PhasePath s σ H x p)
    (hr : s.par x.1 = r) (hlam : (s.phys r).lam ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    s.box σ (p t) ∈ (boxVF s σ H r).dom ∧
    HasDerivAt (s.box σ ∘ p) ((boxVF s σ H r).vec (s.box σ (p t))) t := by
  have he := (h.par t ht).trans hr
  rw [← he] at hlam ⊢
  have hg := h.good ht
  constructor
  · change AnalyticAt ℝ (H ∘ _) _
    exact AnalyticAt.comp (by rw [hg.boxPack_box]; exact h.ham ht) hg.analytic_boxPack
  · have hd := hg.analytic_box.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (h.deriv ht)
    rw [hg.ham_box hlam (h.ham ht).differentiableAt] at hd
    exact hd

private theorem zero_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 :=
  left_mem_Icc.mpr zero_le_one

private theorem one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
  right_mem_Icc.mpr zero_le_one

private theorem PhasePath.flow (h : PhasePath s σ H x p)
    (hr : s.par x.1 = r) (hlam : (s.phys r).lam ≠ 0) :
    1 ∈ (boxVF s σ H r).times (s.box σ x) ∧
      (boxVF s σ H r).flow 1 (s.box σ x) = s.box σ (p 1) := by
  have hs : (boxVF s σ H r).SolvesOn (s.box σ ∘ p) (Icc (0 : ℝ) 1) :=
    ⟨fun _ ht => (h.ode hr hlam ht).1,
      fun _ ht => (h.ode hr hlam ht).2.hasDerivWithinAt⟩
  have he := congrArg (s.box σ) h.init
  have hf := hs.flow ordConnected_Icc zero_mem he one_mem
  exact hf

private theorem PhasePath.angular (h : PhasePath s σ H x p)
    (hr : s.par x.1 = r) (hlam : (s.phys r).lam ≠ 0)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, RotInvariant (H ∘ s.boxPack σ r) (s.box σ (p t))) :
    D.J (s.phys r).lam (s.box σ (p 1)).1 = D.J (s.phys r).lam (s.box σ x).1 := by
  refine h.toTraj.const (fun y => D.J (s.phys r).lam (s.box σ y).1) ?_ 1 one_mem
  intro t ht
  obtain ⟨hm, hd⟩ := h.ode hr hlam ht
  have hw := hamVF_deriv (D.boxForm_isSymp hlam) hm
  have hj := angular_zero hw (hi t ht)
  rw [← hj]
  exact (D.analyticAt_J _ _).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd.fst

private theorem canonical_of_paths {P : D.NPhase → ℝ → D.NPhase}
    {φ : D.NPhase → D.NPhase}
    (hr : s.par x.1 = r) (hlam : (s.phys r).lam ≠ 0) (ha : AnalyticAt ℝ φ x)
    (hp : ∀ᶠ y in 𝓝 x, PhasePath s σ H y (P y) ∧ φ y = P y 1)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, RotInvariant (H ∘ s.boxPack σ r) (s.box σ (P x t))) :
    s.Canonical σ r (s.box σ x) (s.box σ (φ x)) φ := by
  obtain ⟨hx, he⟩ := hp.self_of_nhds
  have hg := hx.good zero_mem
  rw [hx.init] at hg
  let F := s.box σ ∘ φ ∘ s.boxPack σ r
  have ex : s.boxPack σ r (s.box σ x) = x := hr ▸ hg.boxPack_box
  have haF : AnalyticAt ℝ F (s.box σ x) := by
    refine AnalyticAt.comp ?_ (AnalyticAt.comp ?_ (hr ▸ hg.analytic_boxPack))
    · rw [Function.comp_apply, ex, he]
      exact (hx.good one_mem).analytic_box
    · rwa [ex]
  have eval : ∀ᶠ b in 𝓝 (s.box σ x),
      φ (s.boxPack σ r b) = s.boxPack σ r (F b) ∧ F b = (boxVF s σ H r).flow 1 b := by
    have ht : Tendsto (s.boxPack σ r) (𝓝 (s.box σ x)) (𝓝 x) := hr ▸ hg.pack_tendsto
    have hpb := hg.pack_nhds
    rw [hr] at hpb
    filter_upwards [ht.eventually hp, hpb] with b ⟨hy, ey⟩ ⟨hb, eb⟩
    simp only [F, Function.comp_apply, ey]
    constructor
    · have hg := (hy.good one_mem).boxPack_box
      rw [hy.par 1 one_mem, hb] at hg
      exact hg.symm
    · have hf := (hy.flow hb hlam).2
      rw [eb] at hf
      exact hf.symm
  refine ⟨?_, F, ?_, haF, ?_, eval.mono fun _ h => h.1⟩
  · rw [he]
    exact hx.angular hr hlam hi
  · simp only [F, Function.comp_apply, ex]
  · have eq : F =ᶠ[𝓝 (s.box σ x)] (boxVF s σ H r).flow 1 :=
      eval.mono fun _ h => h.2
    rw [eq.fderiv_eq]
    have hb := D.boxForm_isSymp hlam
    exact preserves_flow_const _ hb.skew (fun _ => hamVF_deriv hb) (hx.flow hr hlam).1

end

variable {ι : Type} {l : Filter ι} {M : Model D l}

private theorem rotate (M : Model D l) {i : ι} {x}
    (h : (M.nb i).PhaseGood (M.sFun i) x)
    {g : D.Symmetry} (hg : g.Diag) (he : g.factor = 1) :
    let s := M.nb i
    let σ := M.sFun i
    let b := s.box σ x
    let k := s.boxPack σ (s.par x.1)
    k (g.box b) = g.nPhase (k b) := by
  intro s σ b k
  let r := s.par x.1
  have ga : g.action = 1 := by rw [Dim.Symmetry.action, he, one_pow]
  have gr : g.nbPar r = r := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change g.energy • r.2.2 = _
    rw [Dim.Symmetry.energy, Dim.Symmetry.length, ga, one_pow, inv_one, one_smul]
  have hb : (s.phys r).Good s.idx b.1 := h.good.inputs
  have hu : σ (g.nb (s.pack r b.1)) = g.factor * σ (s.pack r b.1) := by
    rw [he, one_mul]
    unfold σ sFun
    rw [(h.pos.good_pack hb).sc_nb g, ga, one_mul]
    rfl
  have hm := NBScale.boxPack_symm hb hg hu
  rw [gr] at hm
  exact hm

private theorem rotInvariant (M : Model D l) {H : LGerm l D.phaseDom ℝ}
    (hh : Mech.Symmetric H) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter,
      RotInvariant (H.rep z.1 ∘ (M.nb z.1).boxPack (M.sFun z.1) ((M.nb z.1).par z.2.1))
        ((M.nb z.1).box (M.sFun z.1) z.2) := by
  filter_upwards [M.phaseGood, ADom.tendsto_diag.eventually (ADom.thick _ hh)] with z hx hh
  have ht := tendsto_const_nhds (x := z.2) |>.prodMk_nhds hx.pack_tendsto
  filter_upwards [ht.eventually hh] with b hb g hg he hy
  subst b
  have hm := M.rotate hx hg he
  dsimp only at hm
  rw [hx.boxPack_box] at hm
  have hv := hb g hg hm
  rw [Dim.Symmetry.action, he, one_pow, one_mul] at hv
  rw [Function.comp_apply, Function.comp_apply, hx.boxPack_box]
  exact hv

end Cal.Model

namespace NBScale

variable {s : NBScale D} {σ : D.NB → ℝ} {x : D.NPhase} {f g : D.NPhase → D.NPhase}

/-- Decoded gauge at the packing of x is canonical (nonzero coupling). -/
@[expose] def CanonicalAt (s : NBScale D) (σ : D.NB → ℝ)
    (x : D.NPhase) (f : D.NPhase → D.NPhase) : Prop :=
  (s.phys (s.par x.1)).lam ≠ 0 →
  s.Canonical σ (s.par x.1) (s.box σ x) (s.box σ (f x)) f

theorem CanonicalAt.refl : s.CanonicalAt σ x id :=
  fun _ => Canonical.refl

theorem CanonicalAt.comp (hg : s.CanonicalAt σ (f x) g) (hf : s.CanonicalAt σ x f)
    (he : s.par (f x).1 = s.par x.1) :
    s.CanonicalAt σ x (g ∘ f) := by
  intro hlam
  unfold CanonicalAt at hg
  rw [he] at hg
  exact (hg hlam).comp (hf hlam)

theorem CanonicalAt.congr (hf : s.CanonicalAt σ x f) (hx : s.PhaseGood σ x)
    (he : f =ᶠ[𝓝 x] g) :
    s.CanonicalAt σ x g := by
  intro hlam
  rw [← he.self_of_nhds]
  exact (hf hlam).congr (he.comp_tendsto hx.pack_tendsto)

end NBScale
end

namespace Cal.Model
open scoped FastCore
variable {D : Dim}
variable {ι : Type} {l : Filter ι} {M : Model D l}

theorem Gauge.canonical {f : (LGEnd l D.phaseDom)ˣ} (h : M.Gauge f) {φ} (hr : f.val.Rep φ) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter,
      (M.nb z.1).CanonicalAt (M.sFun z.1) z.2 (φ z.1) := by
  induction h generalizing φ with
  | one =>
    filter_upwards [M.phaseGood, ADom.thick _ (LMap.one_rep.eventually hr)] with z hx he
    exact NBScale.CanonicalAt.refl.congr hx he
  | @mul f g _ hg ih ik =>
    have hm := f.val.rep_ok.mul g.val.rep_ok
    filter_upwards [M.phaseGood, ADom.thick _ (hm.eventually hr), hg.par g.val.rep_ok,
      ik g.val.rep_ok, g.val.rep_ok.tendsto.eventually (ih f.val.rep_ok)]
      with z hx he hp h k
    exact (k.comp h hp).congr hx he
  | exp hw =>
    have hc := hw.complete_gauge
    have hp := hc.path.rep_ok
    have hk : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
    filter_upwards [hr.analytic,
      ADom.thick _ ((phasePath hc hp).and (hr.eventually (hc.path_one hp))),
      hc.along hp hk (M.rotInvariant hw.symmetric)] with z ha hx hi
    intro hlam
    refine canonical_of_paths rfl hlam ha hx ?_
    intro t ht
    have h := hi t ht
    rwa [hx.self_of_nhds.1.par _ ht] at h

end Cal.Model
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Displacements and ports through gauges

For §CK.2 the longitude displacement must compare favorably
to the available steering range. We get the stronger exponent
−.989 (relative to A) on the normalized-base change. Moreover
at zero coupling a gauge preserves sticking and internal
angular momentum exactly.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Topology
open Mech
open scoped FastCore

variable {D : Dim} {ι : Type} {l : Filter ι}

/-- Data unaffected by yaw. -/
@[expose] def NBScale.rigid (s : NBScale D) (p : D.NB) :=
  D.slowData (s.base p)

/-- Set the scaled coupling, for estimates on the physical slice. -/
@[expose] def Dim.NPhase.atQ (q : ℝ) (x : D.NPhase) : D.NPhase :=
  (((q, x.1.data), x.1.spin), x.2)

variable {M : Cal.Model D l} {f : (LGEnd l D.phaseDom)ˣ} {q c c' : ι → ℝ}
    {p : ι → D.NPhase → D.State} {φ : ι → D.NPhase → D.NPhase}

namespace NBScale

variable {s : NBScale D} {x : D.NB}

theorem Good.analytic_rigid (h : s.Good x) :
    AnalyticAt ℝ s.rigid x :=
  (D.ncAt_slowData _).analyticAt.comp h.analytic_base

theorem Good.rigid_yaw (h : s.Good x) (hs : s.Pos) (t : ℝ) :
    s.rigid (Dim.NB.yaw t x) = s.rigid x := by
  unfold rigid
  have he := yaw_pack (s := s) (b := s.base x) (r := s.par x) t
  rw [h.pack_base hs] at he
  rw [he, hs.base_pack (h.inputs.yaw t), D.slowData_yaw]

theorem Good.rigid_yawField (h : s.Good x) (hs : s.Pos) :
    fderiv ℝ s.rigid x x.yawField = 0 := by
  have hd := h.analytic_rigid.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    _ x.deriv_yaw x.yaw_zero.symm
  exact hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    (Eventually.of_forall fun t => h.rigid_yaw hs t))

end NBScale

namespace Cal.Model.Gauge

theorem near (hf : M.Gauge f) :
    LMap.Near (M.w (-0.0002)) f.val 1 := by
  induction hf with
  | one => exact .refl _ _
  | mul _ _ ih ik =>
    have h := ih.mul ik
    rw [one_mul] at h
    exact h
  | exp h => exact flow_near_one h.complete_gauge h.field

theorem near_nb (hf : M.Gauge f) :
    LMap.Near (M.w (-0.989)) (LMap.fst.comp f.val) LMap.fst := by
  let F : LMap l D.phaseDom D.nbDom := .fst
  induction hf with
  | one =>
    change LMap.Near _ (F.comp (LMap.ident ..)) F
    rw [F.comp_ident]
    exact .refl _ _
  | @mul f g _ _ ih ik =>
    change LMap.Near _ (F.comp (f.val.comp g.val)) F
    rw [← LMap.comp_assoc]
    exact (ih.comp (.refl _ g.val)).trans ik
  | @exp H h =>
    have he : F.toG.dir (M.field H) = (M.field H).map (ContinuousLinearMap.fst ..) := by
      refine (LMap.fst_rep.dir (M.field H).rep_ok).eq ((M.field H).rep_ok.map _) ?_
      exact Eventually.of_forall fun _ => by rw [fderiv_fst]
    change GEst _ (F.toG.pre (flowExp (M.field H)).val - F.toG)
    apply h.complete_gauge.est_pre_sub
    rw [he]
    exact h.field_fst.mono (by norm_num)

theorem base (hf : M.Gauge f) (hr : f.val.Rep φ) (x : D.NPhase) (hx : x ∈ D.phaseDom) :
    AEst l (fun _ => x) 1 (fun i y => (M.nb i).base (φ i y).1 - (M.nb i).base y.1)
      (M.w (-0.989)) := by
  have h := hf.near_nb.pre_sub M.valid.gest_base
  rw [one_mul] at h
  have hb := M.valid.base_rep
  have he := h.aest ((hb.pre (LMap.fst_rep.comp hr)).sub (hb.pre LMap.fst_rep)) hx
  simpa only [Function.comp_def] using he

theorem rigid_zero (hf : M.Gauge f) (hr : f.val.Rep φ) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter, z.2.1.q = 0 →
      (M.nb z.1).rigid (φ z.1 z.2).1 = (M.nb z.1).rigid z.2.1 := by
  induction hf generalizing φ with
  | one =>
    filter_upwards [hr.eventually LMap.one_rep] with z e _
    rw [e]
    rfl
  | @mul f g _ hg ih ik =>
    filter_upwards [hr.eventually (f.val.rep_ok.mul g.val.rep_ok), ik g.val.rep_ok,
      hg.par g.val.rep_ok, g.val.rep_ok.tendsto.eventually (ih f.val.rep_ok)]
      with z e h hp k hz
    have hq := congrArg Prod.fst hp
    rw [e]
    exact (k (hq.trans hz)).trans (h hz)
  | @exp H hw =>
    have hc := hw.complete_gauge
    have hp := hc.path.rep_ok
    have hk : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
    filter_upwards [hr.eventually (hc.path_one hp), phasePath hc hp,
      hc.along hp hk hw.field_at_zero,
      hc.along hp hk (sharp_rep (M := M) (H := H)).rep_eq] with z e h hw hr hz
    rw [e]
    refine h.toTraj.const (fun y => (M.nb z.1).rigid y.1) ?_
      1 (Set.right_mem_Icc.mpr zero_le_one)
    intro t ht
    have hq := congrArg Prod.fst (h.par t ht)
    obtain ⟨c, he⟩ := hw t ht (hq.trans hz)
    rw [hr t ht] at he
    have hd : HasDerivAt (fun t => (hc.path.rep z.1 (t, z.2)).1)
        (c • (hc.path.rep z.1 (t, z.2)).1.yawField) t := by
      rw [← he]
      exact (h.deriv ht).fst
    have hg := h.good ht
    have dd := hg.good.analytic_rigid.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd
    rw [map_smul, hg.good.rigid_yawField hg.pos, smul_zero] at dd
    exact dd

private theorem rigid_germ (M : Model D l) :
    ∃ a : NGerm D l D.Slow,
      a.Rep (fun i => (M.nb i).rigid) ∧ GEst 1 a := by
  have hj (x : D.NB) (_ : x ∈ D.nbDom) : AnalyticAt ℝ (fun y : D.NB => y.spin.J) x :=
    (Spinor.analyticAt_J D.hd _).comp analyticAt_snd
  have hJ := LMap.fixed_rep (l := l) _ hj (Set.mapsTo_univ ..)
  have h := M.valid
  have hb := (h.base_rep.map (ContinuousLinearMap.fst ..)).pair hJ
  exact ⟨_, hb, (h.gest_base.map _).pair (LMap.est _)⟩

private theorem atQ_near (hq : Tendsto q l (𝓝 0)) :
    ∃ a b : LGEnd l D.phaseDom,
      a.Rep (fun _ => Dim.NPhase.atQ 0) ∧
      b.Rep (fun i => Dim.NPhase.atQ (q i)) ∧ LMap.Near q b a := by
  have ha (x : D.NPhase) (_ : x ∈ D.phaseDom) : AnalyticAt ℝ (Dim.NPhase.atQ 0) x :=
    ((analyticAt_const.prod (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst))).prod
      (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
  have hm : Set.MapsTo (Dim.NPhase.atQ 0) D.phaseDom D.phaseDom := by
    intro x hx
    have he : x.atQ 0 = x := by rw [← hx.1.q]; rfl
    rwa [he]
  have hp := LMap.fixed_rep (l := l) _ ha hm
  let d (i : ι) : D.NPhase := (((q i, 0), 0), 0)
  have hd : d =O[l] q := Asymptotics.isBigO_of_le _ fun i => by
    simp only [d, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), le_refl]
  obtain ⟨b, hb, h⟩ := LMap.exists_near hp (ψ := fun i => Dim.NPhase.atQ (q i))
    (fun x _ => (AEst.const (.of_forall fun _ => zero_lt_one) hd).congr
      (.of_forall fun z => by
        simp only [Dim.NPhase.atQ, Prod.mk_sub_mk, sub_self, sub_zero, d])) hq
  exact ⟨_, b, hp, hb, h⟩

theorem rigid (hf : M.Gauge f) (hr : f.val.Rep φ) (hq : Tendsto q l (𝓝 0))
    (x : D.NPhase) (hx : x ∈ D.phaseDom) :
    AEst l (fun _ => x) 1
      (fun i y => let y' := y.atQ (q i)
                  (M.nb i).rigid (φ i y').1 - (M.nb i).rigid y'.1) q := by
  obtain ⟨g, hg, he⟩ := rigid_germ M
  obtain ⟨a, b, ha, hb, hn⟩ := atQ_near (D := D) hq
  have hd := (hg.pre (LMap.fst_rep.comp hr)).sub (hg.pre LMap.fst_rep)
  have kh := hn.pre_sub ((he.pre (LMap.fst.comp f.val)).sub (he.pre LMap.fst))
  have hz : (g.pre (LMap.fst.comp f.val) - g.pre LMap.fst).pre a = 0 := by
    apply ((hd.pre ha).iff AGerm.zero_rep).mpr
    filter_upwards [ha.tendsto.eventually (hf.rigid_zero hr)] with z e
    exact sub_eq_zero.mpr (e rfl)
  rw [one_mul, hz, sub_zero] at kh
  have he := kh.aest (hd.pre hb) hx
  simpa only [Function.comp_def] using he

end Cal.Model.Gauge

namespace Mech

private theorem nPhase_deck (x : D.NPhase) :
    D.deck.nPhase x = D.deckPhase x := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change D.deck.spinor _ = _
  rw [Dim.deck_spinor]
  rfl

private theorem transport {s : NBScale D} {σ : D.NB → ℝ} {x y : D.NPhase}
    {p : D.NPhase → D.State} {f g : D.NPhase → D.NPhase} {c c' : ℝ}
    (hx : s.par (f x).1 = s.par x.1) (hy : s.par (f y).1 = s.par y.1)
    (hl : s.lam x.1 ≠ 0) (hf : s.CanonicalAt σ x f)
    (hd : dist (D.slowData (s.base (f x).1)) (D.slowData (s.base x.1)) ≤ c' - c)
    (hfg : g (f x) = x) (hfg' : g (f y) = y)
    (he : ∀ a : D.Symmetry, a.Diag → y = a.nPhase x →
      f y = a.nPhase (f x))
    (he' : ∀ a : D.Symmetry, a.Diag → f y = a.nPhase (f x) →
      g (f y) = a.nPhase (g (f x)))
    (hp : Port s σ c p (f x) (f y)) :
    Port s σ c' (p ∘ f) x y := by
  have hl' : s.lam (f x).1 = s.lam x.1 := congrArg (fun r => (s.phys r).lam) hx
  have hw : s.w (f x).1 = s.w x.1 := congrArg (fun r => r.2.1) hx
  obtain ⟨ha, hp, ho, hc, hen, hj, hs, hi, heq⟩ := hp
  rw [hx] at ha hp
  rw [hw] at hp hc hen hj hs
  rw [hl'] at hp hj hs
  obtain ⟨jj, F, eb, af, pf, ef⟩ := hf hl
  have ee : (p ∘ f) ∘ s.boxPack σ (s.par x.1) =ᶠ[𝓝 (s.box σ x)]
      (p ∘ s.boxPack σ (s.par x.1)) ∘ F := ef.fun_comp p
  rw [← eb] at ha hp
  refine ⟨(ha.comp af).congr ee.symm, ?_, ho, hc, ?_, hj.trans jj, ?_, ?_, ?_⟩
  · rw [ee.fderiv_eq, fderiv_comp _ ha.differentiableAt af.differentiableAt]
    exact hp.comp pf
  · have ez : s.energy (f x).1 = s.energy x.1 := congrArg (fun r => r.2.2) hx
    exact hen.trans ez
  · exact (dist_triangle ..).trans ((add_le_add hs hd).trans (add_sub_cancel ..).le)
  · intro e he
    rcases hi (hy.trans (e.trans hx.symm)) he with h | h
    · left
      rw [← hfg', h, hfg]
    · right
      rw [← nPhase_deck] at h
      have h := he' D.deck D.deck_diag h
      rwa [hfg, hfg', nPhase_deck] at h
  · exact fun a h e => heq a h (he a h e)

private theorem slow_bound (hf : M.Gauge f) (hr : f.val.Rep φ)
    (hq : Tendsto q l (𝓝 0)) (hc : c ≤ᶠ[l] c') (hl : q =o[l] (c' - c)) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter, z.2.1.q = q z.1 →
      dist (D.slowData ((M.nb z.1).base (φ z.1 z.2).1))
        (D.slowData ((M.nb z.1).base z.2.1)) ≤ c' z.1 - c z.1 := by
  refine ADom.eventually_local.mpr fun x hx => ?_
  have h := (hf.rigid hr hq x hx).near.isBigO
  rw [show near l (fun _ => x) 1 = _ from near_const x] at h
  have k := (h.trans_isLittleO (hl.comp_tendsto tendsto_fst)).eventuallyLE
  filter_upwards [k, tendsto_fst.eventually hc] with z hz hc he
  have eq : z.2.atQ (q z.1) = z.2 := by rw [← he]; rfl
  dsimp only [Function.comp_apply, Pi.sub_apply] at hz
  rw [eq, Real.norm_of_nonneg (sub_nonneg.mpr hc)] at hz
  rw [dist_eq_norm]
  exact hz

/-- Use gauge coordinates at a port. -/
theorem PortOK.gauge (hp : PortOK M.nb M.sFun q c p l)
    (hf : M.Gauge f) (hr : f.val.Rep φ)
    (hq : Tendsto q l (𝓝 0)) (hne : ∀ᶠ i in l, q i ≠ 0)
    (hc : c ≤ᶠ[l] c') (hl : q =o[l] (c' - c)) :
    PortOK M.nb M.sFun q c' (fun i => p i ∘ φ i) l := by
  have hleft := f⁻¹.val.rep_ok.mul hr
  rw [Units.inv_mul] at hleft
  have h := (hf.par hr).and (hleft.eventually LMap.one_rep)
  filter_upwards [ADom.tendsto_left.eventually (h.and
      ((hf.canonical hr).and (slow_bound hf hr hq hc hl))),
    ADom.tendsto_right.eventually h,
    hf.equivariant hr,
    hr.tendsto_pair.eventually (hf.inv.equivariant f⁻¹.val.rep_ok),
    hr.tendsto_pair.eventually hp,
    ADom.tendsto_local_fst.eventually (M.valid.pos.and hne)]
    with z hx hy he he' hp hs ex ey
  refine transport hx.1.1 hy.1 ?_ hx.2.1 (hx.2.2 ex) hx.1.2 hy.2 he he' (hp ?_ ?_)
  · rw [NBScale.lam, ex]
    exact mul_ne_zero hs.1.dq.ne' hs.2
  · exact (congrArg Prod.fst hx.1.1).trans ex
  · exact (congrArg Prod.fst hy.1).trans ey

end Mech
end OAI.MathematicalPhysics.NewtonianGravity.Three
