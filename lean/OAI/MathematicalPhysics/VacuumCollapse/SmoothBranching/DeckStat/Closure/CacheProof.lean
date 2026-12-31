module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Readback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Closure.Pool
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Building the effective setup

Finish both the `Cache` and `TwinCache` contracts.

* First, lift a tuned pool to CEFE fields and verify all the
  slab requirements, including auxiliary current conservation
  (Bianchi plus gas conservation where the scale is nonzero,
  and local vanishing for the guarded zeros).
* Verify the single-side bottom requirements. Where the scale
  is constant 1 we are in physical gauge, so we have canonical
  ADM slots. And we can identify the chamber auxiliary charge:
  it's the temporal component of (Einstein tensor minus gas),
  read in cut coordinates from the cylinder. This doesn't depend
  on normal derivatives of the choice of matching map. There's
  a subtlety because the *flowed* pool gas is not in general
  carried by that chart. But we need the gas identification
  only on the bottom, where it holds by definition of the flow!
* Thus with a single margin for both sides and all the required
  properties we get the pair of effective slabs prepared for
  welding. They also satisfy `Film`, finishing `Cache`.

The need for uniformity (smooth families and uniform margins)
involves only the effective construction. There is no need for
uniform PDE estimates for actual realizations as we would vary
the seam; `Cache` gives a range of seam offsets for which a
successful realization implies a successful draw.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Closure

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false

sb_fix_matrix

noncomputable section

section
open Model.Extensions SmoothBranching.Extensions
open scoped VRing

open _root_.Set _root_.Filter
open scoped Topology _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed
open Cartan CEFE Render.Gas Bichar

variable {n : ℕ} {ℓ δ : ℝ} {z : V 4} {m : Model} {L : Set (V 4)}
variable {v : ℝ → Model}

/-! ## Conservation of gas in metric slots -/

section
open EAlg

variable [EAlg.GeometryAPI]

lemma Model.div_stress (hn : 2 ≤ n) (h : ∀ y, Model.Regular n m y)
    (hr : Radiant n m.g m.f z) : Coord.div m.g m.stress z = 0 := by
  let G := ten ∘ m.g
  let K := ten ∘ m.stress
  have g y : mat (G y) = m.g y := mat_ten_of_isSymm (h y).sliced.isSymm
  have k y : mat (K y) = m.stress y := mat_ten_of_isSymm (isSymm_tensor ..)
  have cg : ContDiffAt ℝ 2 G z :=
    ten.contDiff.comp_contDiffAt _ (((h z).of_le hn).cdg)
  have ck : ContDiffAt ℝ 2 K z :=
    ten.contDiff.comp_contDiffAt _ (((h z).of_le hn).cd_stress)
  have zero := dvg_density cg (.of_forall (fun y => by rw [g]; exact (h y).sliced))
    (fun p hp => (hr.cd hp).of_le (by exact_mod_cast (show 1 ≤ n by omega))) hr.homo
    (by rw [show Cyl.met G = m.g from funext g]; exact fun _ hp => hr.liouville hp)
  have eq y : dualTen (density (mat (G y)) (m.f y)) = raise (G y) *ᵥ K y := by
    have hs : Sliced (m.g y) := (h y).sliced
    rw [raise_mulVec, dvol, g, k, density_eq hs, map_smul, pull, hs.isSymm.inv.eq,
      abs_of_neg (neg_pos.mp (Real.sqrt_pos.mp (volume_pos hs)))]
    rfl
  have hd : (mat (G z)).det ≠ 0 := by rw [g]; exact (h z).sliced.det_ne
  rw [funext eq, dvg_raise (cg.differentiableAt (by decide))
    (ck.differentiableAt (by decide)) hd] at zero
  have e := (smul_eq_zero.mp zero).resolve_left (dvol_pos hd).ne'
  have e' := congrArg (fun v => mat (G z) *ᵥ v) e
  rwa [Matrix.mulVec_mulVec, mat_mul_inv hd, Matrix.one_mulVec, Matrix.mulVec_zero,
    funext g, funext k] at e'

end

/-! ## Consistency identities -/

section

variable {u : V 4 → Raw} {Y : Current}

lemma E_zero (h : Exact u 0 z Y) : (unsplitAt u z 0).E = 0 := by
  change (unsplitAt u z Y).E = _
  rw [h.eqn]; rfl

lemma F_zero (h : Exact u 0 z Y) : (unsplitAt u z 0).F = 0 := by
  change (unsplitAt u z Y).F = _
  rw [h.eqn]; rfl

lemma get_zero {E : Type} [AddCommGroup E] (i j) : (0 : Two E).get i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact neg_zero

lemma F_e (h : Exact u 0 z Y) (i j) : ((unsplitAt u z 0).F.get i j).e = 0 := by
  rw [F_zero h]
  rw [get_zero]
  rfl

lemma trace_add (e) (Y Z) :
    traceSource e (Y + Z) = traceSource e Y + traceSource e Z := by vring

lemma cons_add (I A) {Y Z : V 4 → Current}
    (hY : DifferentiableAt ℝ Y z) (hZ : DifferentiableAt ℝ Z z) (c) :
    consError I A ((Y + Z) z) c (d₃ (parts (Y + Z) z)) =
      consError I A (Y z) c (d₃ (parts Y z)) +
      consError I A (Z z) 0 (d₃ (parts Z z)) := by
  rw [show parts (Y + Z) z = parts Y z + parts Z z from funext fun _ => pd_add hY hZ, Pi.add_apply]
  generalize parts Y z = a; generalize parts Z z = b
  vring

lemma cons_nil (I A) {Y : V 4 → Current} (h : Y =ᶠ[𝓝 z] 0) :
    consError I A (Y z) 0 (d₃ (parts Y z)) = 0 := by
  have e : parts Y z = 0 := funext fun i => (h.pd_eq).trans (pd_const _)
  rw [e,h.eq_of_nhds,Pi.zero_apply]
  exact show consError I A 0 0 (d₃ 0) = 0 from by vring

end

section

variable {s : Slab} [BridgeAPI] [DivAPI]
  (he : ∀ᶠ y in 𝓝 z, Exact s.u 0 y (s.Y y + s.gasY y))
  (hu : ContDiffAt ℝ 2 s.u z) (hx : ContDiffAt ℝ 1 s.X z)
  (hg : ContDiffAt ℝ 1 s.gas z)

include he hu hg hx in
lemma cons_aux (hs : Sliced (s.g z)) (hsx : (s.X z).IsSymm)
    (hd : Coord.div s.g s.gas z = 0) (hz : s.Ω z = 0 → s.X =ᶠ[𝓝 z] 0) :
    consError (s.u z).I (s.u z).A (s.Y z) (s.trace z) (d₃ (parts s.Y z)) = 0 := by
  rcases eq_or_ne (s.Ω z) 0 with ho|ho
  · rw [Slab.trace, ho, div_zero]
    refine cons_nil _ _ ((hz ho).mono fun _ e => ?_)
    rw [Slab.Y, e]
    exact current_zero _
  have ex := he.self_of_nhds
  have ce : ContDiffAt ℝ 1 s.e z := (cd_rawcof hu).of_le (by decide)
  have dx : DifferentiableAt ℝ s.Y z := (cd_current ce ex.det hx).differentiableAt one_ne_zero
  have dg : DifferentiableAt ℝ s.gasY z := (cd_current ce ex.det hg).differentiableAt one_ne_zero
  have sym y : (s.gas y).IsSymm := isSymm_tensor ..
  have trace : metricTrace (s.g z) (s.gas z) = 0 := by
    rw [metricTrace_eq _ hs.isSymm, Matrix.trace_mul_comm]
    exact trace_tensor hs _
  have zero : (s.u z).cof.det * metricTrace (s.u z).metric (s.gas z) = 0 :=
    mul_eq_zero_of_right _ trace
  have tr : traceSource (legs (s.u z).A) (s.gasY z) = 0 :=
    (traceSource_current _ ex.det).trans zero
  have gas : consError (s.u z).I (s.u z).A (s.gasY z) 0 (d₃ (parts s.gasY z)) = 0 := by
    refine (consError_current (c := 0) (hu.differentiableAt (by decide)) ex.det
      (hg.differentiableAt one_ne_zero) (.of_forall sym) (by rw [zero, mul_zero])
      (by rw [E_zero ex]; intros; rfl) (F_e ex)).trans ?_
    change Coord.div (CEFE.cap s.u).g s.gas z = 0 at hd
    rw [hd,smul_zero,zero_smul,add_zero,Matrix.mulVec_zero,Matrix.mulVec_zero]
  have both := consError_zero (s.trace z) hu (dx.add dg) ho
    (by
      rw [Pi.add_apply, Slab.Y, Slab.gasY, ← current_add]
      exact asymSource_current _ _ (hsx.add (sym _)))
    (by
      rw [Pi.add_apply, trace_add, tr, add_zero, Slab.trace]
      exact (mul_div_cancel₀ _ ho).symm)
    (he.mono fun _ h => h.eqn)
  rwa [cons_add _ _ dx dg, gas, add_zero] at both

end

/-! ## Manufacturing the CEFE lift -/

namespace Model

def frame (m : Model) := sliceCoframe ∘ m.g

def lift (m : Model) := make m.cap m.frame m.total

def slab (m : Model) (L : Set (V 4)) : Slab := ⟨m.lift, m.aux, m.f, L⟩

lemma lift_omega : (m.lift z).I.Ω = m.Ω z := make_Ω ..

lemma lift_cof (hs : Sliced (m.g z)) : (m.lift z).cof = m.frame z :=
  make_cof (m := m.frame) hs.det_sliceCoframe_pos.ne' _

lemma lift_metric (hs : Sliced (m.g z)) : (m.lift z).metric = m.g z := by
  rw [Raw.metric, lift_cof hs]
  exact hs.sliceCoframe_pull

end Model

open Model

namespace Layer

variable (h : Layer n v ℓ)
include h

lemma sliced (z) : Sliced ((v ℓ).g z) := (h.fixed z).sliced

lemma slab_g (L) : ((v ℓ).slab L).g = (v ℓ).g :=
  funext fun z => lift_metric (h.sliced z)

lemma slab_gas (L) : ((v ℓ).slab L).gas = (v ℓ).stress := by
  funext z; rw [Slab.gas, h.slab_g]; rfl

lemma framed (z) : Framed (v ℓ).g (v ℓ).frame n z :=
  Framed.slice (h.fixed z).cdg (.of_forall h.sliced)

end Layer

lemma slab_omega : (m.slab L).Ω = m.Ω := funext fun _ => lift_omega

attribute [local irreducible] SmoothBranching.pd in
lemma Joint.make {c : ℝ → Cap} {e s : ℝ → Met}
    (g : Joint (n+2) (fun l => (c l).g) ℓ z)
    (o : Joint (n+2) (fun l => (c l).Ω) ℓ z)
    (d : Joint n (fun l => (c l).d) ℓ z)
    (f : Joint (n+2) e ℓ z) (t : Joint n s ℓ z)
    (h : Framed (c ℓ).g (e ℓ) (n+2 : ℕ) z) :
    Joint n (fun l => make (c l) (e l) (s l)) ℓ z := by
  let p l := matterP (c l) (s l)
  have hk := Nat.le_add_right n 2
  have hd : ((c ℓ).g z).det ≠ 0 := by
    rw [← h.pull.self_of_nhds]
    exact det_pull_eta h.det
  have r : Joint n p ℓ z :=
    cd_adjustP (g.lower hk) hd (g.schouten hd) (o.lower hk) t
  have a : Joint n (fun l => build (c l).g (e l) (p l)) ℓ z :=
    cd_buildSlot (g.lower hk) hd (f.lower hk) h.det r ((g.christ hd).lower (Nat.le_succ _))
      (contDiffAt_pi.mpr fun j => (f.pd j).lower (Nat.le_succ _))
  have b : Joint n (fun l => buildI (c l).g (e l) (p l) (c l).Ω) ℓ z :=
    cd_buildISlot (g.lower hk) hd (f.lower hk) r (o.lower hk)
      ((g.lower hk).gradUp hd (o.lower (by omega))) (g.hessian hd o)
  refine cd_pack a ?_ b d
  rw [h.build_coframe]
  exact h.det

lemma Per.make {c : Cap} {e s : Met} (g : Per c.g) (o : Per c.Ω)
    (d : Per c.d) (f : Per e) (t : Per s) : Per (make c e s) := by
  have p : Per (matterP c s) :=
    .mk fun _ _ _ => by rw [matterP, g.add, o.add, t.add, g.schouten.add]; rfl
  have a : Per (build c.g e (matterP c s)) :=
    .mk fun _ _ _ => by simp_rw [build, g.add, f.add, p.add, g.christ.add, (f.pd _).add]
  have b : Per (buildI c.g e (matterP c s) c.Ω) :=
    .mk fun _ _ _ => by
      simp_rw [buildI, g.add, f.add, p.add, o.add, (g.gradUp o).add, (g.hessian o).add]
  exact .mk fun _ _ _ => by rw [CEFE.make, a.add, b.add, d.add]; rfl

lemma Per.lift (h : Per m) : Per m.lift :=
  Per.make (c := m.cap) h.metric h.omega h.divided (h.metric.comp _) h.total

lemma Layer.lift_lam [BridgeAPI] (h : Layer n v ℓ) (hn : 1 ≤ n) (z i) :
    (((v ℓ).lift z).A i).lam = 0 := by
  have conn : ((v ℓ).lift z).conn =
      build (v ℓ).g (v ℓ).frame (matterP (v ℓ).cap (v ℓ).total) z :=
    make_conn ((h.framed z).of_le (by exact_mod_cast hn)) _
  have he : Cartan.e ((v ℓ).lift z).conn = frameMid ((v ℓ).frame z) := by
    rw [conn, (h.framed z).build_e]
  have hh := congrFun (congrFun he i) 1
  simp [Cartan.e, Cartan.X, frameMid] at hh
  exact neg_eq_zero.mp hh

lemma Model.physEq (ho : m.Ω z ≠ 0) : PhysEq m.cap 0 z (m.total z) :=
  ⟨ho, ite_eq_right ho, by rw [mul_zero, zero_smul, zero_add]; exact m.einstein ho⟩

namespace Smooth

variable (h : Layer (n+2) v ℓ) (hs : Smooth n v ℓ z)
include h hs

lemma jointTotal : Joint n (fun l => (v l).total) ℓ z :=
  hs.aux.add (((h.reg z).of_le (Nat.le_add_right ..)).cd_stress)

lemma jointLift : Joint n (fun l => (v l).lift) ℓ z :=
  Joint.make (c := fun l => (v l).cap) (h.reg z).cdg (h.reg z).cdo hs.divided
    ((h.sliced z).contDiffAt_sliceCoframe.sb_chain _ (h.reg z).cdg)
    (hs.jointTotal h) (h.framed z)

lemma exact_lift [BridgeAPI] (hn : 2 ≤ n) (L) :
    Exact (v ℓ).lift 0 z (((v ℓ).slab L).Y z + ((v ℓ).slab L).gasY z) := by
  have hb : IsOpen (v ℓ).bulk :=
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun z => (h.fixed z).cdo.continuousAt)
      continuous_const
  have hc : z ∈ physEqClosure (v ℓ).cap 0 (v ℓ).total :=
    closure_mono (interior_maximal (fun _ => physEq) hb) hs.closure
  have h2 : 2 ≤ (n : ℕ∞ω) := by exact_mod_cast hn
  have h4 : 4 ≤ ((n+2:ℕ) : ℕ∞ω) := by exact_mod_cast (show 4 ≤ n+2 by omega)
  rw [Slab.Y, Slab.gasY, h.slab_gas, ← current_add,
    show ((v ℓ).slab L).e z = _ from lift_cof (h.sliced z)]
  exact (make_exact (c := (v ℓ).cap) ((h.framed z).of_le h4)
    ((h.fixed z).cdo.of_le h4) (hs.divided.fixed.of_le h2)
    ((hs.jointTotal h).fixed.of_le h2) hc).2

end Smooth

lemma Layer.symm [CurvatureAPI] (h : Layer n v ℓ) (hn : 2 ≤ n) (z) :
    ((v ℓ).aux z).IsSymm := by
  unfold Model.aux
  split
  · exact Matrix.isSymm_zero
  · rename_i ho
    have hm := (Regular.phys_metric (.of_forall h.fixed) ho).of_le
      (show 2 ≤ (n : ℕ∞ω) by exact_mod_cast hn)
    have he : (Coord.einstein (v ℓ).physical z).IsSymm :=
      hm.isSymm_ricci.sub (hm.isSymm.smul _)
    exact (he.smul _).sub (isSymm_tensor ..)

lemma lift_spin [BridgeAPI] {s : Slab}
    (h : Exact s.u 0 z (s.Y z + s.gasY z)) (hd : DifferentiableAt ℝ s.u z)
    (hl : ∀ i, ((s.u z).A i).lam = 0) (i j) :
    pd i (fun x => (s.e x).col j) z + ((s.u z).A i).γ.act ((s.e z).col j) =
      s.e z *ᵥ (fun k => Coord.christ s.g z k i j) := by
  have hh := spin_torsion hd h.det (F_e h) i j
  rw [show (fun a => ((s.u z).A a).lam) = 0 from funext hl] at hh
  dsimp only at hh
  rw [Pi.zero_apply, zero_smul, Matrix.mulVec_zero, Matrix.mulVec_zero,
    smul_zero, add_zero, sub_zero] at hh
  exact hh

/-! ## Slab requirements -/

namespace Tuned

variable (h : Tuned n v L (2*δ) ℓ)
include h

lemma layer : Layer (n+2) v ℓ := h.layers.self_of_nhds

lemma gasJoint (z) : Joint n (fun l => ((v l).slab L).gas) ℓ z := by
  have c : Joint n (fun l => (v l).stress) ℓ z :=
    ((h.layer.reg z).of_le (Nat.le_add_right ..)).cd_stress
  exact c.congr_of_eventuallyEq ((continuousAt_fst.eventually h.layers).mono fun q hl => by
    exact (congrFun (hl.slab_gas L) q.2 : ((v q.1).slab L).gas q.2 = _))

variable (hd : 0 < δ)
include hd

omit h in
lemma room : δ < 2*δ := by linarith

omit h in
lemma more : Slab.margin δ ⊆ Slab.margin (2*δ) := Slab.margin_mono (room hd).le

lemma clear (hz : z ∈ Slab.margin δ) (ho : (v ℓ).Ω z = 0) :
    (v ℓ).aux =ᶠ[𝓝 z] 0 := by
  have c : ContinuousAt (v ℓ).Ω z := (h.layer.fixed z).cdo.continuousAt
  filter_upwards [Slab.margin_mem_nhds (room hd) hz, c.abs.eventually
    (ge_mem_nhds (show |(v ℓ).Ω z| < 2*δ by rw [ho,abs_zero]; exact hd.trans (room hd)))]
    with y hy hle using (h.low hy hle).1

variable [BridgeAPI] [DivAPI] [CurvatureAPI] [EAlg.GeometryAPI]
  (hn : 2 ≤ n)
include hn

lemma solves (hz : z ∈ Slab.margin δ) : ((v ℓ).slab L).Solves n z := by
  let s := (v ℓ).slab L
  have hs := h.smooth (more hd hz)
  have l := h.layer
  have he : ∀ᶠ y in 𝓝 z, Exact s.u 0 y (s.Y y + s.gasY y) :=
    hs.mono fun _ hh => hh.exact_lift l hn L
  have ex := he.self_of_nhds
  have lam := l.lift_lam (by omega) z
  have hg : Sliced (s.g z) := by rw [l.slab_g]; exact l.sliced _
  have hx := l.symm (by omega) z
  have sm := hs.self_of_nhds
  have u := (sm.jointLift l).fixed
  have g := (h.gasJoint z).fixed
  have h2 : 2 ≤ (n : ℕ∞ω) := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℕ∞ω) := le_trans (by decide) h2
  refine ⟨u, sm.aux.fixed, g, hg, ?_, lam, lift_spin ex
      (u.differentiableAt (by simp; omega)) lam, hx, ?_, ex, ?_, ?_⟩
  · rw [l.slab_g]; exact lift_cof (l.sliced _)
  · rw [l.slab_g]; exact h.radiant _
  · apply (dense_iff (u.of_le h1) ex.det (he.mono fun _ => E_zero)).mp
    simp_rw [lift_omega]; exact sm.closure
  · refine cons_aux he (u.of_le h2) (sm.aux.fixed.of_le h1) (g.of_le h1) hg hx ?_ ?_
    · rw [l.slab_gas, l.slab_g]
      exact div_stress hn (fun y => (l.fixed y).of_le (Nat.le_add_right ..)) (h.radiant _)
    · rw [slab_omega]; exact h.clear hd hz

lemma good : ((v ℓ).slab L).Good n δ := by
  have p : Per (v ℓ) := h.layer.per
  refine ⟨hd, p.lift.slab, p.aux.slab, p.gas.slab, h.solves hd hn, ?_, h.compact, h.sub,
    ?_, h.safe, ?_⟩
  · intro z hz ho
    rw [slab_omega] at ho
    exact (h.low (more hd hz) (ho.trans (room hd).le)).1
  · intro z g hz ht _ he
    rw [h.layer.slab_g, dist_comm] at he
    exact h.step g hz ht (he.trans (room hd)).le
  · intro t x ht ho
    rw [slab_omega] at ho
    have hz : tx t x ∈ Slab.slab := ht
    obtain ⟨k,hk⟩ := (h.low (Slab.slab_subset_margin (by positivity) hz)
      (ho.trans (room hd).le)).2 hz
    exact ⟨k,(PDE.tx_add_latt t x k).symm ▸ hk⟩

omit h in
lemma family (hf : ∀ ⦃l⦄, |l| ≤ δ → Tuned n v L (2*δ) l) :
    Slab.Family (fun l => (v l).slab L) n δ where
  pos := hd
  good hl := (hf hl).good hd hn
  cd hl hz := ((hf hl).smooth (more hd hz)).self_of_nhds.jointLift (hf hl).layer
  cdX hl hz := ((hf hl).smooth (more hd hz)).self_of_nhds.aux
  cdGas hl _ := (hf hl).gasJoint _
  cdF {l z p} hl _ hp :=
    ((((hf hl).layer.reg z).of_le (Nat.le_add_right ..)).cdf hp).sb_chain _
      ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)

end Tuned

/-! ## Temporal charge across a horizontal change of chart -/

section

variable {A B G : Mat 4 4}

lemma coframe_horizontal (h : SliceJac A (1 : Mat 3 3))
    (hg : Sliced G) (hd : A.det ≠ 0) (ht : 0 < A 0 0) :
    sliceCoframe (pull G A) = sliceCoframe G * A := by
  have hs := h.sliced hg hd
  have sp (i) (j : Fin 3) :
      sliceCoframe (pull G A) i j.succ = (sliceCoframe G * A) i j.succ := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [h.zero_succ, h.succ_succ, Matrix.one_apply, mul_zero, zero_add,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (sliceCoframe _).col _ _ = (sliceCoframe _).col _ _
    rw [sliceCoframe_spatial, sliceCoframe_spatial, h.sliceMetric_pull, pull_one]
  have normal : sliceCoframe (pull G A) *ᵥ sliceNormal (pull G A) =
      (sliceCoframe G * A) *ᵥ sliceNormal (pull G A) := by
    rw [hs.sliceCoframe_normal, ← Matrix.mulVec_mulVec,
      h.sliceNormal_pull hg hd ht, hg.sliceCoframe_normal]
  ext i j
  refine Fin.cases ?_ (sp i) j
  have hz := congrFun normal i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sp, add_left_inj] at hz
  exact mul_right_cancel₀ hs.sliceNormal_time.2.ne' hz

lemma horizontal_charge (h : SliceJac A (1 : Mat 3 3))
    (hg : Sliced G) (hd : A.det ≠ 0) (ht : 0 < A 0 0) :
    current (sliceCoframe (pull G A)) (pull B A) 0 = current (sliceCoframe G) B 0 := by
  have adj (j) : A.adjugate 0 j = (1 : Mat 4 4) 0 j := by
    have e := Matrix.ext_iff.mpr (Matrix.mul_adjugate A) 0 j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul, h.det,
      Matrix.det_one, mul_one] at e
    simp only [h.zero_succ, zero_mul, Finset.sum_const_zero, add_zero] at e
    exact mul_left_cancel₀ ht.ne' e
  rw [coframe_horizontal h hg hd ht, current_pull _ _ hd, pull₃, CEFE.push, sum4_eq]
  simp [adj, Matrix.one_apply]

end

variable {x : V 3}

lemma charge_eq {G g g' : Met} {φ ψ : V 4 → V 4} {σ : ℝ}
    (h : Agrees G φ ψ σ σ g g' x) (s : Met) :
    current (sliceCoframe (g (tx 0 x))) (Coord.pullback φ s (tx 0 x)) 0 =
      current (sliceCoframe (g' (tx 0 x))) (Coord.pullback ψ s (tx 0 x)) 0 := by
  have ht := h.sliceJac.oriented h.transfer
  rw [h.left.transfer.sign, one_mul] at ht
  rw [← h.pull_eq, Coord.pullback, h.eq, ← h.mul_bridge, pull_mul]
  exact horizontal_charge h.sliceJac h.transfer.ambient h.transfer.det ht

/-! ## Unit bottom and canonical spatial slots -/

lemma Model.lift_n (h : ∀ᶠ y in 𝓝 z, m.Ω y = 1) : (m.lift z).I.n = 0 := by
  have g : Coord.gradUp m.cap.g m.cap.Ω z = 0 := by
    rw [Coord.gradUp, show (fun j => pd j m.cap.Ω z) = 0 from funext fun j =>
      (Filter.EventuallyEq.pd_eq (g := fun _ => 1) h).trans (pd_const _), Matrix.mulVec_zero]
  rw [← middle_tx (m.lift z).I.Ω (m.lift z).I.s (m.lift z).I.n]
  change middle (m.lift z).I.vec = _
  rw [Model.lift, make_I, buildI, buildISlot, g, evalOne_zero, add_zero,
    middle_add, middle_smul, middle_smul, middle_Y₀, middle_X, smul_zero, smul_zero, add_zero]

lemma unit_tr (I : Tcr) (ho : I.Ω = 1) (hn : I.n = 0) (hd : I.dot I = 0) : I = (1,0,0) := by
  rw [Tcr.dot, ho, hn, show mdot 0 0 = 0 from by vring] at hd
  have : I.s = 0 := by linarith
  exact Prod.ext ho (Prod.ext hn this)

lemma canonical {s : Slab} (h : s.Solves n z) :
    CanonicalSp (s.u z).spatial where
  spacelike := TimeFrame.spacelike (by
    change TimeFrame (s.e z); rw [h.cof]; exact timeFrame_sliceCoframe h.sliced)
  leg := by
    funext j
    rw [spatial_gram]
    change (s.e z).col j.succ = _
    rw [h.cof, sliceCoframe_spatial]; rfl
  lam _ := h.scale _

lemma slice_germ [SecondAPI] {g g' : Met} (e : g =ᶠ[𝓝 (tx 0 x)] g') :
    Coord.sliceData g 0 =ᶠ[𝓝 x] Coord.sliceData g' 0 :=
  ((continuousAt_const.tx continuousAt_id).eventually e.eventually_nhds).mono
    fun _ => Coord.sliceData_congr

lemma old_adm [SecondAPI] [InitialAPI] {s : Slab} (h : s.Good n δ) (hn : 2 ≤ n)
    (hi : ∀ᶠ z in 𝓝 (tx 0 x), (s.u z).I = ((1,0,0) : Tcr)) :
    s.old x = adm 0 s.data x := by
  have sol y := h.solves (Slab.slab_subset_margin h.pos.le
    (show tx 0 y ∈ Slab.slab from ⟨le_rfl,zero_le_one⟩))
  have frame : TimeFrame (s.e (tx 0 x)) := by
    rw [(sol x).cof]
    exact timeFrame_sliceCoframe (sol x).sliced
  have cut : PhysicalCut s.u 0 0 x :=
    ⟨(sol x).cd.of_le (by exact_mod_cast hn), frame, by rw [hi.self_of_nhds]; exact one_ne_zero,
      .of_forall fun y => ⟨_,(sol y).field⟩⟩
  have g : (CEFE.cap s.u).physical =ᶠ[𝓝 (tx 0 x)] s.g := by
    filter_upwards [hi] with z hz
    have o : (CEFE.cap s.u).Ω z = 1 := congrArg Tcr.Ω hz
    rw [Cap.physical,o, inv_one, one_pow, one_smul]; rfl
  refine (cut.eq_adm_of (.of_forall fun y => canonical (sol y)) ?_).trans
    (adm_congr (slice_germ g) _)
  filter_upwards [(continuousAt_const.tx continuousAt_id).eventually hi] with y hy
  dsimp only [id] at hy
  rw [hy]; exact ⟨rfl,rfl⟩

/-! ## Relation to the draft -/

/-- At one offset: from slab to original (pre-flow) pool model. -/
structure Reads (s : Slab) (m : Model) : Prop where
  sliced (z : V 4) : Sliced (m.g z)
  eq : s = (flow m).slab s.guard

namespace Reads

variable {s : Slab} (h : Reads s m)
include h

lemma metric : s.g = m.g := by
  rw [h.eq]
  exact funext fun z => lift_metric (m := flow m) (h.sliced z)

lemma omega : s.Ω = m.Ω := by rw [h.eq, slab_omega]; rfl

lemma gas (x) : s.f (tx 0 x) = m.f (tx 0 x) := by rw [h.eq]; exact flow_bottom ..

lemma unit (good : s.Good n δ) (ho : ∀ᶠ z in 𝓝 (tx 0 x), m.Ω z = 1) :
    ∀ᶠ z in 𝓝 (tx 0 x), (s.u z).I = ((1,0,0) : Tcr) ∧
      Coord.einstein s.g z = s.X z + s.gas z := by

  have hz : tx 0 x ∈ Slab.margin 0 := by rw [Slab.margin_zero]; exact ⟨le_rfl,zero_le_one⟩
  filter_upwards [Slab.margin_mem_nhds good.pos hz, ho.eventually_nhds] with z hz ho
  have hi : (flow m).Ω z = 1 := ho.self_of_nhds
  constructor
  · refine unit_tr _ ?_ ?_ (good.solves hz).field.normEq
    · exact show s.Ω z = 1 from (congrFun h.omega z).trans hi
    · rw [h.eq]; exact lift_n (m := flow m) ho
  · have e := (flow m).einstein (hi.trans_ne one_ne_zero)
    rw [hi, one_pow, one_smul, Coord.einstein_congr
      (Model.phys_eq (m := flow m) ho)] at e
    rw [Slab.gas, h.metric, h.eq]
    exact e

variable {g : Met} {b : Glow} {φ : V 4 → V 4} {σ : ℝ}

/-- If the pre-flow pool model matches the cylinder, compute the
slab auxiliary at the bottom. No transport of pre-flow brightness
through the future hole is required. -/
lemma aux [CurvatureAPI] (good : s.Good n δ)
    (hm : Match m φ σ (cylinder g b) (tx 0 x))
    (reg : ∀ᶠ y in 𝓝 (φ (tx 0 x)), Regular 2 (cylinder g b) y) :
    s.X (tx 0 x) = Coord.pullback φ (cylDefect g b) (tx 0 x) := by
  have one := (h.unit good (hm.maps.mono fun _ hh => hh.omega)).self_of_nhds.2
  rw [Slab.gas, h.gas, h.metric] at one
  have gas : pull (tensor (g _) (b _)) _ =
      tensor (m.g (tx 0 x)) (m.f (tx 0 x)) :=
    reg.self_of_nhds.tensor_pull hm.here
  rw [Coord.pullback, cylDefect, sub_pull, gas, eq_sub_iff_add_eq, ← one,
    Coord.einstein_congr hm.enters.eq,
    einstein_pullback (Regular.metric reg) hm.cd hm.enters.det]
  rfl

end Reads

/-- Identification with world model at one offset. -/
structure Link (s : Slab) (P : Plan) (sh : Side → Side) (ℓ : ℝ) (i : Side) (zone : Set (V 4))
    (U : Ruler) (a : Model) : Prop where
  width : U.W = P.W
  model : ∃ m, Reads s m ∧ ∀ ⦃z⦄, Center z → Match m U.world 1 a z
  covers {z : V 4} : z ∈ P.K (sh i) → U.scale z ∈ s.guard
  foot {x : V 3} : tx 0 x ∈ s.guard →
    ‖x‖ ≤ 0.6 ∧ (P.ρ x ≤ 4 * P.D → P.cut ℓ i (tx 0 x) ∈ interior zone)

variable {sh : Side → Side}
variable {s : Slab} {P : Plan} {i : Side} {zone : Set (V 4)} {g : Met} {b : Glow}
variable {U : Ruler} {w : ℝ → Model} {a : Model}

namespace Link

variable (h : Link s P sh ℓ i zone U a)
include h

lemma world_tx (x) : U.world (tx 0 x) = tx 0 (P.W • x) := by simp [h.width]

lemma metric (hz : Center z) : s.g =ᶠ[𝓝 z] Coord.pullback U.world a.g := by
  obtain ⟨_,r,b⟩ := h.model
  rw [r.metric]
  exact (b hz).enters.eq

lemma omega (hz : Center z) : s.Ω z = a.Ω (U.world z) := by
  obtain ⟨_,r,b⟩ := h.model
  rw [r.omega]
  exact (b hz).here.omega

lemma view (hz : Center (U.scale z)) :
    U.view s z = a.g z ∧ s.Ω (U.scale z) = a.Ω z := by
  rw [Ruler.view, Coord.pullback, (h.metric hz).eq_of_nhds, Coord.pullback, h.omega hz,
    ← tensor_eq, tensor_pull, U.world_scale]
  exact ⟨rfl,rfl⟩

lemma gas (hx : Center (tx 0 x)) (p) :
    s.f (tx 0 x) p = a.f (tx 0 (P.W • x)) (P.W⁻¹ • p) := by
  obtain ⟨_,r,b⟩ := h.model
  rw [r.gas, (b hx).gas_eq, h.world_tx, Ruler.world, Resize.cross U.t_pos.ne' U.w_pos.ne',
    one_smul, h.width]

lemma data [SecondAPI] (hr : ∀ z, Regular 1 a z)
    (hx : Center (tx 0 x)) :
    s.data x = (Coord.sliceData a.g 0).pullback (fun y => P.W • y) x := by
  rw [Slab.data, Coord.sliceData_congr (h.metric hx), ← h.width]
  exact Resize.sliceData U.t_pos U.w_pos.ne' (Regular.metric (.of_forall hr)) (hr _).sliced

end Link

lemma center (hr : P.Kit sh n zone g b) (hx : P.ρ x ≤ P.R) : Center (tx 0 x) := by
  rw [Center,sp_tx]
  exact (P.tiny hr.R_pos hx).trans (by norm_num)

lemma k_mem (hr : P.Kit sh n zone g b) (i : Side) (hx : rad x ∈ Icc P.D P.R) :
    tx 0 x ∈ P.K (sh i) := (P.tx_mem_K).mpr
  ⟨hx.2.trans (by linarith only [hr.R_pos]), fun _ => hr.a_lt.le.trans hx.1⟩

lemma Sheet.of_le (h : Sheet P sh i g b n w ℓ) {k} (hk : k ≤ n) :
    Sheet P sh i g b k w ℓ :=
  {h with reg := fun z => (h.reg z).of_le hk}

namespace Link

variable (h : Link s P sh ℓ i zone U (w ℓ)) (good : s.Good n δ)
  (hr : P.Kit sh n zone g b) (sheet : Sheet P sh i g b n w ℓ)
include h hr

lemma guard (hx : P.ρ x ∈ Icc P.D P.R) : tx 0 x ∈ s.guard := by
  rw [← U.scale_world (tx 0 x), h.world_tx]
  exact h.covers (k_mem hr i hx)

include good sheet

lemma unit (hx : P.ρ x ≤ P.R) :
    ∀ᶠ z in 𝓝 (tx 0 x), (s.u z).I = ((1,0,0) : Tcr) ∧
      Coord.einstein s.g z = s.X z + s.gas z := by
  obtain ⟨m,r,b⟩ := h.model
  refine r.unit good ?_
  have one := sheet.one (y := P.W • x) hx
  rw [← h.world_tx] at one
  filter_upwards [(b (center hr hx)).maps, (U.world.continuous.tendsto _).eventually one]
    with _ hm ho using hm.omega.trans ho

variable [SecondAPI] [CurvatureAPI]
  (hu : Plan.Under n zone g b) (hc : P.Clean n ℓ g) (hn : 2 ≤ n)
include hu hc hn

lemma chamber (hx : P.ρ x ≤ 4*P.D) :
    s.data x = P.cutData ℓ i g x ∧
    s.f (tx 0 x) = (fun p => b (P.cut ℓ i (tx 0 x)) (P.cutCross ℓ i g (tx 0 x) p)) ∧
    s.baseMom x = P.cutCharge ℓ i g (cylDefect g b) x := by
  obtain ⟨m,r,bx⟩ := h.model
  obtain ⟨φ,p⟩ := sheet.chamber hx
  let ψ := φ ∘ U.world
  have cx := center hr (hx.trans (by linarith only [hr.D_pos,hr.D_lt]))
  have hm : Match m ψ i.sign (cylinder g b) (tx 0 x) := by
    rw [← mul_one i.sign]
    exact Match.comp (by rw [h.world_tx]; exact p.toMatch) (bx cx)
  have e : Agrees g ψ (P.cut ℓ i) i.sign i.sign m.g (P.cutMetric ℓ i g) x := by
    refine ⟨hm.enters, hc.cut_enters i x, ?_⟩
    have c : ContinuousAt (fun y => P.W • y) x := (continuousAt_const (y := P.W)).smul continuousAt_id
    filter_upwards [c.eventually p.slice] with y ey
    simp only [Function.comp_apply, ψ, h.world_tx, P.cut_tx]; exact ey
  have ne : ψ (tx 0 x) ≠ 0 := e.eq.trans_ne (P.cut_ne hc.good i x)
  have sm := good.solves (Slab.slab_subset_margin good.pos.le
    (show tx 0 x ∈ Slab.slab from ⟨le_rfl,zero_le_one⟩))
  have xa := r.aux good hm ((eventually_ne_nhds ne).mono
    fun _ h => (cylinder_regular hu h).of_le hn)
  refine ⟨?_, funext fun ξ => ?_, ?_⟩
  · rw [Slab.data, r.metric]
    exact e.data ((hu.metric ne).of_le (by exact_mod_cast (show 1 ≤ n by omega))) rfl
  · rw [r.gas, hm.gas_eq, e.eq, e.cross_eq, i.sign_sq, one_smul]; rfl
  · rw [Slab.baseMom,Slab.Y,sm.cof,r.metric,xa]
    exact charge_eq e _

lemma base [InitialAPI] : Base s P ℓ i zone g b where
  one := h.unit good hr sheet
  canonical hx := old_adm good hn ((h.unit good hr sheet hx).mono fun _ => And.left)
  dark hx hs := by
    funext p
    rw [h.gas (by rw [Center,sp_tx]; exact hs.trans_lt (by norm_num)), sheet.dark hx]
    rfl
  gap hx := good.safe (h.guard hr hx)
  chamber := h.chamber good hr sheet hu hc hn
  outer hx := (h.foot (h.guard hr
    ⟨hx.1,hx.2.trans (by linarith only [hr.D_pos,hr.D_lt])⟩)).2 hx.2
  foot := h.foot

end Link

/-! ## One side at a time -/

lemma offset {p : ℝ → ℝ → Prop} (h : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,0), p q.1 q.2) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ ⦃ℓ⦄, |ℓ| ≤ δ → p δ ℓ := by
  obtain ⟨ε,hε,hp⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε), self_mem_nhdsWithin]
    with δ hd hpos ℓ hl
  have dist : dist (δ,ℓ) (0,0) < ε := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hpos]
    exact ⟨hd,hl.trans_lt hd⟩
  exact hp dist

lemma small {p : ℝ → Prop} (h : ∀ᶠ ℓ in 𝓝 0, p ℓ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ ⦃ℓ⦄, |ℓ| ≤ δ → p ℓ :=
  offset (continuousAt_snd.eventually h)

variable {W : Side → ℝ → Model} {root : ℝ × V 3 × V 3 → ℝ}

lemma Draft.collared (d : Draft P sh g b n W root) (i : Side) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z ∈ P.K (sh i), ∀ᶠ y in 𝓝 z,
      ∀ ⦃ℓ⦄, |ℓ| ≤ δ → Carries P i (W i ℓ) ℓ y := by
  let S := {q : ℝ × V 4 | Carries P i (W i q.1) q.1 q.2}
  have h : {0} ×ˢ P.K (sh i) ⊆ interior S := by
    rintro ⟨_,z⟩ ⟨e,hz⟩
    simp at e
    subst e
    exact mem_interior_iff_mem_nhds.mpr (d.quiet i hz)
  obtain ⟨a,c,ha,hc,h0,hk,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (P.compact_K (sh i)) isOpen_interior h
  filter_upwards [small (ha.eventually_mem (h0 rfl))] with δ hd z hz
  filter_upwards [hc.eventually_mem (hk hz)] with y hy ℓ hl
  exact show (ℓ,y) ∈ S from interior_subset (hsub (show (ℓ,y) ∈ a ×ˢ c from ⟨hd hl,hy⟩))

lemma Origin.link (o : Origin P sh i zone w U v L) (p : Pool n v L) :
    ∀ᶠ ℓ in 𝓝 0, Link ((flow (v ℓ)).slab L) P sh ℓ i zone U (w ℓ) := by
  filter_upwards [o.box,o.visits,p.layers] with ℓ box visits layer
  refine ⟨o.width,⟨v ℓ, ⟨layer.sliced,rfl⟩, box⟩,
    fun hz => (o.covers hz).self_of_nhds (P.time_mem hz).1, ?_⟩
  intro x hx
  exact ⟨by simpa using (o.center hx).le, visits hx⟩

structure Batch (P : Plan) (sh : Side → Side) (i : Side) (zone : Set (V 4)) (n : ℕ)
    (w : ℝ → Model) (δ : ℝ) (s : ℝ → Slab) (U : Ruler) : Prop where
  fam : Slab.Family s n δ
  film : Film P sh i s U δ
  link {l : ℝ} : |l| ≤ δ → Link (s l) P sh l i zone U (w l)

lemma batch [CurvatureAPI] [EAlg.GeometryAPI] [BridgeAPI] [DivAPI]
    (hr : P.Kit sh (n+3) zone g b) (d : Draft P sh g b (n+3) W root) (hn : 2 ≤ n)
    (i : Side) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ s U, Batch P sh i zone n (W i) δ s U := by
  obtain ⟨U,v,L,p,o⟩ := pool hr d (by omega) i
  let v' l := flow (v l)
  have tune : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,0), Tuned n v' L (2*q.1) q.2 := by
    have c : Continuous (fun q : ℝ × ℝ => (2*q.1, q.2)) :=
      (continuous_const.mul continuous_fst).prodMk continuous_snd
    exact (c.tendsto (0,0)).eventually (by simpa using (p.flowing (by omega)).tune)
  filter_upwards [self_mem_nhdsWithin, small (o.link p), d.collared i,
    offset (p := fun δ ℓ => Tuned n v' L (2*δ) ℓ) tune] with δ hd links coll tuned
  refine ⟨fun l => (v' l).slab L,U, Tuned.family hd hn tuned, ⟨o.width, ?_⟩, fun hl => links hl⟩
  intro z hz
  have sz := o.center ((o.covers hz).self_of_nhds hz.1)
  filter_upwards [coll z hz,o.covers hz,
    (U.scale.continuous.tendsto z).eventually (near_center (sz.trans (by norm_num)))]
    with y carry cov center ℓ hl
  have e := (links hl).view center
  refine ⟨cov, (carry hl).omega.symm.trans e.2.symm, fun case => ?_⟩
  have g := congrArg State.g ((carry hl).agrees (case.imp_right Or.inr))
  exact g.symm.trans e.1.symm

/-! ## Assembly -/

def scaledRoot (P : Plan) (root : ℝ × V 3 × V 3 → ℝ) (q : ℝ × V 3 × V 3) :=
  root (q.1, P.W • q.2.1, P.W⁻¹ • q.2.2)

def pairSetup (P : Plan) (root : ℝ × V 3 × V 3 → ℝ)
    (s : Side → ℝ → Slab) (l : ℝ) : Setup :=
  ⟨fun i => s i l, fun x p => scaledRoot P root (l,x,p)⟩

def BrightDisk (P : Plan) (w : ℝ → Model) (δ : ℝ) :=
  ∃ x p, P.ρ x ∈ Ioo (3*P.D) (3.5*P.D) ∧
    ∀ ⦃l⦄, |l| ≤ δ → 0 < (w l).f (tx 0 (P.W • x)) (P.W⁻¹ • p)

lemma bright_disk (hr : P.Kit sh n zone g b) (d : Draft P sh g b n W root) :
    ∀ᶠ δ in 𝓝[>] 0, BrightDisk P (W .past) δ := by
  obtain ⟨y,p,hy,hb⟩ := hr.bright
  have hz := k_mem hr .past (x := y)
    ⟨by linarith only [hr.D_pos,hy.1], by linarith only [hr.D_pos,hy.2,hr.D_lt]⟩
  have eq : W .past 0 (tx 0 y) = quiet P .past (tx 0 y) :=
    (d.quiet _ hz).self_of_nhds.agrees (.inl rfl)
  have pos : 0 < (W .past 0).f (tx 0 y) p := by
    rw [Model.f,eq]; exact hb
  have h := (d.sheet .past).self_of_nhds.reg (tx 0 y)
  have hp : p ≠ 0 := by
    rintro rfl
    exact pos.ne' h.zero
  have c : ContinuousAt (fun l => (W .past l).f (tx 0 y) p) 0 :=
    (h.cdf hp).continuousAt.comp_of_eq
      ((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const) rfl
  filter_upwards [small (c.eventually (lt_mem_nhds pos))] with δ hd
  refine ⟨P.W⁻¹ • y, P.W • p, ?_, fun l hl => ?_⟩
  · rwa [Plan.ρ, smul_inv_smul₀ hr.W_pos.ne']
  · rw [smul_inv_smul₀ hr.W_pos.ne', inv_smul_smul₀ hr.W_pos.ne']
    exact hd hl

section

variable {s : Side → ℝ → Slab} {U : Side → Ruler}
  (hn : 2 ≤ n)
  (hr : P.Kit sh n zone g b)
  (batch : ∀ i, Batch P sh i zone n (W i) δ (s i) (U i))
  (hl : |ℓ| ≤ δ)
include hr batch hl

lemma rooted {k} (hb : Rooted P k (W .past ℓ) root ℓ) (hk : n ≤ k)
    {p} (hx : P.ρ x ∈ Icc (2*P.D) (P.R/3)) (hp : p ≠ 0) :
    ContDiffAt ℝ n (scaledRoot P root) (ℓ,x,p) ∧
      (s .past ℓ).f (tx 0 x) p = scaledRoot P root (ℓ,x,p) ^ 2 := by
  obtain ⟨hc,e⟩ := hb hx (smul_ne_zero (inv_ne_zero hr.W_pos.ne') hp)
  rw [((batch _).link hl).gas (center hr (hx.2.trans (by linarith only [hr.R_pos])))]
  refine ⟨(hc.of_le (by exact_mod_cast hk)).sb_chain _
    (contDiffAt_fst.prodMk (((contDiffAt_const (c := P.W)).smul contDiffAt_snd.fst).prodMk
      ((contDiffAt_const (c := P.W⁻¹)).smul contDiffAt_snd.snd))), e⟩

include hn

lemma common [SecondAPI] (sheets : ∀ i, Sheet P sh i g b n (W i) ℓ)
    (same : SameLeg P (W .past ℓ) (W .future ℓ))
    (hx : P.ρ x ∈ Icc P.D P.R) :
    (s .future ℓ).data x = (s .past ℓ).data.flipK x ∧
    ∀ p, (s .future ℓ).f (tx 0 x) p = (s .past ℓ).f (tx 0 x) (-p) := by
  have c := center hr hx.2
  have d i := ((batch i).link hl).data
    (fun z => ((sheets i).reg z).fixed.of_le (by omega)) c
  obtain ⟨e,k⟩ := same hx
  constructor
  · simp only [Data.flipK, Data.h, Data.k, d, Data.pullback, Coord.pullback, e, neg_pull]
  · intro p
    rw [((batch .future).link hl).gas c, ((batch .past).link hl).gas c, smul_neg]
    exact k _

end

lemma all_sides {X : Type*} {l : Filter X} {p : Side → X → Prop}
    (h : ∀ i, ∀ᶠ x in l, p i x) : ∀ᶠ x in l, ∀ i, p i x := by
  filter_upwards [h .past,h .future] with _ _ _ i
  cases i <;> assumption

variable [CurvatureAPI] [SecondAPI] [EAlg.GeometryAPI] [BridgeAPI] [DivAPI] [InitialAPI]

lemma assembly (hr : P.Kit sh (n+3) zone g b) (hu : Plan.Under n zone g b)
    (d : Draft P sh g b (n+3) W root) (hn : 2 ≤ n) :
    ∃ δ F, Setup.Family F n P δ zone g b ∧
      ∀ i, ∃ U, Film P sh i (fun l => (F l).slab i) U δ := by
  have r := hr.of_le (Nat.le_add_right ..)
  have chooseδ := (all_sides (batch hr d hn)).and
    ((small (Offset.clean (r.clean hu))).and
      ((small (all_sides d.sheet)).and
        ((small d.same).and ((small d.rooted).and (bright_disk hr d)))))
  obtain ⟨δ,bs,clean,sheets,same,roots,bright⟩ := chooseδ.exists
  choose s U bch using bs
  have le := Nat.le_add_right n 3
  refine ⟨δ,pairSetup P root s, ⟨(bch .past).fam.pos, ?_, fun i => (bch i).fam,
    fun hl hx hp => (rooted r bch hl (roots hl) le hx hp).1, ?_⟩,
    fun i => ⟨_,(bch i).film⟩⟩
  · intro ℓ hl
    have sht i := (sheets hl i).of_le le
    have gd i := (bch i).fam.good hl
    refine ⟨gd, clean hl, by linarith only [r.mass,r.room],
      fun i => ((bch i).link hl).base (gd i) r (sht i) hu (clean hl) hn,
      common hn r bch hl sht (same hl), ?_⟩
    intro x p hx hp
    obtain ⟨c,e⟩ := rooted r bch hl (roots hl) le hx hp
    exact ⟨c.sb_chain _ ((contDiffAt_const (c := ℓ)).prodMk contDiffAt_id), e⟩
  · obtain ⟨x,p,hx,hb⟩ := bright
    refine ⟨x,p,hx,fun _ hl => ?_⟩
    have c := center r (hx.2.le.trans (by linarith only [r.D_pos,r.D_lt]))
    exact (hb hl).trans_eq (((bch .past).link hl).gas c p).symm

theorem films : Films := by
  intro sh n P zone g b hn u r
  have le : n+3+2 ≤ n+20 := by omega
  obtain ⟨_,_,d⟩ := draft (by omega) (r.of_le le) (u.of_le le)
  exact assembly (r.of_le (by omega)) (u.of_le (by omega)) d (by omega)

variable [EvolutionAPI] [Quiet.AxisStarAPI] [Quiet.Extend]

public theorem cache : Cache := cache_of_films films

public theorem twinCache : TwinCache := twinCache_of_films films

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Closure.cache
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Closure.twinCache

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Closure
