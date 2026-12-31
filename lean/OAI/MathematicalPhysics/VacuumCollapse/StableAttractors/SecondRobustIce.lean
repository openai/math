module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedPrepared
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Channels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustPolyBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullLinear

-- internal

/-!
# Coupling of frozen settings

For a presented play (output of the focused construction):

* Charts and settings are power close to the reference, with any
  fixed number of derivatives. We package that in `Couple` and derive
  it also for `ice` (settings frozen with their channel responses
  and then pulled back, including chart corrections).
* Polynomially bounded jets for both forms of linear equation
  (in lab or aligned tensor components; always on the aligned domain),
  given such bounds for the metric in either frame and convergence
  in the domain. Allow arbitrary finite derivative count as available,
  losing two derivatives.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Dominance Source.Config

open scoped Accelerate
open Filter Topology Set Wave ER Aug

/-! ## Power-close to all orders -/

namespace Robust
open scoped ER.PolyRel.Tactic

/-- Around the standard point `z`, compare two fields,
one of them standard and smooth there. At the test point `x`,
the whole jet of their difference is dominated by the power-small
cost `d`. -/
structure Couple (K : Scale) (d : ℋ ℝ) (x : ℋ (X 4)) (z : X 4)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℋ (X 4 → E)) (b : X 4 → E) : Prop where
  point : Cv x z
  cost : Pw K d
  ref : CAt ⊤ b z
  delta : K.g.Sym ⊤ (g - b) x 1 d

namespace Couple

variable {K : Scale} {d : ℋ ℝ} {x : ℋ (X 4)} {z : X 4}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : ℋ (X 4 → E)} {b : X 4 → E}
  (h : Couple K d x z g b)
include h

theorem fixed : K.g.Sym ⊤ b x 1 1 := /-impl-/ (CvJet.fixed h.ref h.point).sym.of_ordinary

theorem jet : CvJet ⊤ g x b z := /-impl-/ by
  have j : CvJet ⊤ (g - b) x (fun _ => 0) z := by
    refine ⟨h.delta.uc, contDiffAt_const, fun w hw => ?_⟩
    rw [pds_zero]
    exact Pw.cv_zero (h.cost.of_dom (h.delta.along_bound w hw))
  simpa using j.add (CvJet.fixed h.ref h.point)

theorem sym : K.g.Sym ⊤ g x 1 1 := /-impl-/
  h.jet.sym.of_ordinary

theorem mod (m : ℕ) : CMod K m g x := /-impl-/
  CMod.mk_sym fun _ _ => (h.jet.sym.lower le_top).of_ordinary

theorem prodMk {f : ℋ (X 4 → F)} {a} (h' : Couple K d x z f a) :
    Couple K d x z (fun y => (g y, f y)) (fun y => (b y, a y)) := /-impl-/
  ⟨h.point, h.cost, h.ref.prodMk h'.ref, h.delta.prodMk h'.delta⟩

theorem post [FiniteDimensional ℝ E] [CompleteSpace F] {u : E → F}
    (hu : CAt ⊤ u (b z)) : Couple K d x z (u ∘ g) (u ∘ b) := /-impl-/
  ⟨h.point, h.cost, hu.comp z h.ref, h.delta.along_sub h.fixed.drift h.sym.drift hu
    (h.point.post h.ref.continuousAt) h.jet.val⟩

-- begin internal

private theorem twin : K.g.Twin ⊤ g b x 1 d :=
  ⟨h.sym, h.fixed, h.delta⟩

-- end internal

theorem diff (i) : Couple K d x z (pd i g) (pd i b) := /-impl-/
  ⟨h.point, h.cost, h.ref.pd i le_top, (tw_pd_unit h.twin i).sub_sym⟩

omit h in
theorem pi {ι : Type} [Nonempty ι] [Fintype ι]
    {f : ℋ (X 4 → ι → E)} {a : X 4 → ι → E}
    (hh : ∀ i, Couple K d x z (fun y => f y i) (fun y => a y i)) :
    Couple K d x z f a := /-impl-/
  let i : ι := Classical.ofNonempty
  ⟨(hh i).point, (hh i).cost, CAt.pi_iff.mpr fun j => (hh j).ref, .pi fun j => (hh j).delta⟩

theorem grad : Couple K d x z (grad4 g) (grad4 b) := /-impl-/ .pi h.diff
theorem hes : Couple K d x z (hes4 g) (hes4 b) := /-impl-/ .pi fun i => .pi fun j => (h.diff j).diff i

omit h in
theorem jacobian {φ : ℋ VecF} {ψ} (h : Couple K d x z φ ψ) :
    Couple K d x z (jac φ) (jac ψ) := /-impl-/
  h.grad.post (u := Mat.tp) (CAt.tp contDiffAt_id)

omit h in
theorem change {φ : ℋ VecF} {ψ} (h : Couple K d x z φ ψ) :
    Couple K d x z (changeJet φ) (changeJet ψ) := /-impl-/ h.jacobian.prodMk h.jacobian.grad

end Couple

/-! ## Transporting frozen settings -/

abbrev FrozenVal := ER.Aux ℝ × ℝ × Ten ℝ

/-- Values before adjoining the first jet of auxiliaries. -/
def frozenVal (f : Frozen) (x : X 4) : FrozenVal := (f.a x, f.lam x, f.f x)

-- begin internal

private abbrev CovInput := Mat 4 × Four (Four (X 4)) × FrozenVal

/-- Change settings using Jacobian and Hessian. Pointwise rule,
copied from the definition of pullback. -/
private def cov (arg : CovInput) : FrozenVal :=
  let J := arg.1
  let H := arg.2.1
  let a := arg.2.2.1
  let v := arg.2.2.2.2
  let conn := fun k => pack fun i j => ∑ l, J.inv k l *
    ((Mat.pull (unpack (Raw.conn a l)) J) i j + H i j l)
  (Raw.aux (J.tp.mv (Raw.z a)) conn (J.inv.mv (Raw.T a)) (J.tp.mv (Raw.b a)),
   arg.2.2.2.1, pack (Mat.pull (unpack v) J))

private theorem cov_reg {z : CovInput} (hz : z.1.det ≠ 0) : CAt ⊤ cov z := by
  have hi : CAt ⊤ (fun t => t.1.inv) z := CAt.matInv contDiffAt_fst hz
  unfold cov
  refine ContDiffAt.prodMk ?_ ?_
  · change CAt _ _ _
    unfold Mat.pull Mat.mm Mat.mv Mat.tp
    polysmooth
  · refine contDiffAt_snd.snd.snd.fst.prodMk ?_
    change CAt _ _ _
    unfold Mat.pull Mat.mm Mat.tp
    polysmooth

-- end internal

theorem Couple.data {K : Scale} {d : ℋ ℝ} {x : ℋ (X 4)} {z : X 4}
    {f : ℋ Frozen} {b : Frozen} (h : Couple K d x z (frozenVal f) (frozenVal b)) :
    Couple K d x z f.data b.data := /-impl-/ by
  have ha : Couple K d x z f.a b.a := h.post contDiffAt_fst
  have hl : Couple K d x z f.lam b.lam := h.post contDiffAt_snd.fst
  have hf : Couple K d x z f.f b.f := h.post contDiffAt_snd.snd
  exact ⟨h.point, h.cost, Frozen.data_cAt ha.ref hl.ref hf.ref,
    (Frozen.data_twin ha.twin hl.twin hf.twin).sub_sym⟩

end Robust

namespace Focus.Presented

open Robust

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} (h : Presented v K p)
include h
variable {x : ℋ (X 4)} {z : X 4}

local notation "Δ" => j.drift K.val

theorem lab_pair (hx : Cv x z) (hz : z ∈ Cyl.tube 1) :
    Couple K Δ x z (frozenVal p.frozen) (frozenVal j.base.frozen) := /-impl-/ by
  refine ⟨hx, Companion.fee _ _, ?_, h.settings x⟩
  have hs := h.house.settings
  obtain ⟨_, _, he⟩ := hs.seamed h.house.stage
  refine (he.a_reg hs.base _ _ hz).prodMk (ContDiffAt.prodMk ?_ (he.f_reg hs.base _ _ hz))
  rw [show j.base.frozen.lam = 0 from hs.periodic.rep_lam _]
  exact contDiffAt_const

theorem phi_pair (hx : Cv x z) : Couple K Δ x z p.phi j.base.phi := /-impl-/
  ⟨hx, Companion.fee _ _, h.deck.phi z trivial, (h.full x).sub⟩

theorem psi_pair (hx : Cv x z) : Couple K Δ x z p.psi j.base.psi := /-impl-/
  ⟨hx, Companion.fee _ _, h.deck.psi z trivial, (h.full x).psi_sub⟩

theorem ice_input (hx : Cv x z) (hz : z ∈ Cyl.tube 1) :
    Couple K Δ x z (frozenVal p.frozen ∘ p.phi) (frozenVal j.base.frozen ∘ j.base.phi) := /-impl-/ by
  have hf := h.phi_pair hx
  have h₁ := h.lab_pair hf.jet.val ((h.baseCharts.phi_tube (by norm_num)).mpr hz)
  exact { hf.post h₁.ref with
    delta := Gauge.Sym.along_trans
      (h₁.delta.comp hf.sym.drift.fits_one)
      (hf.post h₁.ref).delta }

theorem base_det (x) : (jac j.base.phi x).det ≠ 0 := /-impl-/
  (h.baseCharts.phi_det (by budget c []) x).ne'

theorem ice_pair (hx : Cv x z) (hz : z ∈ Cyl.tube 1) :
    Couple K Δ x z p.ice.data j.base.ice.data := /-impl-/
  let hf := h.phi_pair hx
  Couple.data ((hf.jacobian.prodMk (hf.hes.prodMk (h.ice_input hx hz))).post
    (cov_reg (h.base_det z)))

theorem chart_pair (hx : Cv x z) :
    Couple K Δ x z (invChange p.phi) (invChange j.base.phi) := /-impl-/
  (h.phi_pair hx).change.post (cAt_change_invert (h.base_det z))

end Focus.Presented

/-! ## Moderate jets of coefficients -/

namespace Robust

variable {K : Scale} {m : ℕ} {x : ℋ (X 4)}

/-- Here the first-order coefficients need not be bounded,
but the transformation is only affine in them. -/
theorem CMod.pull {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : ℋ (LinearEq ι)} {c : ℋ (X 4 → Change)}
    (ha : CMod K m a x) (hc : CMod K m c x)
    {p c₀} (hp : Cv (a x).p p) (hcv : Cv (c x) c₀) :
    CMod K m (fun y => (a y).pull (c y)) x := /-impl-/ by
  apply CMod.mk_sym
  intro G hg
  have a₁ := ha.sym hg
  have c₁ := hc.sym hg
  have d := (a₁.fst.prodMk c₁).drift
  have hw : G.Sym m (fun y => (a y).p.pull (c y)) x 1 1 :=
    d.along_cv (WP.cAt_pull contDiffAt_fst contDiffAt_snd)
      (hp.prodMk_nhds hcv)
  have ht : G.Sym m (fun y => (c y).tr (a y).p) x 1 1 :=
    d.along_cv (Change.cAt_tr contDiffAt_snd contDiffAt_fst)
      (hp.prodMk_nhds hcv)
  refine hw.prodMk (.pi fun i => .pi fun j => .pi fun l => ?_)
  cases i with
  | none => exact ((a₁.snd.apply none).apply j).apply l
  | some k =>
    simp only
    refine Gauge.Sym.sub (.sum _ fun i _ => ?_) ?_
    · simpa only [mul_one] using ((c₁.fst.apply k).apply i).mul
        (((a₁.snd.apply (some i)).apply j).apply l)
    by_cases h : j = l
    · simpa only [ite_eq_left h] using ht.apply k
    · simp only [ite_eq_right h]
      exact .const (by dominance)

end Robust

namespace Focus.Presented

open Robust
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} (h : Presented v K p)
include h

variable {m : ℕ}

omit [c.Ready] h in
theorem quarter {E : Type} [SeminormedAddCommGroup E] {x : ℋ E}
    (hb : K.Bd (-1/4) x) : Pw K x := /-impl-/ by dominance

theorem base_temporal {x} (hx : x ∈ j.D.wedge) :
    Temporal (unpack (j.base.pull x)) := /-impl-/
  h.deck.temporal hx

theorem base_pull_reg {x} (hx : x ∈ j.D.wedge) :
    CAt (watch c) j.base.pull x := /-impl-/
  ((h.ref_pull (Ev.all hx)).uc (watch c) le_rfl).exists.choose_spec

theorem wedge_cv {x : ℋ (X 4)} {z}
    (hx : Ev (x ∈ j.D.wedge)) (hc : Cv x z) : z ∈ j.D.wedge := /-impl-/
  hc.mem_closed h.polyBase.valid.closed hx

variable {x : ℋ (X 4)} {z : X 4}

theorem pull_mod_iff (hc : Cv x z) :
    CMod K m p.pull x ↔ CMod K m p.g (p.phi x) := /-impl-/ by
  have f := (h.phi_pair hc).jet
  have g := (h.psi_pair f.val).jet
  have cs := h.approx.solves
  constructor <;> intro hm <;> apply CMod.mk_sym <;> intro G hg
  · exact (hm.sym hg).along_unpull g.sym.of_ordinary.drift le_top
      (cs.mono fun hs x => (hs.charts.phi_reg x).diff (by budget c []))
      (cs.mono fun hs => hs.charts.psi_phi)
      (cs.mono fun hs => hs.charts.phi_psi)
  · exact (hm.sym hg).along_pull f.sym.of_ordinary.drift le_top

variable (hx : Ev (x ∈ j.D.wedge)) (hc : Cv x z)
include hx hc

theorem pull_cv : Cv (p.pull x) (j.base.pull z) := /-impl-/
  Pw.cv (quarter (h.refl.pull hx)) (hc.post (h.base_pull_reg (h.wedge_cv hx hc)).continuousAt)

theorem pin_cmod (hm : CMod K (m + 2) p.pull x) :
    CMod K m (Pinned.eqn p) x := /-impl-/
  have hz := h.wedge_cv hx hc
  eWave_mod hm ((h.ice_pair hc (h.inside hz)).mod m)
    (h.pull_cv hx hc) (h.base_temporal hz)

theorem aligned_cmod (hm : CMod K (m + 2) p.g (p.phi x)) :
    CMod K m p.alignedEqn x := /-impl-/ by
  have hf := h.phi_pair hc
  have hw := h.chart_pair hc
  have ha : Ev (p.phi x ∈ p.domain) := by
    evt [hx, h.polyBase.stage] with hx he
    exact ⟨_, he.symm ▸ hx, rfl⟩
  obtain ⟨g, hg, ht⟩ := h.polyBase.g_metric ha
  have hz : j.base.phi z ∈ Cyl.tube 1 :=
    (h.baseCharts.phi_tube (by norm_num)).mpr (h.inside (h.wedge_cv hx hc))
  have he : CMod K m p.eqn (p.phi x) :=
    eWave_mod hm ((h.lab_pair hf.jet.val hz).data.mod m) hg ht
  have he' : CMod K m (p.eqn ∘ p.phi) x :=
    CMod.mk_sym fun _ h => (he.sym h).comp ((hf.mod m).sym h).drift.fits_one
  exact he'.pull (hw.mod m) (hg.post (wp_cAt ht).continuousAt :) hw.jet.val

end Focus.Presented

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
