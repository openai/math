module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNearTends
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADMCharge
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPScriStability

/-!
# C¹ tests for late fields

Besides our estimates feeding estimates in spatial norms (`FamilyNear`),
we want pointwise smoothness on steering secants, with background news
also varying **across** secants. For this we give C¹ tests: at each
spacetime point of a compact set we compare families in C¹ of the
parameters. By compact exhaustion this gates a smoothness test at
each fixed spacetime point.

We include both slab fields and the scri continuation, since the latter
feeds the spatial equations. Here as with `FamilyNear` we exploit that
our perturbations actually converge jointly in a power parametrization,
more than enough for the topology we are using.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter AP AP.Scri
open Spatial (resumed anchor)
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

@[expose] public def Tests (Z : ℝ) (c d : Param → Chest) (r : ℝ) : Prop :=
  (∀ p ∈ (late Z).set, ‖p.u‖ ∈ Icc r r⁻¹ →
    ∀ z ∈ params, JetNear 1 (fun y => (c y).u p) (fun y => (d y).u p) z r) ∧
  (∀ p : Sky, p.1 ∈ Icc 0 r⁻¹ → ‖p.2‖ ∈ Icc r r⁻¹ →
    ∀ z ∈ params, JetNear 1 (fun y => resumed (Z/7) (c y) p)
      (fun y => resumed (Z/7) (d y) p) z r)

variable {Z r : ℝ} {m : ℕ}

@[expose] public def signal (c : Param → Chest) (x : Param × Sky) : ℂ :=
  (c x.1).S x.2

def stage : Set (Param × Sky) := params ×ˢ (Ici 0 ×ˢ {0}ᶜ)

def report (Z : ℝ) (c : Param → Chest) (x : Param × Sky) : State :=
  resumed (Z/7) (c x.1) x.2

variable {ι : Type} {l : Filter ι} {c : ι → Param → Chest} {d : Param → Chest}

lemma report_tends (hm : 0 < m) (hZ : 6 < Z)
    (hu : TendsCOn 7 l (fun i => field (c i) ∘ ram m) (field d ∘ ram m)
      (ram m ⁻¹' (params ×ˢ (late Z).set)))
    (hs : TendsCOn 7 l (fun i => signal (c i)) (signal d) stage) :
    TendsCOn 1 l (fun i => report Z (c i)) (report Z d) stage := by
  rintro ⟨z,v,q⟩ ⟨hz, hv, hq⟩
  change 0 ≤ v at hv
  let a := 5 * (Z/7)
  have ha : a ∈ Icc 0.01 Z := by dsimp only [a]; constructor <;> linarith
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha.1
  have hne (p) : tilt level p ≠ 0 := by rw [tilt_level]; exact one_ne_zero
  suffices Ingoing 1 l z (fun _ _ => 1) (fun _ => 1) (fun _ _ => level) (fun _ => level)
    (fun i y => (c i y).S) (fun y => (d y).S)
    a (fun i y => anchor (Z/7) (c i y)) (fun y => anchor (Z/7) (d y)) (v,q) from
    this.tBroadcast
  refine ⟨by decide, hq, contDiffAt_const.tendsCAt, fun w hw =>
    ⟨hne _, contDiffAt_const.tendsCAt,
      (hs (z,w,q) ⟨hz, (le_min ha0 hv).trans hw.1, hq⟩).of_le (by decide)⟩, ?_⟩
  let atZero (u : Param → Chest) (x : Param × Q) := (u x.1).u ((a,0),x.2)
  have ht : TendsCAt 5 l (fun i => atZero (c i)) (atZero d) (z,q) := by
    let g (x : Param × Q) : Param × Pt := (x.1, (a,0), x.2)
    have e (x) : ram m (g x) = g x := by
      simp only [ram,g,Pt.power,Pt.w,Pt.u,Pt.v,zero_pow hm.ne']
    have hu' := hu (g (z,q)) (by
      rw [mem_preimage,e]; exact ⟨hz,ha,⟨le_rfl,show (0:ℝ) ≤ 0.65 by norm_num⟩,hq⟩)
    have hc : ContDiffAt ℝ 7 g (z,q) :=
      contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
    refine ((hc.tendsCAt.andThen hu').of_le (by decide)).congr
      (.of_forall fun x => congrArg _ (e x.2)) (.of_forall fun x => congrArg _ (e x))
  have h := TendsCAt.scri_unemit_arg
    (k := 5) (l := l) (z := z) (e := fun _ _ => 1) (e₀ := fun _ => 1)
    (L := fun _ x => level x.2) (L₀ := fun x => level x.2)
    (p := (a,q)) (hs _ ⟨hz,ha0,hq⟩)
    contDiffAt_const.tendsCAt hq (hne _) contDiffAt_const.tendsCAt (atZero d (z,q))
  exact ((contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)).tendsCAt.prodMk
    ht).andThen h

lemma slices {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → Param × E → F} {g : Param × E → F} {K : Set E}
    (hr : 0 < r) (hK : IsCompact K) (h : TendsCOn 1 l f g (params ×ˢ K)) :
    ∀ᶠ i in l, ∀ p ∈ K, ∀ z ∈ params, JetNear 1
      (fun y => f i (y,p)) (fun y => g (y,p)) z r := by
  have h' : TendsCOn 1 l (fun i => f i ∘ Prod.swap) (g ∘ Prod.swap) (K ×ˢ params) :=
    fun x hx => (contDiffAt_snd.prodMk contDiffAt_fst).tendsCAt.andThen (h _ ⟨hx.2,hx.1⟩)
  filter_upwards [JetNear.of_tends (k := 1) h' (hK.prod isCompact_params) hr]
    with i hi p hp z hz
  exact (hi (p,z) ⟨hp,hz⟩).slice

public lemma tests (hm : 0 < m) (hZ : 6 < Z)
    (hu : TendsCOn 7 l (fun i => field (c i) ∘ ram m) (field d ∘ ram m)
      (ram m ⁻¹' (params ×ˢ (late Z).set)))
    (hs : TendsCOn 7 l (fun i => signal (c i)) (signal d)
      (params ×ˢ (Ici 0 ×ˢ {0}ᶜ)))
    (hr : 0 < r) : ∀ᶠ i in l, Tests Z (c i) d r := by
  let Qs := {q : Q | ‖q‖ ∈ Icc r r⁻¹}
  have hQ : IsCompact Qs :=
    (isCompact_closedBall (0 : Q) r⁻¹).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
      (fun q h => by rw [Metric.mem_closedBall,dist_zero_right]; exact h.2)
  have ne {q} (h : q ∈ Qs) : q ≠ 0 := norm_pos_iff.mp (hr.trans_le h.1)
  let pull (p : Pt) : Pt := ((p.v,p.w^(m:ℝ)⁻¹),p.u)
  have eq {p : Pt} (hw : 0 ≤ p.w) (y) : ram m (y,pull p) = (y,p) := by
    unfold ram Pt.power
    change (y, (p.v,_), p.u) = _
    rw [show (pull p).w = p.w^(m:ℝ)⁻¹ from rfl, Real.rpow_inv_natCast_pow hw hm.ne']
  let W : Set Pt := ((Icc 0.01 Z ×ˢ Icc 0 0.65) ×ˢ Qs)
  have hw : IsCompact (pull '' W) :=
    ((isCompact_Icc.prod isCompact_Icc).prod hQ).image
      ((continuous_fst.fst.prodMk (continuous_fst.snd.rpow_const
        fun _ => Or.inr (by positivity))).prodMk continuous_snd)
  have hh : TendsCOn 1 l (fun i => field (c i) ∘ ram m) (field d ∘ ram m)
      (params ×ˢ (pull '' W)) := by
    rintro ⟨z,p'⟩ ⟨hz,p,⟨⟨hv,hwp⟩,hu'⟩,hp⟩
    change pull p = p' at hp
    subst p'
    exact (hu (z,pull p) (by rw [mem_preimage,eq hwp.1]; exact ⟨hz,hv,hwp,ne hu'⟩)).of_le
      (by decide)
  have hh' : TendsCOn 1 l (fun i => report Z (c i)) (report Z d)
      (params ×ˢ (Icc 0 r⁻¹ ×ˢ Qs)) :=
    fun x hx => report_tends hm hZ hu hs x ⟨hx.1,hx.2.1.1,ne hx.2.2⟩
  filter_upwards [slices hr hw hh, slices hr (isCompact_Icc.prod hQ) hh'] with i hi hi'
  refine ⟨fun p hp hq z hz => ?_, fun p hp hq => hi' p ⟨hp,hq⟩⟩
  simpa only [Function.comp_apply,eq hp.2.1.1] using!
    hi (pull p) ⟨p,⟨⟨hp.1,hp.2.1⟩,hq⟩,rfl⟩ z hz

public lemma cd_resumed {T : Tank} {k : ℕ} {i : Inlet} {c : Param → Chest}
    (hk : 7 ≤ k) (hZ : 6 < Z) (h : T.Runs k Z i c)
    {p : Sky} (hp : 0 ≤ p.1) (hq : p.2 ≠ 0) {z} (hz : z ∈ params) :
    ContDiffAt ℝ 1 (fun y => resumed (Z/7) (c y) p) z := by
  have e : ram 1 = id := by funext y; rw [ram,Pt.power,pow_one]; rfl
  refine ((report_tends (l := pure ()) (c := fun _ => c) (d := c)
    Nat.one_pos hZ ?_ ?_ (z,p) ⟨hz,hp,hq⟩).contDiffAt).comp z
    (contDiffAt_id.prodMk contDiffAt_const)
  · rw [e]
    exact fun _ hx => (((h.at hx.1).u_joint (h.late_subset hx.2)).of_le
      (by exact_mod_cast hk)).tendsCAt
  · exact fun _ hx => (((h.at hx.1).S_joint (h.neg.le.trans hx.2.1) hx.2.2).of_le
      (by decide)).tendsCAt

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest
