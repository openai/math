module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Verify.Definition
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Verify.ActionIntegral
import OAI.Analysis.AsymptoticField.Material

/-!
# Single-layer verification in physical coordinates

On each of the two sides we already have a velocity and potential:
on the layer by descent along the particle chart and in vacuum directly.
Near the seams the impulse (velocity minus potential gradient and
background) vanishes on either side. We use this to stitch the velocity
and then the potential. Jet bounds and the divergence equation carry over.

Finally check impulse transport on the glued solution. In vacuum this is
trivial; in the layer use the pullback test of one-form transport. Indeed
we set up the action to make the pullback constant. This gives precisely
the impulse form (`impulseDt = 0`) of the equation of motion, with
the pressure/gauge term packaged via the advective pairing `q`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Verify

open Set Filter Function
open Analysis.AsymptoticField Endpoint
open scoped Topology FastCol Matrix

variable [Scale]

/-! ## Helpers for the two shores -/

section

variable {S : Set ST} {φ : ST → 𝓡} {p : ST}

theorem regularOn_grad (hf : RegularOn φ S) (hs : IsOpen S) : RegularOn (grad φ) S :=
  .pi fun i => hf.sliceCds_right_open hs [asymptoticUnitVec i]

theorem grad_dot (hf : RegularAt φ p) (v) :
    grad φ p ⬝ᵥ v = dirDerivWithin univ (0, v) φ p :=
  (cgrad_dotProduct ..).trans (hf.dirDerivWithin_right v)

variable {u : ST → AsymptoticVector3}

def div (u : ST → AsymptoticVector3) (p : ST) := cdiv univ (fun x => u (p.1, x)) p.2

theorem div_sum (hu : RegularAt u p) :
    div u p = ∑ i, dirDerivWithin univ (0, asymptoticUnitVec i) u p i := by
  unfold div cdiv
  exact Finset.sum_congr rfl fun _ _ => congrFun (hu.dirDerivWithin_right _) _

end

section

variable {A S : Set ST} {U : AsymptoticVector3}
variable {u : ST → AsymptoticVector3} {φ : ST → 𝓡}

/-- One-sided solenoidal velocity with gauge; velocity matches the gauge
in an open collar accumulating at every point of the seam. -/
structure Shore (A S : Set ST) (U : AsymptoticVector3)
    (u : ST → AsymptoticVector3) (φ : ST → 𝓡) : Prop where
  subset : S ⊆ A
  past : RegPast u A
  past' : RegPast φ A
  sol : ∀ p ∈ A, div u p = 0
  edge : ∀ p ∈ S, ∃ᶠ y in 𝓝 p, ∀ᶠ z in 𝓝 y, z ∈ A ∧ u z = U + grad φ z

private theorem Shore.vac (h : Shore A S U u φ) : VacuumEdge S u := by
  intro p hp
  refine ⟨h.past.atPt (h.subset hp), (h.edge p hp).mono fun _ hy => ?_⟩
  filter_upwards [hy.eventually_nhds] with z hz
  have ha := hz.self_of_nhds.1
  refine ⟨h.sol z ha, ?_⟩
  let f := fun x => φ (z.1, x)
  have hr : RegularAt f z.2 := (h.past'.atPt ha).holdLeft
  have hc : (fun x => u (z.1, x)) =ᶠ[𝓝 z.2] fun x => U + cgrad univ f x :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually (hz.mono fun _ e => e.2)
  rw [jac, jacobianWithin_congr hc, jacobianWithin_const_add]
  exact hr.ccurl_cgrad

private theorem Shore.match_dirDerivWithin (h : Shore A S U u φ)
    {w} (he : EqOn w u A) {p} (hp : p ∈ S) (hw : RegularAt w p) (n vs) :
    cds univ vs (dirDerivWithin univ (0, n) φ) p = cds univ vs (fun q => (w q - U) ⬝ᵥ n) p := by
  refine cds_of_often ((h.past'.atPt (h.subset hp)).cd _)
    ((hw.sub (RegularAt.const _)).dot (RegularAt.const _))
    ((h.edge p hp).mono fun _ hy => hy.mono fun z hz => ?_) _
  beta_reduce
  rw [he hz.1, hz.2, add_sub_cancel_left, grad_dot (h.past'.atPt hz.1)]

private theorem Shore.sol_transfer (h : Shore A S U u φ)
    {w} (he : JetAgree A w u) {p} (hp : p ∈ A) (hw : RegularAt w p) :
    div w p = 0 := by
  rw [← h.sol p hp, div_sum hw, div_sum (h.past.atPt hp)]
  exact Finset.sum_congr rfl fun _ _ => congrFun (he [_] hp) _

theorem grad_transfer {ψ} (he : JetAgree A φ ψ) {p} (hp : p ∈ A)
    (hf : RegularAt φ p) (hg : RegularAt ψ p) :
    grad φ p = grad ψ p := by
  ext i
  exact (hf.dirDerivWithin_right _).trans ((he [_] hp).trans (hg.dirDerivWithin_right _).symm)

end

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

omit [ModelVectorSpace Y Y₀] in
theorem JetAgree.transfer {A P : Set ST} {f g : ST → Y} (he : JetAgree A f g) {x}
    (hx : x ∈ A) (hf : RegularAt f x) {B} (hg : JetBound P g x B) :
    JetBound P f x B :=
  ⟨hf, fun vs hv => by rw [he vs hx]; exact hg.bound vs hv⟩

section

/-! ## Impulse transport -/

def impulseDt (u W : ST → AsymptoticVector3) (p : ST) :=
  dirDerivWithin univ 1 (fun t => W (t, p.2)) p.1 +
    (ccurl univ (fun x => W (p.1, x)) p.2 ⨯₃ u p) +
    grad (fun q => W q ⬝ᵥ u q) p

open Matrix

variable {u W : ST → AsymptoticVector3}

theorem impulseDt_dot {p} (hu : RegularAt u p) (hW : RegularAt W p) (r) :
    impulseDt u W p ⬝ᵥ r =
      dirDerivWithin univ (1, u p) W p ⬝ᵥ r + W p ⬝ᵥ dirDerivWithin univ (0, r) u p := by
  rcases p
  rw [impulseDt, add_dotProduct, add_dotProduct,
    dotProduct_comm (_ ⨯₃ _), triple_product_permutation, dotProduct_comm (ccurl _ _ _),
    ccurl_eq_axial, dot_cross_axial, jacobianWithin_mulVec, jacobianWithin_mulVec,
    grad_dot (hW.dot hu), hW.dirDerivWithin_dotProduct hu,
    hW.dirDerivWithin_pair 1, add_dotProduct, ← hW.dirDerivWithin_right,
    dotProduct_comm r, dotProduct_comm (u _)]
  abel

/-- Test of impulse transport through pullback. -/
theorem impulseDt_path {F : ST → AsymptoticVector3} {t a} (hF : RegularAt F (t, a))
    (hu : RegularAt u (along F (t, a))) (hW : RegularAt W (along F (t, a)))
    (he : ∀ᶠ z in 𝓝 a, dirDerivWithin univ 1 (fun s => F (s, z)) t = u (along F (t, z)))
    (r) :
    dirDerivWithin univ 1
      (fun s => W (along F (s, a)) ⬝ᵥ dirDerivWithin univ r (fun z => F (s, z)) a) t =
      impulseDt u W (along F (t, a)) ⬝ᵥ dirDerivWithin univ r (fun z => F (t, z)) a := by
  rw [impulseDt_dot hu hW]
  have hp : HasRegularDerivAlongAt t 1 (fun s => along F (s, a)) (1, u (along F (t, a))) :=
    HasRegularDerivAlongAt.id.prod (hF.holdRight.cdat 1 |>.of_eq he.self_of_nhds)
  have hd := hF.holdLeft.cdat r
  have hx : HasRegularDerivAlongAt a r (fun z => along F (t, z))
    (0, dirDerivWithin univ r (fun z => F (t, z)) a) :=
    (HasRegularDerivAlongAt.const _).prod hd
  have hr : HasRegularDerivAlongAt t 1 (fun s => dirDerivWithin univ r (fun z => F (s, z)) a)
      (dirDerivWithin univ (0, dirDerivWithin univ r (fun z => F (t, z)) a) u (along F (t, a))) :=
    ⟨(hF.reg_cds_right [r]).holdRight, (hF.dirDerivWithin_swap 1 r).trans
      ((dirDerivWithin_congr_near he r).trans (hx.after u hu).eqn)⟩
  exact ((hp.after W hW).dot hr).eqn

theorem impulseDt_zero {p} (hu : RegularAt u p) (hW : RegularAt W p)
    (hz : ∃ᶠ y in 𝓝 p, ∀ᶠ z in 𝓝 y, W z = 0) :
    impulseDt u W p = 0 := by
  have he := cds_of_often hW (RegularAt.const 0) hz
  have hd (r) : dirDerivWithin univ r W p = 0 := (he [r]).trans (dirDerivWithin_const _ _)
  apply dotProduct_self_eq_zero.mp
  rw [impulseDt_dot hu hW, hd, show W p = 0 from he []]
  simp

end

variable {T : 𝓡} {C R : ℝ} {d : Trial}
variable {t : 𝓡} {a : AsymptoticVector3}

/-! ## Descent, then gluing -/

namespace Trial

variable (d)

def label (R : ℝ) := invFunOn d.path (d.slabDom R)

def wetV (R : ℝ) := uncurry d.V ∘ d.label R
def wetΦ (R : ℝ) := d.action ∘ d.label R

abbrev dryV := uncurry d.v
abbrev dryΦ := uncurry d.φ

variable (T R)

open scoped Classical

def u := (d.wet T R).piecewise (d.wetV R) d.dryV
def Φ := (d.wet T R).piecewise (d.wetΦ R) d.dryΦ
def W (p) := d.u T R p - d.U - grad (d.Φ T R) p
def q (p) := d.W T R p ⬝ᵥ d.u T R p

end Trial

namespace Good

variable (h : Good T C R d) {p : ST}
include h

theorem descend_past {g : ST → Y} (hg : RegularOn g (d.slabDom R)) :
    RegPast (g ∘ d.label R) (d.wet T R) := by
  refine ⟨_, (h.image openSlabDom Subset.rfl).isOpen, image_mono (fun _ hp => h.slab hp.1 hp.2),
    h.regPath.descend (hg.congr (fun _ hp => ?_)) openSlabDom (fun _ hp => (h.fiber hp).bij)⟩
  exact congrArg g (h.inj.leftInvOn_invFunOn hp)

theorem descend_jet {g : ST → Y} {B} (hp : p ∈ d.slabDom R)
    (hj : JetBound (cell (-C)) g p B) :
    JetBound (cell (-(17 * C))) (g ∘ d.label R) (d.path p) B := by
  unfold cell at *
  rw [Real.exp_neg] at hj ⊢
  rw [show (17 : ℝ) * C = ↑(17 : ℕ) * C from rfl, Real.exp_nat_mul]
  refine (h.fiber hp).descend (hj.congr ?_)
  filter_upwards [openSlabDom.isOpen.mem_nhds hp] with q hq
  exact congrArg g (h.inj.leftInvOn_invFunOn hq)

theorem v_wet (hp : p ∈ d.slabDom R) : d.wetV R (d.path p) = d.V p.1 p.2 :=
  congrArg (uncurry d.V) (h.inj.leftInvOn_invFunOn hp)

theorem φ_wet (hp : p ∈ d.slabDom R) : d.wetΦ R (d.path p) = d.action p :=
  congrArg d.action (h.inj.leftInvOn_invFunOn hp)

theorem v_past : RegPast (d.wetV R) (d.wet T R) :=
  h.descend_past h.regV

theorem φ_past : RegPast (d.wetΦ R) (d.wet T R) :=
  h.descend_past h.reg_action

theorem sol_wet (ht : t ∈ times T) (ha : a ∈ layer R) :
    div (d.wetV R) (d.path (t, a)) = 0 := by
  have hp := h.slab ht ha
  have hv : RegularAt (d.wetV R) (d.path (t, a)) :=
    h.v_past.atPt ⟨(t, a), ⟨ht, ha⟩, rfl⟩
  have hY := (h.jetY hp).reg
  have hs : Material.paramRate t 1 (fun _ => 0) d.Y =ᶠ[𝓝 a] fun b => d.wetV R (t, d.Y t b) := by
    filter_upwards [openSlab.isOpen.mem_nhds hp.2] with b hb
    exact ((h.jetY (p := (t, b)) ⟨hp.1, hb⟩).reg.dirDerivWithin_left _).symm.trans
      (h.v_wet (p := (t, b)) ⟨hp.1, hb⟩).symm
  have hm := Material.change_det (u := fun x => d.wetV R (t, x)) hY (.const _) hv.holdLeft hs
  have he : (fun s => (jac (uncurry d.Y) (s, a)).det) =ᶠ[𝓝 t]
      fun _ => (jac (uncurry d.Y) (t, a)).det :=
    eventually_of_mem (openTimes.isOpen.mem_nhds ht) fun _ hs => h.volume _ hs _ ht _ ha
  have hz := (((regJac hY).det.dirDerivWithin_left 1).symm.trans
    (dirDerivWithin_congr_near he _)).trans (dirDerivWithin_const _ _)
  rw [cdiv_const, sub_zero] at hm
  exact (mul_eq_zero.mp (hm.symm.trans hz)).resolve_left (h.fiber hp).det_ne

private theorem test (hp : (t, a) ∈ d.slabDom R) {v : AsymptoticVector3}
    (he : ∀ w, v ⬝ᵥ dirDerivWithin univ w (d.Y t) a = 0) : v = 0 := by
  refine dotProduct_eq_zero v (fun u => ?_)
  have hsur : (jacobianWithin univ (d.Y t) a).det ≠ 0 := (h.fiber hp).det_ne
  rw [← dirDerivWithin_inv_jacobianWithin_mulVec hsur u]
  exact he _

/-- Impulse test on the whole closed layer. -/
theorem path_dot (ht : t ∈ times T) (ha : a ∈ layer R) (w) :
    (d.V t a - d.U - grad (d.wetΦ R) (d.path (t, a))) ⬝ᵥ dirDerivWithin univ w (d.Y t) a =
      d.pull w (t, a) := by
  have hp := h.slab ht ha
  have hf : RegularAt (d.wetΦ R) (d.path (t, a)) :=
    h.φ_past.atPt ⟨(t, a), ⟨ht, ha⟩, rfl⟩
  have hx : HasRegularDerivAlongAt a w (fun z => d.path (t, z))
    (0, dirDerivWithin univ w (d.Y t) a) :=
    (HasRegularDerivAlongAt.const t).prod ((h.jetY hp).reg.holdLeft.cdat _)
  have he : (fun z => d.wetΦ R (d.path (t, z))) =ᶠ[𝓝 a] fun z => d.action (t, z) :=
    eventually_of_mem (openSlab.isOpen.mem_nhds hp.2)
      fun z hz => h.φ_wet (p := (t, z)) ⟨hp.1, hz⟩
  rw [sub_dotProduct, grad_dot hf, Trial.pull]
  exact congrArg (_ - ·) ((hx.after _ hf).eqn.symm.trans (dirDerivWithin_congr_near he w))

theorem wet_vac (ht : t ∈ times T) (ha : a ∈ layer R) (ho : a ∉ d.coreSet) :
    d.V t a = d.U + grad (d.wetΦ R) (d.path (t, a)) := by
  rw [← sub_eq_zero, ← sub_sub]
  refine h.test (h.slab ht ha) (fun w => ?_)
  rw [h.path_dot ht ha, Trial.pull, h.action_space (h.final ht) ha ho w, sub_self]

theorem wetShore :
    Shore (d.wet T R) (d.wet T R ∩ d.dry T R) d.U (d.wetV R) (d.wetΦ R) := by
  refine ⟨inter_subset_left, h.v_past, h.φ_past, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h.sol_wet hp.1 hp.2
  · intro p hp
    refine (h.collarDense hp).mono fun _ hy => ?_
    filter_upwards [h.collarOpen.mem_nhds hy] with z hz
    refine ⟨collar_wet hz, ?_⟩
    obtain ⟨q, hq, rfl⟩ := hz
    have ha := thinLayer hq.2.1
    exact (h.v_wet (h.slab hq.1 ha)).trans (h.wet_vac hq.1 ha (rim_out hq.2.2))

theorem dryShore :
    Shore (d.dry T R) (d.wet T R ∩ d.dry T R) d.U d.dryV d.dryΦ := by
  obtain ⟨S, ho, hr, hs⟩ := h.vacReg
  have hsub : d.dry T R ⊆ S := fun _ hp => hs _ (h.final hp.1) _ hp.2
  refine ⟨inter_subset_right, ⟨S, ho, hsub, (RegularOn.const d.U).add (regularOn_grad hr ho)⟩,
    ⟨S, ho, hsub, hr⟩, ?_, ?_⟩
  · intro p hp
    have hf : RegularAt (d.φ p.1) p.2 := (hr.regAt (ho.mem_nhds (hsub hp))).holdLeft
    change cdiv univ (fun x => d.U + cgrad univ (d.φ p.1) x) p.2 = 0
    rw [(RegularAt.const _).cdiv_add hf.cgrad, hf.cdiv_cgrad, h.harmonic _ hp.1 _ hp.2]
    rw [cdiv_const, add_zero]
  · exact fun _ hp => (h.dryDense hp.2).mono fun _ hy => hy.mono fun _ hz => ⟨hz, rfl⟩

theorem seam_v : EqOn (d.wetV R) d.dryV (d.wet T R ∩ d.dry T R) := by
  rw [h.seam]
  rintro _ ⟨p, hp, rfl⟩
  rw [h.v_wet (h.slab hp.1 (faceLayer hp.2))]
  exact sub_eq_zero.mp (h.jump_zero hp.1 hp.2)

theorem seam_φ : EqOn (d.wetΦ R) d.dryΦ (d.wet T R ∩ d.dry T R) := by
  rw [h.seam]
  rintro _ ⟨p, hp, rfl⟩
  rw [h.φ_wet (h.slab hp.1 (faceLayer hp.2))]
  exact sub_eq_zero.mp (h.gap_zero (h.final hp.1) hp.2)

theorem velocity :
    Stitches (dom T R) (d.wet T R) (d.dry T R) (d.u T R) (d.wetV R) d.dryV :=
  h.split.stitch h.v_past h.dryShore.past
    (h.seamCrossed.velocity h.wetShore.vac h.dryShore.vac h.seam_v)

theorem potential :
    Stitches (dom T R) (d.wet T R) (d.dry T R) (d.Φ T R) (d.wetΦ R) d.dryΦ := by
  refine h.split.stitch h.φ_past h.dryShore.past' (h.seamCrossed.potential
    (fun _ hp => h.φ_past.atPt hp.1) (fun _ hp => h.dryShore.past'.atPt hp.2) h.seam_φ ?_)
  intro n vs p hp
  have hr := h.velocity.reg.regAt (openDom.isOpen.mem_nhds (h.split.subset hp.1))
  rw [h.wetShore.match_dirDerivWithin h.velocity.left.eqOn hp hr,
    h.dryShore.match_dirDerivWithin h.velocity.right.eqOn hp hr]

theorem sol (hp : p ∈ dom T R) : div (d.u T R) p = 0 := by
  have hr := h.velocity.reg.regAt (openDom.isOpen.mem_nhds hp)
  rcases h.split.union.symm.subset hp with hw | hd
  · exact h.wetShore.sol_transfer h.velocity.left hw hr
  · exact h.dryShore.sol_transfer h.velocity.right hd hr

open Trial

/-! ## Bounds -/

theorem regW : RegularOn (d.W T R) (dom T R) :=
  (h.velocity.reg.sub (RegularOn.const d.U)).sub (regularOn_grad h.potential.reg openDom.isOpen)

theorem jets (hp : p ∈ dom T R) :
    JetBound (cell (-(17 * C))) (d.u T R) p (Real.exp (2 * C)) ∧
    JetBound (cell (-(17 * C))) (d.Φ T R) p (Real.exp (5 * C)) := by
  have hu := h.velocity.reg.regAt (openDom.isOpen.mem_nhds hp)
  have hf := h.potential.reg.regAt (openDom.isOpen.mem_nhds hp)
  rcases h.split.union.symm.subset hp with hw | hd
  · refine ⟨h.velocity.left.transfer hw hu ?_, h.potential.left.transfer hw hf ?_⟩
    all_goals
      obtain ⟨q, hq, rfl⟩ := hw
      have hq' := h.slab hq.1 hq.2
    · exact h.descend_jet hq' (h.jetV hq')
    · exact h.descend_jet hq' (h.jet_action hq')
  · have hm : (cell (-(17 * C)) : Set ST) ⊆ cell (-C) := cell_mono (by linarith [h.pos])
    have ht := h.final hd.1
    exact ⟨h.velocity.right.transfer hd hu ((h.jetVac ht hd.2).mono_set hm),
      h.potential.right.transfer hd hf (((h.vacJet _ ht _ hd.2).mono_set hm).mono
        (Real.exp_le_exp.mpr (by linarith [h.pos])))⟩

theorem jetW (hp : p ∈ dom T R) :
    JetBound (cell (-(17 * C))) (d.W T R) p (Real.exp (22 * C)) := by
  obtain ⟨hu, hf⟩ := h.jets hp
  refine ((hu.sub ((JetBound.const d.U).mono h.norm_U)).sub (cjet_grad hf)).mono ?_
  simp only [max_le_iff, Real.exp_le_exp]
  have := h.pos
  constructor
  · constructor <;> linarith
  · linarith

theorem jetQ (hp : p ∈ dom T R) :
    JetBound (cell (-(17 * C))) (d.q T R) p (Real.exp (24 * C)) := by
  rw [show 24 * C = 22 * C + 2 * C by ring, Real.exp_add]
  exact (h.jetW hp).dot (h.jets hp).1

omit h [ModelVectorSpace Y Y₀] in
private theorem cap {S : Set AsymptoticVector3} {f : ST → Y} {A B : ℝ}
    (hr : RegularOn f (times T ×ˢ S))
    (hj : ∀ p ∈ times T ×ˢ S, JetBound (cell (-A)) f p (Real.exp B))
    (ha : A ≤ 1000 * C) (hb : B ≤ 1000 * C) :
    Cap (1000 * C) (times T ×ˢ S) f :=
  ⟨hr, fun p hp =>
    ((hj p hp).mono_set (cell_mono (neg_le_neg ha))).mono (Real.exp_le_exp.mpr hb)⟩

/-! ## Equations -/

theorem wet_path (ht : t ∈ times T) (ha : a ∈ layer R) :
    d.u T R (d.path (t, a)) = d.V t a :=
  (h.velocity.left.eqOn ⟨(t, a), ⟨ht, ha⟩, rfl⟩).trans (h.v_wet (h.slab ht ha))

theorem wet_impulse (ht : t ∈ times T) (ha : a ∈ layer R) :
    d.W T R (d.path (t, a)) = d.V t a - d.U - grad (d.wetΦ R) (d.path (t, a)) := by
  have hw : d.path (t, a) ∈ d.wet T R := ⟨(t, a), ⟨ht, ha⟩, rfl⟩
  rw [W, h.wet_path ht ha,
    grad_transfer h.potential.left hw (h.jets (h.split.subset hw)).2.reg (h.φ_past.atPt hw)]

theorem dry_impulse (hp : p ∈ d.dry T R) : d.W T R p = 0 := by
  rw [W, h.velocity.right.eqOn hp,
    grad_transfer h.potential.right hp (h.jets (h.split.swap.subset hp)).2.reg
      (h.dryShore.past'.atPt hp)]
  change d.U + grad d.dryΦ p - d.U - grad d.dryΦ p = 0
  rw [add_sub_cancel_left, sub_self]

theorem support (hp : p ∈ dom T R) (ho : p.2 ∉ d.Y p.1 '' d.coreSet) :
    d.W T R p = 0 ∧ d.q T R p = 0 := by
  suffices d.W T R p = 0 from ⟨this, by rw [q, this, zero_dotProduct]⟩
  rcases h.split.union.symm.subset hp with hw | hd
  · obtain ⟨⟨t, a⟩, ⟨ht, ha⟩, rfl⟩ := hw
    have hnc : a ∉ d.coreSet := fun g => ho ⟨a, g, rfl⟩
    rw [h.wet_impulse ht ha, h.wet_vac ht ha hnc, add_sub_cancel_left, sub_self]
  · exact h.dry_impulse hd

theorem euler (hp : p ∈ dom T R) : impulseDt (d.u T R) (d.W T R) p = 0 := by
  have hu := (h.jets hp).1.reg
  have hW := (h.jetW hp).reg
  by_cases hd : p ∈ d.dry T R
  · exact impulseDt_zero hu hW
      ((h.dryDense hd).mono fun _ hy => hy.mono fun _ hz => h.dry_impulse hz)
  have hw : p ∈ dom T R \ d.dry T R := ⟨hp, hd⟩
  rw [h.strictWet] at hw
  obtain ⟨⟨t, a⟩, ⟨ht, ha⟩, rfl⟩ := hw
  have hl := thinLayer ha
  have hy := h.slab ht hl
  have he : ∀ᶠ z in 𝓝 a, d.V t z = d.u T R (d.path (t, z)) :=
    eventually_of_mem ((openCyl (.Ioo ..)).isOpen.mem_nhds ha)
      fun _ hz => (h.wet_path ht (thinLayer hz)).symm
  refine h.test hy (fun w => ?_)
  have hre : (fun r => d.W T R (d.path (r, a)) ⬝ᵥ dirDerivWithin univ w (d.Y r) a) =ᶠ[𝓝 t]
      fun r => d.pull w (r, a) := by
    filter_upwards [openTimes.isOpen.mem_nhds ht] with r hr
    rw [h.wet_impulse hr hl, h.path_dot hr hl]
  refine (impulseDt_path (h.jetY hy).reg hu hW he w).symm.trans
    ((dirDerivWithin_congr_near hre 1).trans ?_)
  exact (h.pull_dt (h.final ht) hl (.inl ht) w).eqn

/-! ## Output -/

end Good

open Trial Good

/-- Verification with agreement on the observed germ.
Use with arbitrarily large truncation radius exponent `R`. -/
public theorem verify (hc : 0 < C) (hr : 1000 * C < R) (hv : Valid T C R d) :
    ∃ r : Stage T (1000 * C) R,
      ∀ t ∈ times T, r.u t =ᶠ[𝓝 0] d.v t := by
  have h : Good T C R d := ⟨hv, hc, hr⟩
  have hle : C ≤ 1000 * C := by linarith
  have ha : 17 * C ≤ 1000 * C := by linarith
  refine ⟨{
    u := curry (d.u T R)
    U := d.U
    W := curry (d.W T R)
    q := curry (d.q T R)
    φ := curry (d.Φ T R)
    norm_U := h.norm_U.trans (Real.exp_le_exp.mpr hle)
    impulse := cap h.regW (fun _ => h.jetW) ha (by linarith)
    bern := cap (h.regW.dot h.velocity.reg) (fun _ => h.jetQ) ha (by linarith)
    potential := cap h.potential.reg (fun _ hp => (h.jets hp).2) ha (by linarith)
    decomp := ?_
    sol := fun t ht x hx => h.sol (p := (t, x)) ⟨ht, hx⟩
    euler := fun t ht x hx => h.euler (p := (t, x)) ⟨ht, hx⟩
    X := d.X
    ε := d.ε
    Y := d.Y
    length := ⟨h.length.1, h.length.2.trans (cpowN_le.mpr hle)⟩
    buffer := ⟨(cpowN_le.mpr (neg_le_neg hle)).trans h.buffer.1, h.buffer.2⟩
    particles := cap
      (h.regY.mono (fun _ hp => h.slab hp.1 (h.labelled hp.2)))
      (fun _ hp => h.particle_jet hp.1 hp.2) hle hle
    injective := fun _ ht =>
      (h.injective _ (h.finalI ht)).mono (fun _ ha => h.wider (h.labelled ha))
    jac := fun _ ht _ ha => (Real.exp_le_exp.mpr (neg_le_neg hle)).trans
      (h.jac _ (h.finalI ht) _ (h.wider (h.labelled ha)))
    path := fun _ ht _ ha => (h.wet_path ht (h.labelled ha)).symm
    outside := fun _ ht _ ha => h.outside _ ht _ (h.labelled ha)
    support := fun t ht x hx => h.support (p := (t, x)) ⟨ht, hx⟩
  }, fun _ ht => (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((h.origin ht).mono (fun _ hp => h.velocity.right.eqOn hp))⟩
  intro t _ x _
  change d.u T R (t, x) = d.U + d.W T R (t, x) + grad (d.Φ T R) (t, x)
  rw [W, add_assoc, sub_add_cancel, add_sub_cancel]

end HarmonicTransfer.Verify

end

end OAI.MathematicalPhysics.NavierStokes
