module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDCoord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Jump -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Pullback differentiation

[V]: use an aligned chart to track the axis as parameters change.
Most of the evolution estimates are for the lab-metric components
composed with the chart, but sometimes we want the pulled **tensor**:
for invariant calculations and to read the equation in the aligned coordinates.

We vary `Play.pull` along a line in inputs, in particular varying the
metric and the slots together; the chart itself reacts. This file:

* polarized pullback `bi`;
* joint regularity in parameters (`Plot`);
* pointwise formula and regularity for `linPull` (see `Spot`);
* second formula via the physical Lie derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pull

set_option autoImplicit false
public section
noncomputable section

open Extensions

open ER Aug Set _root_.Filter Topology
open scoped Accelerate

/-! ## The polarized pullback -/

/-- Pullback, polarized in the Jacobian. -/
def bi : Mat 4 →L[ℝ] Mat 4 →L[ℝ] Ten ℝ →L[ℝ] Ten ℝ := /-impl-/ by
  let B (a b : Mat 4) : Ten ℝ →L[ℝ] Ten ℝ := LinearMap.toContinuousLinearMap {
    toFun g := pack (a.tp.mm (Mat.mm (unpack g) b))
    map_add' _ _ := by rw [unpack_add, Mat.add_mm, Mat.mm_add, pack_add]
    map_smul' _ _ := by rw [RingHom.id_apply, unpack_smul, Mat.smul_mm, Mat.mm_smul, pack_smul] }
  have e (a b g) : B a b g = pack (a.tp.mm (Mat.mm (unpack g) b)) := rfl
  refine (LinearMap.mk₂ ℝ B ?_ ?_ ?_ ?_).toContinuousBilinearMap <;>
    intros <;> apply ContinuousLinearMap.ext <;> intro <;>
    simp only [add_apply, smul_apply, e, Mat.tp_add, Mat.tp_smul,
      Mat.add_mm, Mat.mm_add, Mat.smul_mm, Mat.mm_smul, pack_add, pack_smul]

-- Use a proof block: not meant to be `rfl` through module opacity.

theorem bi_apply (a b : Mat 4) (g : Ten ℝ) :
    bi a b g = pack (a.tp.mm (Mat.mm (unpack g) b)) := /-impl-/ by exact rfl

theorem bi_symm (a b : Mat 4) (g : Ten ℝ) : bi a b g = bi b a g := /-impl-/ by
  rw [bi_apply, bi_apply, ← pack_tp, Mat.tp_mm, Mat.tp_mm, Mat.tp_tp, Mat.mm_assoc,
    show Mat.tp (unpack g) = unpack g from funext fun i => funext fun j => unpack_symm g j i]

theorem pull_bi {c : Source.Config} (p : Play c) (z : X 4) :
    p.pull z = bi (jac p.phi z) (jac p.phi z) (p.G z) := /-impl-/ by rw [bi_apply]; rfl

theorem bi_deriv {a : ℝ → Mat 4} {g : ℝ → Ten ℝ} {a' : Mat 4} {g' : Ten ℝ}
    (ha : HasDerivAt a a' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun t => bi (a t) (a t) (g t))
      ((2 : ℝ) • bi a' (a 0) (g 0) + bi (a 0) (a 0) g') 0 := /-impl-/ by
  have hb := ContinuousLinearMap.hasDerivAt_of_bilinear (B := bi) (fun _ => ha) (fun _ => ha)
  refine (hb.clm_apply hg).congr_deriv ?_
  simp only [add_apply, two_smul, bi_symm (a 0) a']

theorem bi_reg {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {k : ℕ∞} {d : D} {a b : D → Mat 4} {g : D → Ten ℝ}
    (ha : CAt k a d) (hb : CAt k b d) (hg : CAt k g d) :
    CAt k (fun z => bi (a z) (b z) (g z)) d := /-impl-/
  (bi.isBoundedBilinearMap.contDiff.comp₂_contDiffAt ha hb).clm_apply hg

/-! ## Mixed differentiation -/

theorem jac_deriv {f : ℝ → VecF} {z : X 4}
    (hf : CAt 2 (fun u => f u.1 u.2) (0, z)) :
    HasDerivAt (fun t => jac (f t) z) (jac (fun y => deriv (f · y) 0) z) 0 := /-impl-/ by
  apply hasDerivAt_pi.mpr; intro i
  apply hasDerivAt_pi.mpr; intro j
  simp only [jac_apply, ← pd_real, ← pd_interchange f hf]
  exact hasDerivAt_pi.mp ((hf.pd_snd j le_rfl).left.diff1.hasDerivAt) i

/-! ## Plots of plays -/

variable {c : Source.Config} {z : X 4} {k : ℕ∞}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Play c}

/-- Joint regularity at the points involved in pulling back to `z`.
We center the plot parameter at zero. No regularity on feeds here. -/
structure Plot (k : ℕ∞) (q : E → Play c) (z : X 4) : Prop where
  valid : ((q 0).pose (z 0)).Valid
  slots : CAt k (fun r => (q r.1).slots r.2) (0, z 0)
  g : CAt k (fun r => (q r.1).g r.2) (0, (q 0).phi z)

theorem plot_phi
    (hv : ((q 0).pose (z 0)).Valid)
    (hs : CAt k (fun r => (q r.1).slots r.2) (0, z 0)) :
    CAt k (fun r => (q r.1).phi r.2) (0, z) := /-impl-/ by
  have ht : CAt k (fun r => r.2 0) ((0 : E), z) :=
    CAt.clm contDiffAt_snd (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ)
  have hp := CAt.thenPost (contDiffAt_fst.prodMk ht) hs
  exact ht.xcons (CAt.thenPost (hp.fst.fst.prodMk contDiffAt_snd.xtail)
    ((hv.smooth_fwd _).lower le_top))

namespace Plot
variable (h : Plot k q z)
include h

theorem phi : CAt k (fun r => (q r.1).phi r.2) (0, z) := /-impl-/ plot_phi h.valid h.slots

theorem G : CAt k (fun r => (q r.1).G r.2) (0, z) := /-impl-/
  CAt.thenPost (contDiffAt_fst.prodMk h.phi) h.g

theorem pull {j : ℕ∞} (hj : j + 1 ≤ k) :
    CAt j (fun r => (q r.1).pull r.2) (0, z) := /-impl-/ by
  simp only [pull_bi]
  have ha := (h.phi.fderiv_snd hj).clm Mat.clmEquiv.symm.toContinuousLinearMap
  exact bi_reg ha ha (h.G.lower ((le_self_add ..).trans hj))

end Plot

/-! ## Affine variations -/

/-- On this line `linPull` is just a parameter derivative of `pull`
(the feed has no effect). -/
@[expose] def line (p : Play c) (u : Feed ℝ) (x : Run c ℝ) (a : ℝ) : Play c :=
  p.withVars (p.feed + a • u) (p.path + a • x)

theorem line_zero (p : Play c) (u : Feed ℝ) (x : Run c ℝ) :
    line p u x 0 = p := /-impl-/ by simp [line, Play.withVars]

variable {p : Play c} {x y : Run c ℝ}

theorem affine {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {e : E} (hf : CAt k f e) (hg : CAt k g e) :
    CAt k (fun z => f z.2 + z.1 • g z.2) ((0 : ℝ), e) := /-impl-/
  (hf.chain contDiffAt_snd).add (contDiffAt_fst.smul (hg.chain contDiffAt_snd))

/-- Local hypotheses on a play and a variation. -/
structure Spot (k : ℕ∞) (p : Play c) (x : Run c ℝ) (z : X 4) : Prop where
  valid : (p.pose (z 0)).Valid
  slots : CAt k p.slots (z 0)
  slots' : CAt k x.slots (z 0)
  g : CAt k p.g (p.phi z)
  g' : CAt k x.g (p.phi z)

theorem lin_phi_reg (hv : (p.pose (z 0)).Valid)
    (hp : CAt k p.slots (z 0)) (hx : CAt k x.slots (z 0)) :
    CAt k (p.linPhi x) z := /-impl-/ by
  have ht : CAt k (fun u => u 0) z :=
    CAt.clm contDiffAt_id (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ)
  have hs := (ht.thenPost hp).fst.fst
  have hh := CAt.thenPost (hs.prodMk contDiffAt_id.xtail)
    ((hv.smooth_fwd _).fderiv_c le_top)
  have hd : CAt k (p.displace x) z :=
    (CAt.const 0).xcons (hh.clm_apply ((ht.thenPost hx).fst.fst.prodMk (CAt.const 0)))
  exact hd.congr ((hs.continuousAt.eventually hv.eventually).mono
    fun _ h => Play.linPhi_eq x h)

namespace Spot
variable (h : Spot k p x z)
include h

theorem lower {l : ℕ∞} (hl : l ≤ k) : Spot l p x z := /-impl-/
  ⟨h.valid, h.slots.lower hl, h.slots'.lower hl, h.g.lower hl, h.g'.lower hl⟩

theorem phi : CAt k p.phi z := /-impl-/ Source.chart_reg h.slots.fst.fst h.valid

theorem linPhi : CAt k (p.linPhi x) z := /-impl-/
  lin_phi_reg h.valid h.slots h.slots'

theorem ev (hk : k ≠ ⊤) : ∀ᶠ u in 𝓝 z, Spot k p x u := /-impl-/ by
  have ht : ContinuousAt (fun y => y 0) z := (continuous_apply 0).continuousAt
  filter_upwards [ht.eventually (h.slots.ev hk), ht.eventually (h.slots'.ev hk),
    h.phi.continuousAt.eventually (h.g.ev hk), h.phi.continuousAt.eventually (h.g'.ev hk),
    ht.eventually (h.slots.fst.fst.continuousAt.eventually h.valid.eventually)]
    with u a b g g' v using ⟨v, a, b, g, g'⟩

theorem plot (u : Feed ℝ) : Plot k (line p u x) z := /-impl-/ by
  constructor
  · rw [line_zero]; exact h.valid
  · exact affine h.slots h.slots'
  · rw [line_zero]
    exact affine h.g h.g'

theorem linG_eq (hk : 1 ≤ k) :
    p.linG x z = x.g (p.phi z) + fderiv ℝ p.g (p.phi z) (p.linPhi x z) := /-impl-/ by
  rw [Play.linPhi_eq x h.valid]
  exact Play.linG_eq h.valid (h.g.diff hk) (h.g'.diff hk)

/-- Differentiate the two Jacobians and the composed metric. -/
theorem formula (hk : 2 ≤ k) :
    p.linPull x z =
      (2 : ℝ) • bi (jac (p.linPhi x) z) (jac p.phi z) (p.G z) +
        bi (jac p.phi z) (jac p.phi z) (p.linG x z) := /-impl-/ by
  have ha : HasDerivAt (fun t => jac (line p 0 x t).phi z) (jac (p.linPhi x) z) 0 :=
    jac_deriv (f := fun t => (line p 0 x t).phi) ((h.plot 0).phi.lower hk)
  have hb : HasDerivAt (fun t => (line p 0 x t).G z) (p.linG x z) 0 :=
    ((h.plot 0).G.left.diff (le_trans (by decide) hk)).hasDerivAt
  change deriv (fun t => (line p 0 x t).pull z) 0 = _
  simp only [pull_bi]
  rw [(bi_deriv ha hb).deriv, line_zero]

/-- Loses only one derivative (the Jacobian).
The joint plot estimate alone would suggest a further loss to variation. -/
theorem pull_reg (hk : 2 ≤ k) {j : ℕ∞} (hj : j + 1 ≤ k) :
    CAt j (p.linPull x) z := /-impl-/ by
  have ht := h.lower ((le_self_add ..).trans hj)
  have ha := jac_reg (h.phi.lower hj)
  have germ := (h.lower hk).ev (by decide)
  have hG : CAt j (p.linG x) z := by
    have hd := (ht.phi.thenPost (h.g.fderiv_c hj)).clm_apply ht.linPhi
    exact CAt.congr ((ht.phi.thenPost ht.g').add hd)
      (germ.mono fun _ h => h.linG_eq (by decide))
  have hb := bi_reg (jac_reg (h.linPhi.lower hj)) ha (ht.phi.thenPost ht.g)
  exact CAt.congr (((CAt.const (2 : ℝ)).smul hb).add (bi_reg ha ha hG))
    (germ.mono fun _ h => h.formula le_rfl)

end Spot

/-! ## Linearity, by testing on planes -/

-- begin internal

private theorem affine₂ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g h : E → F} {e : E} (hf : CAt k f e) (hg : CAt k g e) (hh : CAt k h e) :
    CAt k (fun z => f z.2 + (z.1.1 • g z.2 + z.1.2 • h z.2)) ((0 : ℝ × ℝ), e) :=
  (hf.chain contDiffAt_snd).add ((contDiffAt_fst.fst.smul (hg.chain contDiffAt_snd)).add
    (contDiffAt_fst.snd.smul (hh.chain contDiffAt_snd)))

-- end internal

/-- On any two-dimensional span, exposed linearity via pullback along the plane. -/
theorem Spot.combo (hx : Spot 2 p x z) (hy : Spot 2 p y z) (a b : ℝ) :
    p.linPull (a • x + b • y) z = a • p.linPull x z + b • p.linPull y z := /-impl-/ by
  let q (r : ℝ × ℝ) := p.withVars p.feed (p.path + (r.1 • x + r.2 • y))
  have e : q 0 = p := by simp [q, Play.withVars]
  have h : Plot 2 q z := by
    constructor
    · rw [e]; exact hx.valid
    · exact affine₂ hx.slots hx.slots' hy.slots'
    · rw [e]; exact affine₂ hx.g hx.g' hy.g'
  have hf := (h.pull (j := 1) le_rfl).left.diff1
  let D := fderiv ℝ (fun r => (q r).pull z) 0
  have hD (a b : ℝ) : D (a, b) = p.linPull (a • x + b • y) z := by
    symm
    simpa only [q, zero_add, Prod.smul_mk, smul_eq_mul, mul_smul,
      Play.linPull, Play.lin, smul_add, smul_zero, add_zero] using (hf.along_line (a, b)).deriv
  rw [← hD, show (a, b) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) by simp,
    map_add, map_smul, map_smul, hD, hD]
  simp

/-! ## Physical Lie term -/

-- begin internal

private theorem j_shift (g : TenF) (v : VecF) (z : X 4) (hv : v z 0 = 0) :
    JPhys (fun q => -q 0) g v z =
    fderiv ℝ g z (v z) + (2 : ℝ) • bi (jac v z) (Mat.one 4) (g z) := by
  rw [JPhys, Frozen.J, Raw.J, fderiv_eq_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    change v z k • (pd k g z + (2 * pd k (fun q : X 4 => -q 0) z) • g z) = v z k • _
    by_cases hk : k = 0
    · subst k; rw [hv, zero_smul, zero_smul]
    rw [pd_neg, pd_proj_coord, ite_eq_right (Ne.symm hk), neg_zero, mul_zero, zero_smul, add_zero]
  · rw [bi_apply, Mat.mm_one]
    congr 2
    funext i j
    simp only [Raw.mv, Mat.mm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_comm, unpack_symm _ j k]
    rfl

private theorem pull_sym_bi (a b : Mat 4) (r : Ten ℝ) :
    pullSym a (bi b (Mat.one 4) r) = bi (b.mm a) a r := by
  rw [bi_apply, pullSym_pack, Mat.pull, Mat.mm_one, bi_apply,
    Mat.tp_mm, Mat.mm_assoc, Mat.mm_assoc]

-- end internal

/-- Variable-chart differentiation of the tensor amounts to pulling
after adding the physical Lie derivative. The generator `linPhi ∘ psi`
has no time component; the conformal-factor commutator therefore vanishes.
`j_shift` computes the resulting physical term explicitly. -/
theorem Spot.phys (h : Spot k p x z) (hk : 2 ≤ k) :
    p.linPull x z = pullTen p.phi
      (x.g + JPhys (fun q => -q 0) p.g (p.linPhi x ∘ p.psi)) z := /-impl-/ by
  let v := p.linPhi x ∘ p.psi
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  have hz : p.psi (p.phi z) = z := Source.unchart_chart h.valid
  have hψ : CAt k p.psi (p.phi z) := Source.unchart_reg h.slots.fst.fst h.valid
  have hv : CAt k v (p.phi z) := hψ.thenPost (by rw [hz]; exact h.linPhi)
  have e : v ∘ p.phi =ᶠ[𝓝 z] p.linPhi x :=
    ((h.lower hk).ev (by decide)).mono fun u hu =>
      congrArg (p.linPhi x) (Source.unchart_chart hu.valid)
  have e₀ : v (p.phi z) = p.linPhi x z := e.self_of_nhds
  have ht : v (p.phi z) 0 = 0 := by rw [e₀, Play.linPhi_eq x h.valid]; rfl
  rw [pullTen_eq, Pi.add_apply, j_shift _ v _ ht, e₀, ← add_assoc, ← h.linG_eq hk1,
    map_add, map_smul, pull_sym_bi, ← jac_comp (hv.diff hk1) (h.phi.diff hk1),
    jac_congr e, add_comm, h.formula hk]
  congr 1
  rw [bi_apply, ← Mat.pull]
  rw [← unpack_pullSym, pack_unpack]

/-! ## Pass to slabs -/

variable {I : Set ℝ}

theorem spot (hp : p.Solves) (hx : p.Reg I c.W x) (hz : z ∈ p.slab I) :
    Spot c.W p x z := /-impl-/
  ⟨hp.charts.pose_valid _, hp.sol.reg.slots _ trivial, hx.slots _ hz.2,
    hp.sol.reg.g _ ⟨z, ⟨hz.1, trivial⟩, rfl⟩, hx.g _ ⟨z, hz, rfl⟩⟩

theorem lo [c.Ready] (hp : p.Solves) (hx : p.Reg I c.W x) (hz : z ∈ p.slab I) :
    Spot 2 p x z := /-impl-/
  (spot hp hx hz).lower c.two_W

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pull
