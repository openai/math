module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Wind
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Wind -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.GasPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCvJetIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstReductionGasIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore

-- internal

/-!
# Local gas operators

* Relations between angular and packed regularity; uses GasPack.
* The moment and its variation: algebra and convergence.
* Conservation of matter: `D_mom`. Its first variation: `D_dmom`.
  We give versions with sources, i.e., relating divergence to
  moments against the left hand side of the transport equation.

See also `Wind` for the transport operator itself.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Est

open MeasureTheory

section Packing

variable {d w : ℕ} {b : X d → X 3 → ℝ}

theorem Gas.rep (hb : Gas w b) : RepGas w b :=
  ⟨hb.zeroX, hb.zeroP, hb.hom⟩

variable {n : ℕ∞}

theorem thaws_const {d : ℕ} {b : X d → X 3 → ℝ} :
    Thaws n b b ↔ Glaze n b := /-impl-/
  ⟨fun h _ _ x p => (h _ _ x p _ _ cv_const cv_const).reg,
    fun h _ _ x p _ _ u v => .fixed (h _ _ x p) (u.prodMk_nhds v)⟩

theorem pack_frost {b : ℋ (X d → X 3 → ℝ)} {b₀ : X d → X 3 → ℝ}
    (hb : Ev (RepGas w b)) (hb₀ : RepGas w b₀) {n : ℕ∞} :
    Frost n (pack b) (pack b₀) ↔ Thaws n b b₀ := /-impl-/
  ⟨Sheath.unpack_converges hb hb₀, Sheath.pack_converges⟩

/-- Packed regularity is equivalent to ordinary regularity. -/
theorem RepGas.glaze (hb : RepGas w b) {n : ℕ∞} :
    Glaze n b ↔ Gear.C n (pack b) := /-impl-/ by
  change _ ↔ pack b 0 = 0 ∧ COn _ _ _
  rw [and_iff_right (Sheath.pack_origin _), ← frost_const, pack_frost (Ev.all hb) hb, thaws_const]

theorem packed_eval (d w : ℕ) (s : ℝ) (hs : (d+3)/2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : X d → X 3 → ℝ), RepGas w b →
      ∀ r, DSS.Ub s (pack b) r → ∀ x p, len p = 1 → |b x p| ≤ C * r := /-impl-/ by
  obtain ⟨B, hB, eval⟩ := DSS.ub_eval (d+3) ℝ s (by push_cast; exact hs)
  obtain ⟨ρ, hρ, hw⟩ := exists_window
  have hp : 0 < ρ := zero_lt_one.trans hρ
  have hc : 0 < |ρ^w / window ρ| * B :=
    mul_pos (abs_pos.mpr (div_ne_zero (pow_ne_zero _ hp.ne') hw)) hB
  refine ⟨_, hc, fun b hb r h x p he => ?_⟩
  by_cases hx : x = 0
  · rw [hx, hb.zeroX, abs_zero]
    exact mul_nonneg hc.le h.nonneg
  rw [Sheath.unpack hb hw hx (len_pos.mp (by rw [he]; norm_num)), abs_mul, he, div_one,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (eval h (Sheath.lift_ne hx)) (abs_nonneg _)

theorem RepGas.gas_of_has {k : ℕ} {s : ℝ}
    (hb : RepGas w b) (hk : 0 < k) (hs : 1 + (d+3)/2 < s)
    (hp : DSS.Has k s (pack b)) : Gas w b := /-impl-/ by
  obtain ⟨_, _, eval⟩ := packed_eval d w s (by linarith only [hs])
  refine ⟨hb.zeroX, hb.zeroP, hb.hom, hb.glaze.mpr ⟨Sheath.pack_origin _, ?_⟩,
    _, eval b hb _ (hp.bd.ub hk)⟩
  simpa using DSS.Has.cOn (n := 1) hp (by push_cast; linarith only [hs])

theorem br_gas {k : ℕ} (hk : 0 < k) {b : Br}
    (hb : Gear.Has k 6 b) :
    Gas 4 b := /-impl-/
  RepGas.gas_of_has hb.1 hk (by norm_num) hb.2

theorem launch_gas {k : ℕ} (hk : 0 < k) {b : GasDir}
    (hb : Gear.Has k 6 b) :
    Gas 2 b := /-impl-/
  RepGas.gas_of_has hb.1 hk (by norm_num) hb.2

end Packing

-- begin internal

open Angular Function Filter Topology

-- end internal

section Initial

variable {b : Br}

theorem RepGas.initial {w : ℕ} (hb : RepGas w b) : RepGas w (initial b) := /-impl-/
  ⟨fun p => by simp [Red.initial, hb.zeroX], fun _ => hb.zeroP _, fun _ => hb.hom _⟩

theorem RepGas.mul {d m n : ℕ} {b c : X d → X 3 → ℝ}
    (hb : RepGas m b) (hc : RepGas n c) : RepGas (m+n) (b*c) := /-impl-/
  ⟨by simp [hb.zeroX], by simp [hb.zeroP], fun x p t ht => by
    simp only [Pi.mul_apply, hb.hom x p t ht, hc.hom x p t ht, pow_add]
    ring⟩

variable {n : ℕ∞} {b : ℋ Br} {b₀ : Br}

theorem Thaws.initial (hb : Thaws n b b₀) :
    Thaws n (initial b) (initial b₀) := /-impl-/ by
  intro x p hx hp _ _ cx cp
  let f := fun z : X 3 × X 3 => (X.cons 0 z.1, z.2)
  have c := CvJet.fixed (by unfold f; est : CAt n f (x, p)) (cx.prodMk_nhds cp)
  have q : X.cons 0 x ≠ 0 := fun e => hx (by simpa using congrArg X.tail e)
  exact (hb _ _ q hp _ _ c.val.fst_nhds cp).comp (f := f) (f₀ := f) c

end Initial

section Moments
open Extensions HasIntegral.Extensions

variable {g h k : Met} {b c : Br} {x : X 4}

variable {m : Mat 4} {p : X 3}

-- begin internal

private theorem smoothVel (hm : Temporal m) (hp : p ≠ 0) :
    CAt ⊤ (fun z : Mat 4 × X 3 => Ray.vel z.1 0 z.2) (m, p) :=
  (Ray.vel_reg hm ((Ray.radicand_zero_pos hm).mpr hp)).comp
    (f := fun z : Mat 4 × X 3 => (z.1, (0 : ℝ), z.2)) (m, p) (by fun_prop)

-- end internal

theorem smoothKernel (hm : Temporal m) (hp : p ≠ 0) :
    CAt ⊤ (Function.uncurry kernel) (m, p) := /-impl-/ by
  let v := fun z : Mat 4 × X 3 => Ray.vel z.1 0 z.2
  have hv : CAt ⊤ v (m, p) := smoothVel hm hp
  change CAt _ (fun z i j => v z i * v z j / v z 0) _
  est
  exact (Ray.vel_pos hm ((Ray.radicand_zero_pos hm).mpr hp)).ne'

-- begin internal

private theorem mom_eq : mom g b x = ∫ p, b x p • kernel (g x) p ∂angle := by
  simp only [mom, Angular.integral_eq, mul_smul]

private theorem dmom_angle (hg : ∀ p ∈ belt, CAt 1 (uncurry kernel) (g x, p))
    (hb : ∀ p ∈ belt, ContinuousAt (b x) p) :
    HasIntegral angle (fun p => b x p • fderiv ℝ (fun m => kernel m p) (g x) (h x))
      (dmom g h b x) := by
  let v p := (p, b x p)
  have cv : ContinuousOn v belt :=
    fun p hp => (continuousAt_id.prodMk (hb p hp)).continuousWithinAt
  have cm : AEMeasurable v angle := by
    rw [← Measure.restrict_eq_self_of_ae_mem ae_belt]
    exact cv.aemeasurable compact.measurableSet
  let := Axes.ofBasis (Module.finBasis ℝ (Mat 4))
  have j : IntJet 1 angle (fun m p => b x p • kernel m p) (g x) := by
    refine intJet_compact_param (f := fun m q => q.2 • kernel m q.1) cm
      (compact.image_of_continuousOn cv) (ae_belt.mono fun _ h => ⟨_, h, rfl⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact contDiffAt_snd.snd.smul ((hg p hp).comp
      (f := fun z : Mat 4 × X 3 × ℝ => (z.1, z.2.1)) (g x, v p) (by fun_prop))
  simp only [dmom, mom_eq, Pi.add_apply, Pi.smul_apply]
  rw [pd_real, (j.reg.diff1.along_line (h x)).deriv]
  apply (j.has_fderiv_apply le_rfl (h x)).congr
  refine .of_forall fun p => ?_
  change (fderiv ℝ (b x p • fun m => kernel m p) _ _) = _
  rw [fderiv_const_smul_field]
  rfl

private theorem has_mom (hg : Temporal (g x)) (hb : ∀ p, p ≠ 0 → ContinuousAt (b x) p) :
    HasIntegral angle (fun p => b x p • kernel (g x) p) (mom g b x) :=
  ⟨Angular.int fun p hp => (hb p hp).smul (smoothKernel hg hp).right.continuousAt, mom_eq.symm⟩

-- end internal

/-- Moment variation formula. -/
theorem dmom_eq (hg : Temporal (g x))
    (hb : ∀ p, p ≠ 0 → ContinuousAt (b x) p) :
    dmom g h b x = ∫ p, (shell p * b x p) •
      (fderiv ℝ (fun m => kernel m p) (g x) (h x)) := /-impl-/ by
  have d := dmom_angle (g := g) (h := h)
    (fun p hp => (smoothKernel hg (ne_zero hp)).lower le_top)
    (fun p hp => hb p (ne_zero hp))
  simp only [← d.eq, Angular.integral_eq, mul_smul]

theorem mom_lin (s t : ℝ) (hg : Temporal (g x))
    (hb : ∀ p, p ≠ 0 → ContinuousAt (b x) p)
    (hc : ∀ p, p ≠ 0 → ContinuousAt (c x) p) :
    mom g (s • b + t • c) x = s • mom g b x + t • mom g c x := /-impl-/ by
  rw [mom_eq]
  apply HasIntegral.eq
  apply (((has_mom hg hb).smul s).add ((has_mom hg hc).smul t)).congr
  exact .of_forall fun p => by simp [add_smul, mul_smul]

theorem dmom_lin (s t : ℝ) (hg : Temporal (g x))
    (hb : ∀ p, p ≠ 0 → ContinuousAt (b x) p) :
    dmom g (s • h + t • k) b x = s • dmom g h b x + t • dmom g k b x := /-impl-/ by
  have d (h : Met) := dmom_angle (g := g) (h := h)
    (fun p hp => (smoothKernel hg (ne_zero hp)).lower le_top)
    (fun p hp => hb p (ne_zero hp))
  apply (d _).unique
  apply (((d h).smul s).add ((d k).smul t)).congr
  refine .of_forall fun p => ?_
  simp [smul_add, ← smul_assoc, mul_comm]

theorem mom_scale (t : ℝ) :
    mom (Gear.scale t g) (Gear.scale t b) = Gear.scale t (mom g b) :=
  rfl

theorem dmom_scale (t : ℝ) :
    dmom (Gear.scale t g) (Gear.scale t h) (Gear.scale t b) = Gear.scale t (dmom g h b) :=
  rfl

theorem RepGas.mom_zero {w : ℕ} (hb : RepGas w b) : mom g b 0 = 0 := /-impl-/ by
  simp [mom, hb.zeroX]

theorem RepGas.dmom_zero {w : ℕ} (hb : RepGas w b) : dmom g h b 0 = 0 := /-impl-/ by
  simp [dmom, hb.mom_zero]

-- begin internal

private theorem entry {f : X 3 → Mat 4} {x : Mat 4} (hf : HasIntegral angle f x) (i j) :
    HasIntegral angle (fun p => f p i j) (x i j) :=
  (hf.clm (.proj i)).clm (.proj j)

-- end internal

theorem mom_symm : (mom g b).Symm := /-impl-/ by
  intro x i j
  rw [mom_eq]
  by_cases h : Integrable (fun p => b x p • kernel (g x) p) angle
  · apply (entry h.hasIntegral i j).unique
    apply (entry h.hasIntegral j i).congr
    exact .of_forall fun p => by simp [kernel, mul_comm]
  · rw [integral_undef h]; rfl

theorem dmom_symm : (dmom g h b).Symm := /-impl-/ by
  intro x i j
  let f (s : ℝ) := mom (g + s • h) b x
  change pd () f 0 i j = pd () f 0 j i
  by_cases d : DifferentiableAt ℝ f 0
  · rw [← pd_mat_entry _ d i j, ← pd_mat_entry _ d j i,
      show (fun s => f s i j) = (fun s => f s j i) from
      funext fun s => mom_symm x i j]
  · rw [pd, fderiv_zero_of_not_differentiableAt d]; rfl

end Moments

section Limits

variable {n : ℕ∞} {g h : ℋ Met} {g₀ h₀ : Met} {b : ℋ Br} {b₀ : Br}

theorem Thaws.mom (hb : Thaws n b b₀)
    (hg : Frost n g g₀) (ht : Temp g₀) :
    Frost n (mom g b) (mom g₀ b₀) := /-impl-/ by
  intro x₀ hx x cx
  simp_rw [show ∀ g b, Red.mom g b = fun x => ∫ p, b x p • kernel (g x) p ∂angle from
    fun _ _ => funext fun _ => mom_eq]
  refine (cvJet_integral_compact compact ae_belt (fun p₀ hp p _ cp => ?_)).2
  have i := CvJet.id (k := n) (cx.prodMk_nhds cp)
  have a := (hg _ hx _ cx).comp i.fst
  exact (hb _ _ hx (ne_zero hp) _ _ cx cp).smul
    ((a.prodMk i.snd).smooth ((smoothKernel (ht _ hx) (ne_zero hp)).lower le_top))

/-- No derivative loss in differentiating with respect to the metric:
the derivative goes on the (fixed smooth) kernel. After integrating,
identify the germ: nearby the formula `dmom_angle` is applicable even
though we did not assume temporal metric along the sequence. -/
theorem Thaws.dmom (hb : Thaws n b b₀)
    (hg : Frost n g g₀) (ht : Temp g₀)
    (hh : Frost n h h₀) :
    Frost n (dmom g h b) (dmom g₀ h₀ b₀) := /-impl-/ by
  intro x₀ hx x cx
  let F (g h : Met) (b : Br) x p :=
    b x p • fderiv ℝ (fun m => kernel m p) (g x) (h x)
  have c : CvJet n (fun x => ∫ p, F g h b x p ∂angle) x
      (fun x => ∫ p, F g₀ h₀ b₀ x p ∂angle) x₀ := by
    refine (cvJet_integral_compact compact ae_belt (fun p₀ hp p _ cp => ?_)).2
    have i := CvJet.id (k := n) (cx.prodMk_nhds cp)
    have A := (hg _ hx _ cx).comp i.fst
    have B := (smoothKernel (ht _ hx) (ne_zero hp)).fderiv_fst (l := n) le_top
    exact (hb _ _ hx (ne_zero hp) _ _ cx cp).smul
      (((A.prodMk i.snd).smooth B).eval ((hh _ hx _ cx).comp i.fst))
  apply c.congr
  · refine Spillover.germ ?_ cx
    intro y cy
    have H : Ev (∀ p ∈ belt, CAt 1 (uncurry kernel) (g y, p) ∧ ContinuousAt (b y) p) := by
      refine Ev.forall_imp.mpr fun p hp => ?_
      obtain ⟨p₀, hp₀, cp⟩ := exists_cv_mem compact hp
      rw [Ev.and_iff]
      constructor
      · exact ((hg _ hx _ cy).val.prodMk_nhds cp).eventually
          (((smoothKernel (ht _ hx) (ne_zero hp₀)).lower (l := 1) le_top).ev (by simp))
      · exact ((hb _ _ hx (ne_zero hp₀) _ _ cy cp).uc 0 zero_le).mono fun e => e.right.continuousAt
    exact H.mono fun e => (dmom_angle (fun p hp => (e p hp).1) (fun p hp => (e p hp).2)).eq.symm
  · filter_upwards [eventually_ne_nhds hx] with y hy
    exact (dmom_angle (fun p hp => (smoothKernel (ht _ hy) (ne_zero hp)).lower le_top)
      (fun p hp => (hb _ _ hy (ne_zero hp) _ _ cv_const cv_const).reg.right.continuousAt)).eq.symm

end Limits

/-! ## Conservation

Proof strategy for the divergence with the momentum integral:
write transport along the wind w as a phase-space divergence
(`hamilton`, `flux`), and use parallel transport of velocity v
along w (`parallel`). Thus transport on the physical gas (b divided
by squared radius), times v, is a phase-space divergence with a
connection correction (`point`). The momentum divergence integrates
to zero by our angular IBP (`wash`); what remains gives the divergence
on densities applied to the stress-energy. Note the normalizations:
`tr` and `D` include a radius cubed, and the physical stress density
is the moment divided by squared radius.

Then to linearize in the metric (`dconservation`), use the formula
for variation of the divergence operator, and differentiate under
the integral. At a point where transport vanishes, terms from varying
v on the RHS do not contribute. Add a variation in b by linearity.
-/

section Conservation
open scoped TensRing

variable {g h : Met} {b δ : Br} {x : X 4}

-- begin internal

variable {p : X 3}

private def v (g : Met) (z : RayPt) := Ray.vel (g z.1) 0 z.2
private def w (g : Met) := uncurry (wind g)

private theorem cv (hg : TemporalAt 2 g x) (hp : p ≠ 0) : CAt 1 (v g) (x, p) :=
  ((smoothVel hg.temporal hp).lower le_top).comp (f := fun z => (g z.1, z.2)) (x, p)
    (((hg.of_le (by decide)).smooth.comp (x, p) contDiffAt_fst).prodMk contDiffAt_snd)

private theorem good (hg : TemporalAt 2 g x) (hp : p ≠ 0) :
    Ray.Good g 0 (x 0) (x.tail, p) :=
  Ray.good_null.mpr ⟨by simpa [Ray.event], hp⟩

private theorem base (hg : TemporalAt 2 g x) (hp : p ≠ 0) :
    (w g (x, p)).1 = (v g (x, p) 0)⁻¹ • v g (x, p) := by
  have e := (good hg hp).base
  rw [(good hg hp).tick_eq] at e
  simpa only [Ray.velocity, Ray.event, X.cons_tail] using! e

private theorem parallel (hg : TemporalAt 2 g x) (hp : p ≠ 0) :
    fderiv ℝ (v g) (x, p) (w g (x, p)) =
      -((conn g x (w g (x, p)).1).mv (v g (x, p))) := by
  have h : Ray.Good g (fun _ => 0) (x 0) (x.tail, p) := good hg hp
  have a := h.flows.along (I := Set.univ)
  have P := a.parallel
  have d := a.phase
  have B := a.base
  simp only [Coord.CovAt, id_eq, Ray.flow_self, one_mul, one_smul, ← h.base,
    hasDerivWithinAt_univ, zero_sub] at P B d
  simp only [Ray.velocity, Ray.event, X.cons_tail] at P
  let y t := Ray.flow g 0 (x 0) t (x.tail, p)
  let z t := (Ray.event t (y t), (y t).2)
  have z0 : z (x 0) = (x, p) := by simp [z, y, Ray.event, Ray.flow_self]
  have dz : HasDerivAt z (w g (x, p)) (x 0) := B.prodMk d.snd
  exact (((cv hg hp).diff1.hasFDerivAt).comp_hasDerivAt_of_eq _ dz z0.symm).unique P

private theorem hamilton (hg : TemporalAt 2 g x) (hp : p ≠ 0) :
    CAt 1 (w g) (x, p) ∧
    ∑ i, pd i (fun z => Axes.coord i (w g z)) (x, p) = 0 := by
  have c := regHam hg.smooth ((smoothHam hg.temporal hp).lower le_top)
  let f (z : RayPt) := (X.cons 1 (fun i => pd (.inr i) (Ham g) z),
    fun i : Fin 3 => -pd (.inl i.succ) (Ham g) z)
  have e : w g =ᶠ[𝓝 (x, p)] f :=
    (c.ev (by simp)).mono fun _ d => windHam (d.lower (by decide))
  have cf : CAt 1 f (x, p) := by unfold f; est
  refine ⟨cf.congr e, ?_⟩
  have E (i) : pd i (fun z => Axes.coord i (w g z)) (x, p) =
      pd i (fun z => Axes.coord i (f z)) (x, p) :=
    pd_congr i (e.fun_comp (Axes.coord i))
  simp only [E, f, Fintype.sum_sum_type]
  rw [Fin.sum_univ_succ]
  simp [pd_neg, pd_comm (.inl _) (.inr _) c]

private theorem flux (hg : TemporalAt 2 g x) (hp : p ≠ 0)
    {u : RayPt → ℝ} (cu : CAt 1 u (x, p)) :
    fderiv ℝ u (x, p) (w g (x, p)) =
      (∑ j, pd j (fun y => (w g (y, p)).1 j * u (y, p)) x) +
      ∑ j, pd j (fun p => (w g (x, p)).2 j * u (x, p)) p := by
  have c (i) : DifferentiableAt ℝ (fun z => Axes.coord i (w g z)) (x, p) :=
    (Axes.coord i).differentiableAt.comp _ (hamilton hg hp).1.diff1
  calc
    _ = ∑ i, pd i (fun z => Axes.coord i (w g z) * u z) (x, p) := by
      simp only [pd_mul _ (c _) cu.diff1, Finset.sum_add_distrib, ← Finset.sum_mul,
        (hamilton hg hp).2, zero_mul, zero_add]
      exact fderiv_eq_sum ..
    _ = _ := by
      simp only [Fintype.sum_sum_type, pd_inl _ ((c _).fun_mul cu.diff1),
        pd_inr _ ((c _).fun_mul cu.diff1)]
      rfl

private def u (g : Met) (b : Br) (i : Fin 4) (z : RayPt) :=
  dark b z * v g z i

private def stress (g : Met) (b : Br) (x : X 4) (p : X 3) : Mat 4 :=
  fun j i => (w g (x, p)).1 j * u g b i (x, p)

private def stream (g : Met) (b : Br) (i : Fin 4) (j : Fin 3) (x : X 4) (p : X 3) :=
  (w g (x, p)).2 j * u g b i (x, p)

private theorem cdark {n : ℕ∞} (hx : x ≠ 0) (hb : CAt n (uncurry b) (x, p)) :
    CAt n (dark b) (x, p) :=
  (shade_reg hx).mul hb

private theorem cu (hg : TemporalAt 2 g x) (hx : x ≠ 0) (hb : Gas 4 b)
    (hp : p ≠ 0) (i) : CAt 1 (u g b i) (x, p) :=
  (cdark hx (hb.reg _ _ hx hp)).mul (contDiffAt_pi.mp (cv hg hp) i)

private theorem point (hg : TemporalAt 2 g x) (hx : x ≠ 0) (hb : Gas 4 b)
    (hp : p ≠ 0) (i : Fin 4) :
    tr g b x p * v g (x, p) i =
    len x ^ 3 *
      (((∑ j, pd j (fun x => stress g b x p j i) x) + ∑ j, pd j (stream g b i j x) p)
        + ∑ j, ∑ k, christ g x i j k * stress g b x p j k) := by
  have e : fderiv ℝ (u g b i) (x, p) (w g (x, p)) =
    ((∑ j, pd j (fun x => stress g b x p j i) x) + ∑ j, pd j (stream g b i j x) p) :=
      flux hg hp (cu hg hx hb hp i)
  have d := (cdark hx (hb.reg _ _ hx hp)).diff1
  have dv := (cv hg hp).diff1
  rw [← e, tr, ite_eq_right hp]
  unfold stress u
  rw [fderiv_fun_mul d (differentiableAt_pi.mp dv i), fderiv_apply dv]
  change len x ^ 3 * fderiv ℝ (dark b) (x, p) (w g (x, p)) * _ = _
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, parallel hg hp,
    ContinuousLinearMap.proj_apply, Pi.neg_apply, Mat.mv, conn, smul_eq_mul]
  tens_ring

private theorem wash (hg : TemporalAt 2 g x) (hx : x ≠ 0) (hb : Gas 4 b) (i j) :
    HasIntegral angle (pd j (stream g b i j x)) 0 := by
  apply pd_integral
  · intro p hp
    exact (contDiffAt_pi.mp (hamilton hg hp).1.right.snd j).mul (cu hg hx hb hp i).right
  intro p hp t ht
  have a := (wind_stretch (g := g) one_pos ht x p).2
  simp only [one_smul, Gear.scale_one] at a
  have b' := Ray.vel_dil (g x) 0 ht.le p
  rw [mul_zero] at b'
  simp only [stream, w, uncurry, u, dark, v, a, b', hb.hom x p t ht, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem has_stress (hg : TemporalAt 2 g x) (hx : x ≠ 0) (hb : Gas 4 b) :
    HasIntegral angle (stress g b x) ((len x)⁻¹ ^ 2 • mom g b x) := by
  have m := has_mom hg.temporal (g := g) (b := b) (fun p hp =>
    (hb.reg _ _ hx hp).right.continuousAt)
  apply (m.smul _).congr
  filter_upwards [ae_ne] with p hp
  ext i j
  simp only [kernel, div_eq_mul_inv, Pi.smul_apply, smul_eq_mul, stress, base hg hp,
    v, u, dark]
  ring

private theorem has_pdstress (hg : TemporalAt 2 g x) (hx : x ≠ 0) (hb : Gas 4 b) (j i) :
    HasIntegral angle (fun p => pd j (fun x => stress g b x p j i) x)
      (pd j (fun x => (len x)⁻¹ ^ 2 • mom g b x) x j i) := by
  have c (p) (hp : p ≠ 0) : CAt 1 (uncurry (stress g b)) (x, p) :=
    contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun i =>
      (contDiffAt_pi.mp (hamilton hg hp).1.fst j).mul (cu hg hx hb hp i)
  have s : (fun x => (len x)⁻¹ ^ 2 • mom g b x) =ᶠ[𝓝 x]
      fun x => ∫ p, stress g b x p ∂angle := by
    filter_upwards [hg.eventually (by simp), eventually_ne_nhds hx] with y g y0
    exact (has_stress g y0 hb).eq.symm
  rw [pd_congr _ s]
  have J := intJet_compact_measure compact ae_belt (fun p hp => c p (ne_zero hp))
  apply (entry (J.has_pd le_rfl j) j i).congr
  exact ae_ne.mono fun p hp => (pd_mat_entry j (c p hp).left.diff1 j i).symm

private theorem components {f : X 3 → X 4} {v : X 4}
    (h : ∀ i, HasIntegral angle (fun p => f p i) (v i)) :
    HasIntegral angle f v := by
  have e (x : X 4) : (∑ i, x i • axis (X 4) i) = x := Axes.expansion x
  have s := HasIntegral.sum (s := Finset.univ) (fun i _ => (h i).smul_right (axis (X 4) i))
  simpa only [e] using s

private theorem conservation (hg : TemporalAt 2 g x) (hx : x ≠ 0) (hb : Gas 4 b) :
    HasIntegral angle (fun p => tr g b x p • v g (x, p)) (D g (mom g b) x) := by
  apply components
  intro i
  have a := HasIntegral.sum (s := Finset.univ) (fun j _ => has_pdstress hg hx hb j i)
  have b₁ := HasIntegral.sum (s := Finset.univ) (fun j _ => wash hg hx hb i j)
  have c := HasIntegral.sum (s := Finset.univ) (fun j _ => HasIntegral.sum (s := Finset.univ)
    (fun k _ => (entry (has_stress hg hx hb) j k).smul (christ g x i j k)))
  have e := ((a.add b₁).add c).smul (len x ^ 3)
  rw [Finset.sum_const_zero, add_zero] at e
  exact e.congr (ae_ne.mono fun p hp => (point hg hx hb hp i).symm)

-- end internal

/-- Conservation law with sources. -/
theorem D_mom (hg : x ≠ 0 → TemporalAt 2 g x)
    (hb : Gas 4 b) :
    D g (mom g b) x = ∫ p, (shell p * tr g b x p) • Ray.vel (g x) 0 p := /-impl-/ by
  by_cases hx : x = 0
  · simp [hx, D_zero, trZero (.inl rfl)]
  rw [← (conservation (hg hx) hx hb).eq]
  simp [Angular.integral_eq, v, mul_smul]

-- begin internal

private theorem cMom {n : ℕ∞} (hg : TemporalAt n g x) (hh : CAt n h x)
    (hx : x ≠ 0) (hb : Glaze n b) :
    CAt n (fun z : ℝ × X 4 => mom (g + z.1 • h) b z.2) (0, x) := by
  simp_rw [mom_eq]
  refine (intJet_compact_measure compact ae_belt ?_).reg
  intro p hp
  have k : CAt n (uncurry kernel) (g x + (0 : ℝ) • h x, p) := by
    rw [zero_smul, add_zero]
    exact (smoothKernel hg.temporal (ne_zero hp)).lower le_top
  change CAt n (fun z : (ℝ × X 4) × X 3 => uncurry b (z.1.2, z.2) • uncurry kernel
    (g z.1.2 + z.1.1 • h z.1.2, z.2)) _
  est [hg.smooth, hb _ _ hx (ne_zero hp)]

private theorem persist (hg : TemporalAt 2 g x) (hh : CAt 2 h x) (hs : h.Symm) :
    ∀ᶠ t : ℝ in 𝓝 0, TemporalAt 2 (g + t • h) x := by
  filter_upwards [hg.metricAt.perturb hh (.of_forall hs),
    (metric_line_tendsto g h x).eventually hg.temporal.eventually] with t hm ht
  exact .of_metricAt hm (ht hm.symm.self_of_nhds)

private theorem sweep {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × X 3 → F} {a : E}
    (hf : CAt 1 f (a, p)) (v : E) :
    CAt 1 (fun z : ℝ × X 3 => f (a + z.1 • v, z.2)) (0, p) :=
  (show CAt 1 f (a + (0 : ℝ) • v, p) by simpa).comp
    (f := fun z => (a + z.1 • v, z.2)) (0, p) (by fun_prop)

private theorem RHSreg (hg : TemporalAt 2 g x) (hh : CAt 2 h x)
    (hx : x ≠ 0) (hb : Glaze 2 b) (hp : p ≠ 0) :
    CAt 1 (fun z : ℝ × X 3 => tr (g + z.1 • h) b x z.2) (0, p) ∧
      CAt 1 (fun z : ℝ × X 3 => v (g + z.1 • h) (x, z.2)) (0, p) := by
  constructor
  · have d := cdark hx (hb _ _ hx hp)
    have r := gustReady hg.temporal hp (hg.smooth.lower (by decide)) (hh.lower (by decide))
    refine CAt.congr ?_ r.line
    exact contDiffAt_const.mul
      (((d.fderiv_c le_rfl).comp (0, p) (contDiffAt_const.prodMk contDiffAt_snd)).clm_apply
        (sweep r.model (air h x)))
  · exact sweep ((smoothVel hg.temporal hp).lower le_top) (h x)

private theorem dconservation (G : TemporalAt 2 g x) (H : CAt 2 h x)
    (hs : h.Symm) (hx : x ≠ 0) (hb : Gas 4 b) (hb' : Glaze 2 b) (ht : tr g b x = 0) :
    CAt 1 (dmom g h b) x ∧
      HasIntegral angle (fun p => dtr g h b x p • v g (x, p))
        (D g (dmom g h b) x + dD g h (mom g b) x) := by
  have c := cMom G H hx hb'
  refine ⟨(c.pd_fst () le_rfl).right, ?_⟩
  have d := derD hx (G.of_le (by decide)).metricAt (H.lower (by decide)) (fun g => mom g b) c
  let f (t : ℝ) p := tr (g + t • h) b x p • v (g + t • h) (x, p)
  have j : IntJet 1 angle f 0 :=
    intJet_compact_measure compact ae_belt fun p hp =>
      let a := RHSreg G H hx hb' (ne_zero hp)
      a.1.smul a.2
  have E : (fun t => ∫ p, f t p ∂angle) =ᶠ[𝓝 0]
      (fun t => D (g + t • h) (mom (g + t • h) b) x) :=
    (persist G H hs).mono fun t g => (conservation g hx hb).eq
  have j' := j.has_pd le_rfl ()
  rw [pd_congr _ E, pd_real, d.deriv] at j'
  refine j'.congr (ae_ne.mono fun p hp => ?_)
  obtain ⟨ct, cv⟩ := RHSreg G H hx hb' hp
  exact (pd_smul _ ct.left.diff1 cv.left.diff1).trans (by simp [ht, dtr])

-- end internal

/-- Linearized conservation at a solution point. -/
theorem D_dmom (hg : x ≠ 0 → TemporalAt 3 g x) (hh : x ≠ 0 → CAt 3 h x) (hs : h.Symm)
    (hb : Gas 4 b) (hb' : Glaze 2 b)
    (hδ : Gas 4 δ)
    (ht : tr g b x = 0) :
    D g (dmom g h b + mom g δ) x + dD g h (mom g b) x =
      ∫ p, (shell p * (dtr g h b x p + tr g δ x p)) • Ray.vel (g x) 0 p := /-impl-/ by
  by_cases hx : x = 0
  · simp [hx, D_zero, dD_zero, trZero (.inl rfl), dtrZero (.inl rfl)]
  have G : TemporalAt 2 g x := (hg hx).of_le (by decide)
  have H : CAt 2 h x := (hh hx).lower (by decide)
  obtain ⟨c, i⟩ := dconservation G H hs hx hb hb' ht
  have ce : CAt 1 (mom g δ) x := by
    have G1 : TemporalAt 1 g x := G.of_le (by decide)
    simpa only [zero_smul, add_zero] using (cMom G1 G1.smooth hx hδ.reg).right
  have lin := D_lin (g := g) 1 1 (fun _ => c) (fun _ => ce)
  simp only [one_smul] at lin
  rw [lin, add_right_comm]
  rw [← (i.add (conservation G hx hδ)).eq]
  simp only [Angular.integral_eq, v, mul_smul, add_smul]

end Conservation

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
