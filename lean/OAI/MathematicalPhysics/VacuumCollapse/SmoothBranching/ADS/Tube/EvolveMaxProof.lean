module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Maxwell
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maxwell theorem

Moving between temporal and integral gauges; L² strip estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

namespace Maxwell
open Size.Extensions SmoothBranching.Extensions
open scoped PolyFamily RealArith

open CEFE.FormCalc
variable [Setup]

section
variable [UIdx]

lemma primitive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Fld E} (hf : Quiet f) :
    ∃ g, Quiet g ∧ pd 0 g = f := by
  let g (x : V 4) := ∫ t in firstTime..(x 0), f (tx t (sp x))
  have cd : ContDiff ℝ ∞ g :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_const.integral fine_time.cd.contDiffAt
      (r₀ := fun p => f (tx p.2 (sp p.1)))
      (fun _ _ => (hf.cd.comp ((txCLE 3).contDiff.comp
        (contDiff_snd.prodMk (((txCLE 3).symm.contDiff.comp contDiff_fst).snd)))).contDiffAt)
      (by decide)
  refine ⟨g,⟨⟨cd,?_⟩,?_⟩,?_⟩
  · intro x n
    have e t : tx t (sp (x + lat n)) = tx t (sp x) + lat n := by
      funext i; cases i using Fin.cases <;> simp [lat,sp]
    dsimp only [g]
    rw [show (x + lat n) 0 = x 0 from fine_time.periodic x n]
    exact intervalIntegral.integral_congr fun t _ => by rw [e, hf.periodic]
  · intro x hx
    refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
    rw [Set.uIcc_of_le hx.1]
    exact fun t ht => hf.still _ ⟨ht.1,ht.2.trans hx.2⟩
  · funext x
    rw [← tx_sp x]
    generalize x 0 = t; generalize sp x = y
    have dh (s : ℝ) : HasDerivAt (fun t => tx t y) (unit 0) s := by
      have e : tx 1 (0:V 3) = unit 0 := by
        funext i; cases i using Fin.cases <;> simp [unit]
      rw [← e]
      exact (txCLE 3).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const _ _))
    have hc : Continuous (fun t => f (tx t y)) :=
      hf.cont.comp (continuous_iff_continuousAt.mpr (fun s => (dh s).continuousAt))
    have d : HasDerivAt (fun t => g (tx t y)) (pd 0 g (tx t y)) t :=
      (cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (dh t)
    apply d.unique
    simp only [g,tx_zero,sp_tx]
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

variable {m : Fld Mtx} {u : Fld Pot} {F : Fld MaxA}

omit [Setup] [UIdx] in
lemma edge_change (hu : Fine u) {g : Fld LorAlg} (hg : Fine g) :
    edge₁ (u - edge₀ g) = edge₁ u := by
  have e : edge₁ (u - edge₀ g) = edge₁ u - edge₁ (edge₀ g) :=
    extD_sub alt₁ hu hg.edge₀
  rw [e,dd₀ hg,sub_zero]

lemma temporal (hm : Fine m) (hr : ∀ x ∈ slab, m x ∈ port.range)
    (hu : Quiet u) (hF : Fine F) (he : Law m u F) :
    ∃ v, Picture m v F ∧ Quiet v ∧ edge₁ (rise ∘ v) = edge₁ u := by
  obtain ⟨g,hg,hp⟩ := primitive (hu.lin (ContinuousLinearMap.proj 0))
  let p := u - edge₀ g
  let v := tail ∘ p
  have hv : Quiet v := (hu.sub hg.edge₀).map (L := tail) (plin% (tail : Pot → MaxA))
  have e : rise ∘ v = p := by
    funext x i
    cases i using Fin.cases with
    | zero =>
      change 0 = u x 0 - pd 0 g x
      rw [hp]
      exact (sub_self _).symm
    | succ i => fin_cases i <;> rfl
  have ee : edge₁ (rise ∘ v) = edge₁ u := by
    rw [e]; exact edge_change hu.toFine hg.toFine
  exact ⟨v,⟨hm,hr,hv.1,fun _ hx => hv.still _ ⟨hx.ge,hx.le.trans first_rest.le⟩,
    hF,by unfold Law; rwa [ee]⟩,hv,ee⟩

def raise : MaxA →L[ℝ] Pot := (plin% rise).tubeCL

lemma quiet_gauge (hu : Quiet u) : Quiet (gauge u) :=
  (H₁.quiet_send hu).edge₀

lemma cleared (h : Span) (hu : Quiet u) :
    slab.EqOn (gauge (u - gauge u)) 0 := by
  intro x hx
  have ee := edge_change hu.toFine (H₁.fine_send hu.toFine)
  have hc := cartan₁ h (hu.sub (quiet_gauge hu)) hx
  change gauge _ x + _ = u x - gauge u x at hc
  change edge₁ (u - gauge u) = _ at ee
  have hc₀ : u x - gauge u x = H₂.send (edge₁ u) x :=
    sub_eq_iff_eq_add'.mpr (cartan₁ h hu hx).symm
  rw [ee,hc₀,add_eq_right] at hc
  exact hc

lemma support {s} (hs : Start s) (hu : Fine u) (hz : s.EqOn u 0) :
    s.EqOn (gauge u) 0 := by
  have e := H₁.send_congr hs hz
  rw [H₁.send_zero] at e
  intro x hx; funext i
  change pd i (H₁.send u) x = 0
  rw [hs.eq_pd (H₁.fine_send hu) .zero e i hx]
  simp [pd]

lemma solveGauge [MaxwellAPI] [PDE.VarSymAPI] (h : Span)
    (hm : Fine m) (hr : ∀ x ∈ slab, m x ∈ port.range) (hF : Quiet F) :
    ∃ u, Quiet u ∧ Law m u F ∧ slab.EqOn (gauge u) 0 ∧
      ∀ [Load], Sound → (∀ x ∈ slab, dist (m x) (frame x) ≤ sail) →
        ∀ a ∈ Set.Ioc 0 5, ∀ c ∈ Set.Ico 1 2,
        (sector a c).EqOn F 0 → (sector a c).EqOn u 0 := by
  obtain ⟨v,hv⟩ := solve h hm hr hF.toFine
  let u := rise ∘ v
  have hu : Quiet u := (hv.quiet h hF).lin raise
  refine ⟨_,hu.sub (quiet_gauge hu),?_,cleared h hu,?_⟩
  · unfold Law gauge
    rw [edge_change hu.toFine (H₁.fine_send hu.toFine)]
    exact hv.eqn
  · intro _ hs hd a ha c hc hz
    have he : (sector a c).EqOn u 0 := by
      intro x hx
      have e : v x = 0 := hv.sector_zero hs hd ha hz hx
      change raise (v x) = 0
      rw [e,map_zero]
    intro x hx
    rw [Pi.sub_apply, he hx, support (hs.startSector ⟨ha.1.le,ha.2⟩ hc) hu.toFine he hx,
      sub_self, Pi.zero_apply]

end

/-- Uniform smoothing applied to a constant-coefficient first-order operator
followed by an integral wavelet. -/
lemma onParts [SlabAPI]
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (W : Wavelet F G) (d : Frm E →ₗ[ℝ] F) :
    ∃ C : ℝ, 0 < C ∧ ∀ [UIdx], Span → ∀ {Λ R}, 0 ≤ Λ → 0 ≤ R →
      ∀ {u}, Quiet u → mass Λ (W.run R (extD d u)) ≤ C * mass Λ u := by
  let L (i : Fin 4) : E →L[ℝ] F := d.toContinuousLinearMap.comp (.single ℝ (fun _ => E) i)
  choose C hC hb using fun i => SlabAPI.smoothing (W.pre (L i))
  refine ⟨_, Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty, ?_⟩
  intro _ h Λ R hΛ hR u hu
  let g i x := L i (pd i u x)
  have hg i : Fine (g i) := (hu.toFine.pd i).lin _
  have e : extD d u = ∑ i, g i := by
    funext x
    rw [Finset.sum_apply]
    change d _ = ∑ i, d (Pi.single i (parts u x i))
    rw [← map_sum]
    congr 1; funext j; simp [Pi.single_apply]
  let m := Mode.range R
  change mass Λ (W.act m _) ≤ _
  rw [e, W.act_sum m _ (fun i _ => hg i), Finset.sum_fn, Finset.sum_mul]
  refine (localMass.sum _ fun i _ => (W.fine_act m (hg i)).cont).trans
    (Finset.sum_le_sum fun i _ => ?_)
  unfold g
  rw [← W.pre_act _ m (hu.toFine.pd i)]
  exact hb i h hΛ hR hu i

lemma short [SlabAPI] :
    ∃ C : ℝ, 0 < C ∧ ∀ [UIdx], Span → ∀ {Λ R}, 0 ≤ Λ → 0 ≤ R →
      ∀ {v : Fld MaxA}, Quiet v →
        mass Λ (H₂.run R (edge₁ (rise ∘ v))) ≤ C * mass Λ v := by
  obtain ⟨B,hB,hb⟩ := onParts (E := Pot) H₂ alt₁
  refine ⟨B * ‖raise‖ + 1, by positivity, ?_⟩
  intro _ h Λ R hΛ hR v hv
  refine (hb h hΛ hR (hv.lin raise)).trans ((mul_le_mul_of_nonneg_left
    (localMass.lin raise hv.cont) hB.le).trans ?_)
  rarith [mass_nonneg (f := v) (Λ := Λ)]

lemma energy [MaxwellAPI] [SlabAPI] :
    ∃ C : ℝ, 0 < C ∧ ∀ [UIdx], Span →
      ∀ (m : Fld Mtx), Fine m → (∀ x ∈ slab, m x ∈ port.range) →
      ∀ (u : Fld Pot), Quiet u →
      ∀ (F : Fld MaxA), Fine F → Law m u F →
      ∀ Λ : ℝ, 0 < Λ → (∀ i x, x ∈ slab → C * ‖pd i m x‖ ≤ Λ) →
      Λ * mass Λ u ≤ Λ * mass Λ (gauge u) + C * mass Λ F := by
  obtain ⟨c,B,K⟩ := get_bounds
  obtain ⟨D,hD,hs⟩ := short
  have hc := K.pos
  have hB := K.bp
  let C := max (4 * B / c) (D*(2*B/c))
  refine ⟨C,by unfold C; positivity, ?_⟩
  intro _ h m hm hr u hu F hF he Λ hΛ hd
  obtain ⟨v,P,hv,ee⟩ := temporal hm hr hu hF he
  have ht : Tall m c B Λ := by
    have hC : 4 * B ≤ C * c := (div_le_iff₀ hc).mp (le_max_left ..)
    intro x hx i
    rarith [hC * norm_nonneg (pd i m x), hd i x hx * hc]
  let k := H₂.send (edge₁ u)
  have hh : mass Λ u ≤ mass Λ (gauge u) + mass Λ k :=
    localMass.le_add hu.cont (quiet_gauge hu).cont
      (H₂.fine_send hu.edge₁.toFine).cont (fun x hx =>
        ((congrArg _ (cartan₁ h hu hx)).symm.le).trans (norm_add_le ..))
  have hk : mass Λ k ≤ D * mass Λ v := by
    unfold k
    rw [← ee]
    exact hs h hΛ.le reach_pos.le hv
  have hC : D*(2*B/c) ≤ C := le_max_right ..
  rarith [P.bound h K hΛ ht * hD, hk*hΛ, hh*hΛ, hC*mass_nonneg (Λ := Λ) (f := F)]

/-! ## Strips

Use an exponential weight of intermediate width R (√r);
cut input at this scale near strip center before passing
to temporal gauge. For the output, localize at scale r before
applying the short integral projection.
-/

abbrev Anti := Two LorAlg →L[ℝ] MaxA

def gammaRaw (m : Mtx) : Anti :=
  (plin% (antiAt m)).tubeCL

def gamma : Mtx → Anti :=
  blanket port.range gammaRaw

lemma cd_gamma : ContDiff ℝ ∞ gamma := blanket_cd

lemma gamma_eq [MaxwellAPI] {m : Mtx} (hm : m ∈ port.range) (z : Two LorAlg) :
    gamma m z = antiAt m z := by
  have cd : ContDiffOn ℝ ∞ gammaRaw {m | TimeFrame m} := by
    refine contDiffOn_clm_apply.mpr fun a m hm => ?_
    suffices h : ContDiffAt ℝ ∞ (fun l => antiAt l a) m from h.contDiffWithinAt
    poly_fam; exact hm.det
  have he : gamma m = gammaRaw m :=
    (blanket_agree port.compact MaxwellAPI.open_timeFrame
      (fun _ h => (port_vertical h).1)
      (fun _ h => cd.contDiffAt (MaxwellAPI.open_timeFrame.mem_nhds h)) m hm).self_of_nhds
  rw [he]; rfl

namespace Strip
open scoped DecArith FilterAll Ultra.Grow

section
omit [Setup]

def bump : ContDiffBump (0:ℝ) := ⟨3,4,by rarith,by rarith⟩
def dot : ℝ → ℝ := deriv bump

lemma cd_dot : ContDiff ℝ ∞ dot :=
  ContDiff.deriv' (by simpa using (bump.contDiff (n := ⊤)))

lemma off {s} (h : 4 < |s|) : bump s = 0 ∧ dot s = 0 := by
  have e : ⇑bump =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [(continuous_abs.tendsto s).eventually (lt_mem_nhds h)] with x hx
    exact bump.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact hx.le)
  exact ⟨e.self_of_nhds,e.deriv_eq.trans (deriv_const ..)⟩

def cut (a t : ℝ) (x : V 4) : ℝ := bump (a*(x 0 - t))

def speed (a t : ℝ) (x : V 4) : ℝ := dot (a*(x 0 - t)) * a

lemma fine_cut (a t : ℝ) : Fine (cut a t) :=
  fine_time.post (φ := fun s => bump (a*(s-t))) (fun _ =>
    (bump.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt)

lemma fine_speed (a t : ℝ) : Fine (speed a t) :=
  fine_time.post (φ := fun s => dot (a*(s-t)) * a) (fun _ =>
    ((cd_dot.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      contDiff_const).contDiffAt)

variable {a t : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cut_eq {x : V 4} (hx : |a*(x 0 - t)| < 3) (v : Fld E) :
    cut a t • v =ᶠ[𝓝 x] v := by
  filter_upwards [(((continuous_const.mul (fine_time.cont.sub continuous_const)).abs).tendsto
    x).eventually (gt_mem_nhds hx)] with y hy
  change bump _ • v y = _
  rw [bump.one_of_mem_closedBall,one_smul]
  exact mem_closedBall_zero_iff.mpr hy.le

lemma cut_le (v : Fld E) (x : V 4) :
    ‖(cut a t • v) x‖ ≤ ‖v x‖ := by
  change ‖bump _ • v x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg bump.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) bump.le_one

lemma pd_cut (x : V 4) (i : Fin 4) :
    pd i (cut a t) x = speed a t x * unit 0 i := by
  let q (s : ℝ) := bump (a*(s-t))
  have h : HasDerivAt q (speed a t x) (x 0) :=
    ((bump.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp _
      (by simpa only [mul_one] using ((hasDerivAt_id' (x 0)).sub_const t).const_mul a)
  rw [← dtime x, mul_comm]
  exact (h.hasFDerivAt.comp x (fine_time.diff x).hasFDerivAt).pd

def spill : Pot →L[ℝ] Two LorAlg :=
  (plin% (wedgeK (unit 0))).tubeCL

lemma edge_cut {u : Fld Pot} (hu : Fine u) (x : V 4) :
    edge₁ (cut a t • u) x =
      cut a t x • edge₁ u x + speed a t x • spill (u x) := by
  have he : parts (cut a t • u) x =
      cut a t x • parts u x + speed a t x • (fun i => unit 0 i • u x) := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_smul, ← pd_cut]
    exact (pd_smul ((fine_cut a t).diff x) (hu.diff x)).trans (add_comm ..)
  change alt₁ (parts _ x) = _
  rw [he,map_add,map_smul,map_smul]
  rfl

end

def leak (m : Fld Mtx) (u : Fld Pot) (a t : ℝ) (x : V 4) : MaxA :=
  speed a t x • gamma (m x) (spill (u x))

def source (m : Fld Mtx) (u : Fld Pot) (F : Fld MaxA) (a t : ℝ) : Fld MaxA :=
  cut a t • F + leak m u a t

variable {m : Fld Mtx} {u : Fld Pot} {F : Fld MaxA}

lemma fine_leak (hm : Fine m) (hu : Fine u) (a t : ℝ) :
    Fine (leak m u a t) :=
  ((fine_speed a t).bilin (ContinuousLinearMap.lsmul ℝ ℝ)
    (Fine.bi bi_eval (hm.post (fun _ => cd_gamma.contDiffAt)) (hu.lin spill)) : Fine _)

section
variable [UIdx]

lemma launch [MaxwellAPI] (hm : Fine m) (hr : ∀ x ∈ slab, m x ∈ port.range)
    (hu : Quiet u) (hF : Fine F) (he : Law m u F) (a t : ℝ) :
    ∃ v, Picture m v (source m u F a t) ∧ Quiet v ∧
      edge₁ (rise ∘ v) = edge₁ (cut a t • u) := by
  refine temporal hm hr (Quiet.bilin (ContinuousLinearMap.lsmul ℝ ℝ) (fine_cut _ _) hu)
    (((fine_cut _ _).bilin (ContinuousLinearMap.lsmul ℝ ℝ) hF).add
      (fine_leak hm hu.toFine _ _)) ?_
  intro x hx
  change antiAt _ (edge₁ (cut a t • u) x) = cut a t x • F x + speed a t x • _
  rw [← gamma_eq (hr _ hx), edge_cut hu.toFine, map_add,map_smul,map_smul]
  have e : gamma (m x) (edge₁ u x) = F x := (gamma_eq (hr _ hx) _).trans (he hx)
  rw [e]

lemma weight {a t s : ℝ} (hs : a*(t-s) ≤ 4) :
    wt a s ≤ Real.exp 4 * wt a t := by
  rw [wt,wt, ← Real.exp_add, Real.exp_le_exp]
  rarith [hs]

end

def heat (s : ℝ) (m : Mtx) : Pot →L[ℝ] MaxA :=
  dot s • (gamma m).comp spill

lemma cost :
    ∃ C : ℝ, 0 < C ∧ ∀ [UIdx], ∀ {m : Fld Mtx}, Fine m →
      (∀ x ∈ slab, m x ∈ port.range) →
      ∀ {u : Fld Pot}, Fine u → ∀ {F : Fld MaxA}, Fine F →
      ∀ {a t : ℝ}, 1 ≤ a →
      mass a (source m u F a t) ≤ C * wt a t * a * (mass 0 F + mass 0 u) := by
  have ch : Continuous (fun z : ℝ × Mtx => heat z.1 z.2) :=
    (cd_dot.continuous.comp continuous_fst).smul
      ((cd_gamma.continuous.comp continuous_snd).clm_comp continuous_const)
  obtain ⟨D,hD⟩ := ((isCompact_Icc (a := (-4:ℝ)) (b := 4)).prod
    port.compact).exists_bound_of_continuousOn ch.continuousOn
  let C := Real.exp 4 * max D 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro _ m hm hr u hu F hF a t ha
  have ha₀ : 0 < a := by rarith [ha]
  have hw := wt_pos a t
  have hm' : 0 ≤ C * wt a t * a := by positivity
  have he : 1 ≤ a * max D 1 := one_le_mul_of_one_le_of_one_le ha (le_max_right ..)
  have c₁ : Continuous (cut a t • F) := (fine_cut _ _).cont.smul hF.cont
  have c₂ := (fine_leak hm hu a t).cont
  refine (localMass.add c₁ c₂).trans ?_
  rw [mul_add]
  refine add_le_add (localMass.height_mul c₁ hF.cont hm' ?_)
    (localMass.height_mul c₂ hu.cont hm' ?_)
  all_goals
    intro x hx _
    rw [height,height,wt_zero,one_mul]
    rcases lt_or_ge 4 |a*(x 0 - t)| with hs|hs
    case inl =>
      obtain ⟨hs₁,hs₂⟩ := off hs
      first
      | rw [leak,speed,hs₂,zero_mul,zero_smul]
      | change _ * ‖bump _ • F x‖ ≤ _
        rw [hs₁,zero_smul]
      rw [norm_zero,mul_zero]
      exact mul_nonneg hm' (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (weight (t := t)
      (by rarith [(abs_le.mp hs).1])) (norm_nonneg _)).trans ?_
    rw [show C * wt a t * a = Real.exp 4 * wt a t * (a * max D 1) by unfold C; rarith,
      mul_assoc (Real.exp 4 * wt a t)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
  · exact (cut_le F x).trans (le_mul_of_one_le_left (norm_nonneg _) he)
  · let H := heat (a * (x 0 - t)) (m x)
    have hb : ‖H‖ ≤ D := hD (_,_) ⟨abs_le.mp hs, hr x hx⟩
    have hl : leak m u a t x = a • H (u x) := by
      rw [leak,speed,mul_comm, ← smul_smul]; rfl
    rw [hl,norm_smul,Real.norm_eq_abs,abs_of_pos ha₀,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((H.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_left hb) (norm_nonneg _))) ha₀.le

def base (a t s : ℝ) : ℝ :=
  17 * (Real.pi / 2 - Real.arctan (a^2 * (s-t)))

section
omit [Setup]

lemma cd_base (a t : ℝ) : ContDiff ℝ ∞ (base a t) :=
  contDiff_const.mul (contDiff_const.sub (Real.contDiff_arctan.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))))

lemma base_pos (a t s : ℝ) : 0 ≤ base a t s :=
  mul_nonneg (by rarith) (sub_nonneg.mpr (Real.arctan_lt_pi_div_two _).le)

lemma base_le (a t s : ℝ) : base a t s ≤ 17 * Real.pi := by
  unfold base
  rarith [Real.neg_pi_div_two_lt_arctan (a^2 * (s-t))]

lemma slope_base (a t s : ℝ) :
    deriv (base a t) s ≤ 0 ∧
      (|a^2 * (s-t)| ≤ 4 → deriv (base a t) s ≤ -(a^2)) := by
  let z := a^2 * (s-t)
  have h : HasDerivAt (base a t) (17 * (-(1 / (1 + z^2) * a^2))) s :=
    (((Real.hasDerivAt_arctan z).comp _
      (by simpa only [mul_one] using ((hasDerivAt_id' s).sub_const t).const_mul (a^2))
      (h := fun r => a^2 * (r-t))).const_sub _).const_mul _
  rw [h.deriv]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (by rarith) (neg_nonpos.mpr (by positivity)), ?_⟩
  intro (hz : |z| ≤ 4)
  have he : 1 / 17 ≤ 1 / (1 + z^2) :=
    one_div_le_one_div_of_le (by positivity) (by rarith [sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2])
  rarith [he * sq_nonneg a]

end

section
variable [UIdx]
variable {v : Fld MaxA} {a c B : ℝ}

lemma gain [MaxwellAPI] (h : Span) (P : Picture m v F)
    (K : Bounds c B) (ha : 0 < a) (ht : Tall m c B a) (t : ℝ) :
    c * a^2 * mass a (cut (a^2) t • v) ^ 2 ≤
      2 * B * (17 * Real.pi * mass a F * mass a v) := by
  let b := base a t ∘ time
  have hb : Fine b := fine_time.post (fun _ => (cd_base a t).contDiffAt)
  have hp x : 0 ≤ b x := base_pos ..
  have hi : mass a (fun x => b x • F x) ≤ 17 * Real.pi * mass a F := by
    refine localMass.le_mul (hb.cont.smul P.src.cont) P.src.cont (by positivity) (fun x _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp x)]
    exact mul_le_mul_of_nonneg_right (base_le ..) (norm_nonneg _)
  refine (P.multiplier h K ha ht hb hp _ ((fine_cut _ _).cont.smul P.fine.cont) ?_).trans
    (by rarith [K.bp * hi * mass_nonneg (Λ := a) (f := v)])
  intro x hx
  have hc := K.pos
  refine le_trans ?_ (mul_nonneg (mul_nonneg (mul_nonneg hc.le ha.le) (hp x)) (sq_nonneg _))
  rw [P.db fine_time (cd_base a t) hx, dtime, ← mat_eq (P.range _ hx)]
  have hl := K.lower _ (P.range _ hx) (v x)
  have hz := (mul_nonneg hc.le (sq_nonneg _)).trans hl
  obtain ⟨hd,hs⟩ := slope_base a t (time x)
  rcases lt_or_ge 4 |a^2 * (x 0 - t)| with h₄|h₄
  · have hv : (cut (a^2) t • v) x = 0 := by
      change bump _ • v x = _
      rw [(off h₄).1,zero_smul]
    rw [hv,norm_zero]
    rarith [mul_nonpos_of_nonpos_of_nonneg hd hz]
  rarith [hc * sq_nonneg a * pow_le_pow_left₀ (norm_nonneg _)
    (cut_le (a := a^2) (t := t) v x) 2, hs h₄ * hz, hl * sq_nonneg a]

def band (a t : ℝ) : Set (V 4) := {x | |a^2 * (x 0 - t)| ≤ 1}

omit [Setup] [UIdx] in
lemma smaller {s : ℝ} (ha : 1 ≤ a) : |a*s| ≤ |a^2*s| := by
  rw [sq,mul_assoc,abs_mul a (a*s)]
  exact le_mul_of_one_le_left (abs_nonneg _) (ha.trans (le_abs_self _))

lemma unweight (ha : 1 ≤ a) (t : ℝ) (hu : Fine u) :
    wt a t * localMass (band a t) 0 u ≤ Real.exp 4 * localMass (band a t) a u := by
  rw [mul_comm, ← le_div_iff₀ (wt_pos ..), ← div_mul_eq_mul_div]
  refine localMass.height_mul hu.cont hu.cont
    (div_nonneg (Real.exp_pos _).le (wt_pos ..).le) (fun x hx _ => ?_)
  have hs : a * (x 0 - t) ≤ 1 := (le_abs_self _).trans ((smaller ha).trans hx)
  rw [height,wt_zero,one_mul,height,div_mul_eq_mul_div, le_div_iff₀ (wt_pos ..)]
  rarith [weight (a := a) (s := t) (t := x 0) (by rarith [hs]) * norm_nonneg (u x)]

omit [Setup] [UIdx] in
lemma germ {u v : Fld Pot} {x} (h : u =ᶠ[𝓝 x] v) : edge₁ u x = edge₁ v x :=
  congrArg d₁ (funext fun _ => h.pd_eq)

def scan (R : ℝ) (u : Fld Pot) : Fld Pot :=
  H₂.run R (edge₁ u)

lemma fine_scan (R : ℝ) (hu : Fine u) : Fine (scan R u) :=
  H₂.fine_act (.range R) hu.edge₁

lemma agree (ha : 1 ≤ a) {t R : ℝ} (hR : 0 ≤ R) (hs : a^2 * R ≤ 1)
    (he : edge₁ (rise ∘ v) = edge₁ (cut a t • u)) :
    (band a t).EqOn (scan R u) (scan R (rise ∘ (cut (a^2) t • v))) := by
  intro x hx
  refine H₂.play_eq (m := .range R) hR (f := trim _) (g := trim _) ?_
  intro s hs' z hz
  obtain ⟨hl,hb⟩ := drum_time hz
  let y := x - s • z
  have hy : |a^2 * (y 0 - t)| < 3 := by
    change |a^2 * (x 0 - t)| ≤ 1 at hx
    obtain ⟨hx,hx'⟩ := abs_le.mp hx
    have upp : a^2 * s ≤ 1 :=
      (mul_le_mul_of_nonneg_left hs'.2 (sq_nonneg _)).trans hs
    have nn : 0 ≤ a^2 * s := mul_nonneg (sq_nonneg _) hs'.1
    change |a^2 * (x 0 - s * z 0 - t)| < _
    norm_num at hb hl
    exact abs_lt.mpr ⟨by rarith [hx,nn*hb,upp],by rarith [hx',nn*hl,nn]⟩
  have e := (germ (cut_eq ((smaller ha).trans_lt hy) u)).symm.trans
    ((congrFun he y).symm.trans (germ ((cut_eq hy v).symm.fun_comp rise)))
  exact congrArg (_ • ·) e

end

omit [Setup] in
private lemma account {a X Y W V G Z c D E L M : ℝ}
    (ha : 0 < a) (hx : 0 ≤ X) (hw : 0 < W) (hv : 0 ≤ V) (hz : 0 ≤ Z)
    (hc : 0 < c) (hd : 0 < D) (he : 0 < E) (hl : 0 < L)
    (pay : Y ≤ D * W * a * X)
    (low : a * V ≤ E * Y)
    (mid : c * a^2 * G^2 ≤ L * Y * V)
    (endp : W * Z ≤ M * G) :
    a * Z ^ 2 ≤ (M^2 * L * D^2 * E / c) * X ^ 2 := by
  have lo : V ≤ E * (D * W * X) :=
    le_of_mul_le_mul_left (by rarith [low,pay*he]) ha
  have me : c * a * G^2 ≤ L * D^2 * E * (W * X)^2 :=
    le_of_mul_le_mul_left (by rarith [mid,hl*pay*hv,hl*hd*hw*ha*hx*lo]) ha
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have h := pow_le_pow_left₀ (mul_nonneg hw.le hz) endp 2
  exact le_of_mul_le_mul_left (by rarith [h*ha*hc,sq_nonneg M*me]) (sq_pos_of_pos hw)

lemma estimate [MaxwellAPI] [SlabAPI] {c B : ℝ} (K : Bounds c B) :
    ∃ C : ℝ, ∀ [UIdx], Span → ∀ {m : Fld Mtx}, Fine m →
      (∀ x ∈ slab, m x ∈ port.range) →
      ∀ {u : Fld Pot}, Quiet u → ∀ {F}, Fine F → Law m u F →
      ∀ {a t R}, 1 ≤ a → Tall m c B a → 0 ≤ R → a^2 * R ≤ 1 →
      a * localMass (band a t) 0 (scan R u) ^ 2 ≤ C * (mass 0 F + mass 0 u)^2 := by
  obtain ⟨D,hD,hd⟩ := cost
  obtain ⟨S,_,hS⟩ := short
  have hc := K.pos
  have hB := K.bp
  refine ⟨(Real.exp 4 * S)^2 * (2*B*(17*Real.pi)) * D^2 * (2*B/c) / c, ?_⟩
  intro _ h m hm hr u hu F hF he a t R ha ht hR hs
  obtain ⟨v,P,hv,ee⟩ := launch hm hr hu hF he a t
  let g := cut (a^2) t • v
  have hg : Quiet g := Quiet.bilin (ContinuousLinearMap.lsmul ℝ ℝ) (fine_cut _ _) hv
  have hp : 0 < a := by rarith [ha]
  refine account hp (add_nonneg mass_nonneg mass_nonneg) (wt_pos a t) mass_nonneg
    localMass.nonneg hc hD (by positivity) (by positivity) (hd hm hr hu.toFine hF ha)
    (P.bound h K hp ht) (G := mass a g) ?_ ?_
  · simpa only [g, mul_assoc] using gain h P K hp ht t
  · have f₁ := fine_scan R hu.toFine
    have f₂ : Fine (scan R (rise ∘ g)) := fine_scan R (hg.toFine.lin raise)
    rw [mul_assoc]
    refine (unweight ha t f₁).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact (localMass.congr f₁.cont f₂.cont (agree ha hR hs ee)).le.trans
      ((localMass.le_mass f₂.cont).trans (hS h hp.le hR hg))

variable [Ready]

omit [Ready] in
private lemma recover {a : ℝ} {x y : Hy ℝ} (hx : x ≲[loss] w^(0:ℝ))
    (hy : w ^ (-a/2) * y^2 ≲[loss] x^2) : y ≲[loss] w^(a/4) := by
  simp only [Real.rpow_zero] at hx
  have he : Ev (w^(-a/2) * (w^(a/4))^2 = 1) := by
    filter_upwards with i
    rw [sq, ← wp_add, ← wp_add, show -a/2+(a/4+a/4) = 0 by rarith,Real.rpow_zero]
  have he' : 1 ≲[loss] w^(-a/2) * (w^(a/4))^2 :=
    loss.of_bound (.of_abs_le (filter_all _ => by rw [¡he]))
  vgrow [hx,hy,he']

omit [Ready] in
lemma tall {c B : ℝ} (K : Bounds c B)
    {m : HF Mtx}
    (hd : ∀ i (x : Hy (V 4)), Ev (x ∈ slab) → Size 0 (pd i m x))
    {r : ℝ} (hr : r < 0) :
    Ev (Tall m c B (w^r)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => eventually_all.mpr fun i => ?_
  have hl : B * ‖pd i m x‖ ≲[loss] w^(0:ℝ) := by vgrow [(hd i x hx).bound]
  have hl' : B * ‖pd i m x‖ ≺[loss] w^r :=
    fun hn => wp_strict hr (hn.trans hl)
  have hs := hl'.strict
  filter_upwards [hs.lt_mul (show 0 < c/4 by rarith [K.pos])] with _ he
  rw [abs_of_pos (wppos _)] at he
  exact (le_abs_self _).trans (by rarith [he])

lemma strip [MaxwellAPI] [SlabAPI]
    {m : HF Mtx} (hm : Ev (Fine m)) (hr : Ev (∀ x ∈ slab, m x ∈ port.range))
    (hd : ∀ i (x : Hy (V 4)), Ev (x ∈ slab) → Size 0 (pd i m x))
    {u : HF Pot} (hu : Ev (Quiet u)) (hb : Sea 0 u)
    {F : HF MaxA} (hF : Sea 0 F) (he : Ev (Law m u F))
    (ht : Sea 0.1 (u - scan (w^(1.8:ℝ)) u))
    {γ : ℝ} (hg : 0 < γ) (hle : γ ≤ 0.2) (t : Hy ℝ) :
    Surf {x | |x 0 - t| ≤ w^γ} (γ/4) u := by
  let a : Hy ℝ := w^(-γ/2)
  let R : Hy ℝ := w^(1.8:ℝ)
  have ha : -γ/2 < 0 := by rarith [hg]
  have hs [UIdx] : a^2 * w^γ = 1 := by
    unfold a
    rw [sq, ← wp_add, ← wp_add, show -γ/2 + -γ/2 + γ = 0 by rarith, Real.rpow_zero]
  obtain ⟨_,_,K⟩ := get_bounds
  obtain ⟨C,hC⟩ := estimate K
  have hn : Surf (band a t) (γ/4) (scan R u) := by
    apply Fathom.surf
    refine ⟨filter_all _ => fine_scan _ ¡hb.fine, recover (x := mass 0 F + mass 0 u)
      (.add hF.bound hb.bound) (loss.of_bound (le_bound (c := C)
        (.of_forall (mul_nonneg (wppos _).le (sq_nonneg _))) ?_))⟩
    refine filter_all _ => hC ¡span ¡hm ¡hr ¡hu ¡hF.fine ¡he
      ((Real.rpow_zero w).ge.trans (wple ha.le))
      ¡(tall K hd ha) (wppos _).le ?_
    rw [← hs]
    exact mul_le_mul_of_nonneg_left (wple (by darith [hle])) (sq_nonneg _)
  have hz : Surf (band a t) (γ/4) u :=
    ((ht.anywhere.mono (by darith [hle])).add hn).congr (.of_forall (sub_add_cancel ..))
  refine hz.shrink ?_
  filter_upwards with _
  intro x hx
  change |a^2 * _| ≤ 1
  rw [abs_mul,abs_of_nonneg (sq_nonneg _), ← hs]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

end Strip
end Maxwell

theorem makeMax [MaxwellAPI] [SlabAPI] [PDE.VarSymAPI] : MaxAPI where
  solve := fun h _ hm hr _ hF => Maxwell.solveGauge h hm hr hF
  energy := Maxwell.energy
  strip := Maxwell.Strip.strip

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.makeMax

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
