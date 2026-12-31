module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Annulus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.Weak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Gauges
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj

/-!
# Flux of a conserved stress

Hj5.2, integration by parts identity and error estimate for
the pairing of the tester against a force.

We work with a smooth force f fading to all orders on the wedge
and giving conserved stress `Nf` there; the test has smoothing
factors for time compactness. Local identities can use the adjoint
gauge on the punctured domain; accordingly we first cut off
at distance δ from the tip. The flux coefficients for f admit
smooth fading extensions. The error terms tend to zero by the
annulus estimates, leaving a pairing against the time flux.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped ContDiff Matrix

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => V 4

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

section

/-! ## Pairing helpers -/

variable {I : Type} [Fintype I] {U : Set M}
    {X : Sq (M → I → ℝ)} (h : ∀ x ∈ U, Weak X x)
    {f g : M → I → ℝ}
include h

lemma dotPair_add (hf : Test f U) (hg : Test g U) :
    dotPair X (f + g) = dotPair X f + dotPair X g := by
  simp only [dotPair_eq, Pi.add_apply, map_add]
  exact Distr.pair_add h hf.dual hg.dual

lemma dotPair_sub (hf : Test f U) (hg : Test g U) :
    dotPair X (f - g) = dotPair X f - dotPair X g := by
  rw [eq_sub_iff_add_eq, ← dotPair_add h (hf.sub hg) hg, sub_add_cancel]

lemma dotPair_smul (hf : Test f U) (c : ℝ) :
    dotPair X (c • f) = c • dotPair X f := by
  simp only [dotPair_eq, Pi.smul_apply, map_smul]
  exact pair_smul h hf.dual _

lemma add_dotPair {Y : Sq (M → I → ℝ)} (g : ∀ x ∈ U, Weak Y x) (hf : Test f U) :
    dotPair (X + Y) f = dotPair X f + dotPair Y f :=
  by simp only [dotPair_eq]; exact Distr.add_pair h g hf.dual

omit h in
lemma dotPair_flip (a : M → ℝ) (f : M → I → ℝ) :
    dotPair X (fun x => a x • f x) =
      dotPair (fun x => a x • X x) f := by
  simp only [dotPair, smul_dotProduct, dotProduct_smul]

lemma smul_dotPair (hf : Test f U) (c : ℝ) :
    dotPair (c • X) f = c • dotPair X f :=
  (dotPair_flip (X := X) (fun _ => c) f).symm.trans (dotPair_smul h hf c)

lemma dotPair_local (hf : Test f U) (hg : Test g U)
    (he : ∀ x ∈ U, f =ᶠ[𝓝 x] g ∨ X =ᵈ[x] 0) : dotPair X f = dotPair X g := by
  rw [← sub_eq_zero, ← dotPair_sub h hf hg]
  apply dotPair_eq_zero _ (hf.sub hg).tsupp
  intro x hx
  refine (he x ((hf.sub hg).support hx)).resolve_left fun h => ?_
  exact notMem_tsupport_iff_eventuallyEq.mpr
    (h.mono fun _ he => sub_eq_zero.mpr he) hx

end

/-! ## Stress operators -/

/-- Force as stress. -/
def stress (b : Scope e n) (f : M → G) (x : M) : G :=
  matrixN b x *ᵥ f x

def source (b : Scope e n) (f : M → G) : M → M :=
  EAlg.Weak.D (Beat.phys b.g) (stress b f)

def pull (b : Scope e n) (x : M) (v : M) : M :=
  (-2 : ℝ) • ((mat (Beat.phys b.g x))ᵀ *ᵥ v)

def debit (b : Scope e n) (f : M → G) (x : M) : M :=
  pull b x (source b f x)

lemma debit_congr {f g : M → G} {x}
    (e : f =ᶠ[𝓝 x] g) : debit b f x = debit b g x := by
  have h : stress b f =ᶠ[𝓝 x] stress b g :=
    e.mono fun _ h => by simp [stress, h]
  rw [debit, debit, source, source, EAlg.Weak.D, EAlg.Weak.D, WJ.j1_congr h]

namespace Canopy
open SmoothBranching.Extensions

variable [Cal.SiteCore] (c : Canopy b)

section

open MeasureTheory

include c in
lemma test_debit {U} (hu : U ⊆ c.D) {f : M → G} (hf : Test f U) :
    Test (stress b f) U ∧ Test (debit b f) U := by
  have hi : EAlg.Weak.Inside U f := ⟨hf.compact, hf.support⟩
  have hs : EAlg.Weak.Inside U (stress b f) :=
    hi.post fun _ h => by simp [stress, h]
  have hs' : Test (stress b f) U :=
    ⟨hs.contDiff (fun _ hx => (c.mild_N.cd (hu hx)).matrix_mulVec hf.cd.contDiffAt),
      hs.1, hs.2⟩
  have hd : EAlg.Weak.Inside U (debit b f) :=
    hs.transfer fun x hx => by
      simp [debit, source, pull, EAlg.Weak.D_zero_at hx]
  refine ⟨hs', hd.contDiff (fun x hx => ?_), hd.1, hd.2⟩
  have hp := c.mild_phys.cd (hu hx)
  have h : ContDiffAt ℝ ∞ (source b f) x :=
    dvg_cd (WJ.j1_cd hp (by decide)) (WJ.j1_cd hs'.cd.contDiffAt (by decide))
      (c.det_phys (subset_closure (hu hx)))
  exact ((mat.contDiff.contDiffAt.comp x hp).matrix_transpose.matrix_mulVec h).const_smul (-2 : ℝ)

variable [Tracks] {X : Sq (M → M)} {v : V n} (r : Rear b v X)

lemma test_physical {U} (hu : U ⊆ c.D) {v : V n} {f : M → G} (hf : Test f U) :
    dotPair (Beat.scaled (b.hSend v)) (stress b f) = dotPair (b.testerB v) f := by
  have h [RIdx] (x) :
      stress b f x ⬝ᵥ Beat.scaled (b.hSend v) x = f x ⬝ᵥ b.testerB v x := by
    by_cases hx : f x = 0
    · simp [stress, hx]
    rw [physical, ← mv_dot, stress, inv_mv]
    exact c.det_N (subset_closure (hu (hf.support (subset_tsupport _ hx))))
  simp only [dotPair, h]

include r

lemma test_gauge {U} (hu : U ⊆ c.D) {f : M → G} (hf : Test f U) :
    dotPair (Beat.scaled (Beat.gauge b.g X)) (stress b f) = dotPair X (debit b f) := by
  have hg : EAlg.Weak.Healthy 1 U (Beat.phys b.g) :=
    ⟨fun _ hx => (c.mild_phys.cd (hu hx)).of_le (by decide),
     fun _ hx => c.det_phys (subset_closure (hu hx))⟩
  have t := (c.test_debit hu hf).1
  unfold dotPair
  congr 1
  funext i
  beta_reduce
  rw [Beat.scaled_gauge]
  change ∫ x, stress b f x ⬝ᵥ EAlg.Weak.J (Beat.phys b.g) X x = _
  rw [EAlg.Weak.integral_J hg
      (fun _ _ => t.cd.contDiffAt.of_le (by decide))
      (fun _ hx => (r.weak _ (c.punctured (hu hx))).reps.self_of_nhds.of_le (by decide))
      (.of_left ⟨t.compact, t.support⟩), ← integral_const_mul]
  congr 1
  funext x
  rw [debit, pull, smul_dotProduct, mv_dot, Matrix.transpose_transpose]
  rfl

include c

lemma ibp {f : M → G} {Y : M → M}
    (hf : Test f b.punctured) (hY : Test Y b.punctured)
    (he : ∀ x ∈ b.heart, Y =ᶠ[𝓝 x] debit b f) :
    dotPair (b.testerB v) f = dotPair X Y := by
  let U := c.D ∩ b.warm ∩ {x | b.hSend v =ᵈ[x] Beat.gauge b.g X}
  have hd : U ⊆ c.D := fun _ h => h.1.1
  have hp : U ⊆ b.punctured := fun _ h => c.punctured (hd h)
  have hu x (hx : x ∈ b.heart) : U ∈ 𝓝 x :=
    inter_mem (inter_mem (c.isOpen.mem_nhds (c.heart hx))
      (c.zones.warm_open.mem_nhds (c.hut.warm hx))) (r.eq _ hx).eventually
  obtain ⟨β, hb, hβ⟩ := exists_cutoff (hf.compact.inter_right c.zones.closedInside_closed)
    (fun x hx => hu x ⟨hx.2, hf.support hx.1⟩)
  let g x := β x • f x
  have t : Test g U := hb.smul_right (fun _ _ => hf.sm)
  have e {x} (hx : x ∈ b.heart) : f =ᶠ[𝓝 x] g := by
    by_cases h : x ∈ tsupport f
    · filter_upwards [hβ x ⟨h, hx.1⟩] with y hy
      simp [g, hy]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
      simp [g, hy]
  obtain ⟨ts, td⟩ := c.test_debit hd t
  have e₁ := dotPair_local (fun x _ => (r.testing.B v).weak x) hf (t.mono hp)
    (fun _ hx => (em _).imp (fun h => e ⟨h, hx⟩) (fun h => (r.testing.B v).exterior h))
  have e₂ := dotPair_local r.weak hY (td.mono hp)
    (fun x hx => (em _).imp
      (fun h => (he x ⟨h, hx⟩).trans
        ((e ⟨h, hx⟩).eventuallyEq_nhds.mono fun _ hg => debit_congr hg)) (r.zero x hx))
  rw [e₁, e₂, ← c.test_physical hd t, ← c.test_gauge r hd t]
  exact (dotPair_congr
    (fun _ hx => smul_same hx.2.symm (to_sm Beat.cd_scale))
    (fun _ hx => smul_weak (r.testing.h_weak hx.1.2 v) (to_sm Beat.cd_scale))
    ts).symm

end

/-! ## Conserved stress -/

def pullL (b : Scope e n) (x : M) : M →L[ℝ] M :=
  (-2 : ℝ) • mvc (mat (Beat.phys b.g x))ᵀ

/-- Flux coefficients before extension. -/
def edge (b : Scope e n) (i : Fin 4) (x : M) : G →L[ℝ] M :=
  (pullL b x).comp ((mvc (q i)).comp (mvc (matrixN b x)))

/-- Dressed flux coefficients. -/
def flux (i : Fin 4) (f : M → G) :=
  c.wrap (fun x => edge b i x (f x))

lemma mild_pull : c.Mild (pullL b) :=
  c.mild_phys.map (fun y => (-2 : ℝ) • mvc (mat y)ᵀ) fun _ _ =>
    ((@mvc (Fin 4) (Fin 4) _ _).contDiff.contDiffAt.comp _
      mat.contDiff.contDiffAt.matrix_transpose).const_smul _

lemma mild_edge (i) : c.Mild (edge b i) :=
  (c.mild_pull.prod c.mild_N).map
    (fun p => p.1.comp ((mvc (q i)).comp (mvc p.2))) fun _ _ =>
      contDiffAt_id.fst.clm_comp (contDiffAt_const.clm_comp
        ((@mvc SymIx SymIx _ _).contDiff.contDiffAt.comp _ contDiffAt_id.snd))

structure Flow (f : M → G) : Prop where
  cd : ContDiff ℝ ∞ f
  fading : c.Fading f
  source : ∀ x ∈ c.D, source b f x = 0

variable [MoldStencilAPI] {f : M → G}

variable {c} in
lemma Flow.flux_fading (h : c.Flow f) (i) : c.Fading (c.flux i f) :=
  (h.fading.apply (c.mild_edge i)).wrap

variable {c} in
lemma Flow.flux_cd (h : c.Flow f) (i) : ContDiff ℝ ∞ (c.flux i f) :=
  (h.fading.apply (c.mild_edge i)).wrap_cd

lemma debit_mul (h : c.Flow f) {a : M → ℝ} {x} (hx : x ∈ c.D)
    (ha : DifferentiableAt ℝ a x) :
    debit b (a • f) x = ∑ i, pd i a x • c.flux i f x := by
  have hd := ((c.mild_N.cd hx).matrix_mulVec h.cd.contDiffAt).differentiableAt (by decide)
  change DifferentiableAt ℝ (stress b f) x at hd
  have he : source b (a • f) x =
      a x • source b f x + ∑ i, pd i a x • (q i *ᵥ stress b f x) := by
    have hs : stress b (a • f) = a • stress b f :=
      funext fun x => Matrix.mulVec_smul (matrixN b x) (a x) (f x)
    simp only [source, hs, EAlg.Weak.D, dvg, WJ.j1, grad, pd_smul ha hd,
      show (a • stress b f) x = a x • stress b f x from rfl,
      Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
    abel
  change pullL b x (source b _ x) = _
  rw [he, h.source x hx, smul_zero, zero_add, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, flux, c.wrap_eq _ hx]
  rfl

/-! ## The flux identity with a cutoff -/

def band (δ : ℝ) (a : M → ℝ) : M → ℝ :=
  c.cut δ * c.cut δ * a

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [MoldStencilAPI]

lemma test_cut {δ} (hd : 0 < δ) {f : M → E} (hf : Test f univ) :
    Test (fun x => c.cut δ x • f x) b.punctured := by
  have t := hf.smul_left (fun _ _ => to_sm (c.cut_cd δ))
  refine ⟨t.cd, t.compact, ?_⟩
  intro x hx
  rw [← c.d_pos]
  by_contra! he
  apply (notMem_tsupport_iff_eventuallyEq.mpr _ hx)
  filter_upwards [c.continuous_d.continuousAt.eventually
    (gt_mem_nhds (show c.d x < 2 * δ by linarith))] with y hy
  rw [c.cut_zero hd (le_of_lt hy), zero_smul]; rfl

lemma test_band {δ} (hd : 0 < δ) {a : M → ℝ} (ha : Test a univ)
    {f : M → E} (hf : ContDiff ℝ ∞ f) :
    Test (c.band δ a • f) b.punctured := by
  have he : c.band δ a • f = (fun x => c.cut δ x • (c.cut δ x • (a x • f x))) := by
    funext x
    exact (mul_smul _ _ _).trans (mul_smul _ _ _)
  rw [he]
  exact c.test_cut hd ((ha.smul_right fun _ _ => to_sm hf).smul_left
    fun _ _ => to_sm (c.cut_cd δ))

end

def residue (δ : ℝ) (f : M → G) (x : M) :=
  ∑ i, c.chip (.some i) δ (c.flux i f) x

lemma residue_cd (δ) (hf : c.Flow f) : ContDiff ℝ ∞ (c.residue δ f) :=
  .sum fun i _ => c.chip_cd _ δ (hf.flux_fading i)

lemma residue_rapid {δ : Hy ℝ} (hd : Size δ) (hf : c.Flow f)
    {x : Hy M} {z} (hx : Near (𝓝 z) x) :
    Rapid δ (c.residue δ f) x :=
  fun p => .sum fun i _ => c.chip_rapid _ hd (hf.flux_fading i) hx p

variable {a a' : M → ℝ}

/-- Differentiate a time test with spatial cutoff constant on D. -/
def TimeSlope (a a' : M → ℝ) :=
  ∀ x ∈ c.D, ∀ i, pd i a x = if i = 0 then a' x else 0

lemma debit_band (δ) (hf : c.Flow f) (ha : Test a univ) (hs : c.TimeSlope a a')
    {x} (hx : x ∈ c.D) :
    debit b (c.band δ a • f) x =
      c.band δ a' x • c.flux 0 f x + c.cut δ x • ((2 * a x) • c.residue δ f x) := by
  have hc := (c.cut_cd δ).differentiable (by decide) x
  have hd := ha.cd.differentiable (by decide) x
  rw [c.debit_mul hf (a := c.band δ a) hx ((hc.mul hc).mul hd)]
  have e i : pd i (c.band δ a) x = (if i = 0 then c.band δ a' x else 0)
      + c.cut δ x * (2 * a x * pd i (c.cut δ) x) := by
    rw [band, pd_mul (hc.mul hc) hd, pd_mul hc hc, hs x hx, band]
    simp only [Pi.mul_apply]
    split <;> ring
  simp only [e, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [residue, Finset.smul_sum, Finset.smul_sum]
  simp only [c.chip_eq _ δ hx, shard, mul_smul]

variable [Tracks] {X : Sq (M → M)} {v : V n} (r : Rear b v X)
    (hf : c.Flow f) (ha : Test a univ)

include r hf ha

lemma band_flux (ha' : Test a' univ) (hs : c.TimeSlope a a') {δ} (hd : 0 < δ) :
    dotPair (b.testerB v) (c.band δ a • f) =
      dotPair X (c.band δ a' • c.flux 0 f) +
      dotPair (fun x => c.cut δ x • X x) (fun x => (2 * a x) • c.residue δ f x) := by
  have ht := c.test_band hd ha' (hf.flux_cd 0)
  have ht' : Test (fun x => c.cut δ x • ((2 * a x) • c.residue δ f x)) b.punctured :=
    c.test_cut hd ((ha.const_smul 2).smul_right fun _ _ => to_sm (c.residue_cd δ hf))
  rw [← dotPair_flip, ← dotPair_add r.weak ht ht']
  exact c.ibp r (c.test_band hd ha hf.cd) (ht.add ht') fun _ hx =>
    (c.isOpen.eventually_mem (c.heart hx)).mono fun _ hy =>
      (c.debit_band δ hf ha hs hy).symm

lemma output_flux {g : Ground G} (hg : Brief g)
    (he : EqOn g.uncurry (a • f) b.closedInside) {δ} (hd : 0 < δ) :
    dotPair (b.testerB v) (c.band δ a • f)
      + dotPair (b.testerB v) (fun x => a x • c.chip none δ f x) = b.B g ⬝ᵥ v := by
  have ht := (c.test_band hd ha hf.cd).mono (subset_univ _)
  have ht' := ha.smul_right (fun _ _ => to_sm (c.chip_cd none δ hf.fading))
  have hb := r.testing.B v
  rw [← dotPair_add (fun x _ => hb.weak x) ht ht']
  refine hb.pair (ht.add ht') hg (he.trans ?_)
  refine (Set.EqOn.closure (s := c.D) ?_ (ha.cd.continuous.smul hf.cd.continuous)
    (ht.add ht').cd.continuous).mono fun _ => c.covers
  intro x hx
  change a x • f x = (c.band δ a x) • f x + a x • c.chip none δ f x
  rw [c.chip_eq _ δ hx, ← mul_smul, ← add_smul]
  congr 1
  simp only [band, shard, Pi.mul_apply]
  ring

/-- Pairing with flux, in the limit of removing tip cutoffs. -/
lemma discharge [Transport] [Tent.API]
    (ha' : Test a' univ) (hs : c.TimeSlope a a')
    {g : Ground G} (hg : Brief g) (he : EqOn g.uncurry (a • f) b.closedInside)
    {δ : Hy ℝ} (hd : Size δ) (hn : Near (𝓝 0) δ) :
    Near (𝓝 (b.B g ⬝ᵥ v)) (dotPair X (c.band δ a' • c.flux 0 f)) := by
  have h₁ := c.chip_pair none hd hn
    (fun x => ((r.testing.B v).weak x).db.mono_budget (Budget.base_le _)) ha hf.fading
  have ht := ha.const_smul 2
  have h₂ : Near (𝓝 0)
      (dotPair (fun x => c.cut δ x • X x) (fun x => (2 * a x) • c.residue δ f x)) :=
    rapid_pair hd hn (c.cut_db r hd) ht.compact
      (.of_forall (ht.tsupp.smul_right fun _ _ => to_sm (c.residue_cd δ hf)))
      (fun hx => (c.residue_rapid hd hf hx).smul hd (.of_near ht.cd.contDiffAt hx))
  rw [show b.B g ⬝ᵥ v = b.B g ⬝ᵥ v - 0 - 0 by simp]
  refine ((tendsto_const_nhds.sub h₁.tendsto).sub h₂.tendsto).congr' ?_
  filter_upwards [hd.pos] with _ hd
  beta_reduce
  rw [← c.output_flux r hf ha hg he hd, add_sub_cancel_right,
    c.band_flux r hf ha ha' hs hd, add_sub_cancel_right]

end Canopy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj
