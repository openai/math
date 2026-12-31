module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scene
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.Flow.Peano
public import OAI.Analysis.AsymptoticField.Hyperfinite.TimelineDefs
import OAI.Analysis.AsymptoticField.Stress.Raw.Proof.Short
import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol

/-!
# Hyperfinite joining

Common proof method, for both the raw equations and passive tags:

1. propagate knot agreement to collar agreement,
2. hence solution properties on patches,
3. global regularity via NI gluing and DiscRegion.

Here we also prove retiming stability and record basic lemmas on velocity.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.HyperfiniteJoining

open Analysis.AsymptoticField Set Metric Filter
open scoped Matrix Topology FastCol

variable [Scale]

/-! ## Retiming and cost -/

def Aff (s : 𝓡 → 𝓡) (a : 𝓡) := ∀ t, s t = s 0 + a * t
def Enough (a : 𝓡) (C D : ℝ) := max 1 ‖a‖ * C ≤ D

namespace Enough
variable {a : 𝓡} {C D : ℝ} (e : Enough a C D) (c : 1 ≤ C)
include e c

theorem le : C ≤ D :=
  (le_mul_of_one_le_left (zero_le_one.trans c) (le_max_left ..)).trans e

theorem amp : ‖a‖ * D⁻¹ ≤ C⁻¹ := by
  have c0 := zero_lt_one.trans_le c
  rw [← div_eq_mul_inv, div_le_iff₀ (c0.trans_le (e.le c)),
    inv_mul_eq_div, le_div_iff₀ c0]
  exact (mul_le_mul_of_nonneg_right (le_max_right ..) c0.le).trans e

end Enough

namespace Aff

variable {a : 𝓡} {s : 𝓡 → 𝓡} (h : Aff s a)

def act (s : 𝓡 → 𝓡) (p : 𝓡 × AsymptoticVector3) := (s p.1, p.2)

def linear (a : 𝓡) : 𝓡 × AsymptoticVector3 →L[𝓡] 𝓡 × AsymptoticVector3 :=
  (a • ContinuousLinearMap.fst ..).prod (ContinuousLinearMap.snd ..)

include h

theorem act_eq : act s = fun p => (s 0, 0) + linear a p :=
  funext fun p => Prod.ext (h p.1) (zero_add p.2).symm

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem time_dirDerivWithin (f : 𝓡 → Y) (t) :
    dirDerivWithin univ 1 (fun t => f (s t)) t = a • dirDerivWithin univ 1 f (s t) := by
  rw [funext h]
  exact dirDerivWithin_on_affine ..

variable {Y₀ : ℕ → Type} [Model Y Y₀] {C D T T' : ℝ}

theorem time_jet {f : 𝓡 → Y} {t} (j : JetBound (closedBall 0 T) f (s t) C)
    (w : ‖a‖ * T' ≤ T) :
    JetBound (closedBall 0 T') (fun t => f (s t)) t C := by
  rw [h t] at j
  rw [funext h]
  exact j.comp_affine_one _ _ (fun _ hv => mem_closedBall_zero_iff.mpr (by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) (norm_nonneg _)).trans w))

variable {f : 𝓡 × AsymptoticVector3 → Y} {p : 𝓡 × AsymptoticVector3}

theorem reg {I U} (r : RegularOn f (I ×ˢ univ)) (maps : MapsTo s U I) :
    RegularOn (f ∘ act s) (U ×ˢ univ) := by
  refine r.comp ?_ fun _ hp => ⟨maps hp.1, trivial⟩
  unfold act
  rw [funext h]
  fun_prop

theorem jet (j : JetBound (closedBall 0 C⁻¹) f (act s p) C) (c : 1 ≤ C) (e : Enough a C D) :
    JetBound (closedBall 0 D⁻¹) (f ∘ act s) p D := by
  rw [h.act_eq] at j ⊢
  refine (j.comp_affine _ _ ?_).mono (e.le c)
  intro v hv
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hv ⊢
  refine ⟨?_, hv.2.trans (inv_anti₀ (zero_lt_one.trans_le c) (e.le c))⟩
  change ‖a * v.1‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _)).trans (e.amp c)

theorem material (r : RegularAt f (act s p)) (u : AsymptoticVector3) :
    dirDerivWithin univ (1, a • u) (f ∘ act s) p = a • dirDerivWithin univ (1, u) f (act s p) := by
  rw [h.act_eq] at r ⊢
  rw [← dirDerivWithin_smul_dir]
  exact r.cdr.cds_comp_affine _ _ [(1, a • u)]

end Aff

/-! ## Gluing -/
section

variable {L : Timeline} {r : ℝ} {Y : Type}

theorem glue_agrees {f : Hyper ℕ → 𝓡 → Y}
    (fit : L.Fits r)
    (seam : ∀ i, i + 1 < L.n → f i (L.t (i + 1)) = f (i + 1) (L.t (i + 1)))
    (uniq : ∀ i, i < L.n → ∀ j, j < L.n →
      ∀ U, IsOpen U →
      U ⊆ thicken r (L.seg i) → U ⊆ thicken r (L.seg j) → U ⊆ thicken r L.span →
      ∀ s t, ‖t-s‖ < r → uIcc s t ⊆ U → f i s = f j s → f i t = f j t) :
    ∀ i, i < L.n → EqOn (L.glue f) (f i) (thicken r (L.seg i)) := by
  intro i hi x hx
  refine fit.glue_eq ?_ hi hx
  intro i h t ht
  have hi : i < L.n := Hyper.hsucc_le_iff.mp h.le
  have a : ball (L.t (i + 1)) r ⊆ thicken r (L.seg i) :=
    fun _ ht => ⟨_, L.right_mem hi, mem_ball_iff_norm.mp ht⟩
  refine uniq i hi _ h _ isOpen_ball a
    (fun _ ht => ⟨_, L.left_mem h, mem_ball_iff_norm.mp ht⟩)
    (a.trans (L.thicken_seg_subset hi)) _ _ ht ?_ (seam i h)
  exact fun _ hy => mem_ball_iff_norm.mpr ((norm_le_norm_of_abs_le_abs
    (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left hy))).trans_lt ht)

theorem glue_reg {Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : Hyper ℕ → 𝓡 → AsymptoticVector3 → Y} (hr : 0 < r)
    (joint : NearlyInternalOn (fun p : Hyper ℕ × 𝓡 × AsymptoticVector3 => f p.1 p.2.1 p.2.2)
      {p | p.1 < L.n ∧ p.2.1 ∈ thicken r (L.seg p.1)})
    (agree : ∀ i, i + 1 < L.n → f i (L.t (i + 1)) = f (i + 1) (L.t (i + 1)))
    (reg : ∀ i, i < L.n →
      RegularOn (Function.uncurry (L.glue f)) (thicken r (L.seg i) ×ˢ univ))
    {C : ℝ} (c : 1 ≤ C)
    (jet : ∀ i, i < L.n → ∀ t ∈ thicken r (L.seg i), ∀ x,
      JetBound (closedBall 0 C⁻¹) (Function.uncurry (L.glue f)) (t, x) C) :
    RegularOn (Function.uncurry (L.glue f)) (thicken r L.span ×ˢ univ) := by
  -- Each collar gives a bounded DiscMap on a common width.
  have region (I : Set 𝓡) :
      DiscRegion 𝓡 (thicken r I ×ˢ (univ : Set AsymptoticVector3)) (closedBall 0 (min C⁻¹ r)) := by
    refine ⟨closedBall_mem_nhds _ (by positivity), ?_⟩
    intro x v hx hv t ht
    refine ⟨mem_thicken_of_close hx.1 ?_, trivial⟩
    rw [Prod.fst_add, add_sub_cancel_left]
    change ‖t • v.1‖ < r
    rw [norm_smul]
    have w := le_of_le_min_right (mem_closedBall_zero_iff.mp hv)
    rw [Prod.norm_def] at w
    exact (mul_le_mul_of_nonneg_left ((le_max_left ..).trans w) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hr ht)
  refine DiscMap.regOn (A := C) ?_ (region L.span) ?_
  · intro x hx v hv
    have i := L.idx_lt x.1
    exact DiscMap.of_cjet (region _) (reg _ i)
      (fun _ hy => (jet _ i _ hy.1 _).mono_set (closedBall_subset_closedBall (min_le_left ..)))
      ⟨L.thicken_idx hx.1, trivial⟩ hv
  · refine L.niOn_idx_thicken (f := fun i => Function.uncurry (f i)) NearlyInternalOn.id.fst
      (fun _ hx => hx.1) (joint.mono fun _ hx => ⟨hx.1, hx.2.2⟩) ?_
    intro i hi p _ hp
    simp only [Function.uncurry, hp, agree i hi]

theorem uncurry_eq {f g : 𝓡 → AsymptoticVector3 → Y} {I : Set 𝓡} (e : EqOn f g I) :
    EqOn (Function.uncurry f) (Function.uncurry g) (I ×ˢ univ) :=
  fun _ hx => congrFun (e hx.1) _
end

/-! ## Germ and clock transformations of the equations

No force regularity calculation is needed here; scaling identities
are unconditional for `fderiv`. Regularity needed for the intended
PDE meaning is of course tracked separately (including the safety
bound for the force).
-/

theorem Aff.shader {a s} (h : Aff s a) {t f v μ τ}
    (h₀ : Raw.Shader v μ τ (s t) f) :
    Raw.Shader (a • v) (a * μ) τ t (f ∘ s) := by
  have velocity :
      (f (s t)).vel (a • v) (a * μ) = fun x => a • (f (s t)).vel v μ x := by
    funext x
    simp only [Pi.smul_apply, Raw.vel, mul_smul, smul_add]
  constructor
  · intro x
    simp only [Function.comp_apply, velocity]
    rw [h.time_dirDerivWithin (fun t => (f t).ω x), h₀.vort, ← ccurl_smul_post]
    congr 1
    funext y
    simp only [smul_add, map_smul, LinearMap.smul_apply, mul_assoc,
      mul_smul]
  · intro x
    simp only [Function.comp_apply, velocity]
    rw [h.time_dirDerivWithin (fun t => (f t).W x), h₀.tangent,
      dirDerivWithin_smul_post, dirDerivWithin_smul_dir, smul_sub]
  · intro x
    simp only [Function.comp_apply, velocity]
    rw [h.time_dirDerivWithin (fun t => (f t).a x), h₀.weight, dirDerivWithin_smul_dir, smul_neg]

/-! ## Scene -/

namespace Scene

section
variable {I H μ τ C T f} (h : Scene I H μ τ C T f)
include h

theorem restrict {U} (hu : IsOpen U) (s : U ⊆ I) :
    Scene U H μ τ C T f where
  isOpen := hu
  large := h.large
  reg := h.reg.mono (prod_mono s (Subset.refl _))
  confined _ ht := h.confined _ (s ht)
  jet _ ht := h.jet _ (s ht)
  safe _ ht := h.safe _ (s ht)
  div _ ht := h.div _ (s ht)
  shader _ ht := h.shader _ (s ht)
  far _ ht := h.far _ (s ht)

public theorem congr {H' μ' τ' g} (v : EqOn H H' I) (m : EqOn μ μ' I)
    (u : EqOn τ τ' I) (e : EqOn f g I) :
    Scene I H' μ' τ' C T g where
  isOpen := h.isOpen
  large := h.large
  reg := h.reg.congr (uncurry_eq e.symm)
  confined _ ht := e ht ▸ h.confined _ ht
  jet t ht x := (h.jet t ht x).congr ((uncurry_eq e.symm).eventuallyEq_of_mem
    ((h.isOpen.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩))
  safe _ ht := e ht ▸ h.safe _ ht
  div _ ht := e ht ▸ h.div _ ht
  shader _ ht := by
    rw [← v ht, ← m ht, ← u ht]
    exact (h.shader _ ht).congr (e.symm.eventuallyEq_of_mem (h.isOpen.mem_nhds ht))
  far t ht x hx := (h.far t ht x hx).congr
    ((e.symm.eventuallyEq_of_mem (h.isOpen.mem_nhds ht)).fun_comp (·.b x))

/-- Retime affinely; the slope may have either sign (or vanish). -/
public theorem affine {U} (hu : IsOpen U) {s : 𝓡 → 𝓡} (maps : MapsTo s U I)
    {a} (g : ∀ t, s t = s 0 + a * t)
    {D T' : ℝ} (e : max 1 ‖a‖ * C ≤ D) (w : ‖a‖ * T' ≤ T) :
    Scene U (fun t => a • H (s t)) (fun t => a * μ (s t)) (τ ∘ s) D T' (f ∘ s) := by
  change Aff s a at g
  change Enough a C D at e
  exact {
    isOpen := hu
    large := h.large.trans (e.le h.large)
    reg := g.reg h.reg maps
    confined _ ht := h.confined _ (maps ht)
    jet t ht x := g.jet (p := (t, x)) (h.jet _ (maps ht) x) h.large e
    safe _ ht x hx := (inv_anti₀ (zero_lt_one.trans_le h.large) (e.le h.large)).trans
      (h.safe _ (maps ht) x hx)
    div _ ht := h.div _ (maps ht)
    shader _ ht := g.shader (h.shader _ (maps ht))
    far _ ht x hx := (g.time_jet (h.far _ (maps ht) x hx) w).mono (e.le h.large)
  }

public theorem time_jet {t} (ht : t ∈ I) (x) :
    JetBound (closedBall 0 C⁻¹) (fun t => f t x) t C :=
  (h.jet t ht x).left (fun _ hv => by simpa using hv)

theorem as_picture : Raw.Picture I H μ τ C f where
  reg := h.reg
  window t ht := {
    large := h.large
    reg := h.reg.comp ((RegularOn.const t).prod RegularOn.id) (fun _ _ => ⟨ht, trivial⟩)
    jetNorm x := (h.jet t ht x).right (fun _ hv => by simpa using hv)
    support := (h.confined _ ht).trans (closedBall_subset_closedBall h.large)
    safe := h.safe t ht
    div := h.div t ht
  }
  eqn := h.shader

end

/-- Assemble consecutive pieces given exact knot matching. -/
public theorem glue [NearlyInternal.ColKernelTheory] {L : Timeline} {r : ℝ} (fit : L.Fits r)
    {H μ τ C T} {f : Hyper ℕ → 𝓡 → Raw}
    (h : ∀ i, i < L.n → Scene (thicken r (L.seg i)) H μ τ C T (f i))
    (small : r ≤ C⁻¹)
    (hH : RegularOn (Function.uncurry H) (thicken r L.span ×ˢ univ))
    (hμ : NearlyInternalOn μ (thicken r L.span)) (hτ : NearlyInternalOn τ (thicken r L.span))
    (joint : NearlyInternalOn (fun p : Hyper ℕ × 𝓡 × AsymptoticVector3 => f p.1 p.2.1 p.2.2)
      {p | p.1 < L.n ∧ p.2.1 ∈ thicken r (L.seg p.1)})
    (agree : ∀ i, i + 1 < L.n → f i (L.t (i + 1)) = f (i + 1) (L.t (i + 1))) :
    Scene (thicken r L.span) H μ τ C T (L.glue f) ∧
      ∀ i, i < L.n → EqOn (L.glue f) (f i) (thicken r (L.seg i)) := by
  have eq := glue_agrees fit agree fun i hi j hj U hu a b s _ _ d k =>
    let p := (h i hi).restrict hu a
    let q := (h j hj).restrict hu b
    Raw.Proof.local_unique hu (hH.mono (prod_mono s (Subset.refl _))) (hμ.mono s) (hτ.mono s)
      p.as_picture q.as_picture (fun x _ ht => p.time_jet ht x)
      (fun x _ ht => q.time_jet ht x) k (d.trans_le small)
  have patch i hi := (h i hi).congr (eqOn_refl _ _) (eqOn_refl _ _) (eqOn_refl _ _)
    (eq i hi).symm
  have p t := patch _ (L.idx_lt t)
  have large := (h 0 L.pos).large
  exact ⟨{
    isOpen := isOpen_thicken
    large := large
    reg := glue_reg fit.pos joint agree (fun i hi => (patch i hi).reg)
      large (fun i hi => (patch i hi).jet)
    confined t ht := (p t).confined t (L.thicken_idx ht)
    jet t ht := (p t).jet t (L.thicken_idx ht)
    safe t ht := (p t).safe t (L.thicken_idx ht)
    div t ht := (p t).div t (L.thicken_idx ht)
    shader t ht := (p t).shader t (L.thicken_idx ht)
    far t ht := (p t).far t (L.thicken_idx ht)
  }, eq⟩

end Scene

/-! ## First integrals -/

section
variable {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {y : 𝓡 → AsymptoticVector3}
variable {Y : Type} {Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

public theorem constant_traj [ModelVectorSpace Y Y₀] {a b} (hy : CTraj v y (uIcc a b))
    {F : 𝓡 × AsymptoticVector3 → Y} {U} (h : RegularOn F U) (ho : IsOpen U)
    (maps : ∀ t ∈ uIcc a b, (t, y t) ∈ U)
    (zero : ∀ t ∈ uIcc a b, dirDerivWithin univ (1, v t (y t)) F (t, y t) = 0) :
    F (b, y b) = F (a, y a) := by
  have n := h.ni.comp (NearlyInternalOn.id.prod hy.ni) (fun t ht => maps t ht)
  refine n.eq_of_deriv_zero fun t ht => ?_
  have r := h.regAt (ho.mem_nhds (maps t ht))
  exact ((r.cdat _).along (hasDerivWithinAt_timeGraph (hy.deriv t ht))).congr_deriv (zero t ht)
end

namespace Ribbon

section
variable {I v C q} (h : Ribbon I v C q)
include h

public theorem along {y a b} (hy : CTraj v y (uIcc a b)) (s : uIcc a b ⊆ I) :
    q b (y b) = q a (y a) :=
  constant_traj hy h.reg (h.isOpen.prod isOpen_univ) (fun _ ht => ⟨s ht, trivial⟩)
    (fun _ ht => h.transported _ (s ht) _)

public theorem vanishes {t} (ht : t ∈ I) {x} (hx : 1 < ‖x‖) : q t x = 0 :=
  Raw.Proof.off (h.confined t ht) hx

theorem unique (hv : RegularOn (Function.uncurry v) (I ×ˢ univ))
    {q'} (h' : Ribbon I v C q')
    {a b} (s : uIcc a b ⊆ I) (eq : q a = q' a) : q b = q' b := by
  rw [uIcc_comm] at s
  funext x
  by_contra ne
  -- Any partial trajectory from x must stay in one of the supports.
  have n := hv.ni.mono (prod_mono s (Subset.refl _))
  obtain ⟨y, hy, hx⟩ := NearlyInternalOn.exists_traj_of_bound n (x := x) (B := 1) (by
    intro t ht y hy hx
    apply le_of_not_gt
    intro large
    have sub := (uIcc_subset_uIcc_left ht).trans s
    rw [← hx, ← h.along hy sub, ← h'.along hy sub, h.vanishes (s ht) large,
        h'.vanishes (s ht) large] at ne
    exact ne rfl)
  exact ne (by rw [← hx, ← h.along hy s, ← h'.along hy s, eq])

theorem restrict {U} (hu : IsOpen U) (s : U ⊆ I) : Ribbon U v C q where
  isOpen := hu
  large := h.large
  reg := h.reg.mono (prod_mono s (Subset.refl _))
  confined _ ht := h.confined _ (s ht)
  jet _ ht := h.jet _ (s ht)
  transported _ ht := h.transported _ (s ht)

public theorem congr {v' q'} (hv : EqOn v v' I) (e : EqOn q q' I) :
    Ribbon I v' C q' where
  isOpen := h.isOpen
  large := h.large
  reg := h.reg.congr (uncurry_eq e.symm)
  confined _ ht := e ht ▸ h.confined _ ht
  jet t ht x := (h.jet t ht x).congr ((uncurry_eq e.symm).eventuallyEq_of_mem
    ((h.isOpen.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩))
  transported t ht x := by
    rw [← hv ht, ← h.transported t ht x]
    exact cds_congr_nhds ((uncurry_eq e.symm).eventuallyEq_of_mem
      ((h.isOpen.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)) [_]

/-- Retime affinely; the slope may have either sign (or vanish). -/
public theorem affine {U} (hu : IsOpen U) {s : 𝓡 → 𝓡} (maps : MapsTo s U I)
    {a} (g : ∀ t, s t = s 0 + a * t)
    {D} (e : max 1 ‖a‖ * C ≤ D) :
    Ribbon U (fun t => a • v (s t)) D (q ∘ s) := by
  change Aff s a at g
  change Enough a C D at e
  exact {
    isOpen := hu
    large := h.large.trans (e.le h.large)
    reg := g.reg h.reg maps
    confined _ ht := h.confined _ (maps ht)
    jet t ht x := g.jet (p := (t, x)) (h.jet _ (maps ht) x) h.large e
    transported t ht x := (g.material (p := (t, x)) (h.jet _ (maps ht) x).reg _).trans
      (by simp [Aff.act, h.transported _ (maps ht)])
  }

end

theorem label_covectors {A : AsymptoticVector3 → 𝓡} (ha : Regular A) (x) :
    covectors (fun y => (A y, A y • y)) x = (A x)^2 • 1 := by
  have e : covectors (fun y => (A y, A y • y)) x =
      jacobianWithin univ (fun y => (A x * A y) • (y - x)) x := by
    unfold covectors
    congr 1
    funext y
    dsimp only
    rw [smul_sub, mul_smul, mul_smul, smul_comm (A x) (A y) x]
  rw [e]
  have p : RegularAt (fun y => A x * A y) x :=
    (RegularAt.const _).mul (ha.regAt univ_mem)
  have q := RegularAt.id (p := x)
  have c := RegularAt.const (p := x) x
  ext i j
  rw [jacobianWithin, Matrix.of_apply, p.cdr.dirDerivWithin_smul (q.sub c).cdr,
      q.cdr.dirDerivWithin_sub c.cdr, dirDerivWithin_id_univ, dirDerivWithin_const]
  simp [Matrix.one_apply, asymptoticUnitVec, Pi.single_apply, sq]

/-- Initialize labels reproducing physical coordinates on the vorticity. -/
public theorem marked_label {f : Raw} {A : AsymptoticVector3 → 𝓡} (ha : Regular A)
    (h : ∀ x, f.ω x ≠ 0 → A x = 1) : Marked f (fun x => (A x, A x • x)) :=
  ⟨h, fun x => by rw [label_covectors ha]; simp [← pow_mul]⟩

/-- Assemble consecutive pieces given exact knot matching. -/
public theorem glue {L : Timeline} {r : ℝ} (fit : L.Fits r)
    {v C} {q : Hyper ℕ → 𝓡 → Tag}
    (h : ∀ i, i < L.n → Ribbon (thicken r (L.seg i)) v C (q i))
    (hv : RegularOn (Function.uncurry v) (thicken r L.span ×ˢ univ))
    (joint : NearlyInternalOn (fun p : Hyper ℕ × 𝓡 × AsymptoticVector3 => q p.1 p.2.1 p.2.2)
      {p | p.1 < L.n ∧ p.2.1 ∈ thicken r (L.seg p.1)})
    (agree : ∀ i, i + 1 < L.n → q i (L.t (i + 1)) = q (i + 1) (L.t (i + 1))) :
    Ribbon (thicken r L.span) v C (L.glue q) ∧
      ∀ i, i < L.n → EqOn (L.glue q) (q i) (thicken r (L.seg i)) := by
  have eq := glue_agrees fit agree fun i hi j hj U hu a b s _ _ _ k =>
    ((h i hi).restrict hu a).unique (hv.mono (prod_mono s (Subset.refl _)))
      ((h j hj).restrict hu b) k
  have patch i hi := (h i hi).congr (eqOn_refl _ _) (eq i hi).symm
  have p t := patch _ (L.idx_lt t)
  have large := (h 0 L.pos).large
  exact ⟨{
    isOpen := isOpen_thicken
    large := large
    reg := glue_reg fit.pos joint agree (fun i hi => (patch i hi).reg)
      large (fun i hi => (patch i hi).jet)
    confined t ht := (p t).confined t (L.thicken_idx ht)
    jet t ht := (p t).jet t (L.thicken_idx ht)
    transported t ht := (p t).transported t (L.thicken_idx ht)
  }, eq⟩

end Ribbon

/-! ## Velocity -/

namespace Scene

variable {I H μ τ C T f} (h : Scene I H μ τ C T f)
include h

public theorem omega_zero {t} (ht : t ∈ I) {x} (hx : 1 < ‖x‖) : (f t).ω x = 0 :=
  Raw.Proof.off (Raw.Proof.wsupport (h.confined t ht)) hx

variable [NearlyInternal.ColKernelTheory]

public theorem reg_b : RegularOn (fun p => (f p.1).b p.2) (I ×ˢ univ) :=
  Raw.regularOn_b h.isOpen h.reg h.confined

public theorem reg_vel (hv : RegularOn (Function.uncurry H) (I ×ˢ univ)) (hm : RegularOn μ I) :
    RegularOn (fun p => (f p.1).vel (H p.1) (μ p.1) p.2) (I ×ˢ univ) :=
  Raw.velocity_regularOn h.isOpen h.reg h.confined hv hm

end Scene
end HarmonicTransfer.HyperfiniteJoining

end

end OAI.MathematicalPhysics.NavierStokes
