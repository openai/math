module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# Pulse chart calculus (Mj, Mk)

All-order asymptotic estimates as seen in a fixed chart (`Seen`).
`Probes` describes auxiliary plots controlled by such estimates.

* `RoundAt` uses a uniform Cartesian disk rescaling. `Reg` sets disk scale R.
* `Thin` uses lens coordinates: Cartesian space at scale R, with
  thin-time coordinate s at scale d near the cone. `ThinAt` adds an
  extra transverse scaling σ. `Looks` is the characterization of `Probes`
  for a lens.
* Convenient access: `Reg.plot`, `Thin.plot`, `ThinAt.plot` pull estimates
  back to arbitrary plots controlled by scale conditions on their coordinates.
  For `Looks` at σ=1 one can use `.of_quad` (full plot at R, Q at dR)
  or on the cone `.of_cone` (sp at R and s at d).
* See the last part for comparing estimates at different scales
  and taking a (Cartesian) derivative. `Seen.derivative` tests with a
  curve plot; useful in getting gain for special vector fields.
* `pjet [h1,h2,...]` extends `jgrow` to handle `Seen` (always by going
  into eye coordinates) and some more algebraic operations.

Recall the convention of a suppressed pointwise index argument
(e.g., `Ev (OnCone h r z)`). Comparisons `a ≲[b] c` are in magnitude.
Orders of derivatives are standard.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.JGrow
noncomputable section

open Matrix Filter Set Topology Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise ContDiff
open scoped FastInstances.Normed

sb_fix_matrix

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- All-jet estimate through an eye. -/
def Seen (b : Budget) (e : Hy Eye) (W : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  AllJetAt b W (fun y => f (e.go y)) 0

/-- Isotropic estimate at spatial scale a. -/
abbrev RoundAt (b : Budget) (a W : Hy ℝ) (f : Hy (V 4 → E)) (z : Hy (V 4)) :=
  Seen b (disk a z) W f

/-- Regular scale. -/
abbrev Reg (b : Budget) (r W : Hy ℝ) (f : Hy (V 4 → E)) (z : Hy (V 4)) :=
  RoundAt b (R r z) W f z

/-- Thin scale with extra transverse factor σ. -/
abbrev ThinAt (b : Budget) (r σ W : Hy ℝ) (f : Hy (V 4 → E)) (z : Hy (V 4)) :=
  Seen b (lens r σ z) W f

abbrev Thin (b : Budget) (r W : Hy ℝ) (f : Hy (V 4 → E)) (z : Hy (V 4)) :=
  ThinAt b r 1 W f z

variable {b : Budget} {e : Hy Eye} {W₁ W₂ : Hy ℝ}
  {f g : Hy (V 4 → E)}

namespace Seen

lemma jet (hf : Seen b e W₁ f) : AllJetAt b W₁ (fun y => f (e.go y)) 0 := hf

lemma val (hf : Seen b e W₁ f) : ‖f e.z‖ ≲[b] W₁ := by
  simpa only [Eye.center] using hf.jet.val

lemma mono (hf : Seen b e W₁ f) (hw : W₁ ≲[b] W₂) :
    Seen b e W₂ f := hf.jet.mono hw

lemma mono_budget {b' : Budget} (hf : Seen b e W₁ f) (hb : b ≤ b') :
    Seen b' e W₁ f := hf.jet.mono_budget hb

lemma congr (hf : Seen b e W₁ f) (he : Ev (g =ᶠ[𝓝 e.z] f)) :
    Seen b e W₁ g :=
  hf.jet.congr (he.mono fun h => e.tendsto.eventually h)

lemma congr_eye {e' : Hy Eye} (hf : Seen b e W₁ f) (he : Ev (e = e')) :
    Seen b e' W₁ f :=
  hf.jet.congr (he.mono fun h => h ▸ EventuallyEq.rfl)

lemma zero : Seen b e W₁ (fun _ => (0 : E)) := AllJetAt.zero

lemma const {c : Hy E} (hc : ‖c‖ ≲[b] W₁) :
    Seen b e W₁ (fun _ => c) := AllJetAt.const hc

lemma add (hf : Seen b e W₁ f) (hg : Seen b e W₁ g) :
    Seen b e W₁ (fun y => f y + g y) := hf.jet.add hg

lemma sub (hf : Seen b e W₁ f) (hg : Seen b e W₁ g) :
    Seen b e W₁ (fun y => f y - g y) := hf.jet.sub hg

lemma neg (hf : Seen b e W₁ f) : Seen b e W₁ (fun y => - f y) := hf.jet.neg

lemma smul {p : Hy (V 4 → ℝ)} (hp : Seen b e W₁ p) (hf : Seen b e W₂ f) :
    Seen b e (W₁*W₂) (fun y => p y • f y) := hp.jet.smul hf

lemma const_smul {a : Hy ℝ} (hf : Seen b e W₂ f) (ha : a ≲[b] W₁) :
    Seen b e (W₁*W₂) (fun y => a • f y) := hf.jet.const_smul ha

lemma prodMk {p : Hy (V 4 → F)} (hf : Seen b e W₁ f) (hp : Seen b e W₁ p) :
    Seen b e W₁ (fun y => (f y, p y)) := hf.jet.prodMk hp

lemma sum {ι : Type*} {s : Finset ι} {p : Hy (ι → V 4 → E)}
    (hp : ∀ i ∈ s, Seen b e W₁ (p i)) :
    Seen b e W₁ (fun y => ∑ i ∈ s, p i y) :=
  AllJetAt.sum (f := fun i y => p i (e.go y)) hp

lemma map (L : E →L[ℝ] F) (hf : Seen b e W₁ f) :
    Seen b e W₁ (fun y => L (f y)) := hf.jet.map L

lemma apply {ι : Type*} [Fintype ι] {p : Hy (V 4 → ι → E)}
    (hp : Seen b e W₁ p) (i : ι) :
    Seen b e W₁ (fun y => p y i) := hp.jet.apply i

lemma pi {ι : Type*} [Fintype ι] {p : Hy (V 4 → ι → E)}
    (hp : ∀ i, Seen b e W₁ (fun y => p y i)) :
    Seen b e W₁ p := AllJetAt.pi hp

lemma comp_left {p : Hy (E → F)} (hf : Seen b e 1 f)
    (hp : AllJetAt b W₁ p (f e.z)) :
    Seen b e W₁ (fun y => p (f y)) :=
  hf.jet.comp_left (hp.congr_point (.of_forall (by intro; rw [Eye.center])))

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G) {p : Hy (V 4 → F)}
    (hf : Seen b e W₁ f) (hp : Seen b e W₂ p) :
    Seen b e (W₁*W₂) (fun y => L (f y) (p y)) := hf.jet.bilinear L hp

end Seen

/-- Admissible plot: can be written locally in eye coordinates
with all jet costs bounded by 1. -/
def Probes (b : Budget) (e : Hy Eye) (p : Hy (F → V 4)) (x : Hy F) : Prop :=
  ∃ q : Hy (F → V 4), Ev (q x = 0) ∧ AllJetAt b 1 q x ∧ Ev (p =ᶠ[𝓝 x] e.go ∘ q)

variable {p : Hy (F → V 4)} {x : Hy F}

lemma Seen.probe (hf : Seen b e W₁ f) (hp : Probes b e p x) :
    AllJetAt b W₁ (fun y => f (p y)) x := by
  obtain ⟨q,h0,hq,eq⟩ := hp
  exact (hq.comp_left (hf.jet.congr_point (h0.mono Eq.symm))).congr
    (eq.mono fun h => h.mono fun _ hy => congrArg f hy)

lemma Seen.weaken {e' : Hy Eye} (hf : Seen b e W₁ f)
    (he : Probes b e e'.go 0) : Seen b e' W₁ f := hf.probe he

namespace Probes

lemma center (hp : Probes b e p x) : Ev (p x = e.z) := by
  obtain ⟨q,h0,_,eq⟩ := hp
  filter_upwards [h0,eq] with i h he
  rw [he.self_of_nhds, Function.comp_apply, h, Eye.center]

lemma self : Probes b e e.go 0 :=
  ⟨fun x => x, .of_forall rfl, .id (by ugrow []), .of_forall EventuallyEq.rfl⟩

lemma congr {p' : Hy (F → V 4)} (hp : Probes b e p x) (he : Ev (p' =ᶠ[𝓝 x] p)) :
    Probes b e p' x := by
  obtain ⟨q,h0,hq,eq⟩ := hp
  exact ⟨q,h0,hq,he.mp (eq.mono fun h h' => h'.trans h)⟩

lemma mono_budget {b' : Budget} (hp : Probes b e p x) (hb : b ≤ b') :
    Probes b' e p x := by
  obtain ⟨q,h0,hq,eq⟩ := hp
  exact ⟨q,h0,hq.mono_budget hb,eq⟩

lemma comp {u : Hy (G → F)} {y : Hy G} (hp : Probes b e p x)
    (h0 : Ev (u y = x)) (hu : AllJetAt b 1 u y) :
    Probes b e (fun t => p (u t)) y := by
  obtain ⟨q,h1,hq,eq⟩ := hp
  refine ⟨fun t => q (u t), ?_, hu.comp_left (hq.congr_point (h0.mono Eq.symm)), ?_⟩
  · exact h0.mp (h1.mono fun h h' => (congrArg q h').trans h)
  · filter_upwards [eq, h0, (hu 0).cd] with i he h0 hc
    rw [← h0] at he
    exact hc.continuousAt.eventually he

lemma trans {e' : Hy Eye} (he : Probes b e e'.go 0)
    (hp : Probes b e' p x) : Probes b e p x := by
  obtain ⟨q,h0,hq,eq⟩ := hp
  exact (he.comp h0 hq).congr eq

end Probes

/-! ## Uniform disks -/

variable {a : Hy ℝ} {z : Hy (V 4)}

lemma probes_disk (ha : Ev (0 < a)) :
    Probes b (disk a z) p x ↔
      Ev (p x = z) ∧ AllJetAt b a (fun y => p y - z) x := by
  constructor
  · intro hp
    have h : RoundAt b a a (fun y => y - z) z := by
      change AllJetAt b a (fun y => z + a • y - z) 0
      simp only [add_sub_cancel_left]
      jgrow []
    exact ⟨hp.center,h.probe hp⟩
  · rintro ⟨h0,h⟩
    refine ⟨fun y => a⁻¹ • (p y - z), ?_, ?_, ?_⟩
    · filter_upwards [h0] with i he
      rw [he, sub_self, smul_zero]
    · jgrow [h,ha]
    · filter_upwards [ha] with i hpos
      refine Eventually.of_forall fun y => ?_
      change p y = z + a • a⁻¹ • (p y - z)
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]

lemma RoundAt.cd (hf : RoundAt b a W₁ f z) (ha : Ev (0 < a)) (n : ℕ) :
    Ev (ContDiffAt ℝ n f z) := by
  filter_upwards [(hf n).cd,ha] with i hh hpos
  have hi : ContDiffAt ℝ n (fun y => a⁻¹ • (y-z)) z :=
    (contDiffAt_const (c := a⁻¹)).smul (contDiffAt_id.sub (contDiffAt_const (c := z)))
  have hv : a⁻¹ • (z-z) = 0 := by rw [sub_self, smul_zero]
  rw [← hv] at hh
  refine (hh.comp z hi).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change f y = f (z + a • a⁻¹ • (y-z))
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]

lemma roundAt_one : RoundAt b 1 W₁ f z ↔ AllJetAt b W₁ f z := by
  constructor
  · intro hf
    refine (AllJetAt.comp_add_left (-z)
      (hf.jet.congr_point (y := -z + z) (.of_forall (neg_add_cancel _).symm))).congr ?_
    refine Ev.of_forall ?_
    intro i
    refine Eventually.of_forall fun y => ?_
    change f y = f (z + (1:ℝ) • (-z+y))
    rw [one_smul, add_neg_cancel_left]
  · intro hf
    change AllJetAt b W₁ (fun y => f (z + (1:ℝ) • y)) 0
    simp only [one_smul]
    exact AllJetAt.comp_add_left z (hf.congr_point (.of_forall (add_zero _).symm))

lemma Probes.disk_disk {c : Hy ℝ} (ha : Ev (0 < a)) (hc : c ≲[b] a) :
    Probes b (disk a z) (disk c z).go 0 := by
  rw [probes_disk ha]
  refine ⟨.of_forall (disk _ _).center, ?_⟩
  change AllJetAt b a (fun y => z + c • y - z) 0
  simp only [add_sub_cancel_left]
  jgrow [hc]

lemma RoundAt.shrink {c : Hy ℝ} (hf : RoundAt b a W₁ f z)
    (ha : Ev (0 < a)) (hc : c ≲[b] a) :
    RoundAt b c W₁ f z := hf.weaken (.disk_disk ha hc)

/-! ## Differentiating -/

/-- Taking a derivative in an auxiliary parameter. -/
lemma jet_of_slice {u : Hy (F × ℝ → E)} {v : Hy (F → E)}
    (hu : AllJetAt b W₁ u 0)
    (hv : Ev (∀ᶠ y in 𝓝 0, HasDerivAt (fun t => u (y,t)) (v y) 0)) :
    AllJetAt b W₁ v 0 := by
  have hD : AllJetAt b W₁ (fun y => fderiv ℝ u (y,0) (0,1)) 0 := by
    have h : AllJetAt b W₁ (fun y => fderiv ℝ u y (0,1)) 0 := by jgrow [hu.fderiv]
    have hi : AllJetAt b 1 (fun y : F => (y, (0:ℝ))) 0 := by jgrow []
    exact hi.comp_left h
  refine hD.congr ?_
  filter_upwards [(hu 1).cd,hv] with i hh hv
  have hs : Tendsto (fun y : F => (y,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hs.eventually (hh.eventually (by simp)),hv] with y hh hv
  have hd := (hh.differentiableAt (by simp)).hasFDerivAt
  exact hv.unique (hd.comp_hasDerivAt 0 ((hasDerivAt_const _ y).prodMk (hasDerivAt_id' _)))

lemma Seen.of_smul {a : Hy ℝ} (ha : Ev (0 < a))
    (h : Seen b e W₁ (fun y => a • f y)) :
    Seen b e (W₁/a) f := by
  have h' : Seen b e (W₁/a) (fun y => a⁻¹ • a • f y) := by unfold Seen; jgrow [h.jet]
  refine h'.congr (ha.mono fun h => Eventually.of_forall fun y => ?_)
  exact (inv_smul_smul₀ h.ne' _).symm

lemma Seen.derivative {v : Hy (V 4 → V 4)}
    (hf : Seen b e W₁ f) (ha : Ev (0 < a)) (hs : Ev (ContDiffAt ℝ 1 f e.z))
    (c : Hy (V 4 → ℝ → V 4))
    (hc : Ev (∀ᶠ y in 𝓝 e.z, c y 0 = y ∧ HasDerivAt (c y) (a • v y) 0))
    (hp : Probes b e (fun q : V 4 × ℝ => c (e.go q.1) q.2) 0) :
    Seen b e (W₁/a) (fun y => fderiv ℝ f y (v y)) := by
  apply Seen.of_smul ha
  refine jet_of_slice (hf.probe hp) ?_
  filter_upwards [hs,hc] with i hs hc
  suffices h : ∀ᶠ y in 𝓝 e.z, HasDerivAt (f ∘ c y) (a • fderiv ℝ f y (v y)) 0 from
    e.tendsto.eventually h
  filter_upwards [hs.eventually (by simp),hc] with y hs hc
  have hd := (hs.differentiableAt one_ne_zero).hasFDerivAt
  have hd' : HasFDerivAt f (fderiv ℝ f y) (c y 0) := by rw [hc.1]; exact hd
  simpa only [map_smul] using hd'.comp_hasDerivAt 0 hc.2

lemma Seen.linear {v : Hy (V 4 → V 4)}
    (hf : Seen b e W₁ f) (ha : Ev (0 < a)) (hs : Ev (ContDiffAt ℝ 1 f e.z))
    (hp : Probes b e
      (fun q : V 4 × ℝ => e.go q.1 + q.2 • a • v (e.go q.1)) 0) :
    Seen b e (W₁/a) (fun y => fderiv ℝ f y (v y)) :=
  hf.derivative ha hs (fun y t => y + t • a • v y)
    (.of_forall (Eventually.of_forall fun y => by
      constructor
      · rw [zero_smul, add_zero]
      · simpa only [one_smul] using
          (((hasDerivAt_id' (0:ℝ)).smul_const (a • v y)).const_add y))) hp

lemma RoundAt.fderiv_apply (hf : RoundAt b a W₁ f z) (ha : Ev (0 < a)) (v : V 4) :
    RoundAt b a (W₁/a) (fun y => fderiv ℝ f y v) z := by
  refine hf.linear ha (hf.cd ha 1) ?_
  rw [probes_disk ha]
  refine ⟨.of_forall ?_, ?_⟩
  · intro i
    simp only [Prod.fst_zero, Eye.center, Prod.snd_zero, zero_smul, add_zero]
    rfl
  · change AllJetAt b a
      (fun q : V 4 × ℝ => z + a • q.1 + q.2 • a • v - z) 0
    simp only [add_assoc, add_sub_cancel_left, smul_smul]
    jgrow []

lemma RoundAt.pd (hf : RoundAt b a W₁ f z) (ha : Ev (0 < a)) (i : Fin 4) :
    RoundAt b a (W₁/a) (SmoothBranching.pd i f) z :=
  hf.fderiv_apply ha (Pi.single i 1)

lemma Seen.of_clm_apply [FiniteDimensional ℝ F] {p : Hy (V 4 → F →L[ℝ] E)}
    (hp : ∀ v : F, Seen b e W₁ (fun y => p y v)) :
    Seen b e W₁ p := by
  let B := Module.finBasis ℝ F
  let put i := ContinuousLinearMap.smulRightL ℝ F E (B.coord i).toContinuousLinearMap
  have h : Seen b e W₁ (fun y => ∑ i, put i (p y (B i))) :=
    Seen.sum fun i _ => (hp (B i)).map (put i)
  refine h.congr (.of_forall (Eventually.of_forall fun y => ?_))
  refine ContinuousLinearMap.ext fun v => ?_
  rw [_root_.sum_apply]
  change p y v = ∑ i, (B.repr v) i • p y (B i)
  simp only [← map_smul, ← map_sum, B.sum_repr]

lemma RoundAt.fderiv (hf : RoundAt b a W₁ f z) (ha : Ev (0 < a)) :
    RoundAt b a (W₁/a) (fderiv ℝ f) z :=
  Seen.of_clm_apply (hf.fderiv_apply ha)

/-! ## Extending jet arithmetic -/

namespace PJ

variable {k : Prop} {x : Hy E} {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma tx_rule {t : Hy (E → ℝ)} {v : Hy (E → V n)}
    (ht : JAt k b W₁ t x) (hv : JAt k b W₂ v x) :
    JAt k b (|W₁| + |W₂|) (fun y => tx (t y) (v y)) x :=
  (ht.prodMk' hv).map (txCLE n).toContinuousLinearMap

lemma sp_rule {v : Hy (E → V (n+1))} (hv : JAt k b W₁ v x) :
    JAt k b W₁ (fun y => sp (v y)) x :=
  hv.map (spCLM n)

lemma dot_rule {v w : Hy (E → ι → ℝ)}
    (hv : JAt k b W₁ v x) (hw : JAt k b W₂ w x) :
    JAt k b (W₁*W₂) (fun y => v y ⬝ᵥ w y) x :=
  hv.bilinear dotProductB hw

lemma mulVec_rule {v : Hy (E → Matrix ι κ ℝ)} {w : Hy (E → κ → ℝ)}
    (hv : JAt k b W₁ v x) (hw : JAt k b W₂ w x) :
    JAt k b (W₁*W₂) (fun y => v y *ᵥ w y) x :=
  hv.bilinear mulVecB hw

lemma transpose_rule {v : Hy (E → Matrix ι κ ℝ)} (hv : JAt k b W₁ v x) :
    JAt k b W₁ (fun y => (v y)ᵀ) x :=
  hv.map transposeL

class BoundedTimes (F G H : Type*) [HMul F G H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] : Prop where
  rep : ∃ L : F →L[ℝ] G →L[ℝ] H, ∀ a b, a * b = L a b

instance (priority := low) alg_times {K : Type*} [NormedRing K] [NormedAlgebra ℝ K] :
    BoundedTimes K K K := ⟨.intro (ContinuousLinearMap.mul ℝ K) (fun _ _ => rfl)⟩

instance matrix_times {μ : Type*} [Fintype μ] :
    BoundedTimes (Matrix ι κ ℝ) (Matrix κ μ ℝ) (Matrix ι μ ℝ) :=
  ⟨.intro matrixMulB (fun _ _ => rfl)⟩

lemma mul_rule {H : Type*} [HMul F G H] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [h : BoundedTimes F G H]
    {v : Hy (E → F)} {w : Hy (E → G)}
    (hv : JAt k b W₁ v x) (hw : JAt k b W₂ w x) :
    JAt k b (W₁*W₂) (fun y => v y * w y) x := by
  obtain ⟨L,hL⟩ := h.rep
  simp only [hL]
  exact hv.bilinear L hw

end PJ

end

meta section

namespace PJ

open Ultra Lean Meta Elab Tactic

def ops : Array (Name × Nat × Nat × Name) := #[
  (``tx, 3, 2, ``tx_rule),
  (``sp, 2, 1, ``sp_rule),
  (``dotProduct, 7, 2, ``dot_rule),
  (``Matrix.mulVec, 7, 2, ``mulVec_rule),
  (``Matrix.transpose, 4, 1, ``transpose_rule),
  (``HMul.hMul, 6, 2, ``mul_rule)]

/-- Like `jgrow`, with rules for space-time decomposition, real dot product,
real matrix multiplication, mulVec and transpose. -/
scoped elab &"pjet" "[" hs:term,* "]" : tactic =>
  closeMainGoalUsing `pjet fun target _ => do
    let hints ← hs.getElems.mapM fun h => elabTerm h none
    let hints ← hints.mapM fun h => do
      let h ← instantiateMVars h
      let t ← withReducible <| whnf (← inferType h)
      if t.isAppOf ``Seen then mkAppM ``Seen.jet #[h] else return h
    let goal ← instantiateMVars target
    let t ← withReducible <| whnf goal
    let goal ← if t.isAppOf ``Seen then unfoldDefinition t else pure goal
    JGrow.prove goal hints ops

end PJ

end

noncomputable section
open scoped PJ
open Matrix Filter Set Topology Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise ContDiff
open scoped FastInstances.Normed

sb_fix_matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Budget} {x : Hy E} {A : Hy ℝ}

example {p : Hy (E → Mat 4 3)} {z : Hy (E → V 4)}
    (hp : AllJetAt b A p x) (hz : AllJetAt b 1 z x) :
    AllJetAt b (A^2) (fun y =>
      (p y * (p y)ᵀ) *ᵥ tx ((z y ⬝ᵥ z y) * z y 0) (sp (z y))) x := by
  pjet [hp,hz]

/-! ## Some unit-cost compositions -/

lemma jet_post {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : Hy (E → F)} {v : F → G} {t : F}
    (hu : AllJetAt b 1 u x) (ht : Ev (u x = t)) (hv : ContDiffAt ℝ ∞ v t) :
    AllJetAt b 1 (fun y => v (u y)) x :=
  hu.comp_left (.of_compact isCompact_singleton (by rintro _ rfl; exact hv) ht)

section
open SmoothBranching.Extensions
variable {u : Hy (E → ℝ)}

lemma jet_exp (hu : AllJetAt b 1 (fun y => u y - u x) x) :
    AllJetAt b (Real.exp (u x)) (fun y => Real.exp (u y)) x := by
  have h := jet_post hu (.of_forall (sub_self _)) Real.contDiff_exp.contDiffAt
  have h' : AllJetAt b (Real.exp (u x)) (fun y => Real.exp (u y - u x) * Real.exp (u x)) x := by
    jgrow [h]
  simpa only [← Real.exp_add, sub_add_cancel] using h'

lemma jet_sqrt (hu : AllJetAt b A u x) (hp : Ev (0 < u x)) (hl : A ≲[b] u x) :
    AllJetAt b (√(u x)) (fun y => √(u y)) x := by
  have h : AllJetAt b 1 (fun y => u y / u x) x := by jgrow [hu,hl]
  have hs := jet_post h (hp.mono fun h => div_self h.ne') (Real.contDiffAt_sqrt one_ne_zero)
  have hs' : AllJetAt b (√(u x)) (fun y => √(u x) * √(u y / u x)) x := by jgrow [hs]
  refine hs'.congr (hp.mono fun hp => Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← Real.sqrt_mul hp.le, mul_div_cancel₀ _ hp.ne']

lemma jet_rad {n : ℕ} {p : Hy (E → V n)}
    (hp : AllJetAt b A p x) (hpos : Ev (0 < rad (p x))) (hl : A ≲[b] rad (p x)) :
    AllJetAt b (rad (p x)) (fun y => rad (p y)) x := by
  have h : AllJetAt b (A^2) (fun y => p y ⬝ᵥ p y) x := by pjet [hp]
  refine jet_sqrt h ?_ ?_
  · simpa only [← rad_sq] using hpos.mono (fun hv => pow_pos hv 2)
  · simp only [← rad_sq]
    ugrow [hl]

lemma jet_dir {n : ℕ} {p : Hy (E → V n)}
    (hp : AllJetAt b A p x) (hpos : Ev (0 < rad (p x))) (hl : A ≲[b] rad (p x)) :
    AllJetAt b 1 (fun y => dir (p y)) x := by
  unfold dir
  pjet [hp,jet_rad hp hpos hl,hpos,hl]

lemma jet_prod {ι : Type*} {s : Finset ι} {p : Hy (E → ι → ℝ)}
    (hp : ∀ i ∈ s, AllJetAt b A (fun y => p y i) x) :
    AllJetAt b (A ^ s.card) (fun y => ∏ i ∈ s, p y i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty]
    jgrow []
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, pow_succ', Finset.prod_insert hi]
    exact (hp i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : Hy (E → Matrix ι ι ℝ)}

lemma jet_det (hp : AllJetAt b A p x) :
    AllJetAt b (A ^ Fintype.card ι) (fun y => (p y).det) x := by
  simp only [det_apply']
  refine AllJetAt.sum fun σ _ => ?_
  have h : AllJetAt b (A ^ Fintype.card ι) (fun y => ∏ i, p y (σ i) i) x :=
    jet_prod fun i _ => hp.map (entryL (σ i) i)
  jgrow [h]

lemma jet_minv (hp : AllJetAt b A p x) (hn : Ev ((p x).det ≠ 0))
    (hl : ‖(p x)⁻¹‖ ≲[b] A⁻¹) :
    AllJetAt b (A⁻¹) (fun y => (p y)⁻¹) x := by
  have h : AllJetAt b 1 (fun y => (p x)⁻¹ * p y) x := by pjet [hp,hl]
  have hi : AllJetAt b 1 (fun y => ((p x)⁻¹ * p y)⁻¹) x :=
    jet_post h (hn.mono fun hn => nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn))
      (contDiffAt_id.matrix_inv (by simp))
  have hh : AllJetAt b (A⁻¹) (fun y => ((p x)⁻¹ * p y)⁻¹ * (p x)⁻¹) x := by
    pjet [hi,hl]
  refine hh.congr (hn.mono fun hn => Eventually.of_forall fun y => ?_)
  dsimp only
  have hd := isUnit_iff_ne_zero.mpr hn
  rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hd, mul_assoc, mul_nonsing_inv _ hd,
    mul_one]

end

/-! ## Comparing scales

Some packages of basic arithmetic facts useful with `ugrow`.
-/

variable {r σ : Hy ℝ} {z : Hy (V 4)} {h : Hy Half}

lemma sizes (hr : Ev (0 < r)) (z : Hy (V 4)) :
    Ev (0 < r ∧ r ≤ d r z ∧ d r z ≤ R r z) :=
  hr.mono fun hr => ⟨hr, (le_abs_self _).trans (r_le_d ..), d_le_R hr _⟩

lemma reach (r : Hy ℝ) (z : Hy (V 4)) :
    Ev (‖z‖ ≤ R r z ∧ ‖sp z‖ ≤ R r z) :=
  .of_forall ⟨norm_le_R .., (norm_sp_le _).trans (norm_le_R ..)⟩

lemma cone_sizes (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Ev (0 < ρ z ∧ ρ z ≤ R r z ∧ R r z ≤ 3 * ρ z ∧
      |s h z| ≤ 3 * d r z ∧ R r z ≤ 3 * |s h.op z|) :=
  hc.mp (hr.mono fun hr hc =>
    ⟨hc.pos, ρ_le_R .., hc.radial, hc.thin hr, hc.opposite⟩)

lemma positive_d (hr : Ev (0 < r)) (z : Hy (V 4)) : Ev (0 < d r z) :=
  hr.mono fun h => d_pos h _

lemma positive_R (hr : Ev (0 < r)) (z : Hy (V 4)) : Ev (0 < R r z) :=
  hr.mono fun h => R_pos h _

lemma cone_cases (r : Hy ℝ) (z : Hy (V 4)) :
    (∃ h : Hy Half, Ev (OnCone h r z)) ∨ Ev (∀ h, ¬OnCone h r z) := by
  by_cases hc : Ev (∃ h, OnCone h r z)
  · exact Or.inl (ev_exists.mp hc)
  · exact Or.inr ((ev_not.mpr hc).mono not_exists.mp)

lemma off_sizes (hr : Ev (0 < r)) (hoff : Ev (∀ h, ¬OnCone h r z)) :
    Ev (R r z ≤ 136 * d r z) :=
  hoff.mp (hr.mono fun hr => off_cone hr)

lemma tick_le (hr : Ev (0 < r)) (z : Hy (V 4)) :
    tick r z z ≲ d r z := by
  rcases cone_cases r z with ⟨h,hc⟩ | hoff
  · have e : Ev (tick r z z = s h z) := hc.mono fun h => tick_cone h _
    ugrow [e,cone_sizes hr hc]
  · have q : Ev (|tick r z z| ≤ R r z) := hoff.mono fun hoff => by
      rw [tick_off hoff]
      exact (time_le_rad _).trans (rad_le_R ..)
    ugrow [q,off_sizes hr hoff]

lemma sign_size (h : Hy Half) : Ev (|h.sign| = 1) := .of_forall (sign_abs _)

/-! ## Probing lenses

A plot looks admissible if its spatial jet is controlled at scale R,
thin coordinate at scale d, and transverse variation (relative to the axis)
at scale σR.
-/

structure Looks (b : Budget) (r σ : Hy ℝ) (z : Hy (V 4))
    (p : Hy (E → V 4)) (x : Hy E) : Prop where
  center : Ev (p x = z)
  space : AllJetAt b (R r z) (fun y => sp (p y)) x
  thin : AllJetAt b (d r z) (fun y => tick r z (p y)) x
  cross : AllJetAt b (σ * R r z) (fun y => tran (sp (p y) - sp z)) x

variable {p : Hy (E → V 4)}

lemma lens_space (r : Hy ℝ) (hs : σ ≲[b] 1) (z : Hy (V 4)) :
    ThinAt b r σ (R r z) sp z := by
  change AllJetAt b _ (fun y => sp ((lens r σ z).go y)) 0
  simp only [sp_lens, shade, tran]
  pjet [hs,reach r z]

lemma lens_tick (hr : Ev (0 < r)) (b : Budget) (σ : Hy ℝ) (z : Hy (V 4)) :
    ThinAt b r σ (d r z) (tick r z) z := by
  change AllJetAt b _ (fun y => tick r z ((lens r σ z).go y)) 0
  simp only [tick_lens]
  pjet [tick_le hr z]

lemma lens_cross (b : Budget) (r σ : Hy ℝ) (z : Hy (V 4)) :
    ThinAt b r σ (σ * R r z) (fun y => tran (sp y - sp z)) z := by
  change AllJetAt b _ (fun y => tran (sp ((lens r σ z).go y) - sp z)) 0
  simp only [sp_lens, add_sub_cancel_left, tran_smul, tran_shade]
  unfold tran
  pjet []

lemma Probes.looks (hp : Probes b (lens r σ z) p x)
    (hr : Ev (0 < r)) (hs : σ ≲[b] 1) :
    Looks b r σ z p x :=
  ⟨hp.center, (lens_space r hs z).probe hp,
   (lens_tick hr b σ z).probe hp, (lens_cross b r σ z).probe hp⟩

lemma Looks.probes (hp : Looks b r σ z p x)
    (hr : Ev (0 < r)) (hs : Ev (0 < σ)) :
    Probes b (lens r σ z) p x := by
  refine ⟨fun y => unzoom r σ z (p y), ?_, ?_, ?_⟩
  · filter_upwards [hp.center] with i he
    rw [he, unzoom_self]
  · simp only [unzoom, shade]
    pjet [hp.space,hp.thin,hp.cross,reach r z,tick_le hr z]
  · filter_upwards [hr,hs] with i hr hs
    exact Eventually.of_forall fun _ => (lens_unzoom hr hs ..).symm

lemma looks_lens (hr : Ev (0 < r)) (hs : σ ≲[b] 1) (z : Hy (V 4)) :
    Looks b r σ z (lens r σ z).go 0 :=
  Probes.self.looks hr hs

lemma Looks.of_fields (he : Ev (p x = z))
    (hp : AllJetAt b (R r z) (fun y => sp (p y)) x)
    (ht : AllJetAt b (d r z) (fun y => tick r z (p y)) x) :
    Looks b r 1 z p x := by
  refine ⟨he,hp,ht,?_⟩
  unfold tran
  pjet [hp,reach r z]

lemma Looks.of_cone (hc : Ev (OnCone h r z)) (he : Ev (p x = z))
    (hp : AllJetAt b (R r z) (fun y => sp (p y)) x)
    (ht : AllJetAt b (d r z) (fun y => s h (p y)) x) :
    Looks b r 1 z p x :=
  .of_fields he hp (ht.congr (hc.mono fun h => Eventually.of_forall fun _ => tick_cone h _))

lemma Looks.aperture {τ : Hy ℝ} (hp : Looks b r σ z p x) (hs : σ ≲[b] τ) :
    Looks b r τ z p x :=
  ⟨hp.center,hp.space,hp.thin,hp.cross.mono (by ugrow [hs])⟩

lemma Looks.normal (hp : Looks b r σ z p x) (hc : Ev (OnCone h r z)) :
    AllJetAt b (d r z) (fun y => s h (p y)) x :=
  hp.thin.congr (hc.mono fun h => Eventually.of_forall fun _ => (tick_cone h _).symm)

lemma Looks.time_off (hp : Looks b r σ z p x) (hoff : Ev (∀ h, ¬OnCone h r z)) :
    AllJetAt b (d r z) (fun y => p y 0) x :=
  hp.thin.congr (hoff.mono fun h => Eventually.of_forall fun _ => (tick_off h _).symm)

/-! ### Deriving Cartesian and ray measures of plots -/

lemma plot_radius (hr : Ev (0 < r)) (hc : Ev (OnCone h r z))
    (he : Ev (p x = z)) (hp : AllJetAt b (R r z) (fun y => sp (p y)) x) :
    AllJetAt b (R r z) (fun y => ρ (p y)) x := by
  have hv : Ev (rad (sp (p x)) = ρ z) := he.mono fun e => congrArg ρ e
  have hs := cone_sizes hr hc
  exact (jet_rad hp (by ugrow [hv,hs]) (by ugrow [hv,hs])).mono (by ugrow [hv,hs])

lemma Looks.radius (hp : Looks b r σ z p x) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    AllJetAt b (R r z) (fun y => ρ (p y)) x :=
  plot_radius hr hc hp.center hp.space

lemma Looks.full (hp : Looks b r σ z p x) (hr : Ev (0 < r)) :
    AllJetAt b (R r z) p x := by
  have ht : AllJetAt b (R r z) (fun y => p y 0) x := by
    rcases cone_cases r z with ⟨h,hc⟩ | hoff
    · have hh : AllJetAt b (R r z)
          (fun y => s h (p y) + h.sign * ρ (p y)) x := by
        pjet [hp.normal hc,hp.radius hr hc,sign_size h,sizes hr z]
      simpa only [s, sub_add_cancel] using hh
    · exact (hp.time_off hoff).mono (by ugrow [sizes hr z])
  have hh : AllJetAt b (R r z) (fun y => tx (p y 0) (sp (p y))) x := by
    pjet [ht,hp.space]
  simpa only [tx_sp] using hh

lemma plot_bearing (hr : Ev (0 < r)) (hc : Ev (OnCone h r z))
    (he : Ev (p x = z)) (hp : AllJetAt b (R r z) (fun y => sp (p y)) x) :
    AllJetAt b 1 (fun y => bearing h (p y)) x := by
  have hv : Ev (rad (sp (p x)) = ρ z) := he.mono fun e => congrArg ρ e
  have hs := cone_sizes hr hc
  unfold bearing
  pjet [jet_dir hp (by ugrow [hv,hs]) (by ugrow [hv,hs]), sign_size h]

lemma Looks.bearing_jet (hp : Looks b r σ z p x) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    AllJetAt b 1 (fun y => bearing h (p y)) x :=
  plot_bearing hr hc hp.center hp.space

lemma plot_s (hr : Ev (0 < r)) (hc : Ev (OnCone h r z))
    (he : Ev (p x = z)) (hp : AllJetAt b (R r z) p x) (k : Hy Half) :
    AllJetAt b (R r z) (fun y => s k (p y)) x := by
  have hρ := plot_radius hr hc he (by pjet [hp])
  unfold s
  pjet [hp,hρ,sign_size k]

lemma jet_Q (hp : AllJetAt b A p x) :
    AllJetAt b (A^2) (fun y => Q (p y)) x := by
  simp only [Q,ρ,rad_sq]
  pjet [hp]

lemma Looks.quad (hp : Looks b r σ z p x) (hr : Ev (0 < r)) :
    AllJetAt b (d r z * R r z) (fun y => Q (p y)) x := by
  rcases cone_cases r z with ⟨h,hc⟩ | hoff
  · exact ((hp.normal hc).mul (plot_s hr hc hp.center (hp.full hr) h.op)).congr
      (.of_forall (Eventually.of_forall fun _ => (s_mul_op h _).symm))
  · exact (jet_Q (hp.full hr)).mono (by ugrow [off_sizes hr hoff,sizes hr z])

lemma plot_tick (hr : Ev (0 < r)) (he : Ev (p x = z))
    (hp : AllJetAt b (R r z) p x)
    (hq : AllJetAt b (d r z * R r z) (fun y => Q (p y)) x) :
    AllJetAt b (d r z) (fun y => tick r z (p y)) x := by
  rcases cone_cases r z with ⟨h,hc⟩ | hoff
  · have hv : Ev (0 < R r z ∧ R r z ≤ 3 * |s h.op (p x)|) := by
      filter_upwards [positive_R hr z,hc,he] with i hr hc he
      rw [he]
      exact ⟨hr,hc.opposite⟩
    have hs := plot_s hr hc he hp h.op
    have ht : AllJetAt b (d r z) (fun y => Q (p y) / s h.op (p y)) x := by
      pjet [hq,hs,hv]
    have hn : Ev (s h.op (p x) ≠ 0) := by ugrow [hv]
    refine ht.congr ?_
    filter_upwards [hn,hc,(hs 0).cd] with i hn hc hs
    filter_upwards [hs.continuousAt.eventually_ne hn] with y hy
    rw [tick_cone hc, ← s_mul_op h, mul_div_cancel_right₀ _ hy]
  · have h : AllJetAt b (d r z) (fun y => p y 0) x := by
      pjet [hp,off_sizes hr hoff,sizes hr z]
    exact h.congr (hoff.mono fun ho => Eventually.of_forall fun _ => tick_off ho _)

lemma Looks.of_quad (hr : Ev (0 < r)) (he : Ev (p x = z))
    (hp : AllJetAt b (R r z) p x)
    (hq : AllJetAt b (d r z * R r z) (fun y => Q (p y)) x) :
    Looks b r 1 z p x :=
  .of_fields he (by pjet [hp]) (plot_tick hr he hp hq)

lemma plot_R (hr : Ev (0 < r)) (he : Ev (p x = z))
    (hp : AllJetAt b (R r z) p x) :
    AllJetAt b (R r z) (fun y => R r (p y)) x := by
  have hs : AllJetAt b ((R r z)^2) (fun y => r^2 + rad (p y) ^ 2) x := by
    simp only [rad_sq]
    pjet [hp,sizes hr z]
  have hv : Ev (r^2 + rad (p x) ^ 2 = (R r z)^2) :=
    he.mono fun e => by rw [e, R_sq]
  have h := positive_R hr z
  exact (jet_sqrt hs (by ugrow [hv,h]) (by ugrow [hv])).mono (by ugrow [hv])

lemma Looks.small (hp : Looks b r σ z p x) (hr : Ev (0 < r)) :
    AllJetAt b (d r z) (fun y => d r (p y)) x := by
  have hR := plot_R hr hp.center (hp.full hr)
  have hvR : Ev (R r (p x) = R r z) := hp.center.mono fun e => congrArg (R r) e
  have hs : AllJetAt b ((d r z)^2)
      (fun y => r^2 + (Q (p y) / R r (p y)) ^ 2) x := by
    pjet [hp.quad hr,hR,hvR,sizes hr z]
  have hv : Ev (r^2 + (Q (p x) / R r (p x)) ^ 2 = (d r z)^2) :=
    hp.center.mono fun e => by rw [e,d,soft_sq]
  have h := positive_d hr z
  exact (jet_sqrt hs (by ugrow [hv,h]) (by ugrow [hv])).mono (by ugrow [hv])

lemma probes_radial (hr : Ev (0 < r)) :
    Probes b (disk (R r z) z) p x ↔ Ev (p x = z) ∧ AllJetAt b (R r z) p x := by
  rw [probes_disk (positive_R hr z)]
  constructor
  · rintro ⟨he,h⟩
    have hp : AllJetAt b (R r z) (fun y => p y - z + z) x := by pjet [h,reach r z]
    exact ⟨he,by simpa only [sub_add_cancel] using hp⟩
  · rintro ⟨he,h⟩
    exact ⟨he,by pjet [h,reach r z]⟩

lemma plot_disk (hr : Ev (0 < r)) (b : Budget) (z : Hy (V 4)) :
    AllJetAt b (R r z) (disk (R r z) z).go 0 :=
  ((probes_radial hr).mp Probes.self).2

lemma Looks.disk_probe (hp : Looks b r σ z p x) (hr : Ev (0 < r)) :
    Probes b (disk (R r z) z) p x :=
  (probes_radial hr).mpr ⟨hp.center,hp.full hr⟩

lemma Looks.disk_reg (hr : Ev (0 < r)) (hs : R r z ≲[b] d r z) :
    Looks b r 1 z (disk (R r z) z).go 0 :=
  have hp := plot_disk hr b z
  .of_quad hr (.of_forall (disk ..).center) hp ((jet_Q hp).mono (by ugrow [hs]))

lemma Looks.compose {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q : Hy (G → E)} {y : Hy G} (hp : Looks b r σ z p x)
    (he : Ev (q y = x)) (hq : AllJetAt b 1 q y) :
    Looks b r σ z (fun t => p (q t)) y :=
  have e' := he.mono Eq.symm
  ⟨he.mp (hp.center.mono fun h h' => (congrArg p h').trans h),
    hq.comp_left (hp.space.congr_point e'),
    hq.comp_left (hp.thin.congr_point e'),
    hq.comp_left (hp.cross.congr_point e')⟩

lemma Q_add (z y : V 4) :
    Q (z+y) = Q z + Q y + 2 * (z 0 * y 0 - sp z ⬝ᵥ sp y) := by
  simp only [Q,ρ,rad_sq,Pi.add_apply,sp_add,add_dotProduct,dotProduct_add,
    dotProduct_comm (sp y) (sp z)]
  ring

lemma tran_add (x y : V 3) : tran (x+y) = tran x + tran y := by
  rw [tran, Pi.add_apply, add_smul, tran, tran]; abel

lemma Looks.perturb {q : Hy (E → V 4)}
    (hp : Looks b r σ z p x) (hr : Ev (0 < r))
    (hs : d r z ≲[b] σ * R r z)
    (he : Ev (q x = 0)) (hq : AllJetAt b (d r z) q x) :
    Looks b r σ z (fun y => p y + q y) x := by
  have e : Ev (p x + q x = z) :=
    he.mp (hp.center.mono fun h e => by rw [h,e,add_zero])
  have hf := hp.full hr
  have h : AllJetAt b (R r z) (fun y => p y + q y) x := by
    pjet [hf,hq,sizes hr z]
  refine ⟨e, by pjet [h], plot_tick hr e h ?_, ?_⟩
  · simp only [Q_add]
    pjet [hp.quad hr,jet_Q hq,hf,hq,sizes hr z]
  · simp only [sp_add, add_sub_right_comm, tran_add]
    have hh : AllJetAt b (d r z) (fun y => tran (sp (q y))) x := by
      unfold tran
      pjet [hq]
    exact hp.cross.add (hh.mono hs)

lemma looks_const (hr : Ev (0 < r)) :
    Looks b r σ z (fun _ => z) x := by
  refine ⟨.of_forall rfl, by pjet [reach r z], by pjet [tick_le hr z], ?_⟩
  simp only [sub_self, tran_zero]; exact .zero

lemma Looks.disk_thin (hr : Ev (0 < r)) (hs : d r z ≲[b] σ * R r z) :
    Looks b r σ z (disk (d r z) z).go 0 :=
  (looks_const hr).perturb hr hs (.of_forall (smul_zero _)) (by pjet [])

/-- A bounded aperture, not so small as to impede testing at scale d. -/
structure Width (b : Budget) (r σ : Hy ℝ) (z : Hy (V 4)) : Prop where
  pos : Ev (0 < σ)
  upper : σ ≲[b] 1
  lower : d r z ≲[b] σ * R r z

lemma Width.one (hr : Ev (0 < r)) : Width b r 1 z :=
  ⟨.of_forall zero_lt_one, by ugrow [], by ugrow [sizes hr z]⟩

/-! ## Comparing scales of field estimates -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Hy (V 4 → F)}

lemma Reg.plot (hf : Reg b r A f z) (hr : Ev (0 < r))
    (he : Ev (p x = z)) (hp : AllJetAt b (R r z) p x) :
    AllJetAt b A (fun y => f (p y)) x :=
  hf.probe ((probes_radial hr).mpr ⟨he,hp⟩)

lemma ThinAt.plot (hf : ThinAt b r σ A f z)
    (hr : Ev (0 < r)) (hs : Ev (0 < σ)) (hp : Looks b r σ z p x) :
    AllJetAt b A (fun y => f (p y)) x :=
  hf.probe (hp.probes hr hs)

lemma Thin.plot (hf : Thin b r A f z)
    (hr : Ev (0 < r)) (hp : Looks b r 1 z p x) :
    AllJetAt b A (fun y => f (p y)) x :=
  ThinAt.plot hf hr (.of_forall zero_lt_one) hp

lemma Reg.thin (hf : Reg b r A f z) (hr : Ev (0 < r)) :
    Thin b r A f z :=
  hf.weaken ((looks_lens hr (by ugrow []) z).disk_probe hr)

lemma Thin.reg (hf : Thin b r A f z) (hr : Ev (0 < r)) (hs : R r z ≲[b] d r z) :
    Reg b r A f z :=
  hf.plot hr (.disk_reg hr hs)

lemma Thin.reg_off (hf : Thin b r A f z) (hr : Ev (0 < r))
    (hoff : Ev (∀ h, ¬OnCone h r z)) :
    Reg b r A f z :=
  hf.reg hr (by ugrow [off_sizes hr hoff,sizes hr z])

lemma ThinAt.narrow {τ : Hy ℝ} (hf : ThinAt b r σ A f z)
    (hr : Ev (0 < r)) (hs : Ev (0 < σ)) (ht : τ ≲[b] 1) (hts : τ ≲[b] σ) :
    ThinAt b r τ A f z :=
  hf.plot hr hs ((looks_lens hr ht z).aperture hts)

lemma Thin.narrow (hf : Thin b r A f z)
    (hr : Ev (0 < r)) (hs : σ ≲[b] 1) :
    ThinAt b r σ A f z :=
  ThinAt.narrow hf hr (.of_forall zero_lt_one) hs hs

lemma ThinAt.small (hf : ThinAt b r σ A f z)
    (hr : Ev (0 < r)) (hs : Width b r σ z) :
    RoundAt b (d r z) A f z :=
  hf.plot hr hs.pos (.disk_thin hr hs.lower)

lemma Thin.small (hf : Thin b r A f z) (hr : Ev (0 < r)) :
    RoundAt b (d r z) A f z :=
  ThinAt.small hf hr (.one hr)

lemma Reg.cd (hf : Reg b r A f z) (hr : Ev (0 < r)) (n : ℕ) :
    Ev (ContDiffAt ℝ n f z) :=
  RoundAt.cd hf (positive_R hr z) n

lemma ThinAt.cd (hf : ThinAt b r σ A f z)
    (hr : Ev (0 < r)) (hs : Width b r σ z) (n : ℕ) :
    Ev (ContDiffAt ℝ n f z) :=
  (hf.small hr hs).cd (positive_d hr z) n

lemma Thin.cd (hf : Thin b r A f z) (hr : Ev (0 < r)) (n : ℕ) :
    Ev (ContDiffAt ℝ n f z) :=
  ThinAt.cd hf hr (.one hr) n

lemma Reg.fderiv (hf : Reg b r A f z) (hr : Ev (0 < r)) :
    Reg b r (A / R r z) (fderiv ℝ f) z :=
  RoundAt.fderiv hf (positive_R hr z)

lemma Reg.pd (hf : Reg b r A f z) (hr : Ev (0 < r)) (i : Fin 4) :
    Reg b r (A / R r z) (pd i f) z :=
  RoundAt.pd hf (positive_R hr z) i

lemma ThinAt.fderiv_apply (hf : ThinAt b r σ A f z)
    (hr : Ev (0 < r)) (hs : Width b r σ z) (v : V 4) :
    ThinAt b r σ (A / d r z) (fun y => fderiv ℝ f y v) z := by
  apply hf.linear (positive_d hr z) (hf.cd hr hs 1)
  have hp : Looks b r σ z (fun q : V 4 × ℝ => (lens r σ z).go q.1) 0 :=
    (looks_lens hr hs.upper z).compose (.of_forall rfl) (by pjet [])
  refine Looks.probes (hp.perturb hr hs.lower (.of_forall (zero_smul _ _)) ?_) hr hs.pos
  simp only [smul_smul]
  pjet []

lemma ThinAt.fderiv (hf : ThinAt b r σ A f z)
    (hr : Ev (0 < r)) (hs : Width b r σ z) :
    ThinAt b r σ (A / d r z) (fderiv ℝ f) z :=
  Seen.of_clm_apply (hf.fderiv_apply hr hs)

lemma ThinAt.pd (hf : ThinAt b r σ A f z)
    (hr : Ev (0 < r)) (hs : Width b r σ z) (i : Fin 4) :
    ThinAt b r σ (A / d r z) (pd i f) z :=
  hf.fderiv_apply hr hs (Pi.single i 1)

lemma Thin.fderiv (hf : Thin b r A f z) (hr : Ev (0 < r)) :
    Thin b r (A / d r z) (fderiv ℝ f) z :=
  ThinAt.fderiv hf hr (.one hr)

lemma Thin.pd (hf : Thin b r A f z) (hr : Ev (0 < r)) (i : Fin 4) :
    Thin b r (A / d r z) (pd i f) z :=
  ThinAt.pd hf hr (.one hr) i

lemma Reg.congr_point {r' : Hy ℝ} {z' : Hy (V 4)} (hf : Reg b r A f z)
    (er : Ev (r = r')) (ez : Ev (z = z')) :
    Reg b r' A f z' := by
  refine hf.congr_eye ?_
  filter_upwards [er,ez] with i er ez
  rw [er,ez]

lemma ThinAt.congr_point {r' : Hy ℝ} {z' : Hy (V 4)} (hf : ThinAt b r σ A f z)
    (er : Ev (r = r')) (ez : Ev (z = z')) :
    ThinAt b r' σ A f z' := by
  refine hf.congr_eye ?_
  filter_upwards [er,ez] with i er ez
  rw [er,ez]

/-! ### Canonical fields -/

lemma reg_id (b : Budget) (hr : Ev (0 < r)) (z : Hy (V 4)) :
    Reg b r (R r z) (fun y => y) z := plot_disk hr b z

lemma reg_R (b : Budget) (hr : Ev (0 < r)) (z : Hy (V 4)) :
    Reg b r (R r z) (R r) z :=
  plot_R hr (.of_forall (disk ..).center) (plot_disk hr b z)

lemma reg_ρ (b : Budget) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Reg b r (R r z) ρ z :=
  plot_radius hr hc (.of_forall (disk ..).center)
    (by pjet [plot_disk hr b z])

lemma reg_s (b : Budget) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Reg b r (R r z) (s h) z :=
  plot_s hr hc (.of_forall (disk ..).center) (plot_disk hr b z) h

lemma reg_bearing (b : Budget) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Reg b r 1 (bearing h) z :=
  plot_bearing hr hc (.of_forall (disk ..).center)
    (by pjet [plot_disk hr b z])

lemma thin_d (b : Budget) (hr : Ev (0 < r)) (z : Hy (V 4)) :
    Thin b r (d r z) (d r) z :=
  (looks_lens hr (by ugrow []) z).small hr

lemma thin_Q (b : Budget) (hr : Ev (0 < r)) (z : Hy (V 4)) :
    Thin b r (d r z * R r z) Q z :=
  (looks_lens hr (by ugrow []) z).quad hr

lemma thin_s (b : Budget) (hr : Ev (0 < r)) (hc : Ev (OnCone h r z)) :
    Thin b r (d r z) (s h) z :=
  (looks_lens hr (by ugrow []) z).normal hc

lemma Seen.exp {e : Hy Eye} {f : Hy (V 4 → ℝ)}
    (hf : Seen b e 1 f) :
    Seen b e (Real.exp (f e.z)) (fun y => Real.exp (f y)) := by
  have hh : AllJetAt b 1 (fun y => f (e.go y) - f (e.go 0)) 0 :=
    hf.jet.sub (.const hf.jet.val)
  simpa only [Seen,Eye.center] using jet_exp hh

lemma reg_tail (hr : Ev (0 < r)) (hm : R r z ≲[b] 1) :
    Reg b r (tail r z) (tail r) z := by
  have h : Reg b r 1 (fun y => R r y / √2) z := by pjet [reg_R b hr z,hm]
  exact h.exp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse
