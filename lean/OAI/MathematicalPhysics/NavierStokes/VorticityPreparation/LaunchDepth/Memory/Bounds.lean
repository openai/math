module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.ShellProjectionOperator
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.MemoryPhysical
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Band
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Synthetic shell projection

First establish joint near-internality where depths, functions, etc.,
are allowed to vary in a family. We deduce also the single-test NI
lemmas to justify the operations in subsequent proofs. We also show
congruence and linearity.

Each shell preserves sharp size. This is independent even of
bandwidth, and works with suppression. For convergence, we also get
geometric decay at very small scales by using compensated shells.
These arguments apply to the synthetic formulas, without needing
their physical meaning.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Set Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Memory

open scoped Asymptotic.Hyper
open Asymptotic.Wind Filter

section

/-! ## Near-internality -/

section
variable (M : Memory)

/-- Conditions for a single test (here `f` is one room's source). -/
structure Test (μ : Mask) (v : Visit) (f : AsymptoticVector3 → AsymptoticVector3)
    (p : AsymptoticVector3) : Prop where
  good : M.Good
  fit : M.s.fits v.depth
  angle : NearlyInternal v.angle
  ni : NearlyInternal f

/-- Conditions for a NI family of tests. -/
structure TestFam {I : Type} {I₀} [Model I I₀] (S : Set I)
    (μ : I → Mask) (v : I → Visit) (f : I → AsymptoticVector3 → AsymptoticVector3)
      (p : I → AsymptoticVector3) : Prop where
  good : M.Good
  fit : ∀ i ∈ S, M.s.fits (v i).depth
  mask : NearlyInternalOn μ S
  visit : Visit.Family v S
  src : NearlyInternalOn (Function.uncurry f) (S ×ˢ univ)
  point : NearlyInternalOn p S

end

variable {M : Memory}

omit [Scale] in
/-- Index arithmetic for far. -/
theorem far_le {a k : Hyper ℕ} (hk : k ∈ a.range) : k + 1 ≤ a :=
  Hyper.hsucc_le (Hyper.mem_range.mp hk)

/-- Support in the horizontal offset. -/
theorem Good.kernel_cut (hM : M.Good) {μ v bro obs src j φ y h τ} (hh : 1 < ‖h‖) :
    M.kernel μ v bro obs src j φ y h τ = 0 := by
  by_contra hk
  apply hh.not_ge
  refine (norm_le_of_mem_ccube ?_).trans hM.profile.box_norm.le
  intro i
  rw [uIcc_of_le (neg_le_self hM.profile.box_pos.le)]
  exact abs_le.mp (hM.profile.h_support hk i)

theorem Good.pixel_cut (hM : M.Good) {μ v bro obs src sub0 j f p τ z h} (hh : 1 < ‖h‖) :
    M.pixel μ v bro obs src sub0 j f p τ z h = 0 := by
  rw [pixel, hM.kernel_cut hh, Matrix.zero_mulVec]

variable {I : Type} {I₀} [Model I I₀] {S : Set I}

theorem Test.const {μ v f p} (h : M.Test μ v f p) :
    M.TestFam S (fun _ => μ) (fun _ => v) (fun _ => f) (fun _ => p) :=
  ⟨h.good, fun _ _ => h.fit, .const _, .const h.angle, h.ni.after NearlyInternalOn.id.snd, .const _⟩

namespace TestFam

variable {μ v f p} (hf : M.TestFam S μ v f p)
include hf

theorem comp {J : Type} {J₀} [Model J J₀] {T : Set J}
    {g : J → I} (hg : NearlyInternalOn g T) (hm : MapsTo g T S) :
    M.TestFam T (fun i => μ (g i)) (fun i => v (g i))
      (fun i => f (g i)) (fun i => p (g i)) :=
  ⟨hf.good, fun _ h => hf.fit _ (hm h), hf.mask.comp hg hm, hf.visit.comp hg hm,
    hf.src.comp (hg.liftLeft.prod NearlyInternalOn.id.snd)
      (fun _ h => ⟨hm h.1, h.2⟩),
    hf.point.comp hg hm⟩

theorem ni_src {q} (hq : NearlyInternalOn q S) : NearlyInternalOn (fun i => f i (q i)) S :=
  hf.src.comp (NearlyInternalOn.id.prod hq) (fun _ h => ⟨h, mem_univ _⟩)

theorem ni_sample {j : I → Lens} (hj : NearlyInternalOn j S) (sub0)
    {z} (hz : NearlyInternalOn z S) {h} (hh : NearlyInternalOn h S) :
    NearlyInternalOn (fun i => sample (j i) sub0 (f i) (p i) (z i) (h i)) S := by
  refine NearlyInternalOn.sub (hf.ni_src (hf.point.add ?_)) ?_
  · exact NearlyInternalOn.mk3 (hj.snd.fst.smul hh) hz
  · cases sub0
    · exact .const _
    · exact hf.ni_src hf.point

section

variable {j : I → Lens} (hj : NearlyInternalOn j S) {bro : Bool}
  (hjf : ∀ i ∈ S, (j i).Fits M.P bro (v i).depth) (obs src sub0 : Bool)
include hj hjf

theorem ni_pixel {τ z} (ht : NearlyInternalOn τ S) (hz : NearlyInternalOn z S)
    {h} (hh : NearlyInternalOn h S) :
    NearlyInternalOn (fun i => M.pixel (μ i) (v i) bro obs src sub0 (j i)
      (f i) (p i) (τ i) (z i) (h i)) S := by
  apply NearlyInternalOn.mulVec
  · have hv := hf.visit.family_atZ hf.fit (hf.point.apply 2)
    exact hf.good.kernel_ni hf.mask hv hf.fit bro obs src hj
      (fun i hi => ⟨(hjf i hi).fit (hf.fit i hi), ((hjf i hi).d_pos hf.good.profile).ne'⟩)
      (Lens.ni_gridPhase hf.visit.depth.liftLeft (fun q h => hf.fit q.1 h.1)
        hz.liftLeft NearlyInternalOn.id.snd)
      (hf.point.clm hor) hh ht
  · have hs := Lens.ni_subcell hj hf.visit.depth hf.fit
      (fun i hi => ((hjf i hi).d_pos hf.good.profile).ne') ht
    exact hf.ni_sample hj sub0 (hz.add hs) hh

theorem ni_ray {τ z} (ht : NearlyInternalOn τ S) (hz : NearlyInternalOn z S) :
    NearlyInternalOn (fun i => M.ray (μ i) (v i) bro obs src sub0 (j i)
      (f i) (p i) (τ i) (z i)) S := by
  refine NearlyInternalOn.spaceIntegral
    ((hf.comp NearlyInternalOn.id.fst (fun _ h => h.1)).ni_pixel hj.liftLeft (fun q h => hjf q.1 h.1)
      obs src sub0 ht.liftLeft hz.liftLeft NearlyInternalOn.id.snd) ?_
  exact ⟨1, fun _ _ _ h => hf.good.pixel_cut h⟩

theorem ni_cycle {τ} (ht : NearlyInternalOn τ S) :
    NearlyInternalOn (fun i => M.cycle (μ i) (v i) bro obs src sub0 (j i)
      (f i) (p i) (τ i)) S := by
  have fit := fun i hi => (hjf i hi).fit (hf.fit i hi)
  exact Lens.ni_grid (by ni_hyper; exact hj.fst) fit (fun i hi => (M.s.len_pos (fit i hi)).ne')
    ((hf.comp NearlyInternalOn.id.fst (fun _ h => h.1)).ni_ray hj.liftLeft (fun q h => hjf q.1 h.1)
      obs src sub0 ht.liftLeft NearlyInternalOn.id.snd)

theorem ni_shell :
    NearlyInternalOn (fun i => M.shell (μ i) (v i) bro obs src sub0 (j i) (f i) (p i)) S :=
  (Lens.ni_factor hj (fun i hi => (hjf i hi).fit (hf.fit i hi))).smul
    (NearlyInternalOn.intervalIntegral_const
      ((hf.comp NearlyInternalOn.id.fst (fun _ h => h.1)).ni_cycle hj.liftLeft
        (fun q h => hjf q.1 h.1)
        obs src sub0 NearlyInternalOn.id.snd))

end

theorem ni_farSeq (obs) {k} (hk : NearlyInternalOn k S)
    (hr : ∀ i ∈ S, k i ∈ (v i).depth.range) :
    NearlyInternalOn (fun i => M.farSeq (μ i) (v i) obs (f i) (p i) (k i)) S := by
  have hs : NearlyInternalOn (fun i => k i + 1) S := by ni_hyper; exact hk
  exact (ni_showLevel hf.mask hs).smul
    (hf.ni_shell ((Lens.ni_far _).after hs)
      (fun i hi => Lens.far_fits _ (far_le (hr i hi))) obs obs false)

theorem ni_nearSeq (obs sub0 start) {k} (hk : NearlyInternalOn k S) :
    NearlyInternalOn (fun i => M.nearSeq (μ i) (v i) obs sub0 (f i) (p i) start (k i)) S := by
  have hs : NearlyInternalOn (fun i => start + k i) S := by ni_hyper; exact hk
  exact hf.ni_shell (M.ni_nearLens.after hs)
    (fun _ _ => nearLens_fits hf.good _ _) obs obs sub0

end TestFam

section

variable {μ : I → Mask} {v : I → Visit} {p : I → AsymptoticVector3}
  {f : I → Bool → AsymptoticVector3 → AsymptoticVector3}
  (hf : ∀ src, M.TestFam S μ v (fun i => f i src) p)

include hf

theorem ni_broad (obs) :
    NearlyInternalOn (fun i => M.broad (μ i) (v i) (f i) obs (p i)) S :=
  NearlyInternalOn.sum fun src _ =>
    (hf src).ni_shell ((Lens.ni_broad _).after (hf src).visit.depth)
      (fun _ _ => Lens.broad_fits ..) obs src false

theorem ni_far (obs) :
    NearlyInternalOn (fun i => M.far (μ i) (v i) (f i) obs (p i)) S := by
  have hr : NearlyInternalOn (fun i => (v i).depth.range) S := by ni_hyper; exact (hf obs).visit.depth
  exact NearlyInternalOn.hyperSum_var hr (fun i hi => ((hf obs).fit i hi).small.poly.card_range)
    (((hf obs).comp NearlyInternalOn.id.fst
      (fun _ h => h.1)).ni_farSeq obs NearlyInternalOn.id.snd (fun _ h => h.2))

theorem ni_near (obs sub0 a) {n} (hn : M.s.fits n) :
    NearlyInternalOn (fun i => M.near (μ i) (v i) (f i) obs (p i) sub0 a n) S :=
  NearlyInternalOn.hyperSum hn.small.poly.card_range
    (((hf obs).comp NearlyInternalOn.id.fst
      (fun _ h => h.1)).ni_nearSeq obs sub0 a NearlyInternalOn.id.snd)

theorem ni_part {stride} (hs : M.s.fits stride) (n obs) :
    NearlyInternalOn (fun i => M.part stride (μ i) (v i) n (f i) obs (p i)) S := by
  have h := (hf obs).ni_src (hf obs).point
  exact ((((h.add (ni_broad hf obs)).add (ni_far hf obs)).add
    (ni_near hf obs false 0 hs)).add (ni_near hf obs true stride (hs.natMul n)))

end

/-! ## NI in a single test -/

namespace Test

variable {μ v f p} (hf : M.Test μ v f p)
include hf

section

variable {j : Lens} {bro} (hj : j.Fits M.P bro v.depth) (obs src sub0 : Bool)
include hj

theorem ni_pixel (τ z) :
    NearlyInternal (M.pixel μ v bro obs src sub0 j f p τ z) :=
  hf.const.ni_pixel (.const _) (fun _ _ => hj) obs src sub0 (.const _) (.const _) NearlyInternalOn.id

theorem spaceable_pixel (τ z) :
    Spaceable (M.pixel μ v bro obs src sub0 j f p τ z) :=
  ⟨hf.ni_pixel hj obs src sub0 τ z, 1, fun _ h => hf.good.pixel_cut h⟩

theorem ni_ray (τ) :
    NearlyInternal (M.ray μ v bro obs src sub0 j f p τ) :=
  hf.const.ni_ray (.const _) (fun _ _ => hj) obs src sub0 (.const _) NearlyInternalOn.id

theorem ni_cycle :
    NearlyInternal (M.cycle μ v bro obs src sub0 j f p) :=
  hf.const.ni_cycle (.const _) (fun _ _ => hj) obs src sub0 NearlyInternalOn.id

end

theorem ni_farSeq (obs) :
    NearlyInternalOn (M.farSeq μ v obs f p) v.depth.range.carrier :=
  hf.const.ni_farSeq obs NearlyInternalOn.id (fun _ h => h)

theorem ni_nearSeq (obs sub0 a) {D} :
    NearlyInternalOn (M.nearSeq μ v obs sub0 f p a) D :=
  hf.const.ni_nearSeq obs sub0 a NearlyInternalOn.id

end Test

/-! ## Congruence

This argument works even on arbitrary functions, so gives scene equality
on the nose, not just on the sources that are meant to be projected.
-/

namespace Good

variable (hM : M.Good) {μ v w} (eqv : Visit.Same μ v w) (fit : M.s.fits v.depth)
include hM eqv fit

section

variable {p q : AsymptoticVector3} (hy : hor p = hor q) (hz : p 2 - q 2 ∈ cInt)
  {f : Bool → AsymptoticVector3 → AsymptoticVector3} (hf : ∀ i d, f i (p + d) = f i (q + d))

include hy hz hf

theorem project_congr (stride obs) :
    M.project stride μ v f obs p = M.project stride μ w f obs q := by
  have h0 (i) : f i p = f i q := by simpa using hf i 0
  have shell (bro src sub0) (j : Lens) (le : j.b ≤ v.depth) :
      M.shell μ v bro obs src sub0 j (f src) p = M.shell μ w bro obs src sub0 j (f src) q := by
    unfold Memory.shell
    apply congrArg (fun g => j.factor M.s • intervalIntegral _ _ g)
    funext τ
    unfold cycle
    apply congrArg (Lens.grid _)
    funext z
    unfold ray pixel
    apply congrArg spaceIntegral
    funext r
    have hk := hM.kernel_congr (eqv.same_atZ fit hz) fit
      (φ := Lens.gridPhase M.s v.depth z) (φ' := Lens.gridPhase M.s v.depth z)
      (by simp) bro obs src le
    unfold sample
    rw [hk, hy, hf, h0, eqv.depth]
  have hb : M.broad μ v f obs p = M.broad μ w f obs q := by
    unfold broad
    rw [← eqv.depth]
    exact Finset.sum_congr rfl fun _ _ => shell _ _ _ _ le_rfl
  have hfar : M.far μ v f obs p = M.far μ w f obs q := by
    unfold far farSeq
    rw [← eqv.depth]
    refine Hyper.sum_congr fit.small.poly.card_range ?_
    intro i hi
    rw [shell _ _ _ (Lens.far M.P (i + 1)) (far_le hi)]
  have hn (sub0 a n) : M.near μ v f obs p sub0 a n = M.near μ w f obs q sub0 a n := by
    unfold near
    exact congrArg n.range.sum (funext fun _ => shell _ _ _ _ zero_le)
  unfold project
  apply congrArg (limUnder atTop)
  funext n
  rw [part, part, hb, hfar, hn, hn, h0]

end

theorem scene_congr (stride base) :
    M.scene stride base μ v = M.scene stride base μ w := by
  have he : M.project stride μ v = M.project stride μ w := by
    funext f obs p
    exact hM.project_congr eqv fit rfl (by simp) (fun _ _ => rfl) stride obs
  obtain ⟨ha, hb⟩ := hM.axis_congr eqv fit base
  unfold scene
  rw [he, ha, hb, eqv.depth]

omit eqv in
theorem project_periodic {f : Bool → AsymptoticVector3 → AsymptoticVector3}
    (hf : ∀ i, Function.Periodic (f i) (asymptoticUnitVec 2))
    (stride μ obs) :
    Function.Periodic (M.project stride μ v f obs) (asymptoticUnitVec 2) := by
  intro p
  refine hM.project_congr ⟨rfl, rfl, by simp⟩ fit ?_ ?_ ?_ stride obs
  · rw [map_add, hor_asymptoticUnitVec_two, add_zero]
  · simp [asymptoticUnitVec]
  · intro i d
    rw [add_right_comm, hf i]

end Good

/-! ## Linearity at finite truncations -/

section

variable {a b : 𝓡}

private theorem add_lin {x y z x' y' z' : AsymptoticVector3}
    (h : z = a • x + b • y) (h' : z' = a • x' + b • y') :
    z + z' = a • (x + x') + b • (y + y') := by
  rw [h, h', smul_add, smul_add, add_add_add_comm]

private theorem smul_lin {x y z : AsymptoticVector3} {c : 𝓡} (h : z = a • x + b • y) :
    c • z = a • c • x + b • c • y := by
  rw [h, smul_add, smul_comm c a, smul_comm c b]

private theorem sum_lin {f g l : Hyper ℕ → AsymptoticVector3} {n : Hyper ℕ} (hn : n.Poly)
    (hf : NearlyInternalOn f n.range.carrier) (hg : NearlyInternalOn g n.range.carrier)
    (h : ∀ k ∈ n.range, l k = a • f k + b • g k) :
    n.range.sum l = a • n.range.sum f + b • n.range.sum g := by
  rw [← Hyper.sum_smul hn.card_range hf, ← Hyper.sum_smul hn.card_range hg,
    ← Hyper.sum_add hn.card_range ((NearlyInternalOn.const _).smul hf)
      ((NearlyInternalOn.const _).smul hg)]
  exact Hyper.sum_congr hn.card_range h

private theorem grid_lin {f g l : 𝓡 → AsymptoticVector3} {n : Hyper ℕ} (hn : n.Poly)
    (hf : NearlyInternal f) (hg : NearlyInternal g) (h : ∀ z, l z = a • f z + b • g z) :
    Lens.grid n l = a • Lens.grid n f + b • Lens.grid n g :=
  smul_lin (sum_lin hn (hf.after (Lens.ni_gridNodes hn))
    (hg.after (Lens.ni_gridNodes hn)) (fun _ _ => h _))

private theorem intervalIntegral_lin {f g l : 𝓡 → AsymptoticVector3}
    {s t} (hf : NearlyInternal f) (hg : NearlyInternal g)
    (h : ∀ z, l z = a • f z + b • g z) :
    intervalIntegral s t l = a • intervalIntegral s t f + b • intervalIntegral s t g := by
  have hf := hf.mono (subset_univ (uIcc s t))
  have hg := hg.mono (subset_univ (uIcc s t))
  rw [← intervalIntegral_smul hf, ← intervalIntegral_smul hg, funext h,
    intervalIntegral_add ((NearlyInternalOn.const _).smul hf) ((NearlyInternalOn.const _).smul hg)]

private theorem space_lin {f g l : AsymptoticVector2 → AsymptoticVector3}
    (hf : Spaceable f) (hg : Spaceable g)
    (h : ∀ z, l z = a • f z + b • g z) :
    spaceIntegral l = a • spaceIntegral f + b • spaceIntegral g := by
  rw [← spaceIntegral_smul hf, ← spaceIntegral_smul hg, funext h,
    spaceIntegral_add (hf.smul_left (.const _)) (hg.smul_left (.const _))]

end

section

variable {μ : Mask} {v : Visit} {p : AsymptoticVector3}

private theorem shell_lin {f g : AsymptoticVector3 → AsymptoticVector3}
    (hf : M.Test μ v f p) (hg : M.Test μ v g p)
    {j : Lens} {bro} (hj : j.Fits M.P bro v.depth)
    (obs src sub0) (a b : 𝓡) :
    M.shell μ v bro obs src sub0 j (a • f + b • g) p =
      a • M.shell μ v bro obs src sub0 j f p + b • M.shell μ v bro obs src sub0 j g p := by
  refine smul_lin (intervalIntegral_lin (hf.ni_cycle hj ..) (hg.ni_cycle hj ..) (fun τ => ?_))
  refine grid_lin (hj.fit hf.fit) (hf.ni_ray hj ..) (hg.ni_ray hj ..) (fun z => ?_)
  refine space_lin (hf.spaceable_pixel hj ..) (hg.spaceable_pixel hj ..) (fun r => ?_)
  have e (s) : sample j sub0 (a • f + b • g) p s r =
      a • sample j sub0 f p s r + b • sample j sub0 g p s r := by
    cases sub0
    · simp [sample]
    · simp only [sample, ↓reduceIte, Pi.add_apply, Pi.smul_apply]
      rw [smul_sub, smul_sub, add_sub_add_comm]
  unfold pixel
  rw [e, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

theorem part_lin {f g : Bool → AsymptoticVector3 → AsymptoticVector3}
    (hf : ∀ i, M.Test μ v (f i) p) (hg : ∀ i, M.Test μ v (g i) p)
    {stride} (hs : M.s.fits stride) (n obs) (a b : 𝓡) :
    M.part stride μ v n (a • f + b • g) obs p =
      a • M.part stride μ v n f obs p + b • M.part stride μ v n g obs p := by
  have hnear (sub0) (d) {c} (hc : M.s.fits c) :
      M.near μ v (a • f + b • g) obs p sub0 d c =
        a • M.near μ v f obs p sub0 d c + b • M.near μ v g obs p sub0 d c :=
    sum_lin hc.small.poly ((hf obs).ni_nearSeq obs sub0 d)
      ((hg obs).ni_nearSeq obs sub0 d) (fun _ _ =>
        shell_lin (hf obs) (hg obs)
          (nearLens_fits (hf obs).good _ _) ..)
  refine add_lin (add_lin (add_lin (add_lin rfl ?_) ?_)
    (hnear _ 0 hs)) (hnear _ _ (hs.natMul _))
  · unfold broad
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun src _ =>
      shell_lin (hf src) (hg src) (Lens.broad_fits ..) ..
  · exact sum_lin (hf obs).fit.small.poly ((hf obs).ni_farSeq obs) ((hg obs).ni_farSeq obs)
      (fun _ hk => smul_lin (shell_lin (hf obs) (hg obs) (Lens.far_fits _ (far_le hk)) ..))

end

end

open IsUltrametricDist
open scoped Topology

variable {M : Memory}

/-! ## Each shell -/

namespace Test

variable {μ v f p} (hf : M.Test μ v f p)
include hf

section
variable {j : Lens} {bro} (hj : j.Fits M.P bro v.depth)
include hj

theorem ray_bound_of_sample {obs src sub0 τ z A}
    (hs : ∀ h, ‖h‖ ≤ 1 → ‖sample j sub0 f p (z + j.subcell M.s v.depth τ) h‖ ≤ A) :
    ‖M.ray μ v bro obs src sub0 j f p τ z‖ ≤ A := by
  have ha : 0 ≤ A := (norm_nonneg _).trans (hs 0 (by simp))
  have hsupp (h) (hh : 1 < ‖h‖) : M.pixel μ v bro obs src sub0 j f p τ z h = 0 :=
    hf.good.pixel_cut hh
  refine (norm_spaceIntegral_le (hf.ni_pixel hj obs src sub0 τ z)
    zero_le_one hsupp (A := A) ?_).trans (by rw [one_pow, one_mul])
  intro h
  rcases le_or_gt ‖h‖ 1 with hh | hh
  · refine (norm_mulVec_le ..).trans (le_trans ?_ (hs h hh))
    exact mul_le_of_le_one_left (norm_nonneg _) (hf.good.kernel_bound ..)
  · rw [hsupp h hh, norm_zero]
    exact ha

theorem shell_bound_of_cycle {obs src sub0 A}
    (hc : ∀ τ, ‖τ‖ ≤ 1 → ‖M.cycle μ v bro obs src sub0 j f p τ‖ ≤ A) :
    ‖M.shell μ v bro obs src sub0 j f p‖ ≤ A := by
  rw [shell, norm_smul, hj.norm_factor hf.good.profile hf.fit, one_mul]
  refine (norm_intervalIntegral_le ((hf.ni_cycle hj obs src sub0).mono (subset_univ _))
    (fun τ ht => hc τ (hf.good.profile.norm_le_of_mem_span ht))).trans ?_
  rw [hf.good.profile.norm_diam_span, one_mul]

variable {A} (hb : ∀ q, ‖f q‖ ≤ A)
include hb

theorem ray_bound {obs src sub0 τ z} :
    ‖M.ray μ v bro obs src sub0 j f p τ z‖ ≤ A := by
  refine hf.ray_bound_of_sample hj (fun _ _ => ?_)
  cases sub0
  · simp [sample, hb]
  · simp only [sample, ↓reduceIte]
    exact um_sub (hb _) (hb _)

theorem cycle_bound {obs src sub0 τ} :
    ‖M.cycle μ v bro obs src sub0 j f p τ‖ ≤ A :=
  Lens.norm_grid (hj.fit hf.fit) (M.s.len_pos (hj.fit hf.fit)).ne'
    (hf.ni_ray hj obs src sub0 τ) (fun _ _ => hf.ray_bound hj hb)

theorem shell_bound {obs src sub0} :
    ‖M.shell μ v bro obs src sub0 j f p‖ ≤ A :=
  hf.shell_bound_of_cycle hj (fun _ _ => hf.cycle_bound hj hb)

end

/-- Improved small-shell bound. -/
theorem shell_near_decay {R A} (h : Band R⁻¹ f A)
    (d obs) :
    ‖M.shell μ v false obs obs true (M.nearLens d) f p‖ ≤
      ‖M.s.wid d‖ * (R * A) := by
  let j := M.nearLens d
  have hj : j.Fits M.P false v.depth := nearLens_fits hf.good d _
  have rj : ‖j.r‖ = ‖M.s.wid d‖ := by
    change ‖M.P.R * _‖ = _
    rw [norm_mul, hf.good.profile.R_norm, one_mul]
  have hn : M.s.m.ipow j.b = 1 := Asymptotic.Hyper.ipow_zero _
  refine hf.shell_bound_of_cycle hj (fun τ ht => ?_)
  rw [cycle, hn, Lens.grid_one]
  refine hf.ray_bound_of_sample hj (fun r hr => ?_)
  simp only [sample, ↓reduceIte, zero_add]
  refine (h.norm_sub_le ..).trans ?_
  rw [add_sub_cancel_left, div_inv_eq_mul, mul_assoc, ← rj]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (inv_pos.mp h.pos).le h.nonneg)
  rw [norm_mk3, norm_smul]
  exact max_le (mul_le_of_le_one_right (norm_nonneg _) hr)
    (hj.subcell_le hf.good.profile hf.fit ht)

end Test

/-! ## Convergence on admissible sources -/

/-- Data conditions for evaluating the projection. -/
structure Ready (M : Memory) (stride : Hyper ℕ) (μ : Mask) (v : Visit)
    (e : EvalParams) (f : Bool → AsymptoticVector3 → AsymptoticVector3) (A : ℝ) : Prop where
  good : M.Good
  steps : M.Steps stride
  fit : M.s.fits v.depth
  ni : NearlyInternal v.angle
  source : Scene.Source e f A

theorem Steps.rate {stride} (hs : M.Steps stride) (e : EvalParams) (A : ℝ) :
    Tendsto (fun n => ‖M.s.wid stride‖ ^ (n + 1) * (e.R * A)) atTop (𝓝 0) := by
  simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hs.small).comp
    (tendsto_add_atTop_nat 1)).mul_const (e.R * A))

theorem card_sm {s : Single} {n} (h : s.fits n) : n.range.card.Small := by
  rw [Hyper.card_range]
  exact h.small

namespace Ready

variable {stride μ v e f A} (hf : M.Ready stride μ v e f A)
include hf

theorem test (src p) : M.Test μ v (f src) p :=
  ⟨hf.good, hf.fit, hf.ni, (hf.source.band src).ni⟩

theorem sup (src p) : ‖f src p‖ ≤ A := (hf.source.band src).bound p

theorem nonneg : 0 ≤ A := (hf.source.band false).nonneg

theorem broad_bound (obs p) : ‖M.broad μ v f obs p‖ ≤ A :=
  norm_sum_le_of_forall_le_of_nonneg hf.nonneg fun src _ =>
    (hf.test src p).shell_bound (Lens.broad_fits ..) (hf.sup src)

theorem far_bound (obs p) : ‖M.far μ v f obs p‖ ≤ A := by
  refine (card_sm hf.fit).norm_sum_le ((hf.test obs p).ni_farSeq obs) hf.nonneg ?_
  intro k hk
  rw [farSeq, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_showLevel_le ..)).trans
    ((hf.test obs p).shell_bound (Lens.far_fits _ (far_le hk)) (hf.sup obs))

theorem near_bound (obs p sub0 a) {n} (hn : M.s.fits n) :
    ‖M.near μ v f obs p sub0 a n‖ ≤ A :=
  (card_sm hn).norm_sum_le ((hf.test obs p).ni_nearSeq obs sub0 a) hf.nonneg
    (fun _ _ => (hf.test obs p).shell_bound
      (nearLens_fits hf.good _ _) (hf.sup obs))

theorem near_decay (obs p a) {n} (hn : M.s.fits n) :
    ‖M.near μ v f obs p true a n‖ ≤ ‖M.s.wid a‖ * (e.R * A) := by
  have b := hf.source.band obs
  have hn' := mul_nonneg (inv_pos.mp b.pos).le hf.nonneg
  refine (card_sm hn).norm_sum_le ((hf.test obs p).ni_nearSeq obs true a)
    (mul_nonneg (norm_nonneg _) hn') ?_
  intro k hk
  exact ((hf.test obs p).shell_near_decay b _ obs).trans
    (mul_le_mul_of_nonneg_right (M.s.norm_wid_anti le_self_add) hn')

theorem part_bound (n obs p) : ‖M.part stride μ v n f obs p‖ ≤ A :=
  um_add
    (um_add (um_add (um_add (hf.sup obs p) (hf.broad_bound ..)) (hf.far_bound ..))
      (hf.near_bound obs p false 0 hf.steps.fits))
    (hf.near_bound _ _ _ _ (hf.steps.fits.natMul _))

theorem near_add (obs p sub0 a) {n m}
    (hn : M.s.fits n) (hm : M.s.fits m) :
    M.near μ v f obs p sub0 a (n + m) =
    M.near μ v f obs p sub0 a n + M.near μ v f obs p sub0 (a + n) m := by
  have h := Hyper.sum_range_add hn.small.poly hm.small.poly
    ((hf.test obs p).ni_nearSeq obs sub0 a)
  unfold nearSeq at h
  simp_rw [← add_assoc] at h
  exact h

theorem part_dist (obs p) {n m} (le : n ≤ m) :
    dist (M.part stride μ v n f obs p) (M.part stride μ v m f obs p) ≤
      ‖M.s.wid stride‖ ^ (n + 1) * (e.R * A) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have hs := hf.steps.fits
  unfold part
  rw [Nat.cast_add, add_mul, hf.near_add _ _ _ stride (hs.natMul n) (hs.natMul k),
    ← add_assoc, dist_self_add_right]
  have h := hf.near_decay obs p (stride + n * stride) (hs.natMul k)
  rw [M.s.wid_add, M.s.wid_natMul, ← pow_succ', norm_pow] at h
  exact h

theorem tendsto_part (obs p) :
    Tendsto (fun n => M.part stride μ v n f obs p) atTop
      (𝓝 (M.project stride μ v f obs p)) :=
  (cauchySeq_of_le_tendsto_0' _ (fun _ _ => hf.part_dist obs p)
    (hf.steps.rate e A)).tendsto_limUnder

theorem approx (n obs p) :
    ‖M.project stride μ v f obs p - M.part stride μ v n f obs p‖ ≤
      ‖M.s.wid stride‖ ^ (n + 1) * (e.R * A) := by
  rw [← dist_eq_norm, dist_comm]
  exact le_of_tendsto (tendsto_const_nhds.dist (hf.tendsto_part obs p))
    ((eventually_ge_atTop n).mono (fun _ => hf.part_dist obs p))

theorem project_bound (obs p) :
    ‖M.project stride μ v f obs p‖ ≤ A :=
  le_of_tendsto (hf.tendsto_part obs p).norm (Eventually.of_forall fun n => hf.part_bound n obs p)

theorem project_lin {g B} (hg : M.Ready stride μ v e g B) (a b : 𝓡) :
    M.project stride μ v (a • f + b • g) =
      a • M.project stride μ v f + b • M.project stride μ v g := by
  funext obs p
  have h := ((hf.tendsto_part obs p).const_smul a).add ((hg.tendsto_part obs p).const_smul b)
  simp_rw [← part_lin (fun i => hf.test i p) (fun i => hg.test i p) hf.steps.fits] at h
  exact h.limUnder_eq

end Ready

variable {stride} (hs : M.Steps stride)

namespace Good

variable (hM : M.Good) {I : Type} {I₀} [Model I I₀] {S : Set I}
include hM hs

theorem ni_project {μ : I → Mask} {v}
    (hm : NearlyInternalOn μ S) (hv : Visit.Family v S) (fit : ∀ i ∈ S, M.s.fits (v i).depth)
    {e : EvalParams} {f : I → Bool → AsymptoticVector3 → AsymptoticVector3} {A}
    (hn : ∀ src, NearlyInternalOn (fun q => f q.1 src q.2) (S ×ˢ univ))
    (hf : ∀ i ∈ S, Scene.Source e (f i) A)
    {p} (hp : NearlyInternalOn p S) (obs) :
    NearlyInternalOn (fun i => M.project stride (μ i) (v i) (f i) obs (p i)) S := by
  have ready (i) (hi : i ∈ S) : M.Ready stride (μ i) (v i) e (f i) A :=
    ⟨hM, hs, fit i hi, hv.angle.holdLeft hi, hf i hi⟩
  have fam (src) : M.TestFam S μ v (fun i => f i src) p :=
    ⟨hM, fit, hm, hv, hn src, hp⟩
  refine niOn_of_tendstoUniformlyOn (fun n => ni_part fam hs.fits n obs)
    (Metric.tendstoUniformlyOn_iff.mpr ?_)
  intro ε he
  refine ((hs.rate e A).eventually (gt_mem_nhds he)).mono (fun n hn i hi => ?_)
  rw [dist_eq_norm]
  exact lt_of_le_of_lt ((ready i hi).approx n obs (p i)) hn

theorem scene_ni {μ : I → Mask} {v}
    (hm : NearlyInternalOn μ S) (hv : Visit.Family v S) (fit : ∀ i ∈ S, M.s.fits (v i).depth)
    (base e) :
    Scene.NIFam e (fun i => M.scene stride base (μ i) (v i)) S where
  A b := (hM.axis_ni hm hv fit base b).1
  B b := (hM.axis_ni hm hv fit base b).2.1
  h := (hM.axis_ni hm hv fit base false).2.2
  gate := ni_showLevel hm hv.depth
  P := by
    intro J J₀ _ g T hg hmap f hn A hf obs
    have ni : NearlyInternalOn (fun q : J × AsymptoticVector3 => g q.1) (T ×ˢ univ) := hg.liftLeft
    have map : MapsTo (fun q : J × AsymptoticVector3 => g q.1) (T ×ˢ univ) S :=
      fun _ h => hmap h.1
    exact hM.ni_project hs (hm.comp ni map) (hv.comp ni map) (fun _ h => fit _ (map h))
      (fun b => (hn b).comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
        (fun _ h => ⟨h.1.1, h.2⟩))
      (fun q h => hf q.1 h.1) NearlyInternalOn.id.snd obs

end Good

theorem Ready.project_ni {μ v e f A} (hf : M.Ready stride μ v e f A) (obs) :
    NearlyInternal (M.project stride μ v f obs) :=
  hf.good.ni_project hf.steps (.const _) (.const hf.ni) (fun _ _ => hf.fit)
    (fun src => (hf.source.band src).ni.after NearlyInternalOn.id.snd)
    (fun _ _ => hf.source) NearlyInternalOn.id obs

end Memory
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
