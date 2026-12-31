module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.BeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Eye
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Jet cost helpers

`bjet [h, ...]` uses `jgrow`, extended similarly to `pjet` in Pulse,
including complex scalars, and with `vgrow` rules in comparisons.

Rules for jets in the punctured-space units of `Grade`.
-/

set_option autoImplicit false
@[expose] public section
open scoped Extensions.Matrix
noncomputable section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

namespace BJ

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : Hy E} {s : Prop} {b : Budget} {A B : Hy ℝ}
  {m n p K : Type*} [Fintype m] [Fintype n] [Fintype p]
  [RCLike K]

instance : Pulse.PJ.BoundedTimes (Matrix m n ℂ) (Matrix n p ℂ) (Matrix m p ℂ) :=
  ⟨.intro ((isBoundedBilinearMap_of_linear
    (mulLinearMap (l := m) (m := n) (n := p) (A := ℂ) ℝ)).toContinuousLinearMap)
   (fun _ _ => rfl)⟩

lemma dot {f g : Hy (E → m → K)} (hf : JAt s b A f x) (hg : JAt s b B g x) :
    JAt s b (A * B) (fun y => f y ⬝ᵥ g y) x :=
  hf.bilinear (isBoundedBilinearMap_of_linear
    (dotProductBilin (m := m) (A := K) ℝ ℝ)).toContinuousLinearMap hg

lemma mulVec {f : Hy (E → Matrix m n K)} {g : Hy (E → n → K)}
    (hf : JAt s b A f x) (hg : JAt s b B g x) :
    JAt s b (A * B) (fun y => f y *ᵥ g y) x :=
  hf.bilinear (isBoundedBilinearMap_of_linear
    (Matrix.mulVecBilin (m := m) (n := n) (A := K) ℝ ℝ)).toContinuousLinearMap hg

lemma transpose {f : Hy (E → Matrix m n K)} (hf : JAt s b A f x) :
    JAt s b A (fun y => (f y)ᵀ) x :=
  hf.map (transposeLinearEquiv m n ℝ K).toLinearMap.toContinuousLinearMap

lemma conjTranspose {f : Hy (E → Matrix m n K)} (hf : JAt s b A f x) :
    JAt s b A (fun y => (f y)ᴴ) x :=
  hf.map (LinearMap.toContinuousLinearMap {
    toFun := fun v : Matrix m n K => Matrix.conjTranspose v
    map_add' := Matrix.conjTranspose_add
    map_smul' := fun c v => by simp [Matrix.conjTranspose_smul] })

lemma re {f : Hy (E → ℂ)} (hf : JAt s b A f x) :
    JAt s b A (fun y => (f y).re) x :=
  hf.map Complex.reCLM

lemma im {f : Hy (E → ℂ)} (hf : JAt s b A f x) :
    JAt s b A (fun y => (f y).im) x :=
  hf.map Complex.imCLM

lemma ofReal {f : Hy (E → ℝ)} (hf : JAt s b A f x) :
    JAt s b A (fun y => (f y : ℂ)) x :=
  hf.map Complex.ofRealCLM

lemma castCx {m n : Type} [Fintype m] [Fintype n]
    {f : Hy (E → Matrix m n ℝ)} (hf : JAt s b A f x) :
    JAt s b A (fun y => cx (f y)) x :=
  hf.map (LinearMap.toContinuousLinearMap {
    toFun := cx
    map_add' := by intros; ext; simp [cx]
    map_smul' := by intros; ext; simp [cx] })

end BJ

end

meta section
namespace BJ
open SmoothBranching SmoothBranching.Rig
open Lean Meta Elab Tactic SmoothBranching.Ultra

def ops : Array (Name × Nat × Nat × Name) := #[
  (``dotProduct, 7, 2, ``dot),
  (``Matrix.mulVec, 7, 2, ``mulVec),
  (``Matrix.transpose, 4, 1, ``transpose),
  (``Matrix.conjTranspose, 5, 1, ``conjTranspose),
  (``Complex.re, 1, 1, ``re),
  (``Complex.im, 1, 1, ``im),
  (``Complex.ofReal, 1, 1, ``ofReal),
  (``cx, 3, 1, ``castCx)] ++ Pulse.PJ.ops

def vec : Grow.Hook := fun x => do
  (← Grow.vecHook x).filterMapM fun p => do
    if let .forallE _ d _ .instImplicit ← inferType p then
      if let .some inst ← trySynthInstance d then return some (mkApp p inst)
      else return none
    return some p

/-- `jgrow` with additional rules, including real and complex matrix operations,
and vector rules for the growth comparisons. -/
scoped elab &"bjet" "[" hs:term,* "]" : tactic =>
  closeMainGoalUsing `bjet fun target _ => do
    let hints ← hs.getElems.mapM fun h => elabTerm h none
    JGrow.prove (← instantiateMVars target) (← hints.mapM instantiateMVars) ops vec

end BJ
end

noncomputable section

open scoped SmoothBranching.Ultra.Grow BJ
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

example [Zoom] {f : Hy (V 4 → Mat 4 4)} {g : Hy (V 4 → Matrix (Fin 4) (Fin 4) ℂ)}
    {δ : Hy ℝ} {x : Hy (V 4)} (hf : Grade δ 1 f x) (hg : Grade δ 1 g x) :
    Grade δ 1 (fun y => cx (f y) * (g y)ᴴ) x := by
  bjet [hf, hg]

namespace Grade

variable [Zoom] {δ A B : Hy ℝ} {f g : Hy (V 4 → E)} {x : Hy (V 4)}

theorem jet (h : Grade δ A f x) :
    AllJetAt subp A (fun y => f (x + (δ * rad x) • y)) 0 := h

theorem val (h : Grade δ A f x) : ‖f x‖ ≲[subp] A := by
  simpa only [smul_zero, add_zero] using h.jet.val

theorem mono (h : Grade δ A f x) (hb : A ≲[subp] B) :
    Grade δ B f x := h.jet.mono hb

theorem round (h : Grade δ A f x) :
    Pulse.RoundAt subp (δ * rad x) A f x := h

theorem congr (h : Grade δ A f x) (he : Ev (g =ᶠ[𝓝 x] f)) :
    Grade δ A g x := h.round.congr he

theorem zero : Grade δ A (fun _ => (0 : E)) x := AllJetAt.zero

theorem of_zero (he : Ev (f =ᶠ[𝓝 x] 0)) : Grade δ A f x := zero.congr he

theorem const {c : Hy E} (hc : ‖c‖ ≲[subp] A) :
    Grade δ A (fun _ => c) x := AllJetAt.const hc

theorem add (h : Grade δ A f x) (hg : Grade δ A g x) :
    Grade δ A (fun y => f y + g y) x := h.jet.add hg

theorem neg (h : Grade δ A f x) : Grade δ A (fun y => -f y) x := h.jet.neg

theorem sub (h : Grade δ A f x) (hg : Grade δ A g x) :
    Grade δ A (fun y => f y - g y) x := h.jet.sub hg

theorem map (L : E →L[ℝ] F) (h : Grade δ A f x) :
    Grade δ A (fun y => L (f y)) x := h.jet.map L

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) (h : Grade δ A f x)
    {g : Hy (V 4 → F)} (hg : Grade δ B g x) :
    Grade δ (A * B) (fun y => L (f y) (g y)) x := h.jet.bilinear L hg

theorem pi {ι : Type} [Fintype ι] {p : Hy (V 4 → ι → E)}
    (h : ∀ i, Grade δ A (fun y => p y i) x) :
    Grade δ A p x := AllJetAt.pi h

theorem apply {ι : Type} [Fintype ι] {p : Hy (V 4 → ι → E)}
    (h : Grade δ A p x) (i : ι) :
    Grade δ A (fun y => p y i) x := h.jet.apply i

theorem sum {ι : Type} [Fintype ι] {p : Hy (V 4 → ι → E)}
    (h : ∀ i, Grade δ A (fun y => p y i) x) :
    Grade δ A (fun y => ∑ i, p y i) x := AllJetAt.sum fun i _ => h i

end Grade

structure Scale [Zoom] (δ : Hy ℝ) (x : Hy (V 4)) : Prop where
  pos : Ev (0 < δ)
  bound : δ ≲[subp] 1
  mem : Ev (x ∈ X)

variable [Zoom] {δ A B : Hy ℝ} {f g : Hy (V 4 → E)} {x : Hy (V 4)}

theorem Scale.scale (u : Scale δ x) : Ev (0 < δ * rad x) := by
  filter_upwards [u.pos, u.mem] with i a h using mul_pos a (rad_pos_iff.mpr h)

namespace Grade

theorem cd (h : Grade δ A f x) (u : Scale δ x) (n : ℕ) : Ev (ContDiffAt ℝ n f x) :=
  h.round.cd u.scale n

theorem diff (h : Grade δ A f x) (u : Scale δ x) :
    Ev (DifferentiableAt ℝ f x) :=
  (h.cd u 1).mono fun h => h.differentiableAt (by simp)

theorem shrink (h : Grade δ A f x) (u : Scale δ x) {δ' : Hy ℝ}
    (hle : δ' ≲[subp] δ) : Grade δ' A f x :=
  h.round.shrink u.scale (by ugrow [hle])

theorem plot (h : Grade δ A f x) (u : Scale δ x) {w : Hy (F → V 4)} {z : Hy F}
    (e : Ev (w z = x))
    (hw : AllJetAt subp (δ * rad x) (fun y => w y - x) z) :
    AllJetAt subp A (fun y => f (w y)) z :=
  h.round.probe ((Pulse.probes_disk u.scale).mpr ⟨e, hw⟩)

protected theorem fderiv (h : Grade δ A f x) (u : Scale δ x) :
    Grade δ (A / (δ * rad x)) (fderiv ℝ f) x := h.round.fderiv u.scale

protected theorem pd (h : Grade δ A f x) (u : Scale δ x) (i : Fin 4) :
    Grade δ (A / (δ * rad x)) (SmoothBranching.pd i f) x := h.round.pd u.scale i

end Grade

theorem Scale.one (hx : Ev (x ∈ X)) : Scale 1 x :=
  ⟨.of_forall zero_lt_one, by ugrow [], hx⟩

namespace Scale

theorem rad_pos (u : Scale δ x) : Ev (0 < rad x) := u.mem.mono rad_pos_iff.mpr

theorem grade_id (u : Scale δ x) : Grade δ (rad x) (fun y => y) x := by
  bjet [u.bound, show Ev (‖x‖ ≤ rad x) from .of_forall (norm_le_rad _)]

theorem rad_grade (u : Scale δ x) : Grade δ (rad x) rad x := by
  have h := Pulse.jet_rad u.grade_id.jet (by simpa using u.rad_pos) (by simp; ugrow [])
  simpa [Grade] using h

theorem dir_grade (u : Scale δ x) : Grade δ 1 dir x := by
  apply Pulse.jet_dir u.grade_id.jet (by simpa using u.rad_pos)
  simp; ugrow []

theorem rad_inv (u : Scale δ x) : Grade δ (rad x)⁻¹ (fun y => (rad y)⁻¹) x := by
  have h₁ : Ev (rad (x + (δ * rad x) • (0 : V 4)) = rad x) := .of_forall (by simp)
  bjet [u.rad_grade, u.rad_pos, h₁]

end Scale

/-- The coordinate divergence normalization uses these scaled derivatives. -/
def D (i : Fin 4) (f : V 4 → E) : V 4 → E :=
  fun y => rad y • pd i f y

namespace Grade

protected theorem D (h : Grade δ A f x) (u : Scale δ x) (i : Fin 4) :
    Grade δ (A / δ) (D i f) x := by
  unfold Gaussian.D
  bjet [u.rad_grade, h.pd u i, u.rad_pos, u.pos]

protected theorem grad (h : Grade δ A f x) (u : Scale δ x) :
    Grade δ (A / (δ * rad x)) (SmoothBranching.grad f) x :=
  pi fun i => h.pd u i

protected theorem rj1 (h : Grade δ A f x) (u : Scale δ x) :
    Grade δ (A / δ) (fun y => rj1 f y) x := by
  change Grade δ _ (fun y => (f y, rad y • SmoothBranching.grad f y)) x
  bjet [h, u.rad_grade, h.grad u, u.rad_pos, u.pos, u.bound]

protected theorem rj2 (h : Grade δ A f x) (u : Scale δ x) :
    Grade δ (A / δ^2) (fun y => rj2 f y) x := by
  have he : Grade δ ((A / (δ * rad x)) / (δ * rad x)) (hess f) x :=
    pi fun i => pi fun j => (h.pd u j).pd u i
  change Grade δ _ (fun y => (Render.rj1 f y, (rad y)^2 • hess f y)) x
  bjet [u.rad_grade, he, h.rj1 u, u.rad_pos, u.pos, u.bound]

theorem of_fderiv (hv : ‖f x‖ ≲[subp] A)
    (hf : Ev (ContDiffAt ℝ 1 f x))
    (h : Grade δ (A / (δ * rad x)) (fderiv ℝ f) x) : Grade δ A f x := by
  have h' : Grade δ A (fun y => (δ * rad x) • fderiv ℝ f y) x := by
    bjet [h]
  intro k
  refine (JetAt.of_hasFDerivAt (h'.jet k) ?_ ?_).of_le (.of_forall (Nat.le_succ _))
  · simpa using hv
  filter_upwards [hf] with i hf
  let a := δ * rad x
  let L := a • ContinuousLinearMap.id ℝ (V 4)
  have ht : Filter.Tendsto (fun y : V 4 => x + L y) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using! (continuousAt_const (y := x)).add (L.continuous.continuousAt (x:=0))
  filter_upwards [ht.eventually (hf.eventually (by simp))] with y hy
  convert! (hy.differentiableAt (by simp)).hasFDerivAt.comp y (L.hasFDerivAt.const_add x) using 1
  ext
  simp [L, a]

/-- On shrinking the observation scale, gain if we have smallness in value. -/
theorem gain (h : Grade δ A f x) (u : Scale δ x) {δ' : Hy ℝ} (u' : Scale δ' x)
    (hle : δ' ≲[subp] δ) (hg : A * δ' ≲[subp] B * δ)
    (hv : ‖f x‖ ≲[subp] B) :
    Grade δ' B f x :=
  of_fderiv hv (h.cd u 1) (((h.fderiv u).shrink u hle).mono (by ugrow [u.pos, u'.pos, hg]))

theorem post {k : Hy (E → F)} (hf : Grade δ 1 f x)
    (hk : AllJetAt subp A k (f x)) :
    Grade δ A (fun y => k (f y)) x :=
  hf.jet.comp_left (by simpa)

end Grade

end

/-! ## Tracking values inside a domain, in a macro-sized compact -/

section
open SmoothBranching.Extensions
variable {E F G : Type}

def Kept [TopologicalSpace E] (x : Hy E) (P : E → Prop) : Prop :=
  ∃ k : Hy (Set E), Std 2 k ∧ Ev (IsCompact k ∧ x ∈ k ∧ ∀ y ∈ k, P y)

namespace Kept

variable [TopologicalSpace E] [TopologicalSpace F] {x : Hy E} {P : E → Prop} {Q : F → Prop}

theorem of_compact {s : Set E} (hs : IsCompact s) (hx : Ev (x ∈ s)) :
    Kept x (· ∈ s) :=
  ⟨s, .const _, hx.mono fun h => ⟨hs, h, fun _ h => h⟩⟩

theorem mem (h : Kept x P) : Ev (P x) := by
  obtain ⟨_, _, h⟩ := h
  exact h.mono fun h => h.2.2 _ h.2.1

theorem mono (h : Kept x P) {Q : E → Prop} (hp : ∀ a, P a → Q a) :
    Kept x Q := by
  obtain ⟨k, sk, h⟩ := h
  exact ⟨k, sk, h.mono fun ⟨hc, hx, h⟩ => ⟨hc, hx, fun y hy => hp y (h y hy)⟩⟩

theorem congr (h : Kept x P) {y : Hy E} (he : Ev (y = x)) :
    Kept y P := by
  obtain ⟨k, sk, h⟩ := h
  refine ⟨k, sk, ?_⟩
  filter_upwards [he, h] with i e h using e ▸ h

theorem restrict (h : Kept x P) {s : Set E} (hs : IsClosed s) (hx : Ev (x ∈ s)) :
    Kept x (fun a => P a ∧ a ∈ s) := by
  obtain ⟨k, sk, h⟩ := h
  refine ⟨k∩s, sk.map (· ∩ s), ?_⟩
  filter_upwards [h, hx] with i h hx
  exact ⟨h.1.inter_right hs, ⟨h.2.1, hx⟩, fun _ hy => ⟨h.2.2 _ hy.1, hy.2⟩⟩

theorem prodMk (h : Kept x P) {y : Hy F} (hy : Kept y Q) :
    Kept (x, y) (fun z => P z.1 ∧ Q z.2) := by
  obtain ⟨k, sk, h⟩ := h
  obtain ⟨l, sl, g⟩ := hy
  refine ⟨k ×ˢ l, by ustd [sk, sl], ?_⟩
  filter_upwards [h, g] with i h g
  exact ⟨h.1.prod g.1, ⟨h.2.1, g.2.1⟩, fun _ hy => ⟨h.2.2 _ hy.1, g.2.2 _ hy.2⟩⟩

theorem map (h : Kept x P) {f : E → F} (hf : ∀ a, P a → ContinuousAt f a)
    (hq : ∀ a, P a → Q (f a)) :
    Kept (f x) Q := by
  obtain ⟨k, sk, h⟩ := h
  refine ⟨f '' k, sk.map (f '' ·), ?_⟩
  filter_upwards [h] with i h
  refine ⟨h.1.image_of_continuousOn ?_, ⟨_, h.2.1, rfl⟩, ?_⟩
  · exact fun _ hy => (hf _ (h.2.2 _ hy)).continuousWithinAt
  · rintro _ ⟨a, ha, rfl⟩
    exact hq _ (h.2.2 _ ha)

/-- Cost of a standard continuous function on a kept input. -/
theorem cost (h : Kept x P) {f : E → ℝ} (hf : ∀ a, P a → ContinuousAt f a) :
    f x ≲[mac] 1 := by
  obtain ⟨k, sk, h⟩ := h
  rw [Budget.bound_one]
  refine ⟨sSup ((fun y => |f y|) '' k), by ustd [sk], ?_⟩
  filter_upwards [h] with i h
  exact le_csSup (h.1.image_of_continuousOn (f:=fun y => |f y|)
    (fun _ hy => (hf _ (h.2.2 _ hy)).abs.continuousWithinAt)).bddAbove ⟨_, h.2.1, rfl⟩

end Kept

variable [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x : Hy E} {P : E → Prop}

theorem Kept.norm (h : Kept x P) : ‖x‖ ≲[mac] 1 := h.cost fun _ _ => continuous_norm.continuousAt

theorem Kept.of_bound [ProperSpace E] (h : ‖x‖ ≲[mac] 1) : Kept x (fun _ => True) := by
  rw [Budget.bound_one] at h
  obtain ⟨C, s, h⟩ := h
  refine ⟨Metric.closedBall 0 C, s.map _, ?_⟩
  filter_upwards [h] with i h
  exact ⟨isCompact_closedBall .., by simpa using h, by simp⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem Kept.jet (h : Kept x P) {f : E → F} (hf : ∀ a, P a → ContDiffAt ℝ ∞ f a) :
    AllJetAt mac 1 f x := by
  intro k
  have c (a) (ha : P a) : ContDiffAt ℝ k f a := (hf a ha).of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨h.mem.mono (c x), h.cost fun a ha => (c a ha).continuousAt_jnorm⟩

variable [Zoom] [Early] {δ : Hy ℝ} {y : Hy (V 4)}

theorem Grade.post_kept {f : Hy (V 4 → E)} (h : Grade δ 1 f y) (hx : Kept (f y) P)
    {k : E → F} (hk : ∀ a, P a → ContDiffAt ℝ ∞ k a) :
    Grade δ 1 (fun z => k (f z)) y :=
  h.post ((hx.jet hk).mono_budget mac_subp)

omit [Zoom] [Early] in
theorem Background.kept {g : Hy Fabric} (hg : Background g) (hy : Ev (y ∈ X)) :
    Kept (g y) (fun z => Sliced (mat z)) := by
  obtain ⟨k, sk, h⟩ := hg.compact
  refine ⟨k, sk, ?_⟩
  filter_upwards [h, hy] with i h hy using ⟨h.1, h.2.2 _ hy, h.2.1⟩

theorem Background.grade {g : Hy Fabric} (hg : Background g) (u : Scale δ y) :
    Grade δ 1 g y := by
  apply Grade.shrink _ (Scale.one u.mem) u.bound
  simpa only [Grade, one_mul] using (hg.jet u.mem).mono_budget mac_subp

end

/-! ## Tiny jets -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {b : Budget} {A B : Hy ℝ}

theorem jetComp {f : Hy (E → F)} {g : Hy (F → G)} {y : Hy E} {n : ℕ}
    (hg : JetAt b n A g (f y)) (hf : JetAt b n B f y) (hB : 1 ≲[b] B) :
    JetAt b n (A * B^n) (fun z => g (f z)) y := by
  refine JetAt.of_bound (B := n.factorial * jnorm n g (f y) * (max 1 (jnorm n f y))^n) ?_ ?_
  · exact .mul (by ugrow [hg.bound]) ((hB.max hf.bound).pow n)
  filter_upwards [hg.cd, hf.cd] with i hg hf
  exact ⟨hg.comp _ hf, jnorm_comp hg hf⟩

variable [Zoom] {δ : Hy ℝ} {x : Hy (V 4)} {f g : Hy (V 4 → E)}

theorem Grade.larger (h : Grade δ A f x) (u : Scale δ x) (n : ℕ) :
    JetAt subp n (A / δ^n) (fun z => f (x + rad x • z)) 0 := by
  simp_rw [div_eq_mul_inv, ← inv_pow]
  have hg : AllJetAt subp δ⁻¹ (fun z : V 4 => δ⁻¹ • z) 0 := by bjet []
  apply (jetComp (g := fun y => f (x + (δ * rad x) • y)) (by simpa using h n)
    (hg n) (by ugrow [u.pos, u.bound])).congr
  filter_upwards [u.pos] with i hp
  filter_upwards with y
  rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hp.ne', one_mul]

variable [Depth] [Early] [Slow]

theorem pitch : Ev (0 < r) ∧ r ≺[subp] 1 := by tempoR []

theorem Scale.r_small (hx : Ev (x ∈ X)) : Scale r x :=
  ⟨r_pos, by ugrow [pitch], hx⟩

theorem pitch_mono {s t : ℝ} (hst : s ≤ t) : Ev (r^t ≤ r^s) := by
  filter_upwards [r_pos, r_lt] with i p l
  exact Real.rpow_le_rpow_of_exponent_ge p l.le hst

theorem Scale.rpow {a : ℝ} (hx : Ev (x ∈ X)) (ha : 0 ≤ a) : Scale (r^a) x :=
  ⟨by ugrow [pitch], by ugrow [pitch, pitch_mono ha], hx⟩

namespace TinyJet

theorem any (h : TinyJet f x) (p : ℝ) : Grade 1 (r^p) f x := by
  obtain ⟨n, hn⟩ := exists_nat_ge p
  apply Grade.mono (h n)
  simp_rw [← Real.rpow_natCast]
  ugrow [pitch, pitch_mono hn]

theorem small (h : TinyJet f x) (u : Scale δ x) (p : ℝ) : Grade δ (r^p) f x :=
  (h.any p).shrink (.one u.mem) u.bound

theorem of_r_nat (hx : Ev (x ∈ X)) (h : ∀ n : ℕ, Grade r (r^n) f x) : TinyJet f x := by
  intro n k
  simp only [one_mul]
  apply JetAt.mono ((h (n + k)).larger (.r_small hx) k)
  simp_rw [pow_add]
  ugrow []

theorem of_r (hx : Ev (x ∈ X)) (h : ∀ p : ℝ, Grade r (r^p) f x) : TinyJet f x :=
  of_r_nat hx fun n => by simpa using h n

theorem of_small (u : Scale δ x) (hle : r ≲[subp] δ)
    (h : ∀ p : ℝ, Grade δ (r^p) f x) : TinyJet f x :=
  of_r u.mem fun p => (h p).shrink u hle

omit [Early] [Slow] in section

theorem of_zero (he : Ev (f =ᶠ[𝓝 x] 0)) : TinyJet f x := fun _ => .of_zero he

theorem congr (h : TinyJet f x) (he : Ev (g =ᶠ[𝓝 x] f)) : TinyJet g x :=
  fun n => (h n).congr he

theorem add (h : TinyJet f x) (hg : TinyJet g x) : TinyJet (fun y => f y + g y) x :=
  fun n => (h n).add (hg n)

theorem neg (h : TinyJet f x) : TinyJet (fun y => -f y) x := fun n => (h n).neg

theorem sub (h : TinyJet f x) (hg : TinyJet g x) : TinyJet (fun y => f y - g y) x :=
  fun n => (h n).sub (hg n)

theorem map (L : E →L[ℝ] F) (h : TinyJet f x) : TinyJet (fun y => L (f y)) x :=
  fun n => (h n).map L

protected theorem rj1 (h : TinyJet f x) (hx : Ev (x ∈ X)) :
    TinyJet (fun y => rj1 f y) x :=
  fun n => by simpa only [div_one] using (h n).rj1 (.one hx)

protected theorem rj2 (h : TinyJet f x) (hx : Ev (x ∈ X)) :
    TinyJet (fun y => rj2 f y) x :=
  fun n => by simpa only [one_pow, div_one] using (h n).rj2 (.one hx)

protected theorem D (h : TinyJet f x) (hx : Ev (x ∈ X)) (i : Fin 4) :
    TinyJet (D i f) x :=
  fun n => by simpa only [div_one] using (h n).D (.one hx) i

end

theorem decay (u : Scale δ x) (hle : r ≲[subp] δ)
    (p d : ℝ) (hd : 0 < d) (start : Grade δ (r^p) f x)
    (step : ∀ q : ℝ, Grade δ (r^q) f x → Grade δ (r^(q + d)) f x) :
    TinyJet f x := by
  apply of_small u hle
  intro q
  obtain ⟨n, h⟩ := exists_nat_ge ((q - p) / d)
  have go (j : ℕ) : Grade δ (r^(p + j * d)) f x := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact step _ ih
  apply (go n).mono
  have h' : q ≤ p + n * d := by linarith [(div_le_iff₀ hd).mp h]
  ugrow [pitch, pitch_mono h']

end TinyJet
end

/-! ## Complex exponentials -/

section
variable [Zoom] {δ : Hy ℝ} {x : Hy (V 4)} {φ : Hy (V 4 → ℂ)}

theorem Grade.cexp (h : Grade δ 1 (fun y => φ y - φ x) x) :
    Grade δ (Real.exp (φ x).re) (fun y => Complex.exp (φ y)) x := by
  have j : AllJetAt subp 1 Complex.exp (φ x - φ x) := by
    simp only [sub_self]
    exact AllJetAt.of_near Complex.contDiff_exp.contDiffAt tendsto_const_nhds
  have jc : Grade δ _ (fun _ => Complex.exp (φ x)) x :=
    const (show ‖Complex.exp (φ x)‖ ≲[subp] Real.exp (φ x).re by
      simp_rw [Complex.norm_exp]; ugrow [])
  suffices Grade δ _ (fun y => Complex.exp (φ y - φ x) * Complex.exp (φ x)) x from
    by simpa only [← Complex.exp_add, sub_add_cancel]
  bjet [h.post j, jc]

/-- Oscillation factor. -/
def cis (r : ℝ) (z : ℂ) := Complex.exp (Complex.I * z / r)

omit [Zoom] in section

theorem cis_add (r : ℝ) (z w : ℂ) : cis r (z + w) = cis r z * cis r w := by
  rw [cis, mul_add, add_div, Complex.exp_add];rfl

@[simp] theorem cis_zero (r : ℝ) : cis r 0 = 1 := by simp [cis]

theorem cis_ne_zero (r : ℝ) (z : ℂ) : cis r z ≠ 0 := Complex.exp_ne_zero _

end

variable [Depth] [Early] [Slow]

omit [Early] [Slow] in
theorem Grade.carrier (h : Grade δ r (fun y => φ y - φ x) x) :
    Grade δ (Real.exp (-(φ x).im / r)) (fun y => cis r (φ y)) x := by
  unfold cis
  have e (r : ℝ) (z : ℂ) : (Complex.I * z / r).re = -z.im / r := by simp
  simp_rw [← e]
  apply Grade.cexp (φ:=fun y => Complex.I * φ y / r)
  simp_rw [← sub_div, ← mul_sub, div_eq_mul_inv, ← Complex.ofReal_inv]
  bjet [h]

theorem Grade.wave_factor (h : Grade 1 1 φ x) (hx : Ev (x ∈ X)) :
    Grade r (Real.exp (-(φ x).im / r)) (fun y => cis r (φ y)) x := by
  apply Grade.carrier
  refine (h.sub (const h.val)).gain (.one hx) (.r_small hx) (by ugrow [pitch]) (by ugrow []) ?_
  simp; ugrow []

theorem grade_wave {A : Hy CField} {B : Hy ℝ} (h : Grade 1 1 φ x)
    (hx : Ev (x ∈ X)) (hi : Ev (0 ≤ (φ x).im)) (ha : Grade r B A x) :
    Grade r B (wave r φ A) x := by
  change Grade r B (fun y => cis r (φ y) • A y) x
  have e : Ev (0 < Real.exp (-(φ x).im / r) ∧ Real.exp (-(φ x).im / r) ≤ 1) := by
    filter_upwards [hi, r_pos] with i hi p
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hi) p.le)⟩
  bjet [h.wave_factor hx, e, ha]

theorem TinyJet.wave {A : Hy CField} (ha : TinyJet A x) (h : Grade 1 1 φ x)
    (hx : Ev (x ∈ X)) (hi : Ev (0 ≤ (φ x).im)) :
    TinyJet (wave r φ A) x :=
  of_r hx fun p => grade_wave h hx hi (ha.small (.r_small hx) p)

end

/-! ## Segments and tubes -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem meanValue {b : Budget} {A : Hy ℝ} {x y : Hy E} {f : Hy (E → F)}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[b] A) :
    ‖f y - f x‖ ≲[b] A * dist y x := by
  obtain ⟨C, c, p, u⟩ := b.uniform (· ∈ segment ℝ x y) (fun z => ‖fderiv ℝ f z‖)
    (fun _ => A) (fun z hz => (h z hz).2)
  refine ⟨C, c, p, ?_⟩
  have hf : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  filter_upwards [u, hf] with i u hf
  rw [abs_norm, abs_mul, dist_eq_norm, abs_norm, ← mul_assoc]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le hf
    (fun z hz => by simpa using u z hz) (left_mem_segment ..) (right_mem_segment ..)

theorem rad_close (x y : Hy (V 4)) :
    rad y - rad x ≲ dist y x := by
  have h : Ev (|rad y - rad x| ≤ √↑(4 : ℕ) * dist y x) :=
    .of_forall (by intro; rw [dist_eq_norm]; exact (abs_rad_sub_rad_le ..).trans (rad_le _))
  ugrow [h]

variable {x y z : Hy (V 4)}

theorem rad_cmp (h : dist y x ≺ rad x) :
    Ev (y ∈ X) ∧ rad y ≐ rad x := by
  have hp : Ev (0 ≤ rad y) := .of_forall (rad_nonneg _)
  refine ⟨?_, by ugrow [h, rad_close x y]⟩
  exact (show Ev (0 < rad y) by ugrow [h, hp, rad_close x y]).mono rad_pos_iff.mp

theorem seg_dist (h : Ev (z ∈ segment ℝ x y)) :
    Ev (0 ≤ dist z x ∧ dist z x ≤ dist y x) := by
  filter_upwards [h] with i h
  exact ⟨dist_nonneg, (convex_closedBall x (dist y x)).segment_subset
    (Metric.mem_closedBall_self dist_nonneg) (by simp) h⟩

theorem Grade.segment [Zoom] {A : Hy ℝ} {f : Hy (V 4 → F)} (d : dist y x ≺ rad x)
    (h : ∀ z : Hy (V 4), Ev (z ∈ segment ℝ x y) → Grade 1 A f z) :
    ‖f y - f x‖ ≲[subp] A / rad x * dist y x := by
  apply meanValue
  intro z hz
  obtain ⟨mem, c⟩ := rad_cmp (x:=x) (y:=z) (by ugrow [seg_dist hz, d])
  exact ⟨(h z hz).diff (.one mem),
    ((h z hz).fderiv (.one mem)).val.trans (by ugrow [c])⟩

@[simp] theorem BeamPath.zero (d : BeamPath) (q : ℝ) : d.center q 0 = q := rfl

theorem tube_mono (d : BeamPath) {v w : ℝ} (h : v ≤ w) :
    d.tube v ⊆ d.tube w :=
  fun _ hy => ⟨hy.1, hy.2.trans_le (mul_le_mul_of_nonneg_right h (rad_nonneg _))⟩

theorem tube_segment (d : BeamPath) {y z : V 4} {w : ℝ} (hy : y ∈ d.tube w)
    (hz : z ∈ segment ℝ (d.center (y 0)) y) :
    z ∈ d.tube w := by
  have e : z 0 = y 0 := by
    obtain ⟨a, b, _, _, e, rfl⟩ := hz
    simp [← add_mul, e]
  obtain ⟨h, h'⟩ := hy
  constructor
  · rwa [e]
  rw [e]
  exact (convex_ball _ _).segment_subset
    (Metric.mem_ball_self (dist_nonneg.trans_lt h')) (Metric.mem_ball.mpr h') hz

variable [Zoom] [Depth] [Early] [Slow]
  {d : Hy BeamPath} {q : Hy ℝ}

theorem width_pitch : Ev (0 < width r) ∧ width r ≺[subp] 1 := by
  unfold width; ugrow [pitch]

structure OnTube (d : Hy BeamPath) (y : Hy (V 4)) : Prop where
  data : Input d
  tube : Ev (y ∈ d.tube (width r))

namespace Input

omit [Early] [Slow] in
theorem ctr_mem (dta : Input d) (hq : Ev (q ∈ d.interval)) :
    Ev (d.center q ∈ X) := by
  filter_upwards [dta.through, hq] with i t h using (t q h).mem _ Set.right_mem_uIcc

theorem ctr (dta : Input d) (hq : Ev (q ∈ d.interval)) :
    OnTube d (d.center q) := by
  refine ⟨dta, ?_⟩
  filter_upwards [hq, dta.ctr_mem hq, width_pitch.1] with i h m p
  exact ⟨h, by simpa using mul_pos p (rad_pos_iff.mpr m)⟩

end Input

namespace OnTube

omit [Early] [Slow] in section

theorem segment (s : OnTube d y) (hz : Ev (z ∈ segment ℝ (d.center (y 0)) y)) :
    OnTube d z := by
  refine ⟨s.data, ?_⟩
  filter_upwards [s.tube, hz] with i h hz using tube_segment d h hz

theorem time (s : OnTube d y) : Ev (y 0 ∈ d.interval) := s.tube.mono fun h => h.1

theorem near (s : OnTube d y) :
    Ev (0 ≤ dist y (d.center (y 0)) ∧
      dist y (d.center (y 0)) < width r * rad (d.center (y 0))) :=
  s.tube.mono fun h => ⟨dist_nonneg, h.2⟩

end

theorem close (s : OnTube d y) :
    dist y (d.center (y 0)) ≺[subp] rad (d.center (y 0)) := by
  ugrow [s.near, width_pitch]

theorem near_rad (s : OnTube d y) :
    Ev (y ∈ X) ∧ rad y ≐ rad (d.center (y 0)) :=
  rad_cmp (by ugrow [s.close])

theorem mem (s : OnTube d y) : Ev (y ∈ X) := s.near_rad.1

theorem pos (s : OnTube d y) : Ev (0 < rad y) := s.mem.mono rad_pos_iff.mpr

theorem radius (s : OnTube d y) : rad y ≐[subp] 1 + |y 0| := by
  ugrow [s.data.radius s.time, s.near_rad.2]

theorem one (s : OnTube d y) : Scale 1 y := Scale.one s.mem

theorem compare (s : OnTube d y) {f : Hy (V 4 → F)} {A : Hy ℝ}
    (h : ∀ z, OnTube d z → Grade 1 A f z) :
    ‖f y - f (d.center (y 0))‖ ≲[subp] A / rad y * dist y (d.center (y 0)) :=
  (Grade.segment (by ugrow [s.close]) (fun z hz => h z (s.segment hz))).trans
    (by ugrow [s.near_rad.2])

end OnTube

omit [Early] [Slow] [Depth] in
/-- If the linear part vanishes at x, the variation in grade δ near y gains
one factor from distance as well as one δ. -/
theorem quadratic {f : Hy (V 4 → F)} (d : dist y x ≺ rad x)
    (h : ∀ z : Hy (V 4), Ev (z ∈ segment ℝ x y) → Grade 1 1 f z)
    (zeros : Ev (fderiv ℝ f x = 0))
    {δ η : Hy ℝ} (u : Scale δ y) (hle : δ ≲[subp] η)
    (hd : dist y x ≲[subp] η * rad y) :
    Grade δ (δ * η) (fun z => f z - f y) y := by
  have hy := h y (.of_forall (right_mem_segment ..))
  have v := Scale.one u.mem
  have hb (z : Hy (V 4)) (hz : Ev (z ∈ segment ℝ x y)) :
      Grade 1 (rad x)⁻¹ (fderiv ℝ f) z := by
    obtain ⟨mem, c⟩ := rad_cmp (x:=x) (y:=z) (by ugrow [seg_dist hz, d])
    exact ((h z hz).fderiv (.one mem)).mono (by ugrow [c])
  apply Grade.of_fderiv (by simp; ugrow []) ((hy.cd v 1).mono fun h => h.sub contDiffAt_const)
  have e₀ : ∀ [UIdx], fderiv ℝ (fun z => f z - f y) = fderiv ℝ f :=
    funext (fun _ => fderiv_sub_const _)
  simp_rw [e₀]
  refine (hy.fderiv v).gain v u u.bound (by ugrow [u.pos, hle]) ?_
  have e : Ev (‖fderiv ℝ f y - fderiv ℝ f x‖ = ‖fderiv ℝ f y‖) :=
    zeros.mono fun h => by rw [h, sub_zero]
  ugrow [u.rad_pos, u.pos, hd, e, Grade.segment d hb, (rad_cmp d).2]

namespace PhaseSpec

variable {φ : Hy (V 4 → ℂ)}

theorem dim_zero (h : PhaseSpec d φ) (dt : Input d) (hq : Ev (q ∈ d.interval)) :
    Ev (fderiv ℝ (fun z => φ z - (φ z).re) (d.center q) = 0) := by
  have s := dt.ctr hq
  filter_upwards [hq, h.ray, (h.slow s.tube).diff s.one] with i hq e hd
  let L := ContinuousLinearMap.id ℝ ℂ - Complex.ofRealCLM.comp Complex.reCLM
  change fderiv ℝ (L ∘ φ) _ = _
  rw [fderiv_comp _ L.differentiableAt hd, L.fderiv]
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℝ (Fin 4)).ext
  intro j
  simp [L]
  rw [← pd, (e q hq).2]
  simp

omit [Early] [Slow] in
theorem im_pos (h : PhaseSpec d φ) (s : OnTube d y) : Ev (0 ≤ (φ y).im) := by
  filter_upwards [h.pos, s.tube] with i h hy using h _ hy

theorem gaussian (h : PhaseSpec d φ) (s : OnTube d y)
    {δ η : Hy ℝ} (u : Scale δ y) (hle : δ ≲[subp] η) (hd : δ * η ≲[subp] r)
    (near : dist y (d.center (y 0)) ≲[subp] η * rad y) :
    Grade δ 1 (fun z => cis r (φ z - (φ z).re)) y := by
  refine (Grade.carrier (φ:=fun z => φ z - (φ z).re) ?_).mono ?_
  · refine (quadratic (by ugrow [s.close]) ?_ (h.dim_zero s.data s.time) u hle near).mono hd
    intro z hz
    bjet [h.slow (s.segment hz).tube]
  · simp
    apply Ultra.Budget.Bound.of_le (.of_forall (Real.exp_pos _).le)
    filter_upwards [pitch.1, h.im_pos s] with i pr py
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr py) pr.le)

theorem tail (h : PhaseSpec d φ) (s : OnTube d y)
    (far : Real.sqrt r * rad y ≺[subp] dist y (d.center (y 0))) :
    TinyJet (fun z => cis r (φ z)) y := by
  have hw : T ≲ (φ y).im / r := by
    ugrow [pitch, s.pos, far, h.lower s.tube, T_tick]
  have hp : Ev (0 < (φ y).im / r) := by
    ugrow [T_tick, hw, h.im_pos s, r_pos]
  apply TinyJet.of_r s.mem
  intro p
  apply ((h.slow s.tube).wave_factor s.mem).mono
  simp_rw [neg_div]
  exact Budget.Bound.of_le (.of_forall (Real.exp_pos _).le)
    ((exp_tail hw hp p).mono le_of_lt)

end PhaseSpec
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
