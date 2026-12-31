module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Comparing triples at a laser frequency

Typically:
* lo — field about a macroscopic model
* mid — smooth comparison field, differs with a power gain
* hi — actual field at full laser accuracy

Hi-mid is negligible through order k. Mid-lo is small to all orders.
The fields themselves can cost subpowers. Only mid need be truly smooth;
lo can mean smooth through every fixed order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Tri

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Ultra Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

inductive Layer
| lo | mid | hi

open Layer

abbrev Triple (X : Type*) := Layer → Hy X

def trio {X : Type*} (f g h : Hy X) : Triple X
| lo => f
| mid => g
| hi => h

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Typically δ ≺[σ.sub] 1. Derivative count k is standard. -/
structure At (σ : Laser.Scale) (δ : Hy ℝ) (k : ℕ) (f : Triple (E → F))
    (x : Hy E) : Prop where
  slowPair (m : ℕ) : PairAt σ.sub m δ (f mid) (f lo) x x
  fastPair (n : ℕ) : PairAt σ.sub k (σ.K⁻¹ ^ n) (f hi) (f mid) x x
  smooth : Ev (ContDiffAt ℝ ∞ (f mid) x)

def Halo (σ : Laser.Scale) (δ : Hy ℝ) (k : ℕ) (f : Triple (E → F))
    (x : E) : Prop :=
  ∀ y : Hy E, Near (𝓝 x) y → At σ δ k f y

namespace At

variable {σ : Laser.Scale} {δ : Hy ℝ} {k : ℕ} {x : Hy E}
  {f g : Triple (E → F)}

theorem base (h : At σ δ k f x) : AllJetAt σ.sub 1 (f lo) x :=
  fun m => (h.slowPair m).right

protected theorem mid (h : At σ δ k f x) : SmoothJetAt σ.sub 1 (f mid) x :=
  ⟨fun m => (h.slowPair m).left, fun _ => h.smooth⟩

theorem slow (h : At σ δ k f x) : AllJetAt σ.sub δ (f mid - f lo) x :=
  fun m => (h.slowPair m).sub_jet

theorem fast (h : At σ δ k f x) (n : ℕ) : JetAt σ.sub k (σ.K⁻¹ ^ n) (f hi - f mid) x :=
  (h.fastPair n).sub_jet

theorem jet (h : At σ δ k f x) : ∀ i, JetAt σ.sub k 1 (f i) x
| lo => h.base k
| mid => h.mid.jet k
| hi => (h.fastPair 0).left

theorem of_le {k' : ℕ} (h : At σ δ k f x) (hk : k' ≤ k) : At σ δ k' f x :=
  ⟨h.slowPair, fun n => (h.fastPair n).of_le hk, h.smooth⟩

theorem mono {δ' : Hy ℝ} (h : At σ δ k f x) (hδ : δ ≲[σ.sub] δ') : At σ δ' k f x :=
  ⟨fun m => (h.slowPair m).mono hδ, h.fastPair, h.smooth⟩

theorem congr (h : At σ δ k f x) (e : ∀ i, Ev (g i =ᶠ[𝓝 x] f i)) :
    At σ δ k g x :=
  ⟨fun m => (h.slowPair m).congr (e _) (e _),
   fun n => (h.fastPair n).congr (e _) (e _), (h.mid.congr (e _)).sm⟩

theorem congr_point {y : Hy E} (h : At σ δ k f x) (e : Ev (x = y)) :
    At σ δ k f y :=
  ⟨fun m => (h.slowPair m).congr_point e e,
   fun n => (h.fastPair n).congr_point e e, (h.mid.congr_point e).sm⟩

theorem same {f : Hy (E → F)} (h : SmoothJetAt σ.sub 1 f x) :
    At σ δ k (fun _ => f) x :=
  ⟨fun m => .refl (h.jet m), fun _ => .refl (h.jet k), h.sm⟩

theorem zero : At σ δ k (fun _ => fun _ => (0 : F)) x :=
  same .zero

theorem const {c : Hy F} (hc : ‖c‖ ≲[σ.sub] 1) : At σ δ k (fun _ => fun _ => c) x :=
  same (.const hc)

protected theorem id (hx : ‖x‖ ≲[σ.sub] 1) : At σ δ k (fun _ => fun y => y) x :=
  same (.id hx)

protected theorem fderiv (h : At σ δ (k + 1) f x) :
    At σ δ k (fun i => fderiv ℝ (f i)) x :=
  ⟨fun m => (h.slowPair (m + 1)).fderiv, fun n => (h.fastPair n).fderiv, h.mid.fderiv.sm⟩

variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem map (L : F →L[ℝ] G) (hf : At σ δ k f x) :
    At σ δ k (fun i => fun y => L (f i y)) x :=
  ⟨fun m => (hf.slowPair m).map L,
   fun n => (hf.fastPair n).map L, (hf.mid.map L).sm⟩

theorem prodMk {g : Triple (E → G)} (hf : At σ δ k f x) (hg : At σ δ k g x) :
    At σ δ k (fun i => fun y => (f i y, g i y)) x :=
  ⟨fun m => (hf.slowPair m).prodMk (hg.slowPair m),
   fun n => (hf.fastPair n).prodMk (hg.fastPair n), (hf.mid.prodMk hg.mid).sm⟩

theorem fst {f : Triple (E → F × G)} (hf : At σ δ k f x) :
    At σ δ k (fun i => fun y => (f i y).1) x :=
  ⟨fun m => (hf.slowPair m).fst,
   fun n => (hf.fastPair n).fst, hf.mid.fst.sm⟩

theorem snd {f : Triple (E → F × G)} (hf : At σ δ k f x) :
    At σ δ k (fun i => fun y => (f i y).2) x :=
  ⟨fun m => (hf.slowPair m).snd,
   fun n => (hf.fastPair n).snd, hf.mid.snd.sm⟩

theorem add (hf : At σ δ k f x) (hg : At σ δ k g x) :
    At σ δ k (fun i => fun y => f i y + g i y) x :=
  ⟨fun m => (hf.slowPair m).add (hg.slowPair m),
   fun n => (hf.fastPair n).add (hg.fastPair n), (hf.mid.add hg.mid).sm⟩

theorem neg (hf : At σ δ k f x) :
    At σ δ k (fun i => fun y => -f i y) x :=
  ⟨fun m => (hf.slowPair m).neg,
   fun n => (hf.fastPair n).neg, hf.mid.neg.sm⟩

theorem sub (hf : At σ δ k f x) (hg : At σ δ k g x) :
    At σ δ k (fun i => fun y => f i y - g i y) x :=
  ⟨fun m => (hf.slowPair m).sub (hg.slowPair m),
   fun n => (hf.fastPair n).sub (hg.fastPair n), (hf.mid.sub hg.mid).sm⟩

theorem bilinear {g : Triple (E → G)} (L : F →L[ℝ] G →L[ℝ] H)
    (hf : At σ δ k f x) (hg : At σ δ k g x) :
    At σ δ k (fun i => fun y => L (f i y) (g i y)) x :=
  ⟨fun m => (hf.slowPair m).bilinear L (hg.slowPair m),
   fun n => (hf.fastPair n).bilinear L (hg.fastPair n), (hf.mid.bilinear L hg.mid).sm⟩

theorem clm_apply {f : Triple (E → F →L[ℝ] G)} (hf : At σ δ k f x) (hg : At σ δ k g x) :
    At σ δ k (fun i => fun y => f i y (g i y)) x :=
  ⟨fun m => (hf.slowPair m).clm_apply (hg.slowPair m),
   fun n => (hf.fastPair n).clm_apply (hg.fastPair n), (hf.mid.clm_apply hg.mid).sm⟩

theorem smul {f : Triple (E → ℝ)} (hf : At σ δ k f x) (hg : At σ δ k g x) :
    At σ δ k (fun i => fun y => f i y • g i y) x :=
  ⟨fun m => (hf.slowPair m).smul (hg.slowPair m),
   fun n => (hf.fastPair n).smul (hg.fastPair n), (hf.mid.smul hg.mid).sm⟩

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

theorem mul {f g : Triple (E → R)}
    (hf : At σ δ k f x) (hg : At σ δ k g x) :
    At σ δ k (fun i => fun y => f i y * g i y) x :=
  ⟨fun m => (hf.slowPair m).mul (hg.slowPair m),
   fun n => (hf.fastPair n).mul (hg.fastPair n), (hf.mid.mul hg.mid).sm⟩

theorem sum {ι : Type*} {s : Finset ι} {p : Triple (ι → E → F)}
    (h : ∀ j ∈ s, At σ δ k (fun i => p i j) x) :
    At σ δ k (fun i => fun y => ∑ j ∈ s, p i j y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))

section
variable {ι : Type} [Fintype ι] {W : ι → Type}
  [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
  {p : Triple (E → ∀ j, W j)}

theorem pi (hp : ∀ j, At σ δ k (fun i => fun y => p i y j) x) :
    At σ δ k p x :=
  ⟨fun m => .pi fun j => (hp j).slowPair m, fun n => .pi fun j => (hp j).fastPair n,
   (JAt.pi (p := p mid) fun j => (hp j).mid).sm⟩

theorem apply (hp : At σ δ k p x) (j : ι) : At σ δ k (fun i => fun y => p i y j) x :=
  hp.map (ContinuousLinearMap.proj j)
end

theorem mk' (hδ : δ ≲[σ.sub] 1)
    (base : AllJetAt σ.sub 1 (f lo) x)
    (slow : AllJetAt σ.sub δ (f mid - f lo) x)
    (fast : ∀ n : ℕ, JetAt σ.sub k (σ.K⁻¹ ^ n) (f hi - f mid) x)
    (smooth : Ev (ContDiffAt ℝ ∞ (f mid) x)) :
    At σ δ k f x := by
  have hs m : PairAt σ.sub m δ (f mid) (f lo) x x :=
    .of_right (base m) hδ (slow m)
  refine ⟨hs, fun n => .of_right (hs k).left ?_ (fast n), smooth⟩
  have i : σ.K⁻¹ ≲[σ.sub] 1 := by ugrow [σ.K_sub]
  simpa only [one_pow] using i.pow n

/-- Compare mid at x to low at y. -/
theorem slow_shift {y : Hy E}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → At σ δ k f z)
    (d : ‖x - y‖ ≲[σ.sub] δ) (m : ℕ) : PairAt σ.sub m δ (f mid) (f lo) x y :=
  ((h _ (.of_forall (left_mem_segment ..))).slowPair m).trans
    (.of_segment (fun _ hz => (h _ hz).base (m + 1)) d)

/-- Compare high at x to mid at y. No loss of derivatives. -/
theorem fast_shift {y : Hy E}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → At σ δ k f z) {n : ℕ}
    (d : ‖x - y‖ ≲[σ.sub] σ.K⁻¹ ^ n) :
    PairAt σ.sub k (σ.K⁻¹ ^ n) (f hi) (f mid) x y :=
  ((h _ (.of_forall (left_mem_segment ..))).fastPair n).trans
    (.of_segment (fun _ hz => (h _ hz).mid.jet (k + 1)) d)

theorem comp_segment {g : Triple (F → G)} (hf : At σ δ k f x)
    (hg : ∀ i j (z : Hy F), Ev (z ∈ segment ℝ (f i x) (f j x)) → At σ δ k g z) :
    At σ δ k (fun i => fun y => g i (f i y)) x :=
  ⟨fun m => (slow_shift (hg mid lo) (hf.slowPair m).val m).comp (hf.slowPair m),
   fun n => (fast_shift (hg hi mid) (hf.fastPair n).val).comp (hf.fastPair n),
   (hf.mid.comp_left (hg mid lo _ (.of_forall (left_mem_segment ..))).mid).sm⟩

theorem near {p : F} (hf : At σ δ k f x) (hδ : δ ≺[σ.sub] 1)
    (hp : Near (𝓝 p) (f lo x)) : ∀ i, Near (𝓝 p) (f i x) := by
  have m : Near (𝓝 p) (f mid x) := hp.trans_dist (near_zero_iff.mpr (by
    simp only [dist_eq_norm]
    ugrow [hδ, (hf.slowPair 0).symm.val]))
  intro i
  cases i with
  | lo => exact hp
  | mid => exact m
  | hi =>
    exact m.trans_dist (near_zero_iff.mpr (by
      simp only [dist_eq_norm]
      ugrow [σ.K_sub, (hf.fastPair 1).symm.val]))

@[elab_without_expected_type]
theorem andThen {g : Triple (F → G)} {p : F}
    (hf : At σ δ k f x) (hδ : δ ≺[σ.sub] 1)
    (hp : Near (𝓝 p) (f lo x)) (hg : Halo σ δ k g p) :
    At σ δ k (fun i => fun y => g i (f i y)) x := by
  have hall := hf.near hδ hp
  exact hf.comp_segment fun _ _ _ hz => hg _ ((hall _).of_segment (hall _) hz)

theorem standard {p : E} {f : E → F}
    (hx : Near (𝓝 p) x) (hf : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y) :
    At σ δ k (fun _ => f) x :=
  same (.of_near hf hx)

@[elab_without_expected_type]
theorem post {g : F → G} {p : F}
    (hf : At σ δ k f x) (hδ : δ ≺[σ.sub] 1)
    (hp : Near (𝓝 p) (f lo x)) (hg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ g y) :
    At σ δ k (fun i => fun y => g (f i y)) x :=
  hf.andThen (g := fun _ => g) hδ hp fun _ hy => standard hy hg

theorem pre {g : Hy (E → F)} {f : Triple (F → G)}
    (hf : At σ δ k f (g x)) (hg : SmoothJetAt σ.sub 1 g x) :
    At σ δ k (fun i => fun y => f i (g y)) x :=
  ⟨fun m => (hf.slowPair m).comp (.refl (hg.jet m)),
   fun n => (hf.fastPair n).comp (.refl (hg.jet k)),
   (hg.comp_left hf.mid).sm⟩

end At

theorem germ {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {p : Hy (α → Prop)} {a : α} {x : Hy α}
    (hx : Near (𝓝 a) x) (h : ∀ y : Hy α, Near (𝓝 a) y → Ev (p y)) :
    Ev (∀ᶠ z in 𝓝 x, p z) := by
  obtain ⟨s, hs, e⟩ := exists_set_of_near p h
  exact (e.and (hx.ev (eventually_mem_nhds_iff.mpr hs))).mono
    fun ⟨g, hx⟩ => (eventually_mem_set.mpr hx).mono g

namespace Halo
variable {σ : Laser.Scale} {δ : Hy ℝ} {k : ℕ} {x : E} {f g : Triple (E → F)}

theorem congr (hf : Halo σ δ k f x)
    (h : ∀ i (y : Hy E), Near (𝓝 x) y → Ev (g i y = f i y)) :
    Halo σ δ k g x :=
  fun _ hy => (hf _ hy).congr fun i => germ (p := fun z => g i z = f i z) hy (h i)

theorem of_le {j : ℕ} (hf : Halo σ δ k f x) (h : j ≤ k) : Halo σ δ j f x :=
  fun _ hy => (hf _ hy).of_le h

theorem mono {δ' : Hy ℝ} (hf : Halo σ δ k f x) (h : δ ≲[σ.sub] δ') : Halo σ δ' k f x :=
  fun _ hy => (hf _ hy).mono h

end Halo

end

/-!
## Triple comparison under integration
-/

open Set MeasureTheory

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace F] [OpensMeasurableSpace F]
  {μ : Measure F} [IsFiniteMeasureOnCompacts μ]

variable {b : Budget} {K : Hy (Set F)} {k : ℕ} {x : Hy E}

private theorem germ_int {f : Hy (E × F → G)} (hK : Ev (IsCompact K))
    (hf : ∀ y : Hy F, Ev (y ∈ K) → JetAt b k 1 f (x, y)) :
    Ev (∀ᶠ z in 𝓝 x, Integrable (fun y => f (z, y)) (μ.restrict K)) := by
  have c : Ev (∀ y ∈ K, ContDiffAt ℝ k f (x, y)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hy => (hf _ hy).cd
  refine (c.and hK).mono fun ⟨c, hK⟩ => ?_
  have t : ∀ᶠ z in 𝓝 x, ∀ y ∈ K, ContDiffAt ℝ k f (z, y) :=
    hK.eventually_forall_of_forall_eventually fun y hy => (c y hy).eventually (by simp)
  refine t.mono fun z hz => ContinuousOn.integrableOn_compact hK fun y hy => ?_
  exact ((hz y hy).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem integ {A : Hy ℝ} {f : Hy (E × F → G)} (hK : Ev (IsCompact K))
    (hv : μ.real K ≲[b] 1)
    (hf : ∀ y : Hy F, Ev (y ∈ K) → JetAt b k A f (x, y)) :
    JetAt b k A (fun z => ∫ y in K, f (z, y) ∂μ) x :=
  (JetAt.setIntegral_compact hK hf).mono (by ugrow [hv])

theorem pair_integ {A : Hy ℝ} {f g : Hy (E × F → G)} (hK : Ev (IsCompact K))
    (hv : μ.real K ≲[b] 1)
    (hf : ∀ y : Hy F, Ev (y ∈ K) → PairAt b k A f g (x, y) (x, y)) :
    PairAt b k A (fun z => ∫ y in K, f (z, y) ∂μ) (fun z => ∫ y in K, g (z, y) ∂μ) x x := by
  have l y hy := (hf y hy).left
  have r y hy := (hf y hy).right
  refine .mk_same (integ hK hv l) (integ hK hv r)
    ((integ hK hv (fun _ hy => (hf _ hy).sub_jet)).congr ?_)
  refine ((germ_int (μ := μ) hK l).and (germ_int (μ := μ) hK r)).mono fun ⟨a, b⟩ => ?_
  exact (a.and b).mono fun _ ⟨i, j⟩ => (integral_sub i j).symm

variable {σ : Laser.Scale} {δ : Hy ℝ}

theorem At.integrate' {f : Triple (E × F → G)} (hK : Ev (IsCompact K))
    (hv : μ.real K ≲[σ.sub] 1)
    (hf : ∀ y : Hy F, Ev (y ∈ K) → At σ δ k f (x, y)) :
    At σ δ k (fun i => fun z => ∫ y in K, f i (z, y) ∂μ) x := by
  refine ⟨fun m => pair_integ hK hv fun _ hy => (hf _ hy).slowPair m,
    fun n => pair_integ hK hv fun _ hy => (hf _ hy).fastPair n, ?_⟩
  have c : Ev (∀ y ∈ K, ContDiffAt ℝ ∞ (f .mid) (x, y)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hy => (hf _ hy).smooth
  exact (hK.and c).mono fun ⟨hK, c⟩ => contDiffAt_setIntegral_compact hK c (by simp)

theorem At.integrate {f : Triple (E × F → G)} {K : Set F} (hK : IsCompact K)
    (hf : ∀ y : Hy F, Ev (y ∈ K) → At σ δ k f (x, y)) :
    At σ δ k (fun i => fun z => ∫ y in K, f i (z, y) ∂μ) x :=
  integrate' (ev_const.mpr hK) (by ugrow []) hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Tri
