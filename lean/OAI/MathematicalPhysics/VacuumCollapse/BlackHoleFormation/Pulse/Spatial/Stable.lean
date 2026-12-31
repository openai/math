module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AuxJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SquareRoot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Stable jets

Packages smoothness on a domain with a locally uniform `Twin` bound there.
Used for the past Scri expansion and the circular means profile.

In addition to routine calculus we prove quantitative descent along
the squaring map. The derivatives of an even function through order
`2k` control derivatives through order `k` of the descended function
on the closed half-space; both functions are smooth and defined beyond
the half-space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching
open Filter SmoothBranching.Ultra Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth through a fixed domain; uniformly controlled jets through order `k`
within the domain near each of its standard points. -/
structure Stable (d : Hy ℝ) (k : ℕ) (α : Hy ℝ) (s : Set E)
    (f : Hy (Bool → E → F)) : Prop where
  cd : Ev (∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (f i) x)
  jet {x : Hy E} {x₀ : E} : x₀ ∈ s → Near (𝓝 x₀) x → Ev (x ∈ s) → Twin d k α f x

variable {d α β : Hy ℝ} {k : ℕ} {s : Set E} {f g : Hy (Bool → E → F)}

namespace Stable

theorem mono (hf : Stable d k α s f) (hα : α ≲ β) : Stable d k β s f :=
  ⟨hf.cd, fun hx₀ hn hx => (hf.jet hx₀ hn hx).mono hα⟩

theorem of_le (hf : Stable d k α s f) {j : ℕ} (hj : j ≤ k) : Stable d j α s f :=
  ⟨hf.cd, fun hx₀ hn hx => (hf.jet hx₀ hn hx).of_le hj⟩

theorem congr (hf : Stable d k α s f) (he : Ev (∀ i, ∀ x ∈ s, g i =ᶠ[𝓝 x] f i)) :
    Stable d k α s g := by
  constructor
  · filter_upwards [hf.cd, he] with _ hf he i x hx
    exact (hf i x hx).congr_of_eventuallyEq (he i x hx)
  intro x _ hx₀ hn hx
  apply (hf.jet hx₀ hn hx).congr
  intro i
  filter_upwards [he, hx] with _ he hx
  exact he i x hx

theorem of_smooth {φ : E → F} (hc : ∀ x ∈ s, ContDiffAt ℝ ∞ φ x) :
    Stable d k 1 s (fun _ => φ) :=
  ⟨.of_forall (fun _ => hc), fun hx₀ hn _ =>
    .single (.of_near (contDiffAt_infty.mp (hc _ hx₀) k) hn)⟩

theorem zero : Stable d k α s (fun _ _ => (0 : F)) :=
  ⟨.of_forall (fun _ _ _ => contDiffAt_const), fun _ _ _ => .zero⟩

theorem precomp {t : Set G} (hf : Stable d k α s f) (φ : G → E)
    (hc : ∀ x ∈ t, ContDiffAt ℝ ∞ φ x) (hs : MapsTo φ t s) :
    Stable d k α t (fun i x => f i (φ x)) := by
  constructor
  · exact hf.cd.mono (fun hf i x hx => (hf i _ (hs hx)).comp x (hc x hx))
  intro x x₀ hx₀ hn hx
  exact (hf.jet (hs hx₀) (hn.map_nhds (hc _ hx₀).continuousAt) (hx.mono fun h => hs h)).comp_right
    (AuxJet.centered (.of_near (contDiffAt_infty.mp (hc _ hx₀) k) hn))

theorem map (hf : Stable d k α s f) (L : F →L[ℝ] G) :
    Stable d k α s (fun i x => L (f i x)) :=
  ⟨hf.cd.mono (fun hf i x hx => L.contDiff.contDiffAt.comp x (hf i x hx)),
    fun hx₀ hn hx => (hf.jet hx₀ hn hx).map L⟩

theorem add (hf : Stable d k α s f) (hg : Stable d k α s g) :
    Stable d k α s (fun i x => f i x + g i x) :=
  ⟨(hf.cd.and hg.cd).mono (fun h i x hx => (h.1 i x hx).add (h.2 i x hx)),
    fun hx₀ hn hx => (hf.jet hx₀ hn hx).add (hg.jet hx₀ hn hx)⟩

theorem neg (hf : Stable d k α s f) :
    Stable d k α s (fun i x => -f i x) :=
  hf.map (-ContinuousLinearMap.id ℝ F)

theorem sub (hf : Stable d k α s f) (hg : Stable d k α s g) :
    Stable d k α s (fun i x => f i x - g i x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem prodMk {g : Hy (Bool → E → G)} (hf : Stable d k α s f)
    (hg : Stable d k α s g) :
    Stable d k α s (fun i x => (f i x, g i x)) :=
  ⟨(hf.cd.and hg.cd).mono (fun h i x hx => (h.1 i x hx).prodMk (h.2 i x hx)),
    fun hx₀ hn hx => (hf.jet hx₀ hn hx).prodMk (hg.jet hx₀ hn hx)⟩

theorem fst {f : Hy (Bool → E → F × G)} (hf : Stable d k α s f) :
    Stable d k α s (fun i x => (f i x).1) :=
  hf.map (.fst ℝ F G)

theorem snd {f : Hy (Bool → E → F × G)} (hf : Stable d k α s f) :
    Stable d k α s (fun i x => (f i x).2) :=
  hf.map (.snd ℝ F G)

theorem clm_apply {f : Hy (Bool → E → F →L[ℝ] G)} (hf : Stable d k α s f)
    (hg : Stable d k β s g) :
    Stable d k (α * β) s (fun i x => f i x (g i x)) :=
  ⟨(hf.cd.and hg.cd).mono (fun h i x hx => (h.1 i x hx).clm_apply (h.2 i x hx)),
    fun hx₀ hn hx => (hf.jet hx₀ hn hx).clm_apply (hg.jet hx₀ hn hx)⟩

theorem apply_smooth {f : Hy (Bool → E → F →L[ℝ] G)} (hf : Stable d k α s f)
    (φ : E → F) (hc : ∀ x ∈ s, ContDiffAt ℝ ∞ φ x) :
    Stable d k α s (fun i x => f i x (φ x)) := by
  simpa only [mul_one] using hf.clm_apply (.of_smooth hc)

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (Bool → E → R)}

theorem mul (hf : Stable d k α s f) (hg : Stable d k β s g) :
    Stable d k (α * β) s (fun i x => f i x * g i x) :=
  (hf.map (.mul ℝ R)).clm_apply hg

theorem mul_smooth (hf : Stable d k α s f) (φ : E → R)
    (hc : ∀ x ∈ s, ContDiffAt ℝ ∞ φ x) :
    Stable d k α s (fun i x => φ x * f i x) := by
  simpa only [one_mul] using (of_smooth hc).mul hf

end

protected theorem fderiv (hf : Stable d (k + 1) α s f) :
    Stable d k α s (fun i => fderiv ℝ (f i)) :=
  ⟨hf.cd.mono (fun h i x hx => (h i x hx).fderiv_right le_rfl),
    fun hx₀ hn hx => (hf.jet hx₀ hn hx).fderiv⟩

theorem diff (hf : Stable d k α s f) :
    Ev (∀ i, ∀ p ∈ s, ∀ᶠ r in 𝓝 p, DifferentiableAt ℝ (f i) r) := by
  filter_upwards [hf.cd] with _ h i p hp
  filter_upwards [((h i p hp).of_le (show 1 ≤ ∞ by decide)).eventually (by decide)] with r hr
  exact hr.differentiableAt one_ne_zero

theorem partialRight {s : Set (E × G)} {f : Hy (Bool → E × G → F)}
    (hf : Stable d (k + 1) α s f) {v : G → G} (hv : ContDiff ℝ ∞ v) :
    Stable d k α s (fun i p =>
      _root_.fderiv ℝ (fun q => f i (p.1, q)) p.2 (v p.2)) := by
  apply (hf.fderiv.apply_smooth (fun p => (0, v p.2)) (fun _ _ =>
    contDiffAt_const.prodMk (hv.comp contDiff_snd).contDiffAt)).congr
  filter_upwards [hf.diff] with _ h i p hp
  filter_upwards [h i p hp] with r hr
  exact DFunLike.congr_fun (fderiv_slice2 hr) (v r.2)

section
variable {ι : Type} [Fintype ι] {p : Hy (Bool → E → ι → F)}

theorem pi (hp : ∀ j, Stable d k α s (fun i x => p i x j)) :
    Stable d k α s p :=
  ⟨(eventually_all.mpr (fun j => (hp j).cd)).mono (fun [_] h i x hx =>
    contDiffAt_pi.mpr fun j => h j i x hx),
    fun hx₀ hn hx => Twin.pi (fun j => (hp j).jet hx₀ hn hx)⟩

theorem apply (hp : Stable d k α s p) (j : ι) :
    Stable d k α s (fun i x => p i x j) :=
  hp.map (.proj j)

end
end Stable

/-- Upgrade a zeroth-order bound given bounds on the derivative. -/
theorem Stable.of_fderiv (hf : Stable d 0 α s f)
    (hg : Stable d k α s (fun i => fderiv ℝ (f i))) :
    Stable d (k + 1) α s f := by
  refine ⟨hf.cd, ?_⟩
  intro x x₀ hx₀ hn hx
  have h := hf.jet hx₀ hn hx
  have h' := hg.jet hx₀ hn hx
  have hd (i : Bool) : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt (f i) (fderiv ℝ (f i) y) y) := by
    filter_upwards [hf.diff, hx] with _ hc hx
    filter_upwards [hc i _ hx] with _ h
    exact h.hasFDerivAt
  refine ⟨h'.left.of_hasFDerivAt h.left.val (hd false),
    h'.right.of_hasFDerivAt h.right.val (hd true),
    h'.diff.of_hasFDerivAt h.diff.val ?_⟩
  filter_upwards [hd false, hd true] with _ h1 h2
  filter_upwards [h1, h2] with _ h1 h2
  exact h1.sub h2

/-! ## Integration over the unit interval -/

open MeasureTheory

section integral
open SmoothBranching.Ultra.Extensions

variable {f : E × ℝ → F} {x : E}

theorem interval_cd (hf : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ f (x, t)) :
    ContDiffAt ℝ ∞ (fun z => ∫ t in 0..1, f (z, t)) x := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact contDiffAt_setIntegral_compact isCompact_Icc hf (by simp)

/-- Integrate the derivative acting on a direction. -/
theorem interval_diff (hf : ∀ t ∈ Icc 0 1, ContDiffAt ℝ ∞ f (x, t)) (v : E) :
    ContinuousOn (fun t => fderiv ℝ (fun z => f (z, t)) x v) (Icc 0 1) ∧
    fderiv ℝ (fun z => ∫ t in 0..1, f (z, t)) x v =
      ∫ t in 0..1, fderiv ℝ (fun z => f (z, t)) x v := by
  have hc : ContinuousOn (fun t => fderiv ℝ (fun z => f (z, t)) x) (Icc 0 1) := by
    intro t ht
    have hh : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (fun z => f (z, t)) x) t :=
      ContDiffAt.fderiv (f := fun t z => f (z, t))
        ((hf t ht).comp (t, x) (contDiffAt_snd.prodMk contDiffAt_fst))
        contDiffAt_const le_rfl
    exact hh.continuousAt.continuousWithinAt
  refine ⟨hc.clm_apply continuousOn_const, ?_⟩
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [(hasFDerivAt_setIntegral_compact isCompact_Icc _).fderiv]
  · exact ContinuousLinearMap.integral_apply (hc.integrableOn_compact isCompact_Icc) v
  · exact fun t ht => (hf t ht).of_le (by simp)

theorem Stable.intervalIntegral {f : Hy (Bool → E × ℝ → F)}
    (hf : Stable d k α (s ×ˢ Icc 0 1) f) :
    Stable d k α s (fun i z => ∫ t in 0..1, f i (z, t)) := by
  refine ⟨hf.cd.mono (fun h i x hx => interval_cd (fun t ht => h i (x, t) ⟨hx, ht⟩)), ?_⟩
  intro x x₀ hx₀ hn hx
  have h (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 1)) : Twin d k α f (x, t) := by
    obtain ⟨t₀, h₀, ht'⟩ := isCompact_Icc.exists_near ht
    exact hf.jet ⟨hx₀, h₀⟩ (hn.prodMk ht') (hx.and ht)
  have avg {β : Hy ℝ} {g : Hy (E × ℝ → F)}
      (hj : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → JetAt .base k β g (x, t)) :
      JetAt .base k β (fun z => ∫ t in Icc 0 1, g (z, t)) x := by
    simpa using JetAt.setIntegral_compact (μ := volume) (K := Icc 0 1) (f := fun z t => g (z, t))
      (.of_forall (fun [_] => isCompact_Icc)) hj
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine ⟨avg (fun t ht => (h t ht).left), avg (fun t ht => (h t ht).right),
    (avg (fun t ht => (h t ht).diff)).congr ?_⟩
  -- Commute the subtraction through the integral as germs.
  filter_upwards [hf.cd, hx] with _ hc hx
  have hi (i : Bool) : ∀ᶠ z in 𝓝 x, IntegrableOn (fun t => f i (z, t)) (Icc 0 1) := by
    have : ∀ᶠ z in 𝓝 x, ∀ t ∈ Icc 0 1, ContDiffAt ℝ 0 (f i) (z, t) :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
        ((hc i (x, t) ⟨hx, ht⟩).of_le (by simp)).eventually (by simp)
    filter_upwards [this] with z hz
    exact ContinuousOn.integrableOn_compact isCompact_Icc fun t ht =>
      ((hz t ht).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  filter_upwards [hi false, hi true] with _ h₁ h₂
  exact (integral_sub h₁ h₂).symm

end integral

/-! ## Quantitative descent -/

open SmoothBranching.SquareRoot
variable {x : E}

protected theorem Stable.divide {f : Hy (Bool → E × ℝ → F)}
    {u : Set ℝ} (hf : Stable d (k + 1) α (s ×ˢ u) f)
    (hu : ∀ r ∈ u, ∀ t ∈ Icc (0 : ℝ) 1, t * r ∈ u) :
    Stable d k α (s ×ˢ u) (fun i => divide (f i)) :=
  ((hf.partialRight (contDiff_const (c := (1 : ℝ)))).precomp
    (fun z : (E × ℝ) × ℝ => (z.1.1, z.2 * z.1.2))
    (fun _ _ => contDiffAt_fst.fst.prodMk (contDiffAt_snd.mul contDiffAt_fst.snd))
    (fun _ hz => ⟨hz.1.1, hu _ hz.1.2 _ hz.2⟩)).intervalIntegral

variable {f g : Hy (Bool → E × ℝ → F)}

private theorem step_stable (hf : Stable d (k + 2) α (s ×ˢ univ) f) :
    Stable d k α (s ×ˢ univ) (fun i => step (f i)) :=
  let comp := (ContinuousLinearMap.compL ℝ (E × ℝ) (E × ℝ) F).flip
  ((hf.fderiv.of_le (Nat.le_succ k)).map (comp ((.fst .. : E × ℝ →L[ℝ] E).prod 0))).add
    ((hf.fderiv.divide (fun _ _ _ _ => trivial)).map ((2⁻¹ : ℝ) • comp (.prod 0 (.snd ..))))

variable [CompleteSpace F]

private theorem descent (hs : IsOpen s) (hf : Stable d (2 * k) α (s ×ˢ univ) f)
    (hg : Ev (∀ i, ∀ p ∈ s ×ˢ Ici (0 : ℝ), ContDiffAt ℝ ∞ (g i) p))
    (he : Ev (∀ i, EqOn (g i) (lift (f i)) (s ×ˢ Ioi 0))) :
    Stable d k α (s ×ˢ Ici 0) g := by
  induction k using Nat.strong_induction_on generalizing F with | _ k ih =>
  -- Order zero by composing with the two continuous branches. This formula
  -- gives `g` on the interior, enough by density.
  have h₀ : Stable d 0 α (s ×ˢ Ici 0) g := by
    refine ⟨hg, ?_⟩
    intro x x₀ hx₀ hn hx
    have j (r : ℝ → ℝ) (hr : Continuous r) : Twin d 0 α (fun i z => f i (z.1, r z.2)) x := by
      have c : ContDiffAt ℝ 0 (fun z => (z.1, r z.2)) x₀ :=
        (contDiff_zero.mpr (continuous_fst.prodMk (hr.comp continuous_snd))).contDiffAt
      exact ((hf.of_le (Nat.zero_le _)).jet (x₀ := (x₀.1, r x₀.2)) ⟨hx₀.1, trivial⟩
        (hn.map_nhds c.continuousAt) (hx.mono fun h => ⟨h.1, trivial⟩)).comp_right
          (r := fun z : E × ℝ => (z.1, r z.2)) (AuxJet.centered (.of_near c hn))
    refine AuxJet.transfer_twin (((j _ Real.continuous_sqrt).add
      (j _ Real.continuous_sqrt.neg)).map ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ F)) ?_ ?_
    · exact (hg.and hx).mono fun h i => (h.1 i x h.2).of_le (by simp)
    · filter_upwards [he, hx] with _ he hx
      have h : x ∈ closure (s ×ˢ Ioi 0) := by
        rw [closure_prod_eq, closure_Ioi]; exact ⟨subset_closure hx.1, hx.2⟩
      exact (mem_closure_iff_frequently.mp h).mono fun _ hz =>
        Eventually.mono ((hs.prod isOpen_Ioi).mem_nhds hz) fun _ hz i => he i hz
  cases k with
  | zero => exact h₀
  | succ k =>
    -- The derivative satisfies the analogous hypotheses with the input
    -- replaced by `step` (regularized normal slot).
    refine h₀.of_fderiv (ih k (Nat.lt_succ_self _) (step_stable hf)
      (hg.mono fun hg i p hp => (hg i p hp).fderiv_right le_rfl) ?_)
    filter_upwards [he, hf.cd] with _ he hf i z hz
    exact ((differential (fun r => (hf i (z.1, r) ⟨hz.1, trivial⟩).of_le (by decide))
      hz.2).congr_of_eventuallyEq ((he i).eventuallyEq_of_mem
        ((hs.prod isOpen_Ioi).mem_nhds hz))).fderiv

variable {f : E × ℝ → F}

/-- Smooth descent of a smooth even function along `(x,r) ↦ (x,r²)`. -/
@[expose] def descend (f : E × ℝ → F) : E × ℝ → F :=
  Seeley.extend (lift f)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace F] in
theorem descend_sq (he : ∀ r, f (x, -r) = f (x, r)) (r : ℝ) :
    descend f (x, r ^ 2) = f (x, r) := by
  have he' : f (x, |r|) = f (x, r) := by
    rcases abs_choice r with h | h
    · rw [h]
    · rw [h, he]
  unfold descend
  rw [Seeley.extend_nonneg (by exact sq_nonneg r), lift]
  dsimp only
  rw [Real.sqrt_sq_eq_abs, he, he', ← two_smul ℝ,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

variable [FiniteDimensional ℝ E] [Seeley.Theory]

theorem descend_cd (hf : ∀ r, ContDiffAt ℝ ∞ f (x, r)) (y : ℝ) :
    ContDiffAt ℝ ∞ (descend f) (x, y) := by
  apply Seeley.contDiffAt_extend le_rfl
  intro r hr
  exact contDiffWithinAt_infty.mpr fun n =>
    resolve (by exact Seeley.nonneg_of_mem hr)
      (contDiffAt_infty.mp (hf _) (2 * n)) (contDiffAt_infty.mp (hf _) (2 * n))

protected theorem Stable.descend {g : Hy (Bool → E × ℝ → F)}
    (hf : Stable d (2 * k) α (s ×ˢ univ) g)
    (hs : IsOpen s) :
    Stable d k α (s ×ˢ Ici 0) (fun i => descend (g i)) := by
  refine descent hs hf
    (hf.cd.mono fun h i z hz => descend_cd (fun r => h i (z.1, r) ⟨hz.1, trivial⟩) z.2)
    (.of_forall fun i z hz => Seeley.extend_nonneg (show 0 ≤ z.2 from Ioi_subset_Ici_self hz.2))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
