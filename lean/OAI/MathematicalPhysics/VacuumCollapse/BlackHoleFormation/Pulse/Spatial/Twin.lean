module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.TwinDefs

/-!
# Paired jet API

Besides packages of `JetAt` estimates we include conversions to bounded
jets `PairAt` (useful for smooth nonlinearities) and uniform extraction for
restating results without ultrapowers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
open SmoothBranching

open SmoothBranching.Ultra
open Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Twin

variable {j k : ℕ} {A B d d' : Hy ℝ} {f g : Hy (Bool → E → F)} {x y : Hy E}

theorem mono (h : Twin d k A f x) (hab : A ≲ B) : Twin d k B f x :=
  ⟨h.left.mono (Budget.bound_base.mpr hab), h.right.mono (Budget.bound_base.mpr hab),
    h.diff.mono (Budget.bound_base.mpr (hab.mul (.refl _)))⟩

theorem mono_price (h : Twin d k A f x) (hd : d ≲ d') : Twin d' k A f x :=
  ⟨h.left,h.right,h.diff.mono (Budget.bound_base.mpr (.mul (.refl _) hd))⟩

theorem of_le (h : Twin d k A f x) (hj : j ≤ k) : Twin d j A f x :=
  ⟨h.left.of_le (.of_forall hj), h.right.of_le (.of_forall hj), h.diff.of_le (.of_forall hj)⟩

theorem member (h : Twin d k A f x) (i : Bool) : JetAt .base k A (f i) x := by
  cases i
  · exact h.left
  · exact h.right

theorem congr_point (h : Twin d k A f x) (he : Ev (x = y)) : Twin d k A f y :=
  ⟨h.left.congr_point he, h.right.congr_point he, h.diff.congr_point he⟩

theorem congr (h : Twin d k A f x) (he : ∀ i : Bool, Ev (g i =ᶠ[𝓝 x] f i)) :
    Twin d k A g x := by
  refine ⟨h.left.congr (he _), h.right.congr (he _), h.diff.congr ?_⟩
  filter_upwards [he false, he true] with _ h1 h2
  exact h1.sub h2

theorem single {f : Hy (E → F)} (h : JetAt .base k A f x) :
    Twin d k A (fun _ => f) x :=
  ⟨h,h, by simp only [sub_self]; exact .zero⟩

theorem zero : Twin d k A (fun _ _ => (0 : F)) x :=
  single .zero

theorem const {c : Hy (Bool → F)}
    (h : ∀ i : Bool, ‖c i‖ ≲ A) (hd : ‖c false - c true‖ ≲ A*d) :
    Twin d k A (fun i _ => c i) x :=
  ⟨.const (Budget.bound_base.mpr (h _)), .const (Budget.bound_base.mpr (h _)),
    .const (Budget.bound_base.mpr hd)⟩

theorem add (hf : Twin d k A f x) (hg : Twin d k A g x) :
    Twin d k A (fun i z => f i z + g i z) x := by
  refine ⟨hf.left.add hg.left,hf.right.add hg.right, (hf.diff.add hg.diff).congr ?_⟩
  exact .of_forall (.of_forall fun _ => add_sub_add_comm ..)

theorem neg (hf : Twin d k A f x) :
    Twin d k A (fun i z => -f i z) x := by
  refine ⟨hf.left.neg,hf.right.neg,hf.diff.neg.congr ?_⟩
  exact .of_forall (.of_forall fun z => by simp [sub_eq_add_neg, add_comm])

theorem sub (hf : Twin d k A f x) (hg : Twin d k A g x) :
    Twin d k A (fun i z => f i z - g i z) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem prodMk {g : Hy (Bool → E → G)} (hf : Twin d k A f x) (hg : Twin d k A g x) :
    Twin d k A (fun i z => (f i z,g i z)) x :=
  ⟨hf.left.prodMk hg.left,hf.right.prodMk hg.right, hf.diff.prodMk hg.diff⟩

theorem map (L : F →L[ℝ] G) (hf : Twin d k A f x) :
    Twin d k A (fun i z => L (f i z)) x :=
  ⟨hf.left.map L,hf.right.map L, by simpa only [map_sub] using hf.diff.map L⟩

theorem fst {f : Hy (Bool → E → F × G)} (hf : Twin d k A f x) :
    Twin d k A (fun i z => (f i z).1) x :=
  ⟨hf.left.fst,hf.right.fst,hf.diff.fst⟩

theorem snd {f : Hy (Bool → E → F × G)} (hf : Twin d k A f x) :
    Twin d k A (fun i z => (f i z).2) x :=
  ⟨hf.left.snd,hf.right.snd,hf.diff.snd⟩

section
variable {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)] {p : Hy (Bool → E → (j : ι) → W j)}

theorem apply (hp : Twin d k A p x) (i : ι) :
    Twin d k A (fun b z => p b z i) x :=
  ⟨hp.left.apply i,hp.right.apply i,hp.diff.apply i⟩

theorem pi (hp : ∀ i, Twin d k A (fun b z => p b z i) x) :
    Twin d k A p x :=
  ⟨.pi (fun i => (hp i).left),.pi (fun i => (hp i).right),.pi (fun i => (hp i).diff)⟩
end

theorem clm_apply {f : Hy (Bool → E → F →L[ℝ] G)}
    (hf : Twin d k A f x) (hg : Twin d k B g x) :
    Twin d k (A*B) (fun i z => f i z (g i z)) x := by
  refine ⟨hf.left.clm_apply hg.left (.const k),hf.right.clm_apply hg.right (.const k),?_⟩
  have h1 := hf.diff.clm_apply hg.right (.const k)
  rw [show (A*d*B : Hy ℝ) = (A*B*d : Hy ℝ) from funext (fun _ => mul_right_comm ..)] at h1
  have h2 := hf.left.clm_apply hg.diff (.const k)
  simp_rw [← mul_assoc] at h2
  simpa only [sub_apply, map_sub, sub_add_sub_cancel]
    using h2.add h1

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (Bool → E → G)}
    (hf : Twin d k A f x) (hg : Twin d k B g x) :
    Twin d k (A*B) (fun i z => L (f i z) (g i z)) x :=
  (hf.map L).clm_apply hg

theorem smul {f : Hy (Bool → E → ℝ)} (hf : Twin d k A f x) (hg : Twin d k B g x) :
    Twin d k (A*B) (fun i z => f i z • g i z) x :=
  hf.bilinear (.lsmul ℝ ℝ) hg

theorem mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (Bool → E → R)}
    (hf : Twin d k A f x) (hg : Twin d k B g x) :
    Twin d k (A*B) (fun i z => f i z * g i z) x :=
  hf.bilinear (.mul ℝ R) hg

protected theorem fderiv (h : Twin d (k+1) A f x) :
    Twin d k A (fun i => fderiv ℝ (f i)) x := by
  refine ⟨h.left.fderiv,h.right.fderiv,h.diff.fderiv.congr ?_⟩
  filter_upwards [h.left.cd,h.right.cd] with _ hl hr
  filter_upwards [hl.eventually (by simp),hr.eventually (by simp)] with z hl hr
  exact (fderiv_fun_sub (hl.differentiableAt (by simp)) (hr.differentiableAt (by simp))).symm

theorem pair (h : Twin d k 1 f x) :
    PairAt .base k d (f false) (f true) x x :=
  .mk_same h.left h.right (by simpa only [one_mul] using h.diff)

theorem of_pair (h : PairAt .base k d (f false) (f true) x x) : Twin d k 1 f x :=
  ⟨h.left,h.right, by simpa only [one_mul] using h.sub_jet⟩

theorem comp_left {q : Hy (Bool → F → G)}
    (h : Twin d k 1 f x) (hq : PairAt .base k d (q false) (q true) (f false x) (f true x)) :
    Twin d k 1 (fun i z => q i (f i z)) x :=
  .of_pair (h.pair.comp_left hq)

theorem map_smooth [ProperSpace F] {q : F → G}
    (h : Twin d k 1 f x) (hq : ContDiff ℝ (k+1) q) :
    Twin d k 1 (fun i z => q (f i z)) x :=
  .of_pair (h.pair.map_smooth hq)

theorem map_near {q : F → G} {p : F}
    (h : Twin d k 1 f x) (hq : ContDiffAt ℝ (k+1) q p)
    (hp : ∀ i : Bool, Near (𝓝 p) (f i x)) :
    Twin d k 1 (fun i z => q (f i z)) x :=
  h.comp_left (.of_near hq (hp _) (hp _) h.pair.val)

theorem comp_right {x : Hy G} {r : Hy (G → E)} (h : Twin d k A f (r x))
    (hr : JetAt .base k 1 (fun z => r z - r x) x) :
    Twin d k A (fun i z => f i (r z)) x :=
  ⟨h.left.comp_centered hr (.const _), h.right.comp_centered hr (.const _),
    h.diff.comp_centered hr (.const _)⟩

theorem of_LE (h : Ev (TwinLE d k A f x)) : Twin d k A f x := by
  refine ⟨.of_bound (.refl _) ?_,.of_bound (.refl _) ?_,.of_bound (.refl _) ?_⟩
  · exact h.mono fun h => ⟨h.cd _,h.left⟩
  · exact h.mono fun h => ⟨h.cd _,h.right⟩
  · exact h.mono fun h => ⟨(h.cd _).sub (h.cd _),h.diff⟩

end Twin

theorem TwinLE.mono {d : ℝ} {j k : ℕ} {A B : ℝ} {f : Bool → E → F} {x : E}
    (h : TwinLE d k A f x) (hd : 0 ≤ d) (hj : j ≤ k) (hab : A ≤ B) :
    TwinLE d j B f x :=
  ⟨fun i => (h.cd i).of_le (by exact_mod_cast hj),
    (jnorm_mono hj).trans (h.left.trans hab),
    (jnorm_mono hj).trans (h.right.trans hab),
    (jnorm_mono hj).trans (h.diff.trans (mul_le_mul_of_nonneg_right hab hd))⟩

/-- Extraction paying an arbitrary enlarging factor. -/
theorem Twin.extract {d A B : Hy ℝ} {k : ℕ} {f : Hy (Bool → E → F)} {x : Hy E}
    (h : Twin d k A f x) (hab : A ≺₀ B) (hB : Ev (0 ≤ B)) (hd : Ev (0 ≤ d)) :
    Ev (TwinLE d k B f x) := by
  have l := (Budget.bound_base.mp h.left.bound).trans_little hab zero_lt_one
  have r := (Budget.bound_base.mp h.right.bound).trans_little hab zero_lt_one
  have g := (Budget.bound_base.mp h.diff.bound).trans_little (hab.mul_bound (.refl d)) zero_lt_one
  filter_upwards [l,r,g,h.left.cd,h.right.cd,hB,hd] with _ l r g hl hr hb hd
  rw [one_mul, abs_of_nonneg hb] at l r
  rw [one_mul, abs_of_nonneg (mul_nonneg hb hd)] at g
  exact ⟨by rintro (_|_) <;> assumption, (le_abs_self _).trans l,
    (le_abs_self _).trans r, (le_abs_self _).trans g⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
