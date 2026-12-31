module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal

/-!
# Convergence of finite order jets in the ultrapower

Convenience wrapper around `TendsJet` that includes convergence of the point
and lets us omit index args. Absolute (level 0); finite standard order only.
Equivalences via jnorm of difference, TendsCAt; operations mirroring TendsJet.

When chaining operations, it can be helpful to supply the outer function
to `post`, which cannot be inferred from result type alone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace Ultra

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure NearJet (n : ℕ) (f : Hy (E → F)) (f₀ : E → F) (x : Hy E) (x₀ : E) : Prop where
  point : Near (𝓝 x₀) x
  tendsJet : TendsJet n uf @f @x f₀ x₀

namespace NearJet
open SmoothBranching.Extensions

variable {n m : ℕ} {x : Hy E} {x₀ : E} {f : Hy (E → F)} {f₀ : E → F}

lemma cd (hf : NearJet n f f₀ x x₀) : Ev (ContDiffAt ℝ n f x) :=
  hf.tendsJet.eventually_cd

lemma cd₀ (hf : NearJet n f f₀ x x₀) : ContDiffAt ℝ n f₀ x₀ :=
  hf.tendsJet.cd

lemma iter (hf : NearJet n f f₀ x x₀) (k : ℕ) (hk : k ≤ n) :
    Near (𝓝 (iteratedFDeriv ℝ k f₀ x₀)) (iteratedFDeriv ℝ k f x) :=
  hf.tendsJet.iter k hk

lemma near (hf : NearJet n f f₀ x x₀) : Near (𝓝 (f₀ x₀)) (f x) :=
  hf.tendsJet.tendsto

lemma of_le (hf : NearJet n f f₀ x x₀) (hle : m ≤ n) :
    NearJet m f f₀ x x₀ :=
  ⟨hf.point, hf.tendsJet.of_le hle⟩

lemma congr {g : Hy (E → F)} {g₀ : E → F} (hf : NearJet n f f₀ x x₀)
    (he : Ev (f =ᶠ[𝓝 x] g)) (he₀ : f₀ =ᶠ[𝓝 x₀] g₀) :
    NearJet n g g₀ x x₀ :=
  ⟨hf.point, hf.tendsJet.congr he he₀⟩

lemma congr_point {y : Hy E} {y₀ : E} (hf : NearJet n f f₀ x x₀)
    (he : Ev (x = y)) (he₀ : x₀ = y₀) :
    NearJet n f f₀ y y₀ :=
  ⟨he₀ ▸ hf.point.congr he, hf.tendsJet.congr_point he he₀⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.nearJet (hf : TendsCAt n uf @f f₀ x₀) (hx : Near (𝓝 x₀) x) :
    NearJet n f f₀ x x₀ :=
  ⟨hx, hf.tendsJet hx⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.of_nearJet (h : ∀ x : Hy E, Near (𝓝 x₀) x → NearJet n f f₀ x x₀) :
    TendsCAt n uf @f f₀ x₀ :=
  .of_near_jet (h x₀ (.const _)).cd₀ fun x hx => ⟨(h x hx).cd, fun k hk =>
    (h x hx).iter k (Nat.cast_le.mp hk)⟩

lemma Extensions.ContDiffAt.nearJet (hf : ContDiffAt ℝ n f₀ x₀) (hx : Near (𝓝 x₀) x) :
    NearJet n f₀ f₀ x x₀ :=
  hf.tendsCAt.nearJet hx

open NearJet.Extensions

lemma id (hx : Near (𝓝 x₀) x) : NearJet n (fun y => y) (fun y => y) x x₀ :=
  contDiffAt_id.nearJet hx

lemma const {c : Hy F} {c₀ : F} (hc : Near (𝓝 c₀) c) (hx : Near (𝓝 x₀) x) :
    NearJet n (fun _ => c) (fun _ => c₀) x x₀ :=
  ⟨hx, .const hc⟩

lemma fixed {c : F} (hx : Near (𝓝 x₀) x) : NearJet n (fun _ => c) (fun _ => c) x x₀ :=
  .const (.const _) hx

@[elab_without_expected_type]
lemma andThen {g : Hy (F → G)} {g₀ : F → G}
    (hf : NearJet n f f₀ x x₀) (hg : NearJet n g g₀ (f x) (f₀ x₀)) :
    NearJet n (fun y => g (f y)) (fun y => g₀ (f₀ y)) x x₀ :=
  ⟨hf.point, hf.tendsJet.andThen hg.tendsJet⟩

@[elab_without_expected_type]
lemma post {g : F → G} (hf : NearJet n f f₀ x x₀)
    (hg : ContDiffAt ℝ n g (f₀ x₀)) :
    NearJet n (fun y => g (f y)) (fun y => g (f₀ y)) x x₀ :=
  ⟨hf.point, .post hf.tendsJet hg⟩

@[elab_without_expected_type]
lemma post_family {g : Hy (F → G)} {g₀ : F → G}
    (hf : NearJet n f f₀ x x₀) (hg : TendsCAt n uf @g g₀ (f₀ x₀)) :
    NearJet n (fun y => g (f y)) (fun y => g₀ (f₀ y)) x x₀ :=
  ⟨hf.point, .post_family hf.tendsJet hg⟩

lemma prodMk {g : Hy (E → G)} {g₀ : E → G}
    (hf : NearJet n f f₀ x x₀) (hg : NearJet n g g₀ x x₀) :
    NearJet n (fun y => (f y, g y)) (fun y => (f₀ y, g₀ y)) x x₀ :=
  ⟨hf.point, .prodMk hf.tendsJet hg.tendsJet⟩

lemma fst {f : Hy (E → F × G)} {f₀ : E → F × G} (h : NearJet n f f₀ x x₀) :
    NearJet n (fun y => (f y).1) (fun y => (f₀ y).1) x x₀ :=
  ⟨h.point, .fst h.tendsJet⟩

lemma snd {f : Hy (E → F × G)} {f₀ : E → F × G} (h : NearJet n f f₀ x x₀) :
    NearJet n (fun y => (f y).2) (fun y => (f₀ y).2) x x₀ :=
  ⟨h.point, .snd h.tendsJet⟩

lemma add {g : Hy (E → F)} {g₀ : E → F}
    (hf : NearJet n f f₀ x x₀) (hg : NearJet n g g₀ x x₀) :
    NearJet n (fun y => f y + g y) (fun y => f₀ y + g₀ y) x x₀ :=
  ⟨hf.point, .add hf.tendsJet hg.tendsJet⟩

lemma neg (hf : NearJet n f f₀ x x₀) :
    NearJet n (fun y => -f y) (fun y => -f₀ y) x x₀ :=
  ⟨hf.point, .neg hf.tendsJet⟩

lemma sub {g : Hy (E → F)} {g₀ : E → F}
    (hf : NearJet n f f₀ x x₀) (hg : NearJet n g g₀ x x₀) :
    NearJet n (fun y => f y - g y) (fun y => f₀ y - g₀ y) x x₀ :=
  ⟨hf.point, .sub hf.tendsJet hg.tendsJet⟩

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {a b : Hy (E → A)} {a₀ b₀ : E → A}

lemma mul (ha : NearJet n a a₀ x x₀) (hb : NearJet n b b₀ x x₀) :
    NearJet n (fun y => a y * b y) (fun y => a₀ y * b₀ y) x x₀ :=
  ⟨ha.point, .mul ha.tendsJet hb.tendsJet⟩

lemma pow (ha : NearJet n a a₀ x x₀) (k : ℕ) :
    NearJet n (fun y => a y ^ k) (fun y => a₀ y ^ k) x x₀ :=
  ⟨ha.point, .pow ha.tendsJet k⟩

lemma smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (ha : NearJet n a a₀ x x₀) (hf : NearJet n f f₀ x x₀) :
    NearJet n (fun y => a y • f y) (fun y => a₀ y • f₀ y) x x₀ :=
  ⟨ha.point, .smul ha.tendsJet hf.tendsJet⟩

end

section

variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
  {a b : Hy (E → K)} {a₀ b₀ : E → K}

lemma inv (ha : NearJet n a a₀ x x₀) (hx : a₀ x₀ ≠ 0) :
    NearJet n (fun y => (a y)⁻¹) (fun y => (a₀ y)⁻¹) x x₀ :=
  ⟨ha.point, .inv ha.tendsJet hx⟩

lemma div (ha : NearJet n a a₀ x x₀) (hb : NearJet n b b₀ x x₀) (hx : b₀ x₀ ≠ 0) :
    NearJet n (fun y => a y / b y) (fun y => a₀ y / b₀ y) x x₀ :=
  ⟨ha.point, .div ha.tendsJet hb.tendsJet hx⟩

end

lemma clm (hf : NearJet n f f₀ x x₀) (L : F →L[ℝ] G) :
    NearJet n (fun y => L (f y)) (fun y => L (f₀ y)) x x₀ :=
  ⟨hf.point, .clm hf.tendsJet L⟩

lemma clm_apply {L : Hy (E → F →L[ℝ] G)} {L₀ : E → F →L[ℝ] G}
    (hL : NearJet n L L₀ x x₀) (hf : NearJet n f f₀ x x₀) :
    NearJet n (fun y => L y (f y)) (fun y => L₀ y (f₀ y)) x x₀ :=
  ⟨hL.point, .clm_apply hL.tendsJet hf.tendsJet⟩

lemma clm_comp {L : Hy (E → G →L[ℝ] H)} {L₀ : E → G →L[ℝ] H}
    {M : Hy (E → F →L[ℝ] G)} {M₀ : E → F →L[ℝ] G}
    (hL : NearJet n L L₀ x x₀) (hM : NearJet n M M₀ x x₀) :
    NearJet n (fun y => (L y).comp (M y)) (fun y => (L₀ y).comp (M₀ y)) x x₀ :=
  ⟨hL.point, .clm_comp hL.tendsJet hM.tendsJet⟩

section

variable {α : Type*} [Fintype α] {Y : α → Type*}
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  {g : Hy (E → ∀ j, Y j)} {g₀ : E → ∀ j, Y j}

lemma apply (hg : NearJet n g g₀ x x₀) (j : α) :
    NearJet n (fun y => g y j) (fun y => g₀ y j) x x₀ :=
  ⟨hg.point, hg.tendsJet.apply j⟩

lemma pi (hx : Near (𝓝 x₀) x)
    (hg : ∀ j, NearJet n (fun y => g y j) (fun y => g₀ y j) x x₀) :
    NearJet n g g₀ x x₀ :=
  ⟨hx, .pi fun j => (hg j).tendsJet⟩

end

lemma sum {α : Type*} {f : Hy (α → E → F)} {f₀ : α → E → F} {s : Finset α}
    (hx : Near (𝓝 x₀) x) (hf : ∀ j ∈ s, NearJet n (f j) (f₀ j) x x₀) :
    NearJet n (fun y => ∑ j ∈ s, f j y) (fun y => ∑ j ∈ s, f₀ j y) x x₀ :=
  ⟨hx, .sum fun _ hj => (hf _ hj).tendsJet⟩

lemma fderiv_right (hf : NearJet n f f₀ x x₀) (hle : m + 1 ≤ n) :
    NearJet m (fderiv ℝ f) (fderiv ℝ f₀) x x₀ :=
  ⟨hf.point, hf.tendsJet.fderiv_right hle⟩

lemma near_fderiv (hf : NearJet n f f₀ x x₀) (hn : 1 ≤ n) :
    Near (𝓝 (fderiv ℝ f₀ x₀)) (fderiv ℝ f x) :=
  hf.tendsJet.tendsto_fderiv hn

section

variable {d : ℕ} {v : Hy (V d)} {v₀ : V d} {u : Hy (V d → F)} {u₀ : V d → F}

lemma pd (hu : NearJet n u u₀ v v₀) (i : Fin d) (hle : m + 1 ≤ n) :
    NearJet m (pd i u) (pd i u₀) v v₀ :=
  (hu.fderiv_right hle).clm_apply (.fixed hu.point)

lemma grad (hu : NearJet n u u₀ v v₀) (hle : m + 1 ≤ n) :
    NearJet m (grad u) (grad u₀) v v₀ :=
  .pi hu.point fun i => hu.pd i hle

lemma wavePrincipal {a : Hy (V d → Mat d d)} {a₀ : V d → Mat d d}
    (ha : NearJet m a a₀ v v₀) (hu : NearJet n u u₀ v v₀) (hle : m + 2 ≤ n) :
    NearJet m (fun y => wavePrincipal (a y) u y) (fun y => wavePrincipal (a₀ y) u₀ y) v v₀ :=
  .sum ha.point fun i _ => .sum ha.point fun j _ =>
    ((ha.apply i).apply j).smul ((hu.pd j hle).pd i le_rfl)

end

lemma jnorm (hf : NearJet n f f₀ x x₀) :
    Near (𝓝 (jnorm n f₀ x₀)) (jnorm n f x) := by
  induction n with
  | zero =>
    simpa only [jnorm_zero] using hf.near.norm
  | succ n ih =>
    simp only [jnorm_succ]
    exact (ih (hf.of_le (Nat.le_succ _))).max (hf.iter _ le_rfl).norm

lemma jnorm_sub (hf : NearJet n f f₀ x x₀) :
    Near (𝓝 0) (SmoothBranching.jnorm n (f - f₀) x) := by
  have h := (hf.sub (hf.cd₀.nearJet hf.point)).jnorm
  simp only [sub_self] at h
  have he : SmoothBranching.jnorm n (fun _ => (0 : F)) x₀ = 0 :=
    le_antisymm (jnorm_le_iff.mpr fun _ _ => by simp) (jnorm_nonneg _ _ _)
  rwa [he] at h

lemma of_jnorm (hx : Near (𝓝 x₀) x) (hf : Ev (ContDiffAt ℝ n f x))
    (h : Near (𝓝 0) (SmoothBranching.jnorm n f x)) :
    NearJet n f (fun _ => 0) x x₀ := by
  refine ⟨hx, contDiffAt_const, hf, fun k hk => ?_⟩
  rw [iteratedFDeriv_fun_zero]
  exact squeeze_zero_norm (fun _ => iteratedFDeriv_le_jnorm hk) h

lemma trans {g : Hy (E → F)} (hf : NearJet n f f₀ x x₀)
    (hg : Ev (ContDiffAt ℝ n g x)) (h : Near (𝓝 0) (SmoothBranching.jnorm n (g - f) x)) :
    NearJet n g f₀ x x₀ := by
  have h' : NearJet n (g - f) (fun _ => 0) x x₀ :=
    of_jnorm hf.point ((hg.and hf.cd).mono fun h => h.1.sub h.2) h
  simpa only [zero_add, Pi.sub_apply, sub_add_cancel] using h'.add hf

lemma of_jnorm_sub (hx : Near (𝓝 x₀) x) (hf : Ev (ContDiffAt ℝ n f x))
    (hf₀ : ContDiffAt ℝ n f₀ x₀) (h : Near (𝓝 0) (SmoothBranching.jnorm n (f - f₀) x)) :
    NearJet n f f₀ x x₀ :=
  (hf₀.nearJet hx).trans hf h

lemma zero (hx : Near (𝓝 x₀) x) (ht : Near (𝓝 (f₀ x₀)) (f x))
    (hf : Ev (ContDiffAt ℝ 0 f x)) (hf₀ : ContDiffAt ℝ 0 f₀ x₀) :
    NearJet 0 f f₀ x x₀ :=
  ⟨hx, .zero ht hf hf₀⟩

lemma succ (ht : Near (𝓝 (f₀ x₀)) (f x))
    (hf : Ev (ContDiffAt ℝ (n + 1 : ℕ) f x))
    (hf₀ : ContDiffAt ℝ (n + 1 : ℕ) f₀ x₀)
    (hd : NearJet n (fderiv ℝ f) (fderiv ℝ f₀) x x₀) :
    NearJet (n + 1) f f₀ x x₀ :=
  ⟨hd.point, .succ ht hf hf₀ hd.tendsJet⟩

lemma succ_of_hasFDerivAt {g : Hy (E → E →L[ℝ] F)} {g₀ : E → E →L[ℝ] F}
    (ht : Near (𝓝 (f₀ x₀)) (f x))
    (hf : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt f (g y) y))
    (hf₀ : ∀ᶠ y in 𝓝 x₀, HasFDerivAt f₀ (g₀ y) y)
    (hd : NearJet n g g₀ x x₀) :
    NearJet (n + 1) f f₀ x x₀ :=
  ⟨hd.point, .succ_of_hasFDerivAt ht hf hf₀ hd.tendsJet⟩

variable [CompleteSpace E]

lemma inverse {g : Hy (F → E)} {g₀ : F → E}
    (hf : NearJet n f f₀ x x₀) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x₀).IsInvertible)
    (hg : Ev (∀ᶠ y in 𝓝 x, g (f y) = y))
    (hg₀ : ∀ᶠ y in 𝓝 x₀, g₀ (f₀ y) = y) :
    NearJet n g g₀ (f x) (f₀ x₀) :=
  ⟨hf.near, hf.tendsJet.inverse hn hf.point hd hg hg₀⟩

lemma pull {g : Hy (F → G)} {g₀ : F → G}
    (hf : NearJet n f f₀ x x₀) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x₀).IsInvertible)
    (h : NearJet n (fun y => g (f y)) (fun y => g₀ (f₀ y)) x x₀) :
    NearJet n g g₀ (f x) (f₀ x₀) :=
  ⟨hf.near, hf.tendsJet.pull hn hd h.tendsJet⟩

end NearJet
end Ultra

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
