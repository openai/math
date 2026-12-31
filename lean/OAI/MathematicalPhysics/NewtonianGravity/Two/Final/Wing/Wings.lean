module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Buffer
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Compactness
import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitEst
import OAI.MathematicalPhysics.NewtonianGravity.KickNC
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import OAI.MathematicalPhysics.NewtonianGravity.NC.At

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing
open Filter Set Metric Asymptotics
open scoped Topology ContDiff

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Fixed-patch Cᵏ convergence rate. -/
public structure Rate (k : ℕ) (w : ℕ → ℝ) (x : E) (f : ℕ → E → F) (p : E → F) : Prop where
  conv : CConv (k+1) atTop x f p
  err : CEst k atTop (fun _ => x) (fun _ => 1) (fun i => f i - p) w

variable {k : ℕ} {w : ℕ → ℝ} {x : E} {f : ℕ → E → F} {p : E → F}

namespace Rate

public section

lemma fixed (hp : ContDiffAt ℝ (k+1) p x) : Rate k w x (fun _ => p) p := by
  have fin : (k:ℕ∞ω)+1 ≠ ∞ := by rw [← Nat.cast_add_one]; simp
  refine ⟨cConv_fixed (hp.eventually fin), ?_⟩
  simp only [sub_self]
  exact CEst.zero (.of_forall fun _ => one_pos)

/-- Local rates throughout a compact give uniform rates around that compact. -/
lemma compact {K : Set E} (hK : IsCompact K) (h : ∀ x ∈ K, Rate k w x f p) :
    CEst k (OAI.MathematicalPhysics.NewtonianGravity.wide atTop (fun _ => K)) Prod.snd (fun _ => 1)
      (fun z => f z.1 - p) (fun z => w z.1) := by
  refine CEst.compact hK (σ := Prod.snd)
    ((tendsto_principal.mpr wide_mem).mono_right principal_le_nhdsSet) ?_
  intro x hx
  refine ((h x hx).err.reindex (wide_fst.mono_left inf_le_left)).move
    ((isLittleO_one_iff _).mpr ?_)
  rw [← sub_self x]
  exact (tendsto_iff_comap.mpr inf_le_right).sub_const x

lemma mono (h : Rate k w x f p) {w' : ℕ → ℝ} (hw : w =O[atTop] w') :
    Rate k w' x f p :=
  ⟨h.conv, h.err.mono hw⟩

lemma prod {g : ℕ → E → G} {q : E → G}
    (hf : Rate k w x f p) (hg : Rate k w x g q) :
    Rate k w x (fun i z => (f i z, g i z)) (fun z => (p z, q z)) :=
  ⟨hf.conv.prodMk hg.conv, hf.err.prodMk hg.err⟩

lemma unit (hw : Tendsto w atTop (𝓝 0)) :
    Rate k w x (fun i _ => w i) (fun _ => 0) := by
  refine ⟨cConv_const hw, ?_⟩
  simp only [show (fun _ : E => (0 : ℝ)) = 0 from rfl, sub_zero]
  exact CEst.const (.of_forall fun _ => one_pos) (isBigO_refl _ _)

lemma of_error (hw : Tendsto w atTop (𝓝 0)) (hp : ContDiffAt ℝ (k+1) p x)
    (h : CEst (k+1) atTop (fun _ => x) (fun _ => 1) (fun i => f i - p) w) :
    Rate k w x f p := by
  refine ⟨?_, h.of_le (Nat.le_succ _)⟩
  rw [← Nat.cast_add_one] at hp ⊢
  exact CEst.cConv_sub h hp hw

lemma comp [FiniteDimensional ℝ E] [CompleteSpace G]
    {g : ℕ → F → G} {q : F → G}
    (hf : Rate k w x f p) (hg : Rate k w (p x) g q)
    (hk : 1 ≤ k) (hw : Tendsto w atTop (𝓝 0)) :
    Rate k w x (fun i z => g i (f i z)) (fun z => q (p z)) := by
  refine ⟨hg.conv.comp hf.conv, ?_⟩
  have ho : w =o[atTop] (fun _ => (1 : ℝ)) := (isLittleO_one_iff _).mpr hw
  have hb := hg.conv.cEst (k := k+1) (by rw [Nat.cast_add_one])
  have hp := (((fixed hf.conv.contDiffAt).conv (w := w)).cEst
    (k := k) (le_self_add : (k:ℕ∞ω) ≤ k+1))
  have change₁ := CMov.comp_sub hb.mov hp.mov hf.err ho hk
  simp only [one_mul, div_one] at change₁
  have change₂ := hg.err.comp hp hk
  refine (change₁.add change₂).congr (.of_forall fun z => ?_)
  exact (sub_add_sub_cancel _ _ _).symm

/-- Implicit crossing with a rate. -/
lemma implicit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {res : ℕ → E × F → G} {lim : E × F → G} {y : E → F}
    (h : Rate k w (x, y x) res lim) (hk : 1 ≤ k) (hw : Tendsto w atTop (𝓝 0))
    (hy : ContDiffAt ℝ (k+1) y x) (hs : ∀ᶠ z in 𝓝 x, lim (z, y z) = 0)
    (hi : (fderiv ℝ (fun v => lim (x, v)) (y x)).IsInvertible) :
    ∃ Y : ℕ → E → F,
      CEst k atTop (fun _ => x) (fun _ => 1) (fun i => Y i - y) w ∧
      Tendsto (fun z => Y z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 (y x)) ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 x, res z.1 (z.2, Y z.1 z.2) = 0 := by
  have small : w =o[atTop] (fun _ => (1 : ℝ)) := (isLittleO_one_iff _).mpr hw
  have zero : (fun i => res i (x, y x)) =o[atTop] (fun _ => (1 : ℝ)) := by
    have t := h.conv.tendsto_center
    rw [hs.self_of_nhds] at t
    exact (isLittleO_one_iff _).mpr t
  have fiber := h.conv.comp (p := fun v => (x, v)) (x := y x)
    ((cConv_const tendsto_const_nhds).prodMk cConv_id)
  have td := (fiber.fderiv le_rfl).tendsto_center
  have hd := td.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  have inv := (((hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp td).isBigO_one ℝ)
  have hb := h.conv.cEst (k := k+1) (by rw [Nat.cast_add_one])
  have hi' : (fun i => (fderiv ℝ (fun v => res i (x, v)) (y x)).inverse)
      =O[atTop] (fun _ => (1:ℝ)/1) := by simp only [div_one]; exact inv
  have root := hb.implicit (by omega) (.of_forall fun _ => one_pos) zero hd hi'
  have graph : Rate k w x (fun _ z => (z, y z)) (fun z => (z, y z)) :=
    fixed (contDiffAt_id.prodMk hy)
  have err : CEst k atTop (fun _ => x) (fun _ => 1) (fun i z => res i (z, y z)) w := by
    refine (graph.comp h hk hw).err.congr ?_
    rw [near_const]
    filter_upwards [tendsto_snd.eventually hs] with z hz
    exact (sub_eq_self.mpr hz).symm

  have hg : (fun z : ℕ × E => y z.2 - y x) =o[near atTop (fun _ => x) (fun _ => 1)]
      (fun _ => (1 : ℝ)) := by
    rw [near_const, isLittleO_one_iff]
    simpa only [Function.comp_apply, sub_self] using (hy.continuousAt.tendsto.comp
      (tendsto_snd (f := atTop (α := ℕ)))).sub_const (y x)
  have he := hb.implicit_error (g := fun _ => y) hk (.of_forall fun _ => one_pos)
    zero hd hi' hg err small
  simp only [one_mul, div_one] at he
  have t := root.tendsto
  have solve := root.solves
  rw [near_const, near_const] at t
  rw [near_const] at solve
  exact ⟨(fun i a => rootNear (fun z => res i (a, z)) (y x)), he, t.snd.snd_nhds, solve⟩

end
end Rate

open NC

section Analytic

variable [Coord E] [Coord F] [Coord G]

/-- Analytic and NC on an ordinary seat patch, near a chosen center.
The field `lands` permits composition without estimates at varying centers. -/
public structure Ready (x : E) (y : F) (f : ℕ → E → F) : Prop where
  lands : Tendsto (fun z => f z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 y)
  est : AEst atTop (fun _ => x) (fun _ => 1) f (fun _ => 1)
  fast : ∃ s ∈ 𝓝 x, Fast (fun _ => s) f

namespace Ready

variable {y : F} {z : G}

public section

lemma ball (h : Ready x y f) : ∃ r > 0, Fast (fun _ => closedBall x r) f := by
  obtain ⟨s, hs, hf⟩ := h.fast
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp hs
  exact ⟨r, hr, hf.restrict (.of_forall fun _ => sub)⟩

lemma prod [CompleteSpace F] [CompleteSpace G] {g : ℕ → E → G}
    (hf : Ready x y f) (hg : Ready x z g) :
    Ready x (y, z) (fun i a => (f i a, g i a)) := by
  refine ⟨hf.lands.prodMk_nhds hg.lands, hf.est.prodMk hg.est, ?_⟩
  obtain ⟨s, hs, n, ff⟩ := hf.fast
  obtain ⟨t, ht, m, fg⟩ := hg.fast
  refine ⟨_, inter_mem hs ht, max n m, ?_⟩
  intro α Z i u hi pi hu hm
  exact (ff hi pi hu (hm.mono fun _ ha => ⟨(max_le_iff.mp ha.1).1, ha.2.1⟩)).pair
    (fg hi pi hu (hm.mono fun _ ha => ⟨(max_le_iff.mp ha.1).2, ha.2.2⟩))

lemma comp {g : ℕ → F → G}
    (hf : Ready x y f) (hg : Ready y z g) :
    Ready x z (fun i a => g i (f i a)) := by
  refine ⟨hg.lands.comp (tendsto_fst.prodMk hf.lands), AEst.comp ?_ hf.est, ?_⟩
  · apply hg.est.move
    have t := (hf.lands.comp (tendsto_id.prodMk tendsto_const_nhds)).sub_const y
    rw [sub_self] at t
    exact (isLittleO_one_iff _).mpr t
  · obtain ⟨s, hs, n, ff⟩ := hf.fast
    obtain ⟨t, ht, m, fg⟩ := hg.fast
    obtain ⟨a, ha, b, hb, h⟩ := eventually_prod_iff.mp (hf.lands.eventually ht)
    obtain ⟨k, hk⟩ := eventually_atTop.mp ha
    refine ⟨_, inter_mem hs hb, max n (max m k), ?_⟩
    intro α Z i u hi pi hu hm
    refine fg hi pi (ff hi pi hu (hm.mono fun _ ha => ⟨(max_le_iff.mp ha.1).1, ha.2.1⟩)) ?_
    filter_upwards [hm] with j hj
    obtain ⟨hm, hk'⟩ := max_le_iff.mp (max_le_iff.mp hj.1).2
    exact ⟨hm, h (hk _ hk') hj.2.2⟩

lemma fixed [CompleteSpace F] (hp : NCAt p x) : Ready x (p x) (fun _ => p) := by
  obtain ⟨s, hs, hf⟩ := hp.nc
  refine ⟨hp.analyticAt.continuousAt.tendsto.comp tendsto_snd,
    AEst.fixed hp.analyticAt tendsto_const_nhds, s, hs, 0, ?_⟩
  intro _ _ _ _ _ _ hu hm
  exact hf hu (hm.mono fun _ ha => ha.2)


end
end Ready
end Analytic

section Inverse

/-- Fixed-scale analytic inverse estimates given a solution. -/
private lemma analytic_solution [CompleteSpace E] [CompleteSpace F]
    (hf : AEst atTop (fun _ => x) (fun _ => 1) f 1)
    (hc : CConv 1 atTop x f p) (hi : (fderiv ℝ p x).IsInvertible)
    {z : G} {g : ℕ → G → F} {s : ℕ → G → E}
    (hg : AEst atTop (fun _ => z) (fun _ => 1) g 1)
    (hs : Tendsto (fun a => s a.1 a.2) (atTop ×ˢ 𝓝 z) (𝓝 x))
    (he : ∀ᶠ a in atTop ×ˢ 𝓝 z, f a.1 (s a.1 a.2) = g a.1 a.2) :
    AEst atTop (fun _ => z) (fun _ => 1) s 1 := by
  have tg : Tendsto (fun a => g a.1 a.2) (atTop ×ˢ 𝓝 z) (𝓝 (p x)) :=
    (hc.tendsto.comp (tendsto_fst.prodMk hs)).congr' he
  have err := tg.sub (hc.tendsto_center.comp tendsto_fst)
  rw [sub_self] at err
  have td := (hc.fderiv (k' := 0) (by simp)).tendsto_center
  have inv := (hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp td

  obtain ⟨C, hC⟩ := exists_gt ‖(fderiv ℝ p x).inverse‖
  have hC' := inv.norm.eventually (ge_mem_nhds hC)
  have hcp := (norm_nonneg _).trans_lt hC
  obtain ⟨one, r, hr, M, hM, hf⟩ := hf
  simp only [Pi.one_apply, mul_one, abs_one] at hf
  obtain ⟨δ, hδ, h₁, h₂⟩ : ∃ δ > 0, 4 * C * δ ≤ r ∧ 64 * M * C ^ 2 * δ ≤ r ^ 2 := by
    let δ := min (r / (4*C)) (r^2 / (64*M*C^2))
    exact ⟨δ, by unfold δ; positivity,
      (le_div_iff₀' (by positivity)).mp (min_le_left ..),
      (le_div_iff₀' (by positivity)).mp (min_le_right ..)⟩
  let inv i y := rootNear (fun a => f i a - y) x
  have h : ∀ᶠ i in atTop,
      ABound δ (fun y => inv i y - x) (f i x) (2*C*δ) ∧
      ∀ a ∈ ball x (4*C*δ), ∀ b ∈ ball (f i x) δ, f i a = b → a = inv i b := by
    filter_upwards [hf, hC', td.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)]
      with i hf hC hi
    have h := ABound.inverse hf hr hcp hi hC hδ h₁ h₂
    exact ⟨h.1, fun a ha b hb => (h.2 b hb).2 a ha⟩
  have hest : AEst atTop (fun i => f i x) (fun _ => 1) (fun i y => inv i y - x) 1 := by
    refine ⟨one, δ, hδ, 2*C*δ, by positivity, ?_⟩
    simp only [Pi.one_apply, mul_one, abs_one]
    exact h.mono fun i hi => hi.1

  have hmove : (fun i => g i z - f i x) =o[atTop] (fun _ => (1:ℝ)) :=
    (isLittleO_one_iff _).mpr (err.comp (tendsto_id.prodMk tendsto_const_nhds))
  refine (((hest.move hmove).comp hg).add (AEst.fixed (analyticAt_const (v := x))
    tendsto_const_nhds)).congr ?_
  rw [near_const]
  filter_upwards [tendsto_fst.eventually h, he,
    hs.eventually (ball_mem_nhds x (show 0 < 4*C*δ by positivity)),
    err.norm.eventually (gt_mem_nhds (show ‖(0 : F)‖ < δ by simpa only [norm_zero]))]
    with a ha he hs herr
  simp only [sub_add_cancel]
  exact ha.2 _ hs _ (mem_ball_iff_norm.mpr herr) he

variable {y : F} {res : ℕ → E × F → G} {lim : E × F → G}
variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

private lemma tri (h : DifferentiableAt ℝ lim (x, y))
    (hi : (fderiv ℝ (fun v => lim (x, v)) y).IsInvertible) :
    (fderiv ℝ (fun a => (a.1, lim a)) (x, y)).IsInvertible := by
  let D := fderiv ℝ lim (x, y)
  have hd : HasFDerivAt (fun v => lim (x, v)) (D.comp (.inr ..)) y :=
    h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  rw [hd.fderiv] at hi
  rw [(hasFDerivAt_fst.prodMk h.hasFDerivAt).fderiv]
  refine ⟨.ofBijective _ ?_ ?_, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u, v⟩ he
    obtain rfl : u = 0 := congrArg Prod.fst he
    exact Prod.ext rfl (hi.injective ((congrArg Prod.snd he).trans (map_zero _).symm))
  · apply LinearMap.range_eq_top.mpr
    rintro ⟨u, w⟩
    obtain ⟨v, hv⟩ := hi.surjective (w - D (u, 0))
    change D (0, v) = _ at hv
    refine ⟨(u, v), Prod.ext rfl ?_⟩
    change D (u, v) = w
    rw [show (u, v) = (0, v) + (u, 0) from Prod.ext (zero_add _).symm (add_zero _).symm]
    rw [map_add, hv, sub_add_cancel]

/-- Analyticity and NC for an implicit solution. -/
public lemma Ready.implicit [Coord E] [Coord F] [Coord G] {z : G}
    (hr : Ready (x, y) z res)
    (hc : CConv 2 atTop (x, y) res lim)
    (hi : (fderiv ℝ (fun v => lim (x, v)) y).IsInvertible)
    (hs : Tendsto (fun a => f a.1 a.2) (atTop ×ˢ 𝓝 x) (𝓝 y))
    (he : ∀ᶠ a in atTop ×ˢ 𝓝 x, res a.1 (a.2, f a.1 a.2) = 0) :
    Ready x y f := by
  refine ⟨hs, ?_, ?_⟩
  · suffices AEst atTop (fun _ => x) (fun _ => 1) (fun i u => (u, f i u)) 1 from this.snd
    refine analytic_solution
      ((AEst.fixed analyticAt_fst tendsto_const_nhds).prodMk hr.est)
      (cConv_id.fst.prodMk (hc.of_le (by decide)))
      (tri (hc.contDiffAt.differentiableAt (by decide)) hi)
      (AEst.fixed (analyticAt_id.prod (analyticAt_const (v := 0))) tendsto_const_nhds)
      (tendsto_snd.prodMk_nhds hs) ?_
    exact he.mono fun _ ha => Prod.ext rfl ha
  · obtain ⟨s, hns, n, fast⟩ := hr.fast
    obtain ⟨t, ht, A, hA, go⟩ := RunsROn.of_implicit_uniform' hns hc hi hs he
    obtain ⟨m, hm⟩ := eventually_atTop.mp hA
    refine ⟨t, ht, max n m, ?_⟩
    intro α C i u hi pi hu h
    have hop : RunsROn .nc C (fun j => res (i j)) (fun _ => s) := by
      intro β D p e v hv hv'
      refine fast (hi.lift e) (e.poly pi) hv ?_
      filter_upwards [e.tendsto.eventually h, hv'] with _ hh hv
      exact ⟨(max_le_iff.mp hh.1).1, hv⟩
    exact go (h.mono fun _ ha => hm _ (max_le_iff.mp ha.1).2) hop (.refl _) hu
      (h.mono fun _ ha => ha.2)

end Inverse
end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

/-!
## Continued columns

Two scales of convergence:

* root units, with accurate jets;
* unscaled plaques, with accuracy through the wide-width scale τ³.

On plaques for covered wide coordinates we additionally get analytic
bounds and NC. These estimates persist on continuations.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

open Filter Metric Set NC
open scoped Topology

variable {d : ℕ}
variable {P : Plant d} {C k N : ℕ}
variable {b : Bool} {l : Option (SyncBranch d)} {a : Atom d} {q : Loc d}

open Asymptotics

/-- Assumptions for the wing estimates. -/
public structure Data (P : Plant d) (k N C : ℕ) : Prop where
  valid : P.Valid k N C
  fast : P.Fast
  order : 2 ≤ k
  accuracy : 4 ≤ N

namespace Data

variable (h : Data P k N C)
include h

public lemma one : 1 ≤ k := (by decide : 1 ≤ 2).trans h.order

public lemma tau : Tendsto P.τ atTop (𝓝 0) := h.valid.tendsto_tau

public lemma three : Tendsto (fun i => P.τ i ^ 3) atTop (𝓝 0) := by
  simpa only [zero_pow (by decide : 3 ≠ 0)] using h.tau.pow 3

public lemma small : Tendsto (fun i => P.τ i ^ N) atTop (𝓝 0) := by
  have := h.accuracy
  simpa only [zero_pow (by omega : N ≠ 0)] using h.tau.pow N

public lemma to_three : (fun i => P.τ i ^ N) =O[atTop] (fun i => P.τ i ^ 3) := by
  refine isBigO_of_le _ fun i => ?_
  simp only [Real.norm_eq_abs, abs_of_pos (pow_pos (P.τ_pos i) _)]
  exact pow_le_pow_of_le_one (P.τ_pos i).le (P.τ_le_one i)
    ((by decide : 3 ≤ 4).trans h.accuracy)

/-- Plaque substitution with cubic rate. -/
public lemma plaque_units (q : Loc d) :
    Rate k (fun i => P.τ i ^ 3) q (units P) zeroY := by
  let F (s : ℝ × Loc d) := (s.2.1, s.1 • s.2.2.1, s.2.2.2)
  rw [show zeroY = fun z : Loc d => F (0, z) from funext fun z => by simp [zeroY, F]]
  exact ((Rate.unit h.three).prod (Rate.fixed contDiffAt_id)).comp
    (Rate.fixed (p := F) (contDiffAt_snd.fst.prodMk
      ((contDiffAt_fst.smul contDiffAt_snd.snd.fst).prodMk contDiffAt_snd.snd.snd)))
    h.one h.three

public lemma plaque {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Loc d → E} {f : ℕ → Loc d → E}
    (hg : Rate k (fun i => P.τ i ^ N) (zeroY q) f g) :
    Rate k (fun i => P.τ i ^ 3) q (fun i => f i ∘ units P i) (g ∘ zeroY) :=
  (h.plaque_units q).comp (hg.mono h.to_three) h.one h.three

private lemma column_rate (b mask : Bool) (hp : q.1 ∈ P.patch) :
    Rate k (fun i => P.τ i ^ N) q (co P b mask) (P.limit b) := by
  refine Rate.of_error h.small ?_ ?_
  · -- smoothness from the displacement bound
    rw [← Nat.cast_add_one]
    exact (((eventually_principal.mp (h.valid.bound b).jet.contDiffAt q ⟨hp, trivial⟩).add
      contDiffAt_snd).congr_of_eventuallyEq (.of_forall fun _ => (sub_add_cancel ..).symm))
  · exact (extension h.valid b mask).rate.reindex (a := fun i => (i, q))
      (tendsto_wide.mpr ⟨tendsto_top, .of_forall fun _ => ⟨hp, trivial⟩⟩)

/-- Convergence in root units including off actual bands of coverage. -/
public lemma point_rate (b mask : Bool) (hq : q ∈ P.patch ×ˢ P.box) :
    Rate k (fun i => P.τ i ^ N) q (point P b mask) (Match.root P b) := by
  have hp := root_reg h.valid b (x := (q.1, P.limit b q))
    ⟨hq.1, inside_of_close h.valid (f := P.limit b) (x := q) (h.valid.close b) hq⟩
  exact ((Rate.fixed contDiffAt_fst).prod (h.column_rate b mask hq.1)).comp
    (Rate.fixed hp.analytic_eval.contDiffAt) h.one h.small

/-- Convergence at bounded wides, to the plaque with zero wide argument,
in particular for derivatives in X and parameters. Estimates are local
around any fixed point, so apply uniformly on compacts (see `Rate.compact`). -/
public lemma plaque_point (b mask : Bool) (hp : q.1 ∈ P.patch) (hx : ‖q.2.2‖ ≤ P.R) :
    Rate k (fun i => P.τ i ^ 3) q (fun i => point P b mask i ∘ units P i)
      (Match.root P b ∘ zeroY) :=
  h.plaque (h.point_rate b mask ⟨hp, mem_closedBall_zero_iff.mpr
    (max_le (norm_zero.le.trans ((norm_nonneg _).trans hx)) hx)⟩)

private lemma column_analytic (hq : Seat P b l q) :
    AEst atTop (fun _ => q) (fun _ => 1) (fun i => co P b l.isSome i ∘ units P i) 1 := by
  have hb := hq.on_band h.tau
  suffices AEst atTop (fun _ => q) (fun _ => 1)
      (fun i z => ((column P b l i).map b).f (seat P l i z)) 1 by
    refine this.congr ?_
    rw [near_const]
    filter_upwards [hb] with z hz
    exact congrArg Prod.snd (eval_column h.valid hq.leg hz).symm
  have hc : ∀ᶠ i in atTop, band P l i q :=
    (tendsto_id.prodMk tendsto_const_nhds).eventually hb
  cases l with
  | none =>
    exact (h.valid.analytic b).reindex (a := fun i => (i, q))
      (tendsto_wide.mpr ⟨tendsto_top, hc.mono fun _ hi => ⟨hi.1, hi.2.1⟩⟩)
  | some t =>
    exact (h.valid.analyticLeg b t (hq.leg t rfl)).reindex (a := fun i => (i, q))
      (tendsto_wide.mpr ⟨tendsto_top, hc.mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2 _ rfl⟩⟩)

end Data

public lemma runs_tau (P : Plant d) {α : Type} {D : Ctx α} {i : α → ℕ}
    (hi : Runs .nc D i) (pi : D.Poly i) :
    RunsR .nc D (fun j => P.τ (i j)) := by
  simp only [Stage.τ, Stage.M, ← inv_pow]
  apply RunsR.pow_nat _ hi pi
  nc

public lemma zero_box (hp : q.1 ∈ P.patch) (hn : ‖q.2.2‖ ≤ P.R) :
    zeroY q ∈ P.patch ×ˢ P.box :=
  ⟨hp, mem_closedBall_zero_iff.mpr (max_le ((norm_zero).le.trans ((norm_nonneg _).trans hn)) hn)⟩

public lemma Seat.zero_box (hq : Seat P b l q) : zeroY q ∈ P.patch ×ˢ P.box :=
  Wing.zero_box (interior_subset hq.params) hq.narrow.le

namespace Data
variable (h : Data P k N C)
include h

private lemma column_ready (hq : Seat P b l q) :
    Ready q (P.limit b (zeroY q)) (fun i => co P b l.isSome i ∘ units P i) := by
  refine ⟨(h.plaque (h.column_rate b _ hq.zero_box.1)).conv.tendsto, h.column_analytic hq, ?_⟩
  refine ⟨Prod.fst ⁻¹' P.patch, continuous_fst.continuousAt (mem_interior_iff_mem_nhds.mp hq.params),
    0, ?_⟩
  have hc : DepthNC (co P b l.isSome) (P.patch ×ˢ univ) := by
    cases l
    · exact h.fast.co b
    · exact h.fast.coLeg b
  intro α D i x hi pi hx hm
  have ht := runs_tau P hi pi
  have hu : RunsR .nc D (fun j => units P (i j) (x j)) := by
    unfold units
    nc
  exact hc hi pi hu (hm.mono fun _ hj => ⟨hj.2, trivial⟩)

/-- Analytic continuation on the actual plaque, and NC. -/
public lemma here_ready (hq : Seat P b l q) :
    Ready q (Match.root P b (zeroY q)) (here P b l) := by
  have hp : (P.seat b 0).push.NCAt (q.1, P.limit b (zeroY q)) :=
    root_nc h.valid h.fast b
      ⟨hq.params, inside_of_close h.valid (x := zeroY q) (f := P.limit b)
        (h.valid.close b) hq.zero_box⟩
  exact ((Ready.fixed NCAt.id.fst).prod (h.column_ready hq)).comp (Ready.fixed hp.eval_nc)

/-- Persistence of rates on continuations. -/
public lemma extended_rate (hq : Patch P b l a q) :
    Rate k (fun i => P.τ i ^ N) (zeroY q) (extended P b l a) (last P b a) :=
  (h.point_rate _ _ hq.toSeat.zero_box).comp
    (Rate.fixed hq.nc.eval_nc.analyticAt.contDiffAt) h.one h.small

public lemma extended_ready (hq : Patch P b l a q) :
    Ready q (last P b a (zeroY q)) (fun i => extended P b l a i ∘ units P i) :=
  (h.here_ready hq.toSeat).comp (Ready.fixed hq.nc.eval_nc)

public lemma compared {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Coord E] [CompleteSpace E]
    {g : Loc d → E} {f : ℕ → Loc d → E}
    (hr : Rate k (fun i => P.τ i ^ N) (zeroY q) f g)
    (hs : Ready q (g (zeroY q)) (fun i => f i ∘ units P i)) :
    Compared P k N q g f :=
  ⟨hr.conv.contDiffAt, hr.err, (h.plaque hr).err, hs.est, hs.ball⟩

public lemma estimates {D : ℕ} (hD : travelCost C ≤ D) : Estimates P k N D where
  toGlobal := global_estimates h.valid h.fast D
    ((show cost C ≤ travelCost C by unfold travelCost; omega).trans hD)
  continuation hq := continues h.valid h.fast hq (h.here_ready hq.toSeat).lands
    (h.compared (h.extended_rate hq) (h.extended_ready hq)) hD
  compactReturn he := compact_return h.valid h.fast he (h.here_ready he.send.toSeat).lands hD

end Data

/-! ### Power calculus for longitude -/

section Power
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]
  {s : ℕ → Set E} {t : ℕ → Set F} {D : ℕ}

private lemma Power.comp {f : ℕ → E → F} {g : ℕ → F → G}
    (hf : Power P C s f) (hg : Power P D t g)
    (hs : ∀ᶠ i in atTop, MapsTo (f i) (s i) (t i)) :
    Power P (C+C+D) s (fun i => g i ∘ f i) := by
  constructor
  · apply bounded (C := D) _ le_rfl (by omega)
    refine (hg.est.reindex (a := fun z => (z.1, f z.1 z.2)) (tendsto_wide.mpr
      ⟨wide_fst, eventually_wide.mpr hs⟩)).comp_mov
        (x := Prod.snd) (f := fun z : ℕ × E => f z.1) ?_
    have h : (fun z : ℕ × E => P.τ z.1 ^ (C+C+D)) =O[OAI.MathematicalPhysics.NewtonianGravity.wide
      atTop s]
        (fun z => P.τ z.1 ^ C) := by
      refine isBigO_of_le _ fun z => ?_
      simp only [Real.norm_eq_abs, abs_of_pos (pow_pos (P.τ_pos _) _)]
      exact cost_le P _ (by omega)
    have hv := hf.est.mov.variation (.of_forall fun z => pow_pos (P.τ_pos _) _) h
    simpa only [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_pos (P.τ_pos _) _).ne', one_mul,
      mul_div_cancel_left₀ _ (pow_pos (P.τ_pos _) _).ne'] using hv
  · obtain ⟨m, hf⟩ := hf.fast
    obtain ⟨n, hg⟩ := hg.fast
    obtain ⟨k, hk⟩ := eventually_atTop.mp hs
    refine ⟨max m (max n k), ?_⟩
    intro α Z i x hi pi hx hm
    refine hg hi pi (hf hi pi hx (hm.mono fun _ ha => ⟨(max_le_iff.mp ha.1).1, ha.2⟩)) ?_
    filter_upwards [hm] with j hj
    obtain ⟨hn, hk'⟩ := max_le_iff.mp (max_le_iff.mp hj.1).2
    exact ⟨hn, hk _ hk' hj.2⟩

private lemma Power.raise {f : ℕ → E → F} (hf : Power P C s f) (h : C ≤ D) : Power P D s f :=
  hf.restrict (.of_forall fun _ => Subset.rfl) h

private lemma Power.fst {f : ℕ → E → F × G} (hf : Power P C s f) :
    Power P C s (fun i x => (f i x).1) := by
  obtain ⟨n, h⟩ := hf.fast
  refine ⟨hf.est.fst, n, ?_⟩
  intro _ _ _ _ hi pi hx hm
  exact (h hi pi hx hm).fst

private lemma Power.snd {f : ℕ → E → F × G} (hf : Power P C s f) :
    Power P C s (fun i x => (f i x).2) := by
  obtain ⟨n, h⟩ := hf.fast
  refine ⟨hf.est.snd, n, ?_⟩
  intro _ _ _ _ hi pi hx hm
  exact (h hi pi hx hm).snd

private lemma Power.add {f g : ℕ → E → F} (hf : Power P C s f) (hg : Power P C s g) :
    Power P C s (fun i x => f i x + g i x) := by
  obtain ⟨m, h⟩ := hf.fast
  obtain ⟨n, k⟩ := hg.fast
  refine ⟨hf.est.add hg.est, max m n, ?_⟩
  intro α Z i x hi pi hx hm
  exact (h hi pi hx (hm.mono fun _ ha => ⟨(max_le_iff.mp ha.1).1, ha.2⟩)).add
    (k hi pi hx (hm.mono fun _ ha => ⟨(max_le_iff.mp ha.1).2, ha.2⟩))

private lemma Power.fixed [CompleteSpace F] (P : Plant d) {K : Set E} {f : E → F}
    (hK : IsCompact K) (hf : ∀ x ∈ K, NCAt f x) :
    Power P 0 (fun _ => K) (fun _ => f) := by
  constructor
  · simp only [pow_zero, inv_one]
    exact AEst.fixed_compact hK (fun x hx => (hf x hx).analyticAt)
      ((tendsto_principal.mpr wide_mem).mono_right principal_le_nhdsSet)
  · refine ⟨0, ?_⟩
    intro _ _ _ _ _ _ hx hm
    exact NCAt.runsR_compact hK hf hx ((tendsto_principal.mpr
      (hm.mono fun _ ha => ha.2)).mono_right principal_le_nhdsSet)

private lemma Power.pair_tau [CompleteSpace E] (P : Plant d) {K : Set E}
    (hK : IsCompact K) :
    Power P 0 (fun _ => K) (fun i x => (P.τ i, x)) := by
  constructor
  · simp only [pow_zero, inv_one]
    refine (AEst.const (.of_forall fun _ => one_pos)
      (isBigO_of_le _ fun z => ?_)).prodMk
      (AEst.fixed_compact hK (fun _ _ => analyticAt_id)
        ((tendsto_principal.mpr wide_mem).mono_right principal_le_nhdsSet))
    simpa only [Real.norm_eq_abs, abs_of_pos (P.τ_pos z.1), abs_one] using P.τ_le_one z.1
  · refine ⟨0, ?_⟩
    intro _ _ _ _ hi pi hx _
    exact (runs_tau P hi pi).pair hx

end Power

private lemma power_seat (h : Data P k N C) (hl : l ∈ choices P b) {K : Set (Loc d)}
    (hK : IsCompact K) :
    Power P 0 (fun _ => K) (seat P l) := by
  let g (z : ℝ × Loc d) :=
    let y := (z.2.2.1, z.1 • z.2.2.2)
    (z.2.1, l.elim y (fun t => t.word.act y))
  have fam : SyncReq.Family (P.legs b) := by
    cases b
    · exact h.valid.req.send
    · exact h.valid.req.recv
  have fixed : Power P 0 (fun _ => Icc 0 1 ×ˢ K) (fun _ => g) := by
    refine Power.fixed P (isCompact_Icc.prod hK) fun z _ => NCAt.id.snd.fst.pair ?_
    have hy : NCAt (fun z : ℝ × Loc d => (z.2.2.1, z.1 • z.2.2.2)) z :=
      NCAt.id.snd.snd.fst.pair (NCAt.id.fst.smul NCAt.id.snd.snd.snd)
    cases l with
    | none => exact hy
    | some t => exact hy.word_act (fam.valid _ (hl t rfl)).dyadic
  exact (Power.pair_tau P hK).comp fixed
    (.of_forall fun i _ hx => ⟨⟨(P.τ_pos i).le, P.τ_le_one i⟩, hx⟩)

variable {A : Access d}

private lemma power_longitude {s : ℕ → Set (Loc d)} {J : Set (Loc d)}
    (hp : Power P C s (read (further P A.recv l A.atom) A.recv))
    (hJ : IsCompact J) (hj : J ⊆ A.chart.source)
    (hs : ∀ᶠ i in atTop, MapsTo (((further P A.recv l A.atom i).map A.recv).eval) (s i) J) :
    Power P (C+C) s (A.longitude P l) := by
  let f := read (further P A.recv l A.atom) A.recv
  have eq : A.longitude P l = fun i x => (f i x).2.2 + A.chart.yaw (f i x).1 := by
    funext i x
    simp only [f, read, further_finish]
    rfl
  rw [eq]
  exact (hp.snd.snd.raise (by omega : C ≤ C+C)).add
    (hp.fst.comp (Power.fixed P hJ fun _ hx => A.chart.nc_yaw (hj hx)) hs)

/-- Use an exponent accommodating travel+longitude power costs, and the
quadratic seat buffer. -/
@[expose] public def exponent (C : ℕ) := travelCost C + travelCost C + 2

private lemma access_patch (h : Data P k N C) (ha : A.Valid P)
    (hl : l ∈ choices P A.recv) {u : Rn d} (hw : wide P l u) :
    Patch P A.recv l A.atom (P.p, u, A.X) := by
  refine ⟨⟨hl, h.valid.center, ha.narrow, hw⟩, ha.legit, ?_, ?_⟩
  · rw [ha.dst, ha.src]; cases A.recv <;> rfl
  · cases A with
    | mk b =>
      cases b <;> exact ha.core

private lemma longitude_patch (h : Data P k N C)
    (hq : Patch P A.recv l A.atom q)
    (hx : last P A.recv A.atom (zeroY q) ∈ A.chart.source) :
    ∃ r > 0,
      Power P (exponent C) (fun i => seat P l i '' closedBall q r) (A.longitude P l) ∧
      ∃ J, IsCompact J ∧ J ⊆ A.chart.source ∧ ∀ᶠ i in atTop, ∀ z ∈ closedBall q r,
        extended P A.recv l A.atom i (units P i z) ∈ J := by
  obtain ⟨J, hJ, hj, sub⟩ := exists_compact_subset A.chart.open_source hx
  rw [mem_interior_iff_mem_nhds] at hj
  obtain ⟨r, hr, travel, -, eq⟩ := ((h.estimates le_rfl).continuation hq).travel
  obtain ⟨s, hs, lands⟩ := closed_patch
    (p := fun i z => extended P A.recv l A.atom i (units P i z) ∈ J)
    ((h.extended_ready hq).lands.eventually hj)
  have sr : closedBall q (min r s) ⊆ closedBall q r :=
    closedBall_subset_closedBall (min_le_left ..)
  have ss : closedBall q (min r s) ⊆ closedBall q s :=
    closedBall_subset_closedBall (min_le_right ..)
  refine ⟨_, lt_min hr hs, Power.raise ?_ (Nat.le_add_right _ 2),
    J, hJ, sub, lands.mono fun _ hi z hz => hi z (ss hz)⟩
  refine power_longitude (travel.read.restrict ?_ le_rfl) hJ sub ?_
  · exact .of_forall fun i => (image_mono sr).trans
      (self_subset_thickening (pow_pos (P.τ_pos i) _) _)
  · filter_upwards [lands, eq] with i hl he
    rintro _ ⟨z, hz, rfl⟩
    rw [(he z (sr hz)).2]
    exact hl z (ss hz)

public theorem Data.hyper (h : Data P k N C) : Hyperbolic P k N (exponent C) := by
  intro A ha l hl u hw
  let q := (P.p, u, A.X)
  have hq := access_patch h ha hl hw
  have hx : last P A.recv A.atom (zeroY q) ∈ A.chart.source := ha.mem
  refine ⟨hq, ?_, ?_⟩
  · have hn := A.chart.nc_label hx
    exact h.compared
      ((h.extended_rate hq).comp (Rate.fixed hn.analyticAt.contDiffAt) h.one h.small)
      ((h.extended_ready hq).comp (Ready.fixed hn))
  · obtain ⟨r, hr, hp, J, hJ, hj, hland⟩ := longitude_patch h hq hx
    obtain ⟨s, hs, hbuf⟩ := closed_patch
      (p := fun i z => ball (seat P l i z) (P.τ i ^ 2) ⊆ seat P l i '' closedBall q r)
      (seat_buffer h.tau l hr q)
    have sr : closedBall q (min r s) ⊆ closedBall q r :=
      closedBall_subset_closedBall (min_le_left ..)
    refine ⟨_, lt_min hr hs, hp.restrict ?_ le_rfl, ?_, J, hJ, hj,
      hland.mono fun _ hi z hz => hi z (sr hz)⟩
    · filter_upwards [hbuf] with i hb x hx
      obtain ⟨_, ⟨z, hz, rfl⟩, hx⟩ := mem_thickening_iff.mp hx
      exact hb z (closedBall_subset_closedBall (min_le_right ..) hz)
        (hx.trans_le (cost_le P i (Nat.le_add_left ..)))
    · simpa only [zero_add] using
        (power_seat h hl (isCompact_closedBall q (min r s))).comp hp
          (.of_forall fun _ _ hz => ⟨_, sr hz, rfl⟩)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

/-!
## Detector drawings

This part finishes the Wing theorem by constructing the drawings for
detector joins.

First solve the match using extended columns in root units. This gives
drawings at the requested rate, not tied to individual placements of
bands. The high accuracy of the extended columns is useful even though
they need not be analytic in general.

On return to unscaled coordinates, on an actual pair of bands, the equation
still has fixed margins, is analytic and evaluable in NC. So the same
drawing gives actual calls; the fixed-scale analytic and NC implicit
function lemmas apply there.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

open Filter Metric Set NC
open scoped Topology

open Detect

variable {d k N C : ℕ} {P : Plant d}
variable {p : Param} {x u : PC d} {J : Join d} {a : Atom d} {L : Legs d}

private def gap (a : Atom d) (pair : Loc d × Loc d) : PC d :=
  (a.map.eval pair.1).2 - pair.2.2

private def finite_gap (P : Plant d) (a : Atom d) (m : Bool → Bool) (i : ℕ)
    (w : Loc d × PC d) : PC d :=
  gap a (point P false (m false) i (endpoint false w.1 w.2),
    point P true (m true) i (endpoint true w.1 w.2))

private lemma endpoint_nc (b) (w : Loc d × PC d) :
    NCAt (fun z : Loc d × PC d => endpoint b z.1 z.2) w := by
  cases b
  · exact NCAt.id.fst.fst.pair (NCAt.id.fst.snd.fst.pair NCAt.id.snd.fst)
  · exact NCAt.id.fst.fst.pair (NCAt.id.fst.snd.snd.pair NCAt.id.snd.snd)

section Crossing
variable (hx : Crossing P a (p, 0) x)
include hx

private lemma gap_nc :
    NCAt (gap a)
      (Match.root P false (endpoint false (p, 0) x), Match.root P true (endpoint true (p, 0) x)) :=
  ((hx.legit.nc _ (interior_subset hx.core)).eval_nc.comp
    (f := Prod.fst) (x := (_, Match.root P true (endpoint true (p, 0) x)))
    NCAt.id.fst).snd.sub NCAt.id.snd.snd

private lemma narrow (b) : ‖side b x‖ < P.R := by
  cases b
  · exact (norm_fst_le x).trans_lt hx.narrow
  · exact (norm_snd_le x).trans_lt hx.narrow

private lemma endpoint_box (b) : endpoint b (p, 0) x ∈ P.patch ×ˢ P.box := by
  have h := zero_box (q := endpoint b (p, 0) x) (interior_subset hx.params) (narrow hx b).le
  cases b <;> exact h

private lemma gap_rate (h : Data P k N C) (m : Bool → Bool) :
    Rate k (fun i => P.τ i ^ N) ((p, 0), x) (finite_gap P a m)
      (fun z => residual P a z.1 z.2) := by
  have hr b := (Rate.fixed (endpoint_nc b ((p, 0), x)).analyticAt.contDiffAt).comp
    (h.point_rate b (m b) (endpoint_box hx b)) h.one h.small
  exact ((hr false).prod (hr true)).comp
    (Rate.fixed (gap_nc hx).analyticAt.contDiffAt) h.one h.small

private lemma seats (hf : Fits P L u) (b) : Seat P b (L b) (endpoint b (p, u) x) :=
  ⟨hf.legs b, hx.params, narrow hx b, hf.wide b⟩

private lemma exchange (hf : Fits P L u) : Exchange P L a (fun b => endpoint b (p, u) x) :=
  ⟨⟨seats hx hf false, hx.legit, hx.src, hx.core⟩, seats hx hf true, hx.dst,
   Prod.ext rfl (sub_eq_zero.mp hx.solve)⟩

end Crossing

/-- Substitute level wides (both sides). -/
private def shrink (P : Plant d) (i : ℕ) (z : Loc d) : Loc d :=
  (z.1, P.τ i ^ 3 • z.2)

private lemma cConv_shrink (h : Data P k N C) :
    CConv 2 atTop (p, u) (shrink P) (fun z => (z.1, 0)) := by
  have hc : CConv 2 atTop (p, u) (shrink P) (fun z => (z.1, (0 : ℝ) • z.2)) :=
    cConv_id.fst.prodMk ((cConv_const h.three).smul cConv_id.snd)
  simpa only [zero_smul] using hc

/-- Clause of the drawing construction for each mask. -/
private structure RootSolution (P : Plant d) (k N : ℕ) (J : Join d) (p : Param)
    (m : Bool → Bool) (Y : ℕ → Loc d → PC d) : Prop where
  rate : CEst k atTop (fun _ => (p, 0)) 1 (fun i => Y i - J.X) (fun i => P.τ i ^ N)
  lands : Tendsto (fun w => Y w.1 w.2) (atTop ×ˢ 𝓝 (p, 0)) (𝓝 (J.X (p, 0)))
  solves : ∀ᶠ w in atTop ×ˢ 𝓝 (p, 0), finite_gap P J.atom m w.1 (w.2, Y w.1 w.2) = 0

private lemma solve (h : Data P k N C) (hj : J.At P k p) (m : Bool → Bool) :
    ∃ Y, RootSolution P k N J p m Y := by
  have hx := hj.graph.self_of_nhds.1
  obtain ⟨Y, rate, lands, solves⟩ := (gap_rate hx h m).implicit h.one h.small hj.cd
    (hj.graph.mono fun _ hz => hz.1.solve) hx.transverse
  exact ⟨Y, rate, lands, solves⟩

/-- Unscaled placements. -/
private def placement (P : Plant d) (Z : Draw d) (L : Legs d) (i : ℕ) (z : Loc d) (b : Bool) :=
  endpoint b z (Z.read P L i z)

variable {Z : Draw d}

private lemma on_bands (h : Data P k N C)
    (hx : Crossing P J.atom (p, 0) (J.X (p, 0))) (hf : Fits P L u)
    (hy : RootSolution P k N J p (mask L) (Z.X (mask L))) :
    Ready (p, u) (J.X (p, 0)) (Z.read P L) ∧
    ∀ᶠ w in atTop ×ˢ 𝓝 (p, u), meets P L J.atom w.1 (placement P Z L w.1 w.2) := by
  let f i (w : Loc d × PC d) := finite_gap P J.atom (mask L) i (shrink P i w.1, w.2)
  have sh := cConv_shrink (p := p) (u := u) h
  have t := tendsto_fst.prodMk sh.tendsto
  have lands := hy.lands.comp t
  have solves : ∀ᶠ w in atTop ×ˢ 𝓝 (p, u), f w.1 (w.2, Z.read P L w.1 w.2) = 0 :=
    t.eventually hy.solves
  constructor
  · let x := J.X (p, 0)
    have hc : CConv 2 atTop ((p, u), x) f
        (fun w => residual P J.atom (w.1.1, 0) w.2) := by
      have hk : (2 : WithTop ℕ∞) ≤ k + 1 := by
        exact_mod_cast h.order.trans (Nat.le_succ k)
      exact (((cConv_id (x := ((p, u), x))).fst.post sh).prodMk cConv_id.snd).post
        ((gap_rate hx h (mask L)).conv.of_le hk)
    have hr b := (Ready.fixed (endpoint_nc b ((p, u), x))).comp
      (h.here_ready (seats hx hf b))
    have r : Ready ((p, u), x) (residual P J.atom (p, 0) x) f :=
      ((hr false).prod (hr true)).comp (Ready.fixed (gap_nc hx))
    exact r.implicit hc hx.transverse lands solves
  · filter_upwards [solves] with w hw
    exact Prod.ext rfl (sub_eq_zero.mp hw)

variable {D : ℕ}

private lemma joint_reg (g : Global P D) (hx : Crossing P a (p, 0) x) (hf : Fits P L u)
    {i : ℕ} {z : Loc d} (hz : z ∈ both P L a i) :
    (join P L a i).go.Reg (P.gauge i) (P.gauge i) z := by
  have safe := (g.joint L hf.legs a hx.legit hx.src hx.dst).safe
  have hit := eventually_top.mp (eventually_wide.mp safe.hit) i z hz
  have r : ((join P L a i).map false).Reg
      ((join P L a i).start false).prim ((join P L a i).start true).prim z := hit.reg_map
  rw [join_start, join_start] at r
  exact r

private lemma actual (h : Data P k N C) (he : Estimates P k N D)
    (hx : Crossing P J.atom (p, 0) (J.X (p, 0))) (hf : Fits P L u)
    (hy : RootSolution P k N J p (mask L) (Z.X (mask L))) :
    (∀ᶠ w in atTop ×ˢ 𝓝 (p, u),
      (call P J L w.1).Reg (P.gauge w.1) (P.gauge w.1) (Z.place P L false w.1 w.2) ∧
      (call P J L w.1).eval (Z.place P L false w.1 w.2) = Z.place P L true w.1 w.2) ∧
    AEst atTop (fun _ => (p, u)) 1 (Z.read P L) 1 ∧
    ∃ s > 0, Fast (fun _ => closedBall (p, u) s) (Z.read P L) ∧
      ∀ b, Travel P D (join P L J.atom) b
        (fun i => Z.place P L b i '' closedBall (p, u) s) := by
  let q b := endpoint b (p, u) (J.X (p, 0))
  obtain ⟨ready, matchup⟩ := on_bands h hx hf hy
  have t : Tendsto (fun w => placement P Z L w.1 w.2) (atTop ×ˢ 𝓝 (p, u)) (𝓝 q) :=
    tendsto_pi_nhds.mpr fun b =>
      (endpoint_nc b _).analyticAt.continuousAt.tendsto.comp (tendsto_snd.prodMk_nhds ready.lands)
  obtain ⟨r, hr, travel, eq⟩ := he.compactReturn (exchange hx hf)
  have close := t.eventually (closedBall_mem_nhds q hr)
  refine ⟨?_, ready.est, ?_⟩
  · filter_upwards [close, matchup, tendsto_fst.eventually eq] with w hc hm heq
    obtain ⟨hb, heq⟩ := heq _ hc hm
    exact ⟨joint_reg he.toGlobal hx hf hb, heq⟩
  · obtain ⟨s, hs, hs'⟩ := closed_patch
      (p := fun i z => placement P Z L i z ∈ closedBall q r ∧ meets P L J.atom i (placement P Z L i z))
      (close.and matchup)
    obtain ⟨v, hv, fast⟩ := ready.ball
    refine ⟨_, lt_min hs hv, fast.restrict (.of_forall fun _ =>
      closedBall_subset_closedBall (min_le_right ..)), fun b => (travel b).restrict ?_ le_rfl⟩
    filter_upwards [hs'] with i hi
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hi z (closedBall_subset_closedBall (min_le_left ..) hz), rfl⟩

public theorem Data.wings (h : Data P k N C) : P.Wings k N (exponent C) := by
  have he := h.estimates (D := exponent C) (by unfold exponent; omega)
  refine ⟨he, h.hyper, ?_⟩
  intro J p hj
  choose Y hy using solve h hj
  let Z : Draw d := ⟨Y⟩
  have hx := hj.graph.self_of_nhds.1
  exact ⟨Z, ⟨fun m => (hy m).rate,
    fun _ _ hf => (actual (Z := Z) h he hx hf (hy _)).1⟩,
    fun _ _ hf => (actual (Z := Z) h he hx hf (hy _)).2⟩

public theorem contract : Contract := by
  intro C
  refine ⟨exponent C, by unfold exponent; omega, ?_⟩
  intro d _ P k N hk hN hv hf
  exact Data.wings ⟨hv, hf, hk, hN⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Wing

end
