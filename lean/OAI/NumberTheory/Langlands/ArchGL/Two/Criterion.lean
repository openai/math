module

public import OAI.NumberTheory.Langlands.ArchGL.Two.Profile
public import OAI.NumberTheory.Langlands.Arch.PrincipalWh.Principal
public import OAI.NumberTheory.Langlands.HilbRep.Paired
import OAI.NumberTheory.Langlands.ArchGL.Diff.Transform
import OAI.NumberTheory.Langlands.Arch.Scale
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Whittaker-nonvanishing criterion for intertwiners

An intertwiner to a principal series in rank two whose image has nonnilpotent
upper-unipotent difference composes nontrivially with every nonzero Whittaker
functional. For otherwise Fourier integrals of evaluations (high finite
differences on the open cell) would vanish against every nontrivial character.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Two

open _root_.MeasureTheory Filter Topology
open scoped InnerProductSpace

open Arch

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Iterated upper unipotent finite difference. -/
def diff (π : HilbRep (MGL 2 K)) (x : K) (u : π.Smooth) : ℕ → π.Smooth
  | 0 => u
  | n+1 => π.sρ (upper x) (diff π x u n) - diff π x u n

variable {π σ : HilbRep (MGL 2 K)}

/-- Nonnilpotent finite difference on the image. -/
def Active (T : π.Smooth →L[ℂ] σ.Smooth) : Prop :=
  ∃ x, ∀ n, ∃ u, diff σ x (T u) n ≠ 0

lemma diff_sρ (π : HilbRep (MGL 2 K)) (x : K) (u) (n : ℕ) :
    diff π x (π.sρ (upper x) u) n = π.sρ (upper x) (diff π x u n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [diff, diff, map_sub, ih]

lemma Active.transpose {T : π.Smooth →L[ℂ] σ.Smooth} (h : Active T)
    {π' σ' : HilbRep (MGL 2 K)}
    (hd : DenseRange σ'.sVal)
    {p : σ ≃ₗᵢ[ℂ] σ'} (hp : σ.Paired σ' p) (q : π ≃ₗᵢ[ℂ] π')
    (S : σ'.Smooth →L[ℂ] π'.Smooth)
    (hs : ∀ g v, S (σ'.sρ g v) = π'.sρ g (S v))
    (hS : ∀ u v, ⟪p (T u).val, v.val⟫_ℂ = ⟪q u.val, (S v).val⟫_ℂ) :
    Active S := by
  obtain ⟨x,hx⟩ := h
  have eq u v n : ⟪p (diff σ x (T u) n).val, v.val⟫_ℂ =
      ⟪q u.val, (diff π' (-x) (S v) n).val⟫_ℂ := by
    induction n generalizing v with
    | zero => exact hS u v
    | succ n ih =>
      rw [diff, diff]
      simp
      have e : (upper x)⁻¹ = upper (-x) := inv_eq_of_mul_eq_one_right (by rw [← upper_add]; simp)
      rw [inner_sub_left, inner_sub_right, ih v, hp.inner_left, e]
      congr 1
      simpa [hs, diff_sρ] using ih (σ'.sρ (upper (-x)) v)
  refine ⟨-x, fun n => ?_⟩
  by_contra! H
  obtain ⟨u,hu⟩ := hx n
  apply hu
  refine HilbRep.Smooth.ext (p.injective (ext_inner_right ℂ fun v => ?_))
  refine hd.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  simpa [H] using eq u v n

variable {χ : Fin 2 → LocalChar K}

lemma active_of_grid {T : π.Smooth →L[ℂ] (principal χ).Smooth} (u)
    (h : ∀ n : ℕ, ev χ (upper n) (T u) = if n = 0 then 1 else 0) :
    Active T := by
  have he (m n : ℕ) :
      ev χ (upper n) (diff _ 1 (T u) m) = if n = 0 then (-1)^m else 0 := by
    induction m generalizing n with
    | zero => simp [diff, h]
    | succ m ih =>
      rw [diff, map_sub, ev_sρ, ← upper_add, ← Nat.cast_succ, ih, ih]
      simp [pow_succ]; split <;> simp
  refine ⟨1, fun m => ⟨u, fun e => ?_⟩⟩
  have := he m 0
  rw [e, map_zero, ite_eq_left rfl] at this
  exact (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) this.symm

open Diff

private lemma no_fixed [HasArchCell] (hd : degree χ < 0) (v : (principal χ).Smooth)
    (h : (principal χ).sρ (upper 1) v = v) : v = 0 := by
  let := archAlgebra K
  have : FiniteDimensional ℝ K := .of_locallyCompactSpace ℝ
  refine ext_upper χ fun x => ?_
  have he (n : ℕ) : prof χ (1, x + n) v = ev χ (upper x) v := by
    rw [prof_upper]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, upper_add, ← ev_sρ, h, ih]
  have ht : Tendsto (fun n : ℕ => ‖((1:K), x + (n:K))‖) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ) - ‖x‖) (fun n => ?_)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    rw [Prod.norm_def]
    apply le_trans _ (le_max_right _ _)
    change (n:ℝ) - ‖x‖ ≤ ‖x + (n:K)‖
    have hn : ‖(n : K)‖ = n := by simpa using norm_algebraMap' K (n:ℝ)
    rw [sub_le_iff_le_add, ← hn]
    simpa using norm_sub_le (x + (n:K)) x
  obtain ⟨C,-,hC⟩ := (homogeneous χ v).bound
  have h0 : Tendsto (fun n : ℕ => C * ‖((1:K), x + (n:K))‖ ^ degree χ) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_rpow_neg_atTop (neg_pos.mpr hd)).comp ht).const_mul C
  rw [map_zero]
  refine norm_le_zero_iff.mp (ge_of_tendsto' h0 fun n => ?_)
  rw [← he n]
  exact hC _ (by simp)

lemma active_of_neg [HasArchCell] {T : π.Smooth →L[ℂ] (principal χ).Smooth}
    (ht : T ≠ 0) (hd : degree χ < 0) : Active T := by
  obtain ⟨u,hu⟩ : ∃ u, T u ≠ 0 := by
    by_contra! h
    exact ht (ContinuousLinearMap.ext h)
  refine ⟨1, fun n => ⟨u,?_⟩⟩
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [diff]
    exact sub_ne_zero.mpr (fun h => ih (no_fixed hd _ h))

private abbrev f (v : (principal χ).Smooth) (x : K) := ev χ (upper x) v

private lemma diff_eval (v : (principal χ).Smooth) (a : K) (n : ℕ) :
    δ a (f v) n = f (diff _ a v n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [δ, ih, diff]
    unfold f
    rw [map_sub, ev_sρ, ← upper_add]

private lemma vanish [PrincipalWh] {T : π.Smooth →L[ℂ] (principal χ).Smooth}
    (hT : ∀ g u, T (π.sρ g u) = (principal χ).sρ g (T u))
    {ψ : AddCharacter K} (hs : Function.Surjective ψ.scale)
    {L} (hl : L ∈ wh ψ (principal χ)) (hne : L ≠ 0) (hz : L.comp T = 0)
    {φ : AddCharacter K} (hφ : φ ≠ 1) {M} (hm : M ∈ wh φ (principal χ)) (u) :
    M (T u) = 0 := by
  obtain ⟨x,rfl⟩ := hs φ
  let a := Units.mk0 x (fun e => hφ ((congrArg ψ.scale e).trans ψ.scale_zero))
  have hne' : L.comp ((principal χ).sρ (MGL.scaleDiag 2 a)) ≠ 0 := by
    intro h
    refine hne (ContinuousLinearMap.ext fun v => ?_)
    have hv := DFunLike.congr_fun h ((principal χ).sρ (MGL.scaleDiag 2 a)⁻¹ v)
    rw [ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul,
      mul_inv_cancel, map_one] at hv
    exact hv
  obtain ⟨c,rfl⟩ := PrincipalWh.unique χ _ hφ _ (comp_mem_wh_scale hl a) hne' M hm
  rw [smul_apply, ContinuousLinearMap.comp_apply, ← hT,
    ← ContinuousLinearMap.comp_apply, hz]
  simp

private lemma FT_wh [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (φ : AddCharacter K) (a : K) (n : ℕ) (M : (principal χ).Smooth →L[ℂ] ℂ)
    (h : ∀ v, M v = FT μ φ (δ a (f v) n)) :
    M ∈ wh φ (principal χ) := by
  intro u v
  let x := u.val 0 1
  have hs : φ.whit u = φ x := by
    rw [AddCharacter.whit_apply]; simp [MGL.simpleSum, Fin.sum_univ_two, x]
  rw [h, h, hs, ← FT_add]
  congr 1
  exact funext (δ_map (fun y => y+x) (fun y => add_right_comm y a x)
    id (fun _ _ => rfl) (fun y => by
      change f _ y = f _ (y+x)
      rw [f, f, ev_sρ, upper_add, show upper x = u.val from upper_of_mem u.property]) _)

lemma Active.whExact [HasArchCell] [PrincipalWh]
    {T : π.Smooth →L[ℂ] (principal χ).Smooth} (h : Active T)
    (hT : ∀ g u, T (π.sρ g u) = (principal χ).sρ g (T u))
    {ψ : AddCharacter K} (hs : Function.Surjective ψ.scale) :
    WhExact ψ T := by
  let := archAlgebra K
  have : FiniteDimensional ℝ K := .of_locallyCompactSpace ℝ
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.addHaar
  obtain ⟨a,ha⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt (degree χ + Module.finrank ℝ K)
  have hf (v : (principal χ).Smooth) :
      f v = fun x => prof χ (1, x) v := funext fun x => (prof_upper χ x v).symm
  have hc (v) : Continuous (@f K _ _ _ χ v) := by
    rw [hf]
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact ContinuousAt.comp (f := fun y => (1,y))
      (contDiffAt_prof χ (by simp) v).continuousAt (by fun_prop)
  have hi (v : (principal χ).Smooth) : Integrable (δ a (f v) n) μ := by
    rw [hf]
    exact (homogeneous χ v).integrable_δ_slice hn a one_ne_zero
  intro L hl hne hz
  obtain ⟨u,hu⟩ := ha (n+1)
  have hae : δ a (f (T u)) (n+1) =ᵐ[μ] 0 := by
    refine δ_zero (hi _) fun φ hφ => ?_
    obtain ⟨M,hM⟩ := exists_FT_clm (fun x => ev χ (upper x)) hi φ
    exact (hM (T u)).symm.trans
      (vanish hT hs hl hne hz hφ (FT_wh μ φ a n M hM) u)
  rw [diff_eval] at hae
  have he := Measure.eq_of_ae_eq hae (hc _) continuous_const
  exact hu (ext_upper χ fun x => (congrFun he x).trans (map_zero _).symm)

end OAI.NumberTheory.Langlands.ArchGL.Two
