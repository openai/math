module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Curvature

/-!
# Fubini–Study potentials and patching
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Filter VK
open scoped Topology ComplexConjugate

variable {X : Type} [TopologicalSpace X] {C : Scene X}
    {x : X}

namespace Scene.HolAt

section
variable {z : X → ℂ} (h : C.HolAt (Salon ℂ) z x)
include h

lemma smooth_sq : C.SmoothAt (Room ℝ) (fun y ↦ ‖z y‖ ^ 2) x := by
  simpa only [Complex.normSq_eq_norm_sq] using h.smooth.normSq

lemma blueD_sq :
    C.blueD (fun y ↦ ‖z y‖ ^ 2) x = conj (z x) • C.df z x := by
  have e : C.fn (fun y ↦ ((‖z y‖ ^ 2:ℝ):ℂ)) = C.fn z * C.bar (C.fn z) := by
    rw [C.bar_fn,← map_mul]
    congr 1
    funext y
    rw [Pi.mul_apply,Complex.mul_conj',Complex.ofReal_pow]
  have k := h.holo_fn.good
  rw [C.blueD_def,e,k.del_mul k.bar,C.del_bar,C.bar_apply (C.delbar _),
    h.holo_fn.delbar,
    map_zero,mul_zero,add_zero,h.holo_fn.del_eq,C.d_fn,C.bar_fn,C.fn_apply,mul_smul_comm,mul_one]

lemma redD_sq :
    C.redD (fun y ↦ ‖z y‖ ^ 2) x = z x • C.bar (C.df z) x := by
  rw [← C.bar_blueD,C.bar_apply,h.blueD_sq,Blade.bar_smul,
    starRingEnd_self_apply,C.bar_apply]

lemma curvature_sq :
    C.curvature (fun y ↦ ‖z y‖ ^ 2) x = leviSq (C.df z x) := by
  have e : C.Agree x (C.redD (fun y ↦ ‖z y‖ ^ 2)) (z • C.bar (C.df z)) :=
    h.eventually.mono fun _ k ↦ k.redD_sq
  rw [C.curvature_def,Pi.smul_apply,e.del.eq,
    h.holo_df.good.bar.del_smul_fn h.smooth,C.del_bar,C.bar_apply (C.delbar (C.df z)),
    h.holo_df.delbar,map_zero,smul_zero,add_zero,h.holo_fn.del_eq,C.d_fn,C.bar_apply]
  rfl

lemma curvature_log_sq (hz : z x ≠ 0) :
    C.curvature (fun y ↦ Real.log (‖z y‖ ^ 2)) x = 0 := by
  have h0 : ‖z x‖ ^ 2 ≠ 0 := by positivity
  rw [C.curvature_log h.smooth_sq h0,h.curvature_sq,h.blueD_sq,
    leviSq_smul, Complex.norm_conj, smul_smul,← Complex.ofReal_mul,
    neg_mul,sq (‖z x‖ ^ 2)⁻¹,mul_assoc,inv_mul_cancel₀ h0,mul_one,
    Complex.ofReal_neg, neg_smul,add_neg_cancel]

end

end Scene.HolAt

namespace VK

variable {ι : Type} [Fintype ι]

/-- Log squared norm potential. -/
@[expose] def logSq (z : X → ι → ℂ) (x : X) : ℝ :=
  Real.log (∑ i, ‖z x i‖ ^ 2)

variable {z : X → ι → ℂ} (h : C.HolAt (Salon (ι → ℂ)) z x)

section
include h

lemma smooth_sum_sq : C.SmoothAt (Room ℝ) (fun y ↦ ∑ i, ‖z y i‖ ^ 2) x :=
  Stage.SmoothAt.sum fun i _ ↦ (h.apply i).smooth_sq

lemma smooth_logSq (hp : 0 < ∑ i, ‖z x i‖ ^ 2) :
    C.SmoothAt (Room ℝ) (logSq z) x :=
  (smooth_sum_sq h).log hp.ne'

theorem strict_logSq {i} (hi : ∀ᶠ y in 𝓝 x, z y i = 1)
    (hd : Function.Injective (C.dv z x)) : C.StrictPSH (logSq z) x := by
  have hx : z x i ≠ 0 := hi.self_of_nhds ▸ one_ne_zero
  have hp := sqTotal_pos ⟨i,hx⟩
  refine ⟨smooth_logSq h hp, ?_⟩
  unfold Scene.Strict logSq
  let s : X → ℝ := fun y ↦ ∑ j, ‖z y j‖ ^ 2
  let l := fun j ↦ C.df (fun y ↦ z y j) x
  have es : s = ∑ j, fun y ↦ ‖z y j‖ ^ 2 := by ext; simp [s]
  have ec : C.curvature s x = ∑ j, leviSq (l j) := by
    rw [es,map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ (h.apply j).curvature_sq
  have eb : C.blueD s x = ∑ j, conj (z x j) • l j := by
    rw [es,map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ (h.apply j).blueD_sq
  rw [C.curvature_log (smooth_sum_sq h) hp.ne',ec,eb]
  refine strict_fubini (z x) (l := l) (fun j ↦ (h.apply j).both_df) ⟨i,hx,?_⟩ ?_
  · dsimp [l]
    rw [C.df_congr (v := fun _ ↦ 1) hi,C.df_const,Pi.zero_apply]
  intro v e
  apply hd
  rw [map_zero]
  funext j
  rw [← h.smooth.dv_apply, ← (h.apply j).smooth.read_df]
  rw [Blade.read_apply, ← Blade.eval_nil, ← Blade.eval_cons]
  exact e j

end

theorem curvature_scale {w : X → ι → ℂ} {u : X → ℂ}
    (hu : C.HolAt (Salon ℂ) u x) (hx : u x ≠ 0)
    (hp : ∀ᶠ y in 𝓝 x, 0 < ∑ i, ‖z y i‖ ^ 2)
    (hw : ∀ᶠ y in 𝓝 x, w y = u y • z y) :
    C.curvature (logSq w) x = C.curvature (logSq z) x := by
  have e : logSq w =ᶠ[𝓝 x] (fun y ↦ Real.log (‖u y‖ ^ 2)) + logSq z := by
    filter_upwards [hu.continuousAt.eventually_ne hx,hp,hw] with y hy h k
    simp only [Pi.add_apply, logSq, k, Pi.smul_apply, smul_eq_mul, norm_mul,
      mul_pow, ← Finset.mul_sum]
    exact Real.log_mul (by positivity) h.ne'
  rw [C.curvature_congr e,map_add,Pi.add_apply,hu.curvature_log_sq hx,zero_add]

end VK

namespace Kahler

/-- Replace on an open, given agreement off a closed subset within; specify result on open. -/
theorem replaceOn (g : Kahler C) {U V : Set X}
    (hu : IsOpen U) (hv : IsClosed V) (hs : V ⊆ U)
    {a} (ha : ∀ x ∈ U, C.KahlerAt a x)
    (e : ∀ x ∈ U, x ∉ V → a x = g.ω x) :
    ∃ g' : Kahler C, ∀ x ∈ U, g'.ω x = a x := by
  classical
  let b : C.Form := fun x ↦ if x ∈ U then a x else g.ω x
  have hb x : C.KahlerAt b x := by
    by_cases hx : x ∈ U
    · refine (ha x hx).congr ?_
      filter_upwards [hu.mem_nhds hx] with y hy
      exact (_root_.ite_eq_left hy).symm
    · refine (g.kahlerAt x).congr ?_
      have hx' : x ∉ V := fun h ↦ hx (hs h)
      filter_upwards [hv.isOpen_compl.mem_nhds hx'] with y hy
      dsimp [b]
      split
      · exact (e y (by assumption) hy).symm
      · rfl
  exact ⟨ofLocal b hb, fun x hx ↦ _root_.ite_eq_left hx⟩

/-- Patch with a smooth strict psh potential on an open set. Suppose there is
a global metric admitting an exhausting potential on this set. Then we can
replace the metric by a global metric agreeing, on a prescribed
compact, with the curvature of the desired potential. -/
theorem patch (g : Kahler C)
    {U : Set X} (hu : IsOpen U)
    {ψ : X → ℝ} (hs : ∀ x ∈ U, C.SmoothAt (Room ℝ) ψ x)
    (he : ∀ x ∈ U, g.ω x = C.curvature ψ x)
    (hex : ∀ r, IsCompact {x ∈ U | ψ x ≤ r})
    {K : Set X} (hk : IsCompact K) (hku : K ⊆ U)
    {φ} (hp : ∀ x ∈ U, C.StrictPSH φ x) :
    ∃ g' : Kahler C, ∀ x ∈ K, g'.ω x = C.curvature φ x := by
  let := C.t2
  have sp x (hx : x ∈ U) : C.StrictPSH ψ x :=
    ⟨hs x hx,(g.pos x).congr (he x hx)⟩
  obtain ⟨r,hr⟩ := hk.bddAbove_image (f := ψ)
    (fun x hx ↦ (hs x (hku hx)).continuousAt.continuousWithinAt)
  have onK x (hx : x ∈ K) : ψ x ≤ r := hr ⟨x,hx,rfl⟩
  let U' := {x ∈ U | ψ x < r+3}
  let V := {x ∈ U | ψ x ≤ r+2}
  have hu' : IsOpen U' := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,h⟩
    exact inter_mem (hu.mem_nhds hx) ((hs x hx).continuousAt (gt_mem_nhds h))
  have hv : IsClosed V := (hex _).isClosed
  have hvu : V ⊆ U' := by rintro x ⟨hx,h⟩; exact ⟨hx, by linarith⟩
  obtain ⟨c,hc,bound⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U', |φ x| + 1 < c := by
    obtain ⟨B,hB⟩ := (hex (r+3)).exists_bound_of_continuousOn (f := φ)
      (fun x hx ↦ (hp x hx.1).smooth.continuousAt.continuousWithinAt)
    refine ⟨|B|+2,by positivity,fun x hx ↦ ?_⟩
    have h := hB x ⟨hx.1,hx.2.le⟩
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self B]
  let θ := c • (ψ - fun _ ↦ r+1)
  let a := C.curvature (φ + bend ∘ (θ-φ))
  have st x (hx : x ∈ U) : C.StrictPSH θ x :=
    ((sp x hx).sub_const _).smul hc
  have ea x (hx : x ∈ U) :
      a x = blend (C.curvature φ x) (C.curvature θ x)
        (c * (ψ x - (r+1)) - φ x) (C.blueD (θ-φ) x) :=
    C.curvature_blend (hp x hx).smooth (st x hx).smooth
  have shell (x) (hx : x ∈ U') (hn : x ∉ V) : a x = (g.scale hc).ω x := by
    have h : r+2 < ψ x := lt_of_not_ge fun h ↦ hn ⟨hx.1,h⟩
    have b : 1 < c * (ψ x - (r+1)) - φ x := by
      have l := mul_lt_mul_of_pos_left (show 1 < ψ x - (r+1) by linarith) hc
      linarith [bound x hx,le_abs_self (φ x)]
    rw [ea x hx.1,blend_right b]
    unfold θ
    rw [map_smul,map_sub,C.curvature_const,sub_zero,← Complex.coe_smul,
      g.scale_omega,Pi.smul_apply,Pi.smul_apply,he x hx.1]
  obtain ⟨g',hg⟩ := (g.scale hc).replaceOn hu' hv hvu
    (fun x hx ↦ ((hp x hx.1).blend (st x hx.1)).kahlerAt) shell
  refine ⟨g', fun x hx ↦ ?_⟩
  have h : x ∈ U' := ⟨hku hx, by linarith [onK x hx]⟩
  have b : c * (ψ x - (r+1)) - φ x < 0 := by
    have l := mul_le_mul_of_nonneg_left
      (show ψ x - (r+1) ≤ -1 by linarith [onK x hx]) hc.le
    linarith [bound x h, neg_le_abs (φ x)]
  exact (hg x h).trans ((ea x h.1).trans (blend_left b ..))

end Kahler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
