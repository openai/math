module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Single
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel.Decode

/-! Spectral recovery corollaries. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

namespace Spectral

open MeasureTheory Filter Common
open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius Topology

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

open CategoryTheory
attribute [local instance 2000] Preorder.smallCategory
variable {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
  [(Ind.yoneda (C := C)).PreservesZeroMorphisms]
  [MonoidalCategory C] [Length C]
  {W : Pole ⥤ C} {R : Cohomology C}


/-! ## Isolation -/

open Classical in
private lemma spot_eq (χ ψ : Character K) (v t)
    (f : Gal(K/ℚ) → ℝ → ℝ) (hf : P1.Single false (irr χ) v f)
    (hm : mult ψ (critical t) ≠ 0) :
    ‖P1.fourier (irr ψ) f (P1.center t)‖ ^ 2 = spot χ ψ v t := by
  rw [mult_critical] at hm
  have et :
      spot χ ψ v t =
        (if (irr ψ, t) = (irr χ,v) then 1 else 0) +
        if (irr ψ,t) = (star (irr χ),-v) then 1 else 0 := by
    simp only [spot,Prod.mk.injEq, Irr.ext_iff]
    rw [show (star (irr χ)).char = (fun g => conj (χ.fn g)) from
      funext (irr χ).star_char]
    rfl
  apply mul_left_cancel₀ (show (P1.mult (irr ψ) t : ℝ) ≠ 0 by exact_mod_cast hm)
  rw [hf.term, et, mul_add]
  congr 1
  · split
    · next e =>
      rcases Prod.mk.inj e with ⟨he,rfl⟩
      rw [he,mul_one]
    · rw [mul_zero]
  · split
    · next e =>
      rcases Prod.mk.inj e with ⟨he,rfl⟩
      rw [he,mul_one,P1.mult_star,neg_neg]
    · rw [mul_zero]

theorem isolation (hr : RiemannRoch weights W R)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Isolation weights R K := by
  intro χ v _ I hI
  obtain ⟨a,left,e,hc⟩ :
      ∃ a left, P1.Interpolation.halfline left a = I ∧ IsClosed I := by
    rcases hI with ⟨a,rfl|rfl⟩
    · exact ⟨a,false,rfl,isClosed_Ici⟩
    · exact ⟨a,true,rfl,isClosed_Iic⟩
  have hb : 1/2 < (1 : ℝ) := by norm_num
  obtain ⟨f,hf,hfn,hfz,hspot,-,he⟩ := P1.isolating_test (irr χ) v a left hb
  rw [e] at hfz
  let p g t := f g t / Real.exp (t/2)
  have hp g t : Real.exp (t/2) * p g t = f g t :=
    mul_div_cancel₀ _ (Real.exp_pos _).ne'
  refine ⟨p, ?_, fun g t => div_nonneg (hfn g t) (Real.exp_pos _).le,
    fun g => ?_, fun ψ M t hm => ?_, fun j s h => ?_⟩
  · simp_rw [regular_iff,hp]
    exact ⟨_,hb,hf⟩
  · refine closure_minimal (fun x hx => ?_) hc
    contrapose! hx
    simpa [p] using hfz g x hx
  · have hl g : laplace (p g) (critical t) =
        P1.laplace (fun x => f g x) (P1.center t - 1/2) := by
      simp only [laplace,P1.laplace,← hp,Complex.ofReal_mul,← mul_assoc,
        Complex.ofReal_exp,← Complex.exp_add,critical_eq]
      push_cast; ring_nf
    simp_rw [hs_eq,hl]
    exact spot_eq χ ψ v t f hspot hm
  · have hz : (seams s).Modulates j f := by
      intro z
      exact (congrArg (Real.exp _ * ·) (h z.t z.g)).trans (hp _ _)
    have hm : weights.energy s = mult χ (critical v) := by
      rw [mult_critical]
      exact hz.energy.trans he
    exact ⟨hm, fun A B hc => hm ▸ cancels hr hc⟩


/-! ## Kernels -/

theorem kernels : Kernels := by
  intro ε he
  obtain ⟨k,hk⟩ := P2.Recovery.Kernel.exists_radius (show 0 < ε/3 by positivity)
  have hs : tsupport k.f ⊆ Set.Icc (-k.radius) k.radius :=
    closure_minimal (fun x hx => abs_le.mp (k.support x hx)) isClosed_Icc
  exact ⟨k.f, ⟨k.nonneg, k.smooth, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,
    k.pos⟩, hs.trans (Set.Icc_subset_Ioo (by linarith) (by linarith))⟩


/-! ## Recovery -/

private lemma kernel_exists {f : ℝ → ℝ} (h : Kernel f) :
    ∃ k : P2.Recovery.Kernel, k.f = f := by
  obtain ⟨hn,hd,hc,ht⟩ := h
  obtain ⟨c,hc⟩ := hc.isCompact.isBounded.exists_norm_le
  exact ⟨⟨f, hn, hd, c, fun x hx => hc x (subset_tsupport f hx), ht⟩, rfl⟩

private lemma regular (j : K →ₐ[ℚ] Qbar) (S : P2.Seam)
    {p : Gal(K/ℚ) → ℝ → ℝ} (h : ∀ z, S z = p (restrict j z.g) z.t) :
    Regular p := by
  choose σ e using GalAbs.quotient_surjective j
  have : p = fun g t => S ⟨t,σ g⟩ := by
    ext g t
    rw [h]
    change _ = p (GalAbs.quotient j (σ g)) t
    rw [e]
  obtain ⟨a,ha,h⟩ := S.smooth
  rw [this, regular_iff]
  exact ⟨a,ha,h.decay.reindex σ⟩

private lemma raw (k : P2.Recovery.Kernel) (t : ℝ) (g : Gal(K/ℚ)) :
    k.raw (F := K) ⊥ 0 1 ⟨t,g⟩ = probe k.f g t := by
  classical
  simp only [P2.Recovery.Kernel.raw,probe,degree,inv_one,one_mul,Subgroup.mem_bot,
    Subgroup.index_bot,IsGalois.card_aut_eq_finrank]
  split <;> ring_nf

private lemma test (k : P2.Recovery.Kernel)
    (j : K →ₐ[ℚ] Qbar) (e : P2.Recovery.Cycle Gal(K/ℚ)) (n : ℕ) (z) :
    k.test j e n z = echo k.f (cycled e) n (restrict j z.g) z.t := by
  change k.raw (F := K) ⊥ 0 1 _ + k.raw (F := K) ⊥ (schedule n) (cycled e n) _ = _
  rw [raw,k.probe_translate,raw]
  rfl

private lemma recovers {k : P2.Recovery.Kernel}
    {j : K →ₐ[ℚ] Qbar} {e : P2.Recovery.Cycle Gal(K/ℚ)} {y : ℕ → ℝ}
    (h : k.Observes j e y) :
    Recovers k.f (cycled e) y := by
  have hm := h.mean_limit
  simp only [Finset.expect_eq_sum_div_card,Finset.card_range] at hm
  refine ⟨_,hm,fun χ v => ?_⟩
  have ht : theta k.f v = k.theta v := k.lap v
  rw [mult_critical,ht]
  refine (h.read_limit (irr χ) v).congr (fun N => ?_)
  rw [P2.Recovery.Kernel.read, Finset.expect_eq_sum_div_card, Finset.card_range]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_comm, P1.demod, ← mul_assoc]
  rfl


theorem recovery (hr : RiemannRoch weights W R)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    Recovery weights R K := by
  intro f hf
  obtain ⟨k,rfl⟩ := kernel_exists hf
  constructor
  · let j : K →ₐ[ℚ] Qbar := IsAlgClosed.lift
    exact regular j (k.probe j ⊥ 0 1) (fun _ => raw ..)
  · intro j e
    refine ⟨fun n => regular j _ (test k j e n), fun y hy => ?_⟩
    apply recovers (j := j)
    apply P2.Recovery.Kernel.observes_of_eventually
    filter_upwards [hy] with n hn
    obtain ⟨s,A,B,h,hc,he⟩ := hn
    have eq : seams s = k.test j e n :=
      P2.Seam.ext (fun z => (h z.t z.g).trans (test k j e n z).symm)
    rw [he, ← eq]
    exact (cancels hr hc).1

end Spectral
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
