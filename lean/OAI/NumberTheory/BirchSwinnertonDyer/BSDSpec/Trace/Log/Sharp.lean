module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Continuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Abel.Abel
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.API

/-!
# From Band cancellation to a sharp Euler logarithm
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log

open Sums Mellin Abel BSD.Common Filter Set
open scoped Topology

variable {ι : Type} [Euler.Base ι]

def through (g : GoodQ (Euler.q (ι := ι))) (y : ℝ) : Finset ι :=
  (g.preimage (Finset.Icc 0 ⌊y⌋₊).finite_toSet).toFinset

variable (g : GoodQ (Euler.q (ι := ι))) (Λ Λ' : ι → Multiset ℂ)

lemma mem_through (y : ℝ) (v : ι) : v ∈ through g y ↔ (Euler.q v : ℝ) ≤ y := by
  have hv := g.ge v
  simp [through, Nat.le_floor_iff' (show Euler.q v ≠ 0 by omega)]

lemma tendsto_through : Tendsto (through g) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  have : ∀ᶠ y in atTop, ∀ v ∈ t, v ∈ through g y := by
    rw [eventually_all_finset]
    intro v hv
    simp only [mem_through]
    exact eventually_ge_atTop _
  exact this.mono fun _ hy _ hv ↦ hy _ hv

lemma front_coeffs (y : ℝ) (s : ℂ) :
    front (coeffs Euler.q Λ Λ') y s =
      ∑ v ∈ through g y, ((Λ v).sum - (Λ' v).sum) * (Euler.q v : ℂ)^(-s) := by
  have h := g.finsum (Finset.Icc 0 ⌊y⌋₊).finite_toSet (fun v ↦ (Λ v).sum - (Λ' v).sum)
    (fun _ ↦ 1) (fun n ↦ (n:ℂ)^(-s))
  rw [finsum_mem_coe_finset, finsum_mem_eq_finite_toFinset_sum _ (g.preimage (Finset.finite_toSet _))] at h
  simpa only [one_mul] using! h

def localTail (v : ι) (s : ℂ) := ∑' n, (euler Λ).logTerm v (n+1) s

def frontTail (y : ℝ) (s : ℂ) := ∑ v ∈ through g y, localTail Λ v s

variable {Λ Λ'} {α : ℝ}

lemma Valid.exp_tail (h : Valid Euler.q Λ α) (v : ι) {s : ℂ} (hs : α < s.re) :
    Complex.exp ((Λ v).sum * (Euler.q v : ℂ)^(-s) + localTail Λ v s) =
      factors Euler.q Λ v s := by
  have he : (euler Λ).logLocal v s = _ := (h.good.hasSum_logLocal hs v).summable.tsum_eq_zero_add
  rw [factors, factor_eq, ← h.good.exp_logLocal hs, he]
  simp [Euler.logTerm, Euler.tr_one, localTail]

lemma exp_front (h : Valid Euler.q Λ α) (h' : Valid Euler.q Λ' α)
    (y : ℝ) {s : ℂ} (hs : α < s.re) :
    Complex.exp (front (coeffs Euler.q Λ Λ') y s + (frontTail g Λ y s - frontTail g Λ' y s)) =
      ∏ᶠ v ∈ {v | (Euler.q v : ℝ) ≤ y}, (factors Euler.q Λ / factors Euler.q Λ') v s := by
  have hset : {v : ι | (Euler.q v : ℝ) ≤ y} = ↑(through g y) := by ext; simp [mem_through]
  rw [front_coeffs g, frontTail, frontTail, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Complex.exp_sum, hset, finprod_mem_coe_finset]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Pi.div_apply, Pi.div_apply, ← h.exp_tail _ hs, ← h'.exp_tail _ hs, ← Complex.exp_sub]
  congr 1
  ring

variable {l : Filter ℝ}

lemma Valid.tendsto_tail (h : Valid Euler.q Λ α) (hl : l ≤ atTop) :
    TendstoLocallyUniformlyOn (frontTail g Λ) (tail Λ) l (region (α+1/2)) := by
  obtain ⟨d,hd⟩ := h.good.degree_bdd
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro s hs
  change α + 1/2 < s.re at hs
  obtain ⟨a,ha,has⟩ := exists_between hs
  refine ⟨region a, mem_nhdsWithin_of_mem_nhds ((isOpen_region a).mem_nhds has), ?_⟩
  have hmaj := (Euler.summable_majorant_tail (ι := ι) (k := 1) (t := a - α)
    (by push_cast; linarith)).mul_left (d : ℝ)
  have hb (z) (hz : z ∈ region a) (v : ι) (n : ℕ) :=
    h.good.norm_logTerm_le (show α + (a-α) ≤ z.re from by change a < _ at hz; linarith)
      v (n+1) (hd v)
  have ht : TendstoUniformlyOn (fun t : Finset ι ↦ fun z ↦ ∑ v ∈ t, localTail Λ v z)
      (tail Λ) atTop (region a) := by
    refine (tendstoUniformlyOn_tsum (f := localTail Λ) hmaj.prod ?_).congr_right ?_
    · intro v z hz
      exact tsum_of_norm_bounded (hmaj.prod_factor v).hasSum (hb z hz v)
    · intro z hz
      have hsum : Summable (fun i : ι × ℕ ↦ (euler Λ).logTerm i.1 (i.2+1) z) :=
        hmaj.of_norm_bounded (fun i ↦ hb z hz i.1 i.2)
      exact hsum.tsum_prod.symm
  exact fun V hV ↦ ((tendsto_through g).mono_left hl).eventually (ht V hV)

private lemma cexp_locally {U : Set ℂ} {f : ℂ → ℂ} {F : ℝ → ℂ → ℂ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (h : TendstoLocallyUniformlyOn F f l U) :
    TendstoLocallyUniformlyOn (fun y s ↦ Complex.exp (F y s)) (fun s ↦ Complex.exp (f s)) l U := by
  rw [hU.tendstoLocallyUniformlyOn_iff_forall_tendsto] at h ⊢
  intro z hz
  have ht : Tendsto (fun x ↦ f x.2) (l ×ˢ 𝓝 z) (𝓝 (f z)) :=
    (hf.continuousAt (hU.mem_nhds hz)).tendsto.comp tendsto_snd
  have he : Tendsto (fun x ↦ f x.2 - F x.1 x.2) (l ×ˢ 𝓝 z) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [dist_eq_norm] using tendsto_uniformity_iff_dist_tendsto_zero.mp (h z hz)
  have hF : Tendsto (fun x ↦ F x.1 x.2) (l ×ˢ 𝓝 z) (𝓝 (f z)) := by
    simpa using ht.sub he
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  simpa using ht.cexp.dist hF.cexp

variable {D A a : ℝ}

include g

lemma ratio_ordered (h : Valid Euler.q Λ α) (h' : Valid Euler.q Λ' α)
    (hd : Mild (coeffs Euler.q Λ Λ') α)
    (ht : Thresholds (coeffs Euler.q Λ Λ') α D A)
    (ha : D ≤ a) (hb : Boundary (coeffs Euler.q Λ Λ') a l) (hl : l ≤ atTop) :
    Ordered Euler.q (factors Euler.q Λ / factors Euler.q Λ') (ratio Λ Λ') a l := by
  have hsmall := fun n ↦ coeffs_small g Λ Λ' (n := n)
  have hm : region a ⊆ region (α+1/2) := region_mono (ht.lo.trans ha)
  have hf : TendstoLocallyUniformlyOn (front (coeffs Euler.q Λ Λ'))
      (first (coeffs Euler.q Λ Λ')) l (region a) :=
    (tendsto_front hsmall ht.toInput hb hl ha).congr_right
      ((limit_eq hsmall ht (analytic hd) (fun _ hs ↦ first_agree g h h' hs)).mono (region_mono ha))
  have hlog : TendstoLocallyUniformlyOn _ (ratio Λ Λ') l (region a) :=
    hf.add (((h.tendsto_tail g hl).sub (h'.tendsto_tail g hl)).mono hm)
  refine (cexp_locally (isOpen_region a)
    ((ratio_isLog g h h' hd).analytic.continuousOn.mono hm) hlog).congr ?_
  intro y s hs
  have hs' : α + 1/2 < s.re := hm hs
  exact exp_front g h h' y (by linarith)

lemma ratio_sharp (ha : 0 ≤ α) (h : Valid Euler.q Λ α) (h' : Valid Euler.q Λ' α)
    {Z β : ℝ} (hZ : 0 ≤ Z) (hb : 0 ≤ β) (hb' : β ≤ maxBeta Z)
    (hd : Band (coeffs Euler.q Λ Λ') α 0 0 Z β) :
    SharpLog Euler.q (factors Euler.q Λ / factors Euler.q Λ') α Z β (ratio Λ Λ') := by
  obtain ⟨hv,hs⟩ := seqGoal _ _ _ _ _ _ le_rfl ha hZ hb hb' (h.growth h' g) hd
  have hm := hv.mild
  have ht := thresholds ha hZ hb' hs
  refine ⟨ratio_isLog g h h' hm, ?_, ratio_ordered g h h' hm ht ht.mid ht.all le_rfl, ?_⟩
  · intro δ ε hδ hε
    apply ratio_bound_sharp g h h' hZ hδ hε
    intro η hη
    refine ⟨⌈B Z⌉₊, ?_⟩
    simpa only [L_zero] using hv.sup compact hη
  · obtain ⟨E,he,hme,hi,he'⟩ := ht.outside
    exact ⟨E,he,hme,hi,ratio_ordered g h h' hm ht le_rfl he' inf_le_left⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log
