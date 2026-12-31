module

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reaction
import OAI.NumberTheory.Langlands.BlochKato.Cal.Saturation
import OAI.NumberTheory.Langlands.BlochKato.Cal.Shear

/-!
# Lever and compression

Dummy reach rates on graph rows/columns come from saturation support and the
shear calculation, thus providing all inputs to the analytic lever theorem.
In particular we handle singular circuits with no rank assumptions.
Take limits in the temperature at the last step; this supports applications
with temperature inequalities only holding asymptotically.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands

open Filter _root_.Matrix EN Cov


variable {I κ m n : Type} {q : Filter I} [q.NeBot] {G : I → Geo finiteKit} {r : ℝ}
  {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {L L' : I → Lab finiteKit} {t : Probes L}
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {E : κ → Type} {C : Circuit q W E}
  {S : Stack E m} {j : Reward L m} {p : Ports L m W}
  {T : Stack E n} {e : ∀ i, L' i ≃ L i × (n → W i)}
  {j' : Reward L' (m ⊕ n)}
  {d a : ℝ}

private lemma lower (h : Dock G r C S j p T e j') (hr : WordRate q G r W)
    (ht : Moderate q G t)
    {A M} (hA : C S T A M)
    (ha : ∀ᶠ i in q, ∀ x y, A i *ᵥ (p i).read x ≠ A i *ᵥ (p i).read y → a ≤ t i x y) :
    HotBound (-j' (extendProbe e t a)) a (fromCols M (1 : Matrix n n ℂ)) := by
  rw [hotBound_iff]
  intro x s hs
  rw [mul_comm a, mul_assoc]
  refine (h.hot hA).support h.law hr (.of_forall fun _ => on_fromCols_one _)
    (on_fromCols_one _) (ht.extend hr e a) ?_ x hs
  intro b hb
  filter_upwards [ha,ht.good,hr.reg (n := n)] with i hi gt hrate
  rw [← mul_assoc,mul_assoc (b*a), ← hrate]
  exact shear_heat _ _ hb gt hi

private lemma upper (h : Dock G r C S j p T e j') (hr : WordRate q G r W)
    (ht : Moderate q G t)
    (hd : ∀ᶠ i in q, Tempered (p i) d (t i))
    {B M} (hB : C T S B M)
    (ha : ∀ᶠ i in q, ∀ x v, t i x ((p i).shift x (B i *ᵥ v)) ≤ a) :
    ColdBound (-j' (extendProbe e t a)) a (fromRows M (1 : Matrix n n ℂ)) := by
  rw [coldBound_iff]
  intro x s hs
  rw [mul_comm (-a), mul_assoc]
  refine (h.cold hB).support h.law hr (.of_forall fun _ => into_fromRows_one _)
    (into_fromRows_one _) (ht.extend hr e a) ?_ x hs
  intro b hb
  filter_upwards [ha,ht.good,hd,hr.reg (n := n)] with i hi gt hdi hrate
  rw [← mul_assoc,mul_assoc (b * -a), ← hrate,mul_neg, ← neg_mul]
  exact shear_cool _ _ hb gt hdi.shift hi

private lemma lever (h : Dockable G r C S j p) (hr : WordRate q G r W)
    (ht : Moderate q G t)
    (hd : ∀ᶠ i in q, Tempered (p i) d (t i)) : HasLever (-j t) d := by
  have h0 : 0 ≤ d := by
    obtain ⟨i,hi⟩ := hd.exists
    obtain ⟨x⟩ : Nonempty (L i) := inferInstance
    exact (hi.bounds x x).1.trans (hi.bounds x x).2
  obtain ⟨L',e,j',h',more⟩ := h.dock S
  obtain ⟨_,_,_,h''⟩ := more (S.sum S)
  have ht' := ht.extend hr e 0
  refine ⟨h0,?_,_,_,h'.dummy hr ht 0,h'.dummy hr ht d,h'.lip hr ht h0,
    lower h' hr ht (C.id S) ?_, upper h' hr ht hd (C.zero S S) ?_,
    lower h' hr ht (C.zero S S) ?_, upper h' hr ht hd (C.id S) ?_,
    _,h''.dummy hr ht' 0, lower h'' hr ht' (C.id _) ?_⟩
  · intro x y s hs
    simp only [Pi.neg_apply]
    linarith only [h.law.concave ht x y s hs]
  · exact hd.mono fun _ hi x y _ => (hi.bounds x y).1
  · filter_upwards [ht.good] with i gt x v
    rw [Pi.zero_apply,zero_mulVec,Port.shift_zero,gt.self]
  · simp
  · exact hd.mono fun _ hi x v => (hi.bounds ..).2
  · exact hd.mono fun i hi x y _ => ((hi.extend _ (e i) ⟨le_rfl,h0⟩).bounds x y).1

private lemma grad {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : V → ℝ) (g : V) (h : HasGradientAt (fun x => -f x) g 0) :
    HasGradientAt (fun x => f (-x)) g 0 := by
  rw [hasGradientAt_iff_hasFDerivAt] at *
  have h' := h.neg
  rw [show (0 : V) = (-id : V → V) 0 from (neg_zero ..).symm] at h'
  simpa [Function.comp_def] using h'.comp _ (hasFDerivAt_id (𝕜 := ℝ) (0 : V)).neg

open scoped Topology ComplexOrder

omit [DecidableEq n] in
private lemma psd_closed : IsClosed {A : Matrix n n ℂ | A.PosSemidef} := by
  simp only [posSemidef_iff_dotProduct_mulVec, IsHermitian, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq (by fun_prop) continuous_id').inter
    (isClosed_iInter (fun x => isClosed_le continuous_const (by fun_prop)))

omit [DecidableEq n] in
private lemma psd_lim {b : ℝ} (f : ℝ → Matrix n n ℂ) (S : Set ℝ) [NeBot (𝓝[S] b)]
    (hf : Continuous f) (h : ∀ a ∈ S, (f a).PosSemidef) :
    (f b).PosSemidef :=
  psd_closed.mem_of_tendsto (hf.continuousWithinAt (s := S))
    (mem_of_superset self_mem_nhdsWithin (fun _ ha => h _ ha))

private lemma compress [ResponseTheorems] (hr : WordRate q G r W)
    (h : Dockable G r C S j p) (ht : Fits q G p t d) :
    Reaction C S p t d (j t) := by
  obtain ⟨b₀,h₀⟩ := exists_gt d
  have lev := lever h hr ht.toModerate (ht.tempered b₀ h₀)
  refine ⟨h.law.concave ht.toModerate,
    fun F => grad (fun H => j t (F • Cov.exp H)) _ (ResponseTheorems.hasGradient lev F),
    fun F => (ResponseTheorems.bounds lev F).1, ?_, ?_, ?_⟩
  · intro F
    exact psd_lim (fun a => (a • 1 - response (-j t) F).val) (Set.Ioi d) (by fun_prop)
      fun a ha => (ResponseTheorems.bounds (lever h hr ht.toModerate (ht.tempered a ha)) F).2
  · intro n _ T B M hB b hot F A
    classical
    obtain ⟨_,_,_,h',_⟩ := h.dock T
    exact psd_lim (fun a => A * (response (-j t) F - a • 1).val * Aᴴ) (Set.Iio b) (by fun_prop)
      fun a ha => ResponseTheorems.lower lev (h'.dummy hr ht.toModerate a)
        (lower h' hr ht.toModerate hB (hot a ha)) F
  · intro n _ T B M hB b cold F A
    classical
    obtain ⟨_,_,_,h',_⟩ := h.dock T
    exact psd_lim (fun a => Aᴴ * (a • 1 - response (-j t) F).val * A) (Set.Ioi b) (by fun_prop)
      fun a ha => ResponseTheorems.upper lev (h'.dummy hr ht.toModerate a)
        (upper h' hr ht.toModerate (ht.tempered b₀ h₀) hB (cold a ha)) F

theorem compression [ResponseTheorems] : Compression where
  reaction := compress

end OAI.NumberTheory.Langlands.BlochKato.Cal
