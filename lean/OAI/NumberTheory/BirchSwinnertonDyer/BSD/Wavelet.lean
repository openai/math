module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.CruiseG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-!
# Wavelet calculus
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Depth
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

universe k

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [Linear ℂ C]
  {I J : Type k} {X Y Z : I → DSeq (Formal C)}
  {u v a b a' b' w g : I → ℝ} {η η' : ℝ} {z : I → ℂ}
  {F G : ∀ i, Mat (X i) (Y i)} {H : ∀ i, Mat (Y i) (Z i)}

namespace Wavelet

lemma price (h : Wavelet u v a b η F) (hv : WaveView u v w g z) :
    ∃ l, CruiseG v a b g l ∧ PMWt w l (fun i => (a i, b i))
      (fun i => wavePrice (a i) (b i) η (g i) (z i))
      (fun i => (F i).center (z i) 1) :=
  h.view id hv

lemma reindex (h : Wavelet u v a b η F) (f : J → I) :
    Wavelet (fun i => u (f i)) (fun i => v (f i)) (fun i => a (f i)) (fun i => b (f i))
      η (fun i => F (f i)) :=
  ⟨h.ticks.pmreindex f, fun g => h.view (f ∘ g)⟩

lemma congr (h : Wavelet u v a b η F) (he : ∀ i, F i = G i) :
    Wavelet u v a b η G := funext he ▸ h

lemma congr_delay (h : Wavelet u v a b η F) (ha : ∀ i, a i = a' i) (hb : ∀ i, b i = b' i) :
    Wavelet u v a' b' η F := funext ha ▸ funext hb ▸ h

variable [CostLinear ℝ C]

lemma mono (h : Wavelet u v a b η F) {u' v'} (hu : Poly u' u) (hv : Lin v' v) :
    Wavelet u' v' a b η F := by
  refine ⟨h.ticks.mono hu hv, ?_⟩
  intro _ f w g z k
  obtain ⟨l, hl, hf⟩ := h.view f ({ k with
    size := (hu.comp f).mono k.size
    geometry := (hv.poly.comp f).mono k.geometry } : WaveView _ _ w g z)
  exact ⟨_, hl.mono (hv.comp f), hf⟩

lemma relax (h : Wavelet u v a b η F) (hη : η ≤ η') :
    Wavelet u v a b η' F := by
  refine ⟨h.ticks, ?_⟩
  intro _ f w g z k
  obtain ⟨l, hl, hf⟩ := h.view f k
  exact ⟨_, hl, hf.of_le fun i => wavePrice_mono (hl.ab i) le_rfl le_rfl hη (hl.pos i) _⟩

lemma widen (h : Wavelet u v a b η F)
    (ha : Poly u a') (hb : Poly u b') (ha' : ∀ i, a' i ≤ a i) (hb' : ∀ i, b i ≤ b' i) :
    Wavelet u v a' b' η F := by
  refine ⟨h.ticks.widen ha hb ha' hb', ?_⟩
  intro _ f _ _ _ k
  obtain ⟨_, hl, hf⟩ := h.view f k
  obtain ⟨_, hm, hr, hle⟩ := hl.widen hf.regular
    ((ha.comp f).mono k.size) ((hb.comp f).mono k.size)
    (fun i => ha' _) (fun i => hb' _)
  exact ⟨_, hm, ((hf.weaken hr hle).of_le fun i =>
    wavePrice_mono (hl.ab i) (ha' _) (hb' _) le_rfl (hl.pos i) _).relax
      fun i => ⟨ha' _, hb' _⟩⟩

lemma zero (hX : Format u fun i => (X i).toShape)
    (hY : Format u fun i => (Y i).toShape)
    (ha : Poly u a) (hb : Poly u b) (hab : ∀ i, a i ≤ b i) :
    Wavelet u v a b η (fun i => (0 : Mat (X i) (Y i))) := by
  have h : Ticks u v a b (fun i => (0 : Mat (X i) (Y i))) := .zero hX hY ha hb hab
  refine ⟨h, ?_⟩
  intro _ f _ _ _ k
  obtain ⟨_, hl, hf⟩ := (h.pmreindex f).mono k.size (.refl _)
  exact ⟨_, .of_cruise hl k.one,
    (DWt.zero hf.source hf.target hf.regular).congr fun _ => (Mat.zero_center ..).symm⟩

lemma empty [IsEmpty I] : Wavelet u v a b η F :=
  (zero ⟨.id, isEmptyElim⟩ ⟨.id, isEmptyElim⟩
    ⟨.id, isEmptyElim⟩ ⟨.id, isEmptyElim⟩ isEmptyElim).congr isEmptyElim

lemma fixed (h : Ticks u v 0 0 F) : Wavelet u v 0 0 0 F := by
  refine ⟨h, ?_⟩
  intro _ f w g z k
  obtain ⟨_, hl, hf⟩ := (h.pmreindex f).mono k.size (.refl _)
  refine ⟨_, .of_cruise hl k.one, (hf.of_le ?_).congr fun i => ?_⟩
  · intro j
    simp [wavePrice, typeShift]
  · have e : (F (f i)).head.formal = F (f i) := by
      ext y x n
      have eq := hf.entries.pmweight.eq_atom ⟨i,x,y⟩ le_rfl
      exact congrArg (fun s => s n) ((Formal.atom_zero_time _).symm.trans eq.symm)
    rw [← e]
    exact (Mat.center_formal ..).symm

lemma ebound (h : Wavelet u v a b η F) (i : I) : ∃ l, EBound l (F i) := by
  obtain ⟨_, _, h⟩ := h.ticks.entire
  exact ⟨_, h.ebound i⟩

variable [CostLinear ℂ C]

lemma add (h : Wavelet u v a b η F) (k : Wavelet u v a b η G) :
    Wavelet u v a b η (fun i => F i + G i) := by
  refine ⟨h.ticks.add k.ticks, ?_⟩
  intro _ f _ _ _ s
  obtain ⟨_, hl, hf⟩ := h.view f s
  obtain ⟨_, hm, hg⟩ := k.view f s
  have t := hf.add_sup hg
  simp only [sup_idem] at t
  refine ⟨_, hl.sup hm, t.congr fun i => ?_⟩
  obtain ⟨_, hl⟩ := h.ebound (f i)
  obtain ⟨_, hm⟩ := k.ebound (f i)
  exact (hl.entireEntries.center_add hm.entireEntries _ _).symm

lemma neg (h : Wavelet u v a b η F) : Wavelet u v a b η (fun i => - F i) := by
  refine ⟨h.ticks.neg, ?_⟩
  intro _ f _ _ z s
  obtain ⟨_, hl, hf⟩ := h.view f s
  refine ⟨_, hl, hf.neg.congr fun i => ?_⟩
  obtain ⟨_, hl⟩ := h.ebound (f i)
  simpa only [neg_one_smul] using
    (hl.entireEntries.center_smul (-1 : ℂ) (z i) 1).symm

lemma sub (h : Wavelet u v a b η F) (k : Wavelet u v a b η G) :
    Wavelet u v a b η (fun i => F i - G i) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma comp (h : Wavelet u v a b η F) (k : Wavelet u v a' b' η' H)
    (ha : ExpLin v fun i => Real.exp (-a i)) :
    Wavelet u v (fun i => a i + a' i) (fun i => b i + b' i)
      (η + η') (fun i => (F i).comp (H i)) := by
  refine ⟨h.ticks.comp k.ticks ha, ?_⟩
  intro _ f _ _ _ s
  obtain ⟨_, hl, hf⟩ := h.view f s
  obtain ⟨_, hm, hg⟩ := k.view f s
  refine ⟨_, hl.mul hm (ha.comp f), ((hf.comp hg).of_le fun i =>
    (wavePrice_add (h.ticks.ab _) (k.ticks.ab _) _ _ _ _).ge).congr fun i => ?_⟩
  obtain ⟨_, hl⟩ := h.ebound (f i)
  obtain ⟨_, hm⟩ := k.ebound (f i)
  exact (hl.center_comp hm _ _).symm

lemma post (h : Wavelet u v a b η F) (k : Ticks u v 0 0 H)
    (ha : ExpLin v fun i => Real.exp (-a i)) :
    Wavelet u v a b η (fun i => (F i).comp (H i)) := by
  simpa only [Pi.zero_apply, add_zero] using h.comp (fixed k) ha

lemma pre (k : Ticks u v 0 0 F) (h : Wavelet u v a b η H) :
    Wavelet u v a b η (fun i => (F i).comp (H i)) := by
  simpa only [Pi.zero_apply, zero_add] using (fixed k).comp h (.const v (Real.exp (-0)))

section Sum

omit [Linear ℝ C] [CostLinear ℝ C] in
private lemma center_sum {A B : DSeq (Formal C)} {α : Type*}
    (F : α → Mat A B) (h : ∀ i, ∃ l, EBound l (F i)) (s : Finset α) (z : ℂ) :
    ∑ i ∈ s, (F i).center z 1 = (∑ i ∈ s, F i).center z 1 ∧
    ∃ l, EBound l (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨(Mat.zero_center ..).symm, .basic, .zero⟩
  | insert i s hi ih =>
    obtain ⟨_, hl⟩ := h i
    obtain ⟨e, _, hm⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, e]
    exact ⟨(hl.entireEntries.center_add hm.entireEntries _ _).symm, _, hl.add_sup hm⟩

variable {α : I → Type} [∀ i, Fintype (α i)] {f : ∀ i, α i → Mat (X i) (Y i)}

lemma sum (hX : Format u fun i => (X i).toShape)
    (hY : Format u fun i => (Y i).toShape)
    (ha : Poly u a) (hb : Poly u b) (hab : ∀ i, a i ≤ b i)
    (hα : Moderate u fun i => Nat.card (α i))
    (h : Wavelet (fun p : Σ i, α i => u p.1) (fun p => v p.1)
      (fun p => a p.1) (fun p => b p.1) η (fun p => f p.1 p.2)) :
    Wavelet u v a b η (fun i => ∑ j, f i j) := by
  have t := DRuns.sum hX hY ha hb hab hα h.ticks
  refine ⟨t, ?_⟩
  intro J π w g z s
  obtain ⟨_, hl, hf⟩ := h.view (fun p : Σ i : J, α (π i) => ⟨π p.1, p.2⟩) (s.reindex Sigma.fst)
  obtain ⟨c, _, hle⟩ := hl.le_envelope
  have t' := (t.reindex π).mono s.size (.refl _)
  have hr := CruiseG.envelope_regular t'.poly_a t'.poly_b s.geometry s.gain t'.ab s.one c
  refine ⟨_, CruiseG.envelope_cruise _ t'.ab s.one c, ?_⟩
  exact (DWt.sum (f := fun i j => (f (π i) j).center (z i) 1)
    t'.source t'.target hr ((hα.comp π).mono s.size)
    (hf.weaken (hr.reindex Sigma.fst) hle)).congr fun i =>
      (center_sum _ (fun j => h.ebound ⟨π i,j⟩) _ _).1

lemma sum_nonempty (hne : ∀ i, Nonempty (α i))
    (hα : Moderate u fun i => Nat.card (α i))
    (h : Wavelet (fun p : Σ i, α i => u p.1) (fun p => v p.1)
      (fun p => a p.1) (fun p => b p.1) η (fun p => f p.1 p.2)) :
    Wavelet u v a b η (fun i => ∑ j, f i j) := by
  have t := h.ticks.reindex fun i => ⟨i, (hne i).some⟩
  exact sum t.source t.target t.poly_a t.poly_b t.ab hα h

end Sum

private lemma cruise_glue (p : I → Prop) {l}
    (h : CruiseG (fun i : {i // p i} => v i) (fun i => a i) (fun i => b i)
      (fun i => g i) (fun i => l i))
    (k : CruiseG (fun i : {i // ¬ p i} => v i) (fun i => a i) (fun i => b i)
      (fun i => g i) (fun i => l i)) :
    CruiseG v a b g l := by
  classical
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · exact if hi : p i then h.a ⟨i,hi⟩ else k.a ⟨i,hi⟩
  · exact if hi : p i then h.b ⟨i,hi⟩ else k.b ⟨i,hi⟩
  · exact if hi : p i then h.one ⟨i,hi⟩ else k.one ⟨i,hi⟩
  obtain ⟨c,hc,hK⟩ := h.budget
  obtain ⟨d,_,hK'⟩ := k.budget
  refine ⟨max c d, hc.trans (le_max_left ..), fun i => ?_⟩
  by_cases hi : p i
  · exact (hK ⟨i,hi⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · exact (hK' ⟨i,hi⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

omit [CostLinear ℂ C] in
lemma glue (p : I → Prop)
    (hp : Wavelet (fun i : {i // p i} => u i) (fun i => v i)
      (fun i => a i) (fun i => b i) η (fun i => F i))
    (hn : Wavelet (fun i : {i // ¬ p i} => u i) (fun i => v i)
      (fun i => a i) (fun i => b i) η (fun i => F i)) :
    Wavelet u v a b η F := by
  classical
  refine ⟨DRuns.glue p hp.ticks hn.ticks, ?_⟩
  intro J f w g z s
  let q i := p (f i)
  obtain ⟨l, hl, hf⟩ := hp.view (fun i : {i // q i} => ⟨f i, i.property⟩) (s.reindex Subtype.val)
  obtain ⟨m, hm, hg⟩ := hn.view (fun i : {i // ¬ q i} => ⟨f i, i.property⟩) (s.reindex Subtype.val)
  let k i := if hi : q i then l ⟨i,hi⟩ else m ⟨i,hi⟩
  have pos : (fun i : {i // q i} => k i) = l := funext fun i => _root_.dite_eq_left i.property
  have neg : (fun i : {i // ¬ q i} => k i) = m := funext fun i => _root_.dite_eq_right i.property
  refine ⟨k, cruise_glue q ?_ ?_, DWt.glue q ?_ ?_⟩
  · rwa [pos]
  · rwa [neg]
  · rwa [pos]
  · rwa [neg]

end Wavelet
end BSD.Depth

namespace BSD.P3.Vol

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound CategoryTheory

private lemma bound_monomial {M B x : ℝ} (hx : |x| ≤ M - 1) (hB : M ≤ B) (n : ℕ) :
    |x|^n / n.factorial ≤ Real.exp (Real.log (B^n / n.factorial) - n/M) := by
  have hp : 0 < M := by linarith [abs_nonneg x]
  have bp := hp.trans_le hB
  have hx' : |x| ≤ Real.exp (-1/M) * B := calc
    _ ≤ M - 1 := hx
    _ = (-1/M + 1)*M := by field_simp; ring
    _ ≤ _ := by gcongr; exact Real.add_one_le_exp _
  rw [show Real.log (B^n / n.factorial) - n/M = n*(-1/M) + Real.log (B^n / n.factorial) by ring,
    Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, ← mul_div_assoc, ← mul_pow]
  gcongr

variable {I : Type*} {C : I → Type*} [∀ i, Category* (C i)]
    [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
    [∀ i, Linear ℝ (C i)] [∀ i, CostLinear ℝ (C i)]
    {A D : ∀ i, C i} {u a b w : I → ℝ} {F : ∀ i, Series (A i) (D i)}

lemma PMWeight.coeff_wider (h : PMWeight u a b w F)
    (ha : Moderate u a) (hb : Moderate u b)
    {B : I → ℝ} (hB : ∀ i, max |a i| |b i| + 1 ≤ B i) (n : I → ℕ) :
    Weight u (fun i => w i + Real.log ((B i)^(n i) / (n i).factorial))
      (fun i => F i (n i)) := by
  let M i := max |a i| |b i| + 1
  have hM : Moderate u M := by unfold M; growth_bound
  have mp (i) : 0 < M i := by unfold M; positivity
  let d (i : I) : ℝ := n i / M i
  let v (i : I) := |u i| + ell (d i)
  have hu : Poly v u := by unfold v; growth_bound
  have hd : Moderate v d := by unfold v; growth_bound
  have hn : Moderate v (fun i => (n i : ℝ)) :=
    (hd.mul (hM.mono hu)).congr fun i => div_mul_cancel₀ _ (mp i).ne'
  have bound (i) (x) (hx : x ∈ Set.Icc (a i) (b i)) :
      |x|^(n i) / (n i).factorial ≤
        Real.exp (Real.log ((B i)^(n i) / (n i).factorial) - d i) := by
    refine bound_monomial ?_ (hB i) _
    rw [add_sub_cancel_right]
    exact abs_le.mpr ⟨(neg_le.mp ((neg_le_abs _).trans (le_max_left ..))).trans hx.1,
      hx.2.trans ((le_abs_self _).trans (le_max_right ..))⟩
  refine (Weight.absorb ((h.mono hu).coeff hn bound) zero_lt_one).of_le fun i => ?_
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mp i).le)]
  linarith

end BSD.P3.Vol
namespace BSD.Depth

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
    {I : Type*} {X Y : I → DSeq (Formal C)}
    {u v a b w g B : I → ℝ} {l : I → Label} {F : ∀ i, Mat (X i) (Y i)}

lemma DWt.coeff_wider (h : PMWt u l (fun i => (a i, b i)) w F)
    (ha : Moderate u a) (hb : Moderate u b)
    (hB : ∀ i, max |a i| |b i| + 1 ≤ B i) (n : I → ℕ) :
    PWt u l (fun i => w i + Real.log ((B i)^(n i) / (n i).factorial))
      (fun i => (F i).coeff (n i)) := by
  refine ⟨h.source, h.target, h.regular, ?_⟩
  have r := h.entries.pmweight.coeff_wider
    ((ha.comp Entry.i).mono (Entry.poly _))
    ((hb.comp Entry.i).mono (Entry.poly _))
    (fun e => hB e.i) (fun e => n e.i)
  exact r.of_le fun _ => (add_right_comm ..).le

lemma Wavelet.coeff [Linear ℂ C] {η : ℝ} {z : I → ℂ}
    (h : Wavelet u v a b η F) (hv : WaveView u v w g z)
    (hB : ∀ i, max |a i| |b i| + 1 ≤ B i) (n : I → ℕ) :
    ∃ l, CruiseG v a b g l ∧ PWt w l
      (fun i => wavePrice (a i) (b i) η (g i) (z i) + Real.log ((B i)^(n i) / (n i).factorial))
      (fun i => ((F i).center (z i) 1).coeff (n i)) := by
  obtain ⟨_, hl, hf⟩ := h.price hv
  exact ⟨_, hl, hf.coeff_wider (h.ticks.poly_a.mono hv.size).moderate
    (h.ticks.poly_b.mono hv.size).moderate hB n⟩

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
