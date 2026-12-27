module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IsLUB

/-!
# Continuous extended lengths

Assume countable continuity for increasing joins (size) and decreasing meets
(cosize). We extend to arbitrary directed joins and meets. Pushing/pulling then
gives corresponding continuity of the defect, and completeness in the rank
emetric.
-/

public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open scoped ENNReal ERankMetric
variable {C : Type u} [Category.{v} C] [Abelian C]
  [SubobjectComplete C] [LengthInf C] [LengthInf.Continuous C] {X Y : C}
variable {ι : Sort*}

private theorem upgrade {L : Type*} [CompleteLattice L] {p : L → ℝ≥0∞}
    (hm : Monotone p)
    (hf : ∀ {x y}, x ≤ y → p y ≤ p x → p x ≠ ∞ → x = y)
    (hc : ∀ {s : ℕ → L}, Monotone s → p (⨆ n, s n) = ⨆ n, p (s n))
    [Nonempty ι] {s : ι → L} (hs : Directed (· ≤ ·) s) :
    p (⨆ i, s i) = ⨆ i, p (s i) := by
  apply le_antisymm _ (iSup_le fun i => hm (le_iSup s i))
  by_cases h : (⨆ i, p (s i)) = ∞
  · rw [h]
    exact le_top
  obtain ⟨u, -, hu, hr⟩ := exists_seq_tendsto_sSup
    (Set.range_nonempty fun i => p (s i)) (OrderTop.bddAbove _)
  choose v hv using hr
  choose join hL hR using hs
  let σ : ℕ → ι := Nat.rec (v 0) fun n i => join i (v (n+1))
  let t : ℕ → L := fun n => s (σ n)
  have ht : Monotone t := monotone_nat_of_le_succ fun n => hL (σ n) _
  have eq : p (⨆ n, t n) = ⨆ i, p (s i) := by
    rw [hc ht]
    refine le_antisymm (iSup_le fun n => le_iSup (fun i => p (s i)) (σ n)) ?_
    apply le_of_tendsto' hu
    intro n
    rw [← hv n]
    apply le_iSup_of_le n
    apply hm
    cases n
    · exact le_rfl
    · exact hR _ _
  rw [← eq]
  apply hm
  apply iSup_le
  intro i
  have fixed : (⨆ n, t n) = (⨆ n, t n) ⊔ s i := by
    refine hf le_sup_left ?_ (eq.symm ▸ h)
    rw [eq, iSup_sup, hc (s := fun n => t n ⊔ s i) (ht.sup monotone_const)]
    exact iSup_le fun n => le_iSup_of_le (join (σ n) i)
      (hm (sup_le (hL ..) (hR ..)))
  rw [fixed]
  exact le_sup_right

theorem esize_iSup {s : ι → Subobject X} (hs : Directed (· ≤ ·) s) :
    esize (⨆ i, s i) = ⨆ i, esize (s i) := by
  cases isEmpty_or_nonempty ι
  · simp
  · exact upgrade esize_mono eq_of_le_of_esize_le LengthInf.Continuous.esize_mono hs

omit [SubobjectComplete C] [LengthInf.Continuous C] in
theorem elen_quot_antitone :
    Antitone (fun s : Subobject X => elen s.quot) := by
  intro s t h
  simpa using edefect_antitone_right ⊤ h

omit [SubobjectComplete C] [LengthInf.Continuous C] in
theorem eq_of_le_of_elen_quot_le {s t : Subobject X} (h : s ≤ t)
    (hq : elen s.quot ≤ elen t.quot) (ht : elen t.quot ≠ ∞) : s = t := by
  apply le_antisymm h
  rw [← edefect_eq_zero]
  apply le_antisymm _ bot_le
  apply (ENNReal.add_le_add_iff_left ht).mp
  simpa [← edefect_top_left, edefect_add_edefect le_top h] using hq

theorem elen_quot_iInf {s : ι → Subobject X} (hs : Directed (· ≥ ·) s) :
    elen (⨅ i, s i).quot = ⨆ i, elen (s i).quot := by
  cases isEmpty_or_nonempty ι
  · simp [← edefect_top_left]
  · exact upgrade (L := (Subobject X)ᵒᵈ) (p := fun s => elen (OrderDual.ofDual s).quot)
      elen_quot_antitone.dual_left
      (fun h hq ht => (eq_of_le_of_elen_quot_le h hq ht).symm)
      LengthInf.Continuous.elen_quot_anti hs

omit [SubobjectComplete C] [LengthInf.Continuous C] in
theorem edefect_eq_elen_quot_pull (s t : Subobject X) :
    edefect s t = elen (t.pull s.arrow).quot := by
  simpa using edefect_push s.arrow ⊤ t

theorem edefect_iSup {s : ι → Subobject X} (hs : Directed (· ≤ ·) s) (t : Subobject X) :
    edefect (⨆ i, s i) t = ⨆ i, edefect (s i) t := by
  simp only [edefect_eq_esize_push, Subobject.push_iSup]
  apply esize_iSup
  intro i j
  obtain ⟨k, hi, hj⟩ := hs i j
  exact ⟨k, Subobject.push_mono _ hi, Subobject.push_mono _ hj⟩

theorem edefect_iInf (s : Subobject X) {t : ι → Subobject X} (ht : Directed (· ≥ ·) t) :
    edefect s (⨅ i, t i) = ⨆ i, edefect s (t i) := by
  simp only [edefect_eq_elen_quot_pull, Subobject.pull_iInf]
  apply elen_quot_iInf
  intro i j
  obtain ⟨k, hi, hj⟩ := ht i j
  exact ⟨k, Subobject.pull_mono _ hi, Subobject.pull_mono _ hj⟩

section
variable {κ : Type*} [Preorder κ] [IsDirectedOrder κ]

omit [IsDirectedOrder κ] in
private lemma tends_zero {d b : κ → ℝ≥0∞} {x : ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 x)) (he : ∀ i, d i + b i = x) (hx : x ≠ ∞) :
    Tendsto d atTop (𝓝 0) := by
  have eq : d = fun i => x - b i := by
    funext i
    exact (ENNReal.cancel_of_ne (ne_top_of_le_ne_top hx
      (le_add_self.trans_eq (he i)))).eq_tsub_of_add_eq (he i)
  rw [eq, ← tsub_self x]
  exact (ENNReal.tendsto_sub (.inl hx)).comp (tendsto_const_nhds.prodMk_nhds hb)

theorem tendsto_subobject_iSup {s : κ → Subobject X} (hs : Monotone s)
    (t : Subobject X) (ht : ∀ i, t ≤ s i) (h : edefect (⨆ i, s i) t ≠ ∞) :
    Tendsto s atTop (𝓝 (⨆ i, s i)) := by
  rw [tendsto_iff_edist_tendsto_0]
  have hb : Tendsto (fun i => edefect (s i) t) atTop (𝓝 (edefect (⨆ i, s i) t)) := by
    rw [edefect_iSup hs.directed_le]
    exact tendsto_atTop_iSup fun i j hij => edefect_mono_left (hs hij) _
  apply tends_zero hb _ h
  intro i
  rw [edist_comm, edist_eq_edefect (le_iSup s i)]
  exact edefect_add_edefect (le_iSup s i) (ht i)

theorem tendsto_subobject_iInf {s : κ → Subobject X} (hs : Antitone s)
    (t : Subobject X) (ht : ∀ i, s i ≤ t) (h : edefect t (⨅ i, s i) ≠ ∞) :
    Tendsto s atTop (𝓝 (⨅ i, s i)) := by
  rw [tendsto_iff_edist_tendsto_0]
  have hb : Tendsto (fun i => edefect t (s i)) atTop (𝓝 (edefect t (⨅ i, s i))) := by
    rw [edefect_iInf _ hs.directed_ge]
    exact tendsto_atTop_iSup fun i j hij => edefect_antitone_right _ (hs hij)
  apply tends_zero hb _ h
  intro i
  rw [edist_eq_edefect (iInf_le s i), add_comm]
  exact edefect_add_edefect (ht i) (iInf_le s i)

omit [LengthInf.Continuous C] in
theorem push_iInf_of_tendsto [Nonempty κ] {s : κ → Subobject X}
    (hs : Tendsto s atTop (𝓝 (⨅ i, s i))) (f : X ⟶ Y) :
    (⨅ i, s i).push f = ⨅ i, (s i).push f := by
  refine le_antisymm (le_iInf fun i => Subobject.push_mono f (iInf_le s i)) ?_
  exact ge_of_tendsto' ((ERankMetric.continuous_push f).tendsto _ |>.comp hs)
    (fun i => iInf_le (fun j => (s j).push f) i)

end

/-- Summable cost to span the whole sequence, telescoping consecutive defects. -/
theorem edefect_iSup_seq (s : ℕ → Subobject X) :
    edefect (⨆ n, s n) (s 0) ≤ ∑' n, edefect (s (n+1)) (s n) := by
  let t : ℕ → Subobject X := Nat.rec (s 0) (fun n u => s (n+1) ⊔ u)
  have ht : Monotone t := monotone_nat_of_le_succ fun _ => le_sup_right
  have hst (n : ℕ) : s n ≤ t n := by
    cases n
    · exact le_rfl
    · exact le_sup_left
  apply (edefect_mono_left (iSup_mono hst) _).trans
  rw [edefect_iSup ht.directed_le]
  apply iSup_le
  intro n
  apply le_trans _ (ENNReal.sum_le_tsum (Finset.range n))
  induction n with
  | zero => simp [show t 0 = s 0 by rfl]
  | succ n ih =>
    rw [show t (n+1) = s (n+1) ⊔ t n by rfl, edefect_sup, Finset.sum_range_succ]
    exact add_le_add ih (edefect_antitone_right _ ((hst n).trans le_sup_right))

namespace ERankMetric

scoped instance : CompleteSpace (Subobject X) := by
  obtain ⟨B, hB, hsum⟩ := ENNReal.exists_pos_sum_of_countable' ENNReal.top_ne_zero ℕ
  apply EMetric.complete_of_convergent_controlled_sequences B hB
  intro s hs
  let t (n : ℕ) := ⨆ k : ℕ, s (k + n)
  have hst {n m : ℕ} (hn : n ≤ m) : s m ≤ t n := by
    rw [← Nat.sub_add_cancel hn]
    exact le_iSup (fun k => s (k+n)) (m-n)
  have ht : Antitone t := fun _ _ h => iSup_le fun _ => hst (by omega)
  refine ⟨⨅ n, t n, tendsto_iff_edist_tendsto_0.mpr ?_⟩
  have hb := ENNReal.tendsto_sum_nat_add B hsum.ne
  rw [← add_zero (0 : ℝ≥0∞)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hb.add hb)
  · exact fun n => by simp
  intro n
  dsimp only
  rw [edist_eq_edefect_add, edefect_iInf _ ht.directed_ge]
  apply add_le_add
  · apply iSup_le
    intro m
    calc
      _ ≤ edefect (s n) (s (max n m)) :=
        edefect_antitone_right _ (hst (le_max_right ..))
      _ ≤ B n := (edefect_le_edist ..).trans (hs n _ _ le_rfl (le_max_left ..)).le
      _ ≤ _ := by simpa using ENNReal.le_tsum (f := fun k => B (k+n)) 0
  · apply (edefect_mono_left (iInf_le t n) _).trans
    have h := edefect_iSup_seq (fun k => s (k + n))
    simp only [zero_add] at h
    exact h.trans (ENNReal.tsum_le_tsum fun k =>
      (edefect_le_edist ..).trans (hs (k+n) _ _ (by omega) le_rfl).le)

end ERankMetric

section
variable {I : Type*}

theorem edefect_iInf_le (s t : I → Subobject X) :
    edefect (⨅ i, s i) (⨅ i, t i) ≤ ∑' i, edefect (s i) (t i) := by
  classical
  have h : Antitone (fun F : Finset I => F.inf t) := fun _ _ e => Finset.inf_mono e
  have le : (⨅ F : Finset I, F.inf t) ≤ ⨅ i, t i :=
    le_iInf fun i => iInf_le_of_le {i} (by simp)
  apply (edefect_antitone_right _ le).trans
  rw [edefect_iInf _ h.directed_ge]
  apply iSup_le
  intro F
  apply le_trans _ (ENNReal.sum_le_tsum F)
  apply le_trans _ (edefect_finset_inf_le F s t)
  exact edefect_mono_left (Finset.le_inf fun i _ => iInf_le s i) _

theorem edefect_iSup_le (s t : I → Subobject X) :
    edefect (⨆ i, s i) (⨆ i, t i) ≤ ∑' i, edefect (s i) (t i) := by
  classical
  have h : Monotone (fun F : Finset I => F.sup s) := fun _ _ e => Finset.sup_mono e
  have le : (⨆ i, s i) ≤ ⨆ F : Finset I, F.sup s :=
    iSup_le fun i => le_iSup_of_le {i} (by simp)
  apply (edefect_mono_left le _).trans
  rw [edefect_iSup h.directed_le]
  apply iSup_le
  intro F
  apply le_trans _ (ENNReal.sum_le_tsum F)
  apply le_trans _ (edefect_finset_sup_le F s t)
  exact edefect_antitone_right _ (Finset.sup_le fun i _ => le_iSup t i)

theorem esize_iSup_le (s : I → Subobject X) :
    esize (⨆ i, s i) ≤ ∑' i, esize (s i) := by
  simpa using edefect_iSup_le s (fun _ => ⊥)

theorem elen_quot_iInf_le (s : I → Subobject X) :
    elen (⨅ i, s i).quot ≤ ∑' i, elen (s i).quot := by
  simpa using edefect_iInf_le (fun _ => ⊤) s

omit [SubobjectComplete C] [LengthInf.Continuous C] in
theorem elen_quot_kernel (f : X ⟶ Y) :
    elen (kernelSubobject f).quot = erk f := by
  simpa only [Subobject.push_top, esize_imageSubobject, edefect_top_left] using (esize_push_eq_edefect f ⊤).symm

theorem erk_le_tsum_of_jointly_mono (f : X ⟶ Y) {A : I → C}
    (π : ∀ i, Y ⟶ A i)
    (h : ∀ {W : C} (a b : W ⟶ Y), (∀ i, a ≫ π i = b ≫ π i) → a = b) :
    erk f ≤ ∑' i, erk (f ≫ π i) := by
  simp only [← elen_quot_kernel]
  apply le_trans _ (elen_quot_iInf_le _)
  apply elen_quot_antitone
  rw [Subobject.le_kernel_iff]
  apply h
  intro i
  rw [Category.assoc, zero_comp, ← Subobject.le_kernel_iff]
  exact iInf_le _ _

theorem erk_le_tsum_of_jointly_epi (f : X ⟶ Y) {A : I → C}
    (ι : ∀ i, A i ⟶ X)
    (h : ∀ {W : C} (a b : X ⟶ W), (∀ i, ι i ≫ a = ι i ≫ b) → a = b) :
    erk f ≤ ∑' i, erk (ι i ≫ f) := by
  simp only [← esize_imageSubobject]
  apply le_trans _ (esize_iSup_le _)
  apply esize_mono
  have ker (U : Subobject Y) : kernelSubobject U.proj = U := by
    rw [← Subobject.pull_bot, Subobject.pull_proj_bot]
  rw [← ker (⨆ i, imageSubobject (ι i ≫ f)), Subobject.image_le_kernel_iff]
  apply h
  intro i
  rw [← Category.assoc, comp_zero, ← Subobject.image_le_kernel_iff, ker]
  exact le_iSup (fun i => imageSubobject (ι i ≫ f)) i

theorem elen_pi (A : I → C) [HasProduct A] : elen (∏ᶜ A) = ∑' i, elen (A i) := by
  classical
  apply le_antisymm
  · rw [← erk_id]
    exact (erk_le_tsum_of_jointly_mono _ (Pi.π A) fun _ _ => Pi.hom_ext _ _).trans
      (ENNReal.tsum_le_tsum fun _ => erk_le_elen_target _)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let B := fun i : s => A i
  let g : (⨁ B) ⟶ ∏ᶜ A := Pi.lift fun i =>
    if h : i ∈ s then biproduct.π B ⟨i, h⟩ else 0
  have : Mono g := ⟨fun x y e => biproduct.hom_ext x y fun i => by
    simpa [g, Pi.lift_π, i.property] using e =≫ Pi.π A i⟩
  rw [← Finset.sum_attach]
  exact (elen_biproduct B).ge.trans (elen_le_of_mono g)

theorem elen_sigma (A : I → C) [HasCoproduct A] : elen (∐ A) = ∑' i, elen (A i) := by
  classical
  apply le_antisymm
  · rw [← erk_id]
    exact (erk_le_tsum_of_jointly_epi _ (Sigma.ι A) fun _ _ => Sigma.hom_ext _ _).trans
      (ENNReal.tsum_le_tsum fun _ => erk_le_elen_source _)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let B := fun i : s => A i
  let g : ∐ A ⟶ (⨁ B) := Sigma.desc fun i =>
    if h : i ∈ s then biproduct.ι B ⟨i, h⟩ else 0
  have : Epi g := ⟨fun x y e => biproduct.hom_ext' x y fun i => by
    simpa [g, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, i.property] using Sigma.ι A i ≫= e⟩
  rw [← Finset.sum_attach]
  exact (elen_biproduct B).ge.trans (elen_le_of_epi g)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
