module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.Remove
import OAI.NumberTheory.Langlands.Values
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Collision
import OAI.NumberTheory.Langlands.Sb.GradeCyl

/-!
# Functoriality and intersection of sections
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

open FiniteTest Combinatorics.Langlands.AsymTest
open scoped Ac NNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    {k : KernelSource R G} {A : R.Bundle} {X : A.Cut} {w : ℝ}
    [CoreAPI] [GermExactAPI] [SuccessiveAPI] [UpperAPI]

namespace Good

open CategoryTheory.Langlands Combinatorics.Langlands

variable (hk : k.Good s m)
include hk

private lemma pass_sections (hw : 0 ≤ w) (hx : s.Core A X) :
    k.IsSection s w A X (k.sections s w A X) :=
  (hk.result hw hx).section_prop

private lemma sec_mono (hw : 0 ≤ w) {Y : A.Cut} (hx : s.Core A X) (hy : s.Core A Y)
    (h : X ≤ Y) :
    k.sections s w A X ≤ k.sections s w A Y := by
  refine (hk.result hw hy).section_iff.mp fun ε hε => ?_
  filter_upwards [hk.pass_sections hw hx ε hε] with f hf z
  have ht : k.test s w A X f z ≤ k.test s w A Y f z :=
    Sb.boxPlus_mono ((hk.sample.action.act_le_act hx hy z).mpr h) le_rfl
  exact (gap_anti_right ht _).trans (hf z)

private lemma sec_inf (hw : 0 ≤ w) {Y : A.Cut} (hx : s.Core A X) (hy : s.Core A Y) :
    k.sections s w A (X ⊓ Y) = k.sections s w A X ⊓ k.sections s w A Y := by
  have hc := hk.sample.action.core_inf hx hy
  refine le_antisymm (le_inf (hk.sec_mono hw hc hx inf_le_left)
    (hk.sec_mono hw hc hy inf_le_right)) ((hk.result hw hc).section_iff.mp ?_)
  intro ε hε
  filter_upwards [hk.pass_sections hw hx _ (half_pos hε),
    hk.pass_sections hw hy _ (half_pos hε)] with f hf hg z
  simp only [asymTest,test,hk.sample.action.act_inf hx hy,Sb.inf_boxPlus]
  exact (gap_inf₂ ..).trans ((add_le_add (hf z) (hg z)).trans (by rw [← mul_add, add_halves]))

private lemma sec_clear (hw : 0 ≤ w) (ha : A.Neutral) (hx : A.Clear X) :
    k.sections s w A X = (tRight (k.T w).gen).sub X := by
  have hc := hk.sample.action.core_clear ha hx
  symm
  refine eq_of_le_of_rk_ge ((hk.result hw hc).section_iff.mp ?_) ?_
  · refine fun ε hε => .of_forall fun f z => ?_
    simp only [asymTest,test,hk.sample.action.act_clear ha hx,Sb.boxPlus,
      gap_eq_zero.mpr le_sup_left]
    exact mul_nonneg (mul_nonneg hk.mult_pos.le f.mass_nonneg) hε.le
  · obtain ⟨Y,hy,hyr,he⟩ := A.exists_capacity X w
    rw [(hk.result hw hc).rank,he,Sb.rk_tRight_sub]
    change _ ≤ _ * (k.T w).rank
    rw [hk.source.rank hw,mul_comm (rk X),mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (add_le_of_nonpos_left ?_)
      (mul_le_mul_of_nonneg_left (rk_mono hy) hw)) hk.mult_pos.le
    exact EReal.coe_nonpos.mp (hyr.valD_eq.trans_le (ha.nonpos _))

private lemma sec_sInf (hw : 0 ≤ w) (ha : A.Neutral) {S : Set A.Cut}
    (h : ∀ X ∈ S, s.Core A X) :
    k.sections s w A (sInf S) = ⨅ X ∈ S, k.sections s w A X := by
  classical
  have hs : s.Core A (sInf S) := by
    rw [sInf_eq_iInf]
    exact hk.sample.action.core_iInf ha fun _ => hk.sample.action.core_iInf ha (h _)
  refine eq_of_le_of_rk_ge (le_iInf₂ fun X hx => hk.sec_mono hw hs (h X hx) (sInf_le hx)) ?_
  let M (t : Finset S) := t.inf Subtype.val
  have hm : Antitone M := fun _ _ ht => Finset.inf_mono ht
  have he : sInf S = ⨅ t, M t := by
    refine le_antisymm (le_iInf fun _ => Finset.le_inf fun x _ => sInf_le x.prop)
      (le_sInf fun X hx => ?_)
    simpa [M] using iInf_le M {⟨X,hx⟩}
  rw [(hk.result hw hs).rank,he]
  refine ge_of_tendsto ((A.degree.tendsto_capacity_iInf hm w).const_mul k.mult)
    (.of_forall fun t => ?_)
  have ht : s.Core A (M t) ∧ (⨅ X ∈ S, k.sections s w A X) ≤ k.sections s w A (M t) := by
    induction t using Finset.induction_on with
    | empty =>
      simpa [M,hk.sec_clear hw ha (hk.sample.action.clear_of_fixed
        (hk.sample.action.core_top ha) (hk.sample.action.act_top ha))] using hk.sample.action.core_top ha
    | @insert x t _ ih =>
      have hx := h _ x.prop
      rw [show M (insert x t) = x.val ⊓ M t by simp [M], hk.sec_inf hw hx ih.1]
      exact ⟨hk.sample.action.core_inf hx ih.1, le_inf (iInf₂_le _ x.prop) ih.2⟩
  exact (rk_mono ht.2).trans_eq (hk.result hw ht.1).rank

variable {B : R.Bundle} {Y : B.Cut}
    {l : KernelSource R G} (hl : l.Good s m) {v : ℝ}

include hl in
private lemma sec_map (hw : 0 ≤ w) (hv : 0 ≤ v) (hx : s.Core A X) (hy : s.Core B Y)
    (F : (A.tensor (k.T w)).Cut → (B.tensor (l.T v)).Cut)
    (hi : ∀ x y, F (x ⊓ y) = F x ⊓ F y) (h1 : F ⊤ = ⊤)
    (c : ℝ) (hc : 0 < c) (hg : ∀ x y, gap (F x) (F y) ≤ c * gap x y)
    (ht : ∀ᶠ f in Profile.thin G, ∀ z, F (k.test s w A X f z) = l.test s v B Y f z) :
    l.sections s v B Y = F (k.sections s w A X) :=
  (map_eq_of_sections (hk.pass_sections hw hx) (hl.pass_sections hv hy)
    (hk.result hw hx).approx (hl.result hv hy).approx hk.mult_pos hl.mult_pos
    F hi h1 c hc hg ht).symm

private lemma sec_pull (hw : 0 ≤ w) (hy : s.Core B Y) (ha : A.Neutral)
    {p : Mor A.gen B.gen} (hp : A.Integral B p) :
    k.sections s w A (p.pull Y) = (p ▷ₐ (k.T w).gen).pull (k.sections s w B Y) := by
  refine hk.sec_map hk hw hw hy (hk.sample.action.core_pull hy ha hp) _
    (Mor.pull_inf _) (Mor.pull_top _) 1 one_pos
    (fun x y => by rw [one_mul]; exact Mor.gap_pull ..) (.of_forall fun f z => ?_)
  rw [test,test,Sb.boxPlus_pullL,hk.sample.action.act_pull hy ha hp]

private lemma sec_left (hw : 0 ≤ w) (hy : s.Core B Y) (ha : A.Neutral) :
    k.sections s w (A.tensor B) ((tLeft A.gen).sub Y) =
      (tAssoc _ _ _).hom.pull ((tLeft A.gen).sub (k.sections s w B Y)) := by
  let e := tAssoc A.gen B.gen (k.T w).gen
  have he := tLeft_exact A.gen
  refine hk.sec_map hk hw hw hy (hk.sample.action.core_tLeft hy ha)
    (fun x => e.hom.pull ((tLeft A.gen).sub x))
    (by intros; rw [he.sub_inf,Mor.pull_inf]) (by simp) (A.rank + 1)
    (add_pos_of_nonneg_of_pos (R.rank_nonneg _) one_pos) ?_ (.of_forall fun f z => ?_)
  · intro x y
    refine (Mor.gap_pull ..).trans ?_
    rw [gap,← he.sub_inf,Sb.rk_tLeft_sub,Sb.rk_tLeft_sub,← mul_sub]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (gap_nonneg ..)
  · rw [test,test,hk.sample.action.act_tLeft hy ha,Sb.boxPlus,Sb.boxPlus,
      he.sub_sup]
    have h1 := Sb.assoc_push_tensor (⊤ : A.Cut) (s.act B z Y) (⊤ : (k.T w).Cut)
    have h2 := Sb.assoc_push_tensor (⊤ : A.Cut) (⊤ : B.Cut) (k.ker w (f.right z))
    rw [Sb.tensor_top,Sb.top_tensor,Sb.top_tensor,Sb.tensor_top] at h1
    rw [Sb.top_tensor_top,Sb.top_tensor,Sb.top_tensor,Sb.top_tensor] at h2
    rw [← h1, ← h2, ← Mor.push_sup]
    exact e.hom_monic.pull_push _

theorem secLaws : k.SectionLaws s where
  core_ker hw f := hk.ker_core hw f
  act_ker := hk.act_kernel
  d_act := hk.d_translate
  capacity_act := hk.capacity_translate_empty
  le_sections hw _ _ hx := (hk.result hw hx).section_iff.symm
  clear_sections hw _ _ hx := hk.clear_sections hw hx
  rk_sections hw _ _ hx := (hk.result hw hx).rank
  rk_prior hw _ _ hx := hk.rank_prior hw hx
  sections_clear hw _ ha _ hx := hk.sec_clear hw ha hx
  sections_inf hw _ _ _ hx hy := hk.sec_inf hw hx hy
  sections_sInf hw _ ha _ h := hk.sec_sInf hw ha h
  sections_pull hw _ _ _ hy ha _ hp := hk.sec_pull hw hy ha hp
  sections_tLeft hw _ _ _ hy ha := hk.sec_left hw hy ha
  approx hw _ _ hx := (hk.result hw hx).approx

include hl

lemma pull_tape (hw : 0 ≤ w) (hv : 0 ≤ v) {p : Mor (k.T w).gen (l.T v).gen}
    (hp : ∀ᶠ f in Profile.thin G, ∀ z, k.ker w (f.right z) = p.pull (l.ker v (f.right z)))
    (hx : s.Core A X) :
    k.sections s w A X = (A.gen ◁ₐ p).pull (l.sections s v A X) := by
  refine hl.sec_map hk hv hw hx hx _
    (Mor.pull_inf _) (Mor.pull_top _) 1 one_pos
    (fun x y => by rw [one_mul]; exact Mor.gap_pull ..) ?_
  filter_upwards [hp] with f hf z
  rw [test,test,Sb.boxPlus_pullR,hf z]

lemma push_tape (hw : 0 ≤ w) (hv : 0 ≤ v) {p : Mor (k.T w).gen (l.T v).gen}
    (hp : ∀ᶠ f in Profile.thin G, ∀ z, p.push (k.ker w (f.right z)) ≤ l.ker v (f.right z))
    (hx : s.Core A X) :
    (A.gen ◁ₐ p).push (k.sections s w A X) ≤ l.sections s v A X := by
  refine (hl.secLaws.le_sections hv hx).mpr ((hk.pass_sections hw hx).map
    hk.mult_pos hl.mult_pos _ 1 one_pos (fun _ _ => by rw [one_mul]; exact Mor.gap_push ..) ?_)
  filter_upwards [hp] with f hf z
  rw [test,test,Mor.push_le_iff,Sb.boxPlus_pullR]
  exact Sb.boxPlus_mono le_rfl (Mor.push_le_iff.mp (hf z))

end Good
end KernelSource
end OAI.NumberTheory.Langlands.ArithmeticIntersections
