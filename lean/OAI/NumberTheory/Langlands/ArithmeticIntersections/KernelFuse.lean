module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SharpProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Collision
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Fusing a test with a prior kernel

As in transfer:masked and transfer:jets. A clear cut tested
against a sum of cylinders, with or without error; on restricting
by masks one strengthens both targets by collision, at no extra error.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

open scoped Ac

namespace Sample

open Combinatorics.Langlands

variable {R : Arith} {P : PrimePlaces R}
variable {G : Type} [TopologicalSpace G] [Group G]

/-- Merge a test with a mask at a return. -/
structure Fuse (s : Sample P G) (A : R.Bundle) (M X Z : A.Cut) : Prop where
  mask : s.Core A M
  test : s.Core A X
  final : s.Core A Z
  fuse : ∀ (γ : ReturnGerm P), γ.Selected s → γ.theta s = 1 →
    ∀ ε > (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ),
      gap (γ.bar A b (fun n => M ⊓ s.act A (tauBack n) X)) (γ.bar A b (fun _ => Z)) ≤ b * ε

variable {s : Sample P G} {A B : R.Bundle} {M X X' : A.Cut} {N Y Y' : B.Cut}

lemma Action.fuse_top [GermRankAPI] (ha : s.Action) (hx : s.Core A X) :
    s.Fuse A ⊤ X X where
  mask := ha.core_top hx.neutral
  test := hx
  final := hx
  fuse γ hγ hθ ε hε := by
    obtain ⟨c,hc,h⟩ := hx.family.matching ε hε
    filter_upwards [Ioc_mem_nhdsGT hc] with b hb
    specialize h 1 γ hγ hb.1 (by simpa using hb.2)
    rw [γ.distance_eq,dist_comm,dist_eq_rdist] at h
    refine (gap_le_rdist ..).trans ?_
    simpa [hθ,hx.act_one] using h

/-- Inside the mask both targets may be restricted. -/
lemma gap_restrict (Z : (A.tensor B).Cut) :
    gap (Z ⊓ M.tensor N) ((M ⊓ X).boxPlus (N ⊓ Y)) ≤ gap Z (X.boxPlus Y) := by
  let T := Z ⊓ M.tensor N
  have hm : T ≤ (tRight B.gen).sub M := by
    unfold T; rw [Sb.tensor_eq_inf]; exact inf_le_right.trans inf_le_left
  have hn : T ≤ (tLeft A.gen).sub N := by
    unfold T; rw [Sb.tensor_eq_inf]; exact inf_le_right.trans inf_le_right
  have hm' : T ≤ M.boxPlus (N ⊓ Y) := hm.trans le_sup_left
  have hn' : T ≤ X.boxPlus N := hn.trans le_sup_right
  change gap T _ ≤ _
  rw [Sb.inf_boxPlus,Sb.boxPlus_inf X, gap, ← inf_assoc, inf_eq_left.mpr hm', ← inf_assoc,
    inf_eq_left.mpr hn']
  exact gap_mono_left inf_le_left _

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R] [GermAPI] [CoreAPI]

lemma Valid.gap_fuse {m : ℝ} (hs : s.Valid m) (hx : s.Fuse A M X X') (hy : s.Fuse B N Y Y')
    {Z : (A.tensor B).Cut} (hz : (A.tensor B).Clear Z) :
    gap (Z ⊓ M.tensor N) (X'.boxPlus Y') ≤ gap Z (X.boxPlus Y) := by
  have ha := hx.test.neutral
  have hb := hy.test.neutral
  have hc := ha.tensor hb
  have h := hs.action
  let T := Z ⊓ M.tensor N
  let C := A.tensor B
  have hz' := h.core_clear hc hz
  have ht : s.Core C T := h.core_inf hz' (by
    rw [Sb.tensor_eq_inf]
    exact h.core_inf (h.core_tRight hx.mask hb) (h.core_tLeft hy.mask ha))
  have hf : s.Core C (X'.boxPlus Y') :=
    h.core_sup (h.core_tRight hx.final hb) (h.core_tLeft hy.final ha)
  let V n := M ⊓ s.act A (tauBack n) X
  let W n := N ⊓ s.act B (tauBack n) Y
  let S n := (V n).boxPlus (W n)
  have htlow (n) : gap T (S n) ≤ gap Z (X.boxPlus Y) := by
    have hx' := h.core_tRight hx.test hb
    have hy' := h.core_tLeft hy.test ha
    rw [Sb.boxPlus,← h.gap_act hz' (h.core_sup hx' hy') (tauBack n),
      h.act_clear hc hz, h.act_sup hx' hy', h.act_tRight hx.test hb, h.act_tLeft hy.test ha]
    exact gap_restrict (A := A) (B := B) _
  obtain ⟨γ,_,hγ,hθ⟩ := hs.exists_return _ (Ultrafilter.of_le atTop) 1
  have hg := hγ.good hs.places
  have lim : (γ.lim fun i => gap T (S i.1)) ≤ gap Z (X.boxPlus Y) :=
    le_of_tendsto (γ.tendsto_gap (fun _ => T) (fun i => S i.1)) (.of_forall fun _ => htlow _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have he : A.rank+B.rank < A.rank+B.rank+1 := lt_add_of_pos_right _ one_pos
  have hc := (add_nonneg (R.rank_nonneg _) (R.rank_nonneg _)).trans_lt he
  obtain ⟨d,hd,hde⟩ := exists_between (div_pos hε hc)
  have hd' : d*(A.rank+B.rank) ≤ ε :=
    le_trans (mul_le_mul_of_nonneg_left he.le hd.le) ((lt_div_iff₀ hc).mp hde).le
  obtain ⟨b,bpos,bx,by'⟩ := ((show ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b from self_mem_nhdsWithin).and
    ((hx.fuse γ hγ hθ d hd).and (hy.fuse γ hγ hθ d hd))).exists
  have hbar := hg.gap_bar b ht.visible hf.visible
  have hb' := hg.gap_bar_le C b (fun _ => T) S
  rw [max_eq_left bpos.le] at hbar hb'
  apply (mul_le_mul_iff_right₀ bpos).mp
  rw [← hbar,mul_add]
  refine (gap_triangle _ (γ.bar C b S) _).trans (add_le_add
    (hb'.trans (mul_le_mul_of_nonneg_left lim bpos.le)) ?_)
  unfold S
  rw [hg.bar_boxPlus, hg.bar_boxPlus A B b (fun _ => X') (fun _ => Y')]
  refine (gap_sup₂ ..).trans ?_
  rw [(γ.cyl_left A B).gap_map,(γ.cyl_right A B).gap_map]
  refine (add_le_add (mul_le_mul_of_nonneg_right bx (R.rank_nonneg _))
    (mul_le_mul_of_nonneg_right by' (R.rank_nonneg _))).trans ?_
  rw [add_comm, ← mul_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hd' bpos.le

end Sample

namespace KernelSource.Good

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    [GermAPI] [CoreAPI]
    {k : KernelSource R G} (hk : k.Good s m) {w : ℝ}

section
include hk

lemma fuse (hw : 0 ≤ w) (g f : Profile G) :
    s.Fuse (k.T w) (k.ker w g) (k.ker w f) (k.ker w (g+f)) where
  mask := hk.ker_core hw _
  test := hk.ker_core hw _
  final := hk.ker_core hw _
  fuse γ hγ hθ ε hε := by
    obtain ⟨c,hc,h⟩ := hk.add_prior hw (g+f) hε
    filter_upwards [Ioc_mem_nhdsGT hc] with b hb
    specialize h 1 γ hγ hb.1 (by simpa using hb.2) (f := g) (g := f) (by simp)
    simpa [hk.act_kernel hw,hθ,high,low,Pi.inf_def] using! h.1

end

variable [SuccessiveAPI] [UpperAPI]

include hk in
lemma masked_rect {l : KernelSource R G} (hl : l.Good s m)
    (hw : 0 ≤ w) {v : ℝ} (hv : 0 ≤ v) {f a b : Profile G}
    (h : ∀ᵐ y ∂(kappa G), ∀ᵐ x ∂(kappa G), 0 < a x → 0 < b y →
        a x + b y / scale (x*y⁻¹) ≤ f (x*y⁻¹)) (M N : Profile G) :
    k.diagonal l s w v f ⊓ (k.ker w M).tensor (l.ker v N)
      ≤ (k.ker w (M + a)).boxPlus (l.ker v (N + b)) :=
  gap_nonpos.mp ((hk.sample.gap_fuse (hk.fuse hw M a) (hl.fuse hv N b)
    (hl.clear_sections hv (hk.ker_core hw f))).trans
    (gap_nonpos.mpr (hk.diag_rect hl hw hv h)))

lemma jet_error (r : ℝ) {A : R.Bundle} {X : A.Cut} (hx : s.Core A X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in Profile.thin G, ∀ {k : KernelSource R G}, k.Good s r → ∀ {w : ℝ}, 0 ≤ w →
      ∀ M z, gap (k.prior s w A X M) ((s.act A z X).boxPlus (k.ker w (M + f.right z)))
        ≤ k.mult * f.mass * ε := by
  by_cases hs : s.Valid r
  · have h := (Sample.small_err hx.neutral hs hs.action).small hx
    filter_upwards [h.eventually (ge_mem_nhds hε)] with f hf k hk w hw M z
    have hg := hs.gap_fuse (hs.action.fuse_top (hx.act_core z))
      (hk.fuse hw M (f.right z)) (hk.clear_sections hw hx)
    rw [Sb.top_tensor] at hg
    exact hg.trans (((hk.result hw hx).gap_test f z).trans
      (mul_le_mul_of_nonneg_left hf (mul_nonneg hk.mult_pos.le f.mass_nonneg)))
  · exact .of_forall fun _ _ hk => (hs hk.sample).elim

end KernelSource.Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections
