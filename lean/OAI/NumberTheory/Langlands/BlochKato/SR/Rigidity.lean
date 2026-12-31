module

public import OAI.NumberTheory.Langlands.BlochKato.SR.SRBeacon
public import OAI.NumberTheory.Langlands.BlochKato.SR.Floor
import OAI.NumberTheory.Langlands.BlochKato.SR.FirstOrder

/-! # First-order rigidity -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter Response _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
  {b ρ i K s r : ℝ} {C : Response R}

/-- An admissible first variation as in §55.
Test class is tiles. Intended for interior points with finite low. -/
structure Variation (z : ℕ → Shot R K) (s r) (D : Response R) : Prop where
  bound : D.hsSq ≤ 2 * lowVal z (s,r)
  reached : ∃ u : ℕ → ℕ, StrictMono u ∧ FirstOrder (map u atTop) z s r D

variable {z : ℕ → Shot R K}

lemma FirstOrder.finer {D} {l l' : Filter ℕ}
    (h : FirstOrder l z s r D) (le : l' ≤ l) :
    FirstOrder l' z s r D := by
  obtain ⟨e,pe,t⟩ := h
  refine ⟨e,pe,fun f hf => ?_⟩
  obtain ⟨A,g⟩ := t f hf
  exact ⟨A,fun X hX a ha => le (g X hX a ha)⟩

def Admiss.study (h : Admiss ρ i atTop z) (hk : 0 < K)
    (U : Ultrafilter ℕ) (le : (U : Filter ℕ) ≤ atTop) : Study R :=
  ⟨ℕ,U,K,hk,ρ,i,z,h.comp (tendsto_id.mono_left le)⟩

lemma SkyBeacon.of_first (bcn : SkyBeacon b C)
    (h : Admiss ρ i atTop z) (hk : 0 < K) (hs : s < 0) (hr : r < 0)
    {D} {l : Filter ℕ} [l.NeBot] (le : l ≤ atTop) (f : FirstOrder l z s r D) :
    D.pair C = -(i * √(profile s r)) :=
  bcn.pairing (h.study hk (Ultrafilter.of l) ((Ultrafilter.of_le l).trans le))
    hs hr (f.finer (Ultrafilter.of_le l))

theorem SkyBeacon.pair (bcn : SkyBeacon b C)
    (h : Admiss ρ i atTop z) (hk : 0 < K) (hs : s < 0) (hr : r < 0)
    {D} (v : Variation z s r D) :
    D.pair C = -(i * √(profile s r)) := by
  obtain ⟨_,m,f⟩ := v.reached
  exact bcn.of_first h hk hs hr m.tendsto_atTop f

variable [Nonempty ι]

theorem SkyBeacon.pointwise (bcn : SkyBeacon b C) : Pointwise R b := by
  intro ρ i K hk z h s r hs hr a ha
  obtain ⟨u,m,hu⟩ := extraction_of_frequently_atTop ha
  have h' := h.comp m.tendsto_atTop
  obtain ⟨_,D,n,d,f⟩ := h'.first_subseq hk hs hr ((Upper.const _).cover (.of_forall hu))
  have g := D.pair_sq_le C
  apply le_trans _ (show C.hsSq * (2*a) ≤ _ by rw [bcn.mass]; exact le_of_eq (by ring))
  apply le_trans _ (mul_le_mul_of_nonneg_left d C.hsSq_nonneg)
  rw [bcn.of_first h' hk hs hr n.tendsto_atTop f, neg_sq, mul_pow, Real.sq_sqrt (profile_pos ..).le] at g
  exact g

private lemma pass {u v : ℕ → ℕ} {f : ℕ → ℝ} {a : ℝ}
    (h : Upper (map v atTop) (fun i => f (u i)) a) :
    Upper (map (u ∘ v) atTop) f a := h

/-- Can pass to any subsequence for which the surplus is
asymptotically bounded by the finite liminf. -/
theorem Admiss.further (h : Admiss ρ i atTop z) (hk : 0 < K)
    (hs : s < 0) (hr : r < 0)
    {u : ℕ → ℕ} (m : StrictMono u)
    (hu : Upper atTop (fun j => (z (u j)).S s r) (lowVal z (s,r))) :
    ∃ (v : ℕ → ℕ) (D : Response R), StrictMono v ∧ Variation z s r D ∧
      FirstOrder (map (u ∘ v) atTop) z s r D := by
  obtain ⟨v,D,n,d,f⟩ := (h.comp m.tendsto_atTop).first_subseq hk hs hr hu
  have f' : FirstOrder (map (u ∘ v) atTop) z s r D := by
    obtain ⟨e,pe,t⟩ := f
    refine ⟨e,pe,fun g hg => ?_⟩
    obtain ⟨A,k⟩ := t g hg
    exact ⟨A,fun X hX => pass (k X hX)⟩
  exact ⟨v,D,n,⟨d,_,m.comp n,f'⟩,f'⟩

theorem Admiss.variation (h : Admiss ρ i atTop z) (hk : 0 < K)
    (hs : s < 0) (hr : r < 0) (fin : low z (s,r) < ∞) : ∃ D, Variation z s r D := by
  let v := lowVal z (s,r)
  have g (m : ℕ) : ∃ᶠ n in atTop, (z n).S s r < v + 1/(m+1) :=
    h.hits hs hr fin (lt_add_of_pos_right _ (by positivity))
  obtain ⟨u,m,hu⟩ := extraction_forall_of_frequently g
  have t : Upper atTop (fun j => (z (u j)).S s r) v := by
    intro a ha
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
      (sub_pos.mpr ha)] with j hj
    exact (hu j).le.trans (le_sub_iff_add_le'.mp hj)
  obtain ⟨_,_,_,w,_⟩ := h.further hk hs hr m t
  exact ⟨_,w⟩

/-- Real majorant. Nonnegative on interior with finite low;
other values junk (a.e. irrelevant). -/
def allowance (z : ℕ → Shot R K) (i b : ℝ) (p : ℝ × ℝ) :=
  2 * lowVal z p - (i-b/2) * profile p.1 p.2

namespace Admiss

variable (h : Admiss ρ i atTop z)
include h

lemma allowance_integrable (b : ℝ) : Integrable (allowance z i b) law2 :=
  (h.integrable_low.const_mul _).sub (profile_integrable.const_mul _)

lemma allowance_integral (b : ℝ) :
    (∫ p, allowance z i b p ∂law2) ≤ (b-ρ)/2 := by
  unfold allowance
  rw [integral_sub (h.integrable_low.const_mul _) (profile_integrable.const_mul _),
    integral_const_mul,integral_const_mul,profile_integral]
  have e := h.integral_low
  unfold budget at e
  linarith

variable (bcn : SkyBeacon b C) (hk : 0 < K)
include bcn hk

omit [Nonempty ι] in
theorem projection {D} (hs : s < 0) (hr : r < 0)
    (v : Variation z s r D) (hb : 0 < b) :
    hsSq (D + (i/(2*b)*√(profile s r)) • C) ≤
      2*(lowVal z (s,r) - i^2/(4*b)*profile s r) := by
  rw [hsSq_shift,bcn.pair h hk hs hr v,bcn.mass]
  apply le_trans (add_le_add (add_le_add v.bound le_rfl) le_rfl)
  field_simp
  linear_combination -4*i^2 * Real.sq_sqrt (profile_pos s r).le

omit [Nonempty ι] in
theorem rigid {D} (hs : s < 0) (hr : r < 0)
    (v : Variation z s r D) :
    hsSq (D + (√(profile s r)/2) • C) ≤ allowance z i b (s,r) := by
  rw [hsSq_shift,bcn.pair h hk hs hr v,bcn.mass,allowance]
  linear_combination v.bound - (i-b/2)*Real.sq_sqrt (profile_pos s r).le

lemma allowance_nonneg (hs : s < 0) (hr : r < 0)
    (fin : low z (s,r) < ∞) : 0 ≤ allowance z i b (s,r) := by
  obtain ⟨D,v⟩ := h.variation hk hs hr fin
  exact (hsSq_nonneg _).trans (h.rigid bcn hk hs hr v)

lemma allowance_ae : ∀ᵐ p ∂law2, 0 ≤ allowance z i b p := by
  filter_upwards [law2_neg,h.low_finite] with p hp fin
  exact h.allowance_nonneg bcn hk hp.1 hp.2 fin

end Admiss
end OAI.NumberTheory.Langlands.BlochKato.SR
