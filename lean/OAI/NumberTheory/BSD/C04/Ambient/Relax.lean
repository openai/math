module

public import OAI.NumberTheory.BSD.C04.Ambient.LocalGap
public import OAI.NumberTheory.BSD.C04.RLim.Gamma

/-!
# Passage to limits

Height relaxation preserves submodularity. Local gaps pass to limits along
any representatives.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter OAI.NumberTheory.BSD.C04
open scoped Topology

namespace OAI.NumberTheory.BSD.RLim

variable {ι : Type*} {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
variable (r : RLim U k L K)

lemma gamma_submod [UFree U] {c : ∀ i, L i → WithTop ℝ}
    (ht : Tight U c) (h : ∀ᶠ i in (U : Filter ι), Submod (c i)) :
    Submod (r.gamma c) := by
  intro X Y
  obtain ⟨x, rfl, hx⟩ := r.gamma_opt ht X
  obtain ⟨y, rfl, hy⟩ := r.gamma_opt ht Y
  rw [← r.lim_inf, ← r.lim_sup]
  exact (add_le_add (r.gamma_le ht (ht.tendsto _)) (r.gamma_le ht (ht.tendsto _))).trans
    (le_of_tendsto_of_tendsto ((ht.tendsto _).add (ht.tendsto _)) (hx.add hy)
      (h.mono fun i hi => hi (x i) (y i)))

def limGap (g : ∀ i, ℝ → L i → L i → ℝ) (d : ℝ) (x y : K) : ℝ :=
  limUnder U fun i => k i * g i d (r.rep x i) (r.rep y i)

variable {g : ∀ i, ℝ → L i → L i → ℝ} (h : ∀ᶠ i in (U : Filter ι), IsLocalGap (g i))

include h

lemma tendsto_limGap (d x y) :
    Tendsto (fun i => k i * g i d (x i) (y i)) U (𝓝 (r.limGap g d (r.lim x) (r.lim y))) := by
  let f (x y : ∀ i, L i) i := k i * g i d (x i) (y i)
  have ht (x y) : Tendsto (f x y) U (𝓝 (limUnder U (f x y))) := by
    apply ultra_tendsto
    · refine ⟨0, ?_⟩
      exact (h.and r.nonneg).mono fun _ hi => mul_nonneg hi.2 (hi.1.nonneg ..)
    · refine ((r.tendsto_gap x y).const_mul (max d 0)).isBoundedUnder_le.mono_le ?_
      exact (h.and r.nonneg).mono fun _ hi =>
        (mul_le_mul_of_nonneg_left (hi.1.le_gap ..) hi.2).trans_eq (mul_left_comm ..)
  have hm (x y x' y') (hx : r.lim x = r.lim x') (hy : r.lim y = r.lim y') :
      limUnder U (f x y) ≤ limUnder U (f x' y') := by
    have e := ((r.tendsto_gap x x').add (r.tendsto_gap y' y)).const_mul (max d 0)
    rw [hx, hy, gap_self, gap_self, add_zero, mul_zero] at e
    refine sub_nonpos.mp (le_of_tendsto_of_tendsto ((ht _ _).sub (ht _ _)) e ?_)
    filter_upwards [h, r.nonneg] with i hi hk
    unfold f
    rw [← mul_sub, ← mul_add, mul_left_comm (max d 0)]
    exact mul_le_mul_of_nonneg_left (hi.sub_le ..) hk
  have e : r.limGap g d (r.lim x) (r.lim y) = limUnder U (f x y) :=
    le_antisymm (hm _ _ _ _ (r.lim_rep _) (r.lim_rep _))
      (hm _ _ _ _ (r.lim_rep _).symm (r.lim_rep _).symm)
  rw [e]
  exact ht _ _

lemma isLocalGap_limGap : IsLocalGap (r.limGap g) := by
  have H := h.and r.nonneg
  have T := r.tendsto_limGap h
  constructor
  · exact fun d X Y => r.induction X fun _ => r.induction Y fun _ =>
      ge_of_tendsto (T ..) (H.mono fun _ hi => mul_nonneg hi.2 (hi.1.nonneg ..))
  · exact fun d X Y => r.induction X fun _ => r.induction Y fun _ =>
      le_of_tendsto_of_tendsto (T ..) ((r.tendsto_gap ..).const_mul _)
        (H.mono fun _ hi => (mul_le_mul_of_nonneg_left (hi.1.le_gap ..) hi.2).trans_eq
          (mul_left_comm ..))
  · refine fun d X Y => r.induction X fun x => r.induction Y fun y => ?_
    refine tendsto_nhds_unique_of_eventuallyEq ((T ..).sub (T ..))
      (((r.tendsto_len _).sub (r.tendsto_len _)).const_mul _) ?_
    filter_upwards [h] with i hi
    rw [← mul_sub, ← mul_sub, hi.sub_rev, mul_left_comm]
  · exact fun d X Y Z => r.induction X fun _ => r.induction Y fun _ => r.induction Z fun _ =>
      le_of_tendsto_of_tendsto (T ..) ((T ..).add (T ..))
        (H.mono fun _ hi => (mul_le_mul_of_nonneg_left (hi.1.triangle ..) hi.2).trans_eq
          (mul_add ..))
  · exact fun hd X Y => r.induction X fun _ => r.induction Y fun _ =>
      le_of_tendsto_of_tendsto (T ..) (T ..)
        (H.mono fun _ hi => mul_le_mul_of_nonneg_left (hi.1.mono_d hd ..) hi.2)
  · refine fun hd X Y => r.induction X fun x => r.induction Y fun y => ?_
    refine le_of_tendsto_of_tendsto ((T ..).sub (T ..)) ((r.tendsto_gap ..).const_mul _) ?_
    filter_upwards [h, r.nonneg] with i hi hk
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (hi.sub_d hd ..) hk).trans_eq (mul_left_comm ..)

end OAI.NumberTheory.BSD.RLim
