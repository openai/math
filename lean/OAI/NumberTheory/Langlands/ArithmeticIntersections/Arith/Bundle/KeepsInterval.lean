module

public import OAI.NumberTheory.Langlands.KeepsOpt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

/-!
# Passing optimizer retention to coherent intervals
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith}

private theorem payoff_cons (A : R.Bundle) (J : CutTilt A.Cut) z x p :
    A.payoff (z::J) x p = A.payoff J x p + ((z.1 : ℝ) * rk (z.2 ⊓ p) : ℝ) := by
  simp only [payoff, List.map_cons, List.sum_cons, EReal.coe_add, sub_eq_add_neg]
  ac_rfl

/-- A closed optimization subset gives one on a lattice interval
with compatible ranks and degrees. -/
theorem KeepsOpt.interval [R.Coherent] {A B : R.Bundle} {s}
    (h : B.KeepsOpt s) (f : A.Cut → B.Cut)
    (hi : ∀ p q, f (p ⊓ q) = f p ⊓ f q)
    (hs : ∀ p q, f (p ⊔ q) = f p ⊔ f q)
    (hr : ∀ p, rk (f p) = rk (f ⊥) + rk p)
    (c : ℝ) (hd : ∀ p, B.d (f p) = c + A.d p)
    (surj : Set.Icc (f ⊥) (f ⊤) ⊆ Set.range f)
    (hbot : f ⊥ ∈ s) (htop : f ⊤ ∈ s) :
    A.KeepsOpt (f ⁻¹' s) := by
  have hm : Monotone f := fun _ _ hp =>
    inf_eq_left.mp (by rw [← hi, inf_eq_left.mpr hp])
  have he : Isometry f := by
    have hg (p q) : gap (f p) (f q) = gap p q := by
      rw [gap, ← hi, hr p, hr (p ⊓ q), add_sub_add_left_eq_sub, gap]
    exact isometry_iff_dist_eq.mpr fun p q => by rw [dist_eq_rdist, dist_eq_rdist,
      rdist, hg, hg, rdist]
  refine ⟨h.closed.preimage he.continuous, hbot, htop,
    fun {_ _} hp hq => Set.mem_preimage.mpr ((hs ..).symm ▸ h.sup hp hq),
    fun {_ _} hp hq => Set.mem_preimage.mpr ((hi ..).symm ▸ h.inf hp hq), ?_⟩
  intro J hJ x
  have shift : ∃ d : ℝ, ∀ p,
      B.payoff (J.refMap f) x (f p) = A.payoff J x p + d := by
    clear hJ
    induction J with
    | nil =>
      refine ⟨c - x * rk (f ⊥), fun p => ?_⟩
      simp only [CutTilt.refMap, payoff, List.map_nil, List.sum_nil, EReal.coe_zero, add_zero]
      rw [hd, hr p, mul_add, add_comm _ (A.d p)]
      simp only [sub_eq_add_neg, add_assoc, ← EReal.coe_add, ← EReal.coe_neg]
      congr 2
      ring
    | cons z J ih =>
      obtain ⟨d, ih⟩ := ih
      refine ⟨d + z.1 * rk (f ⊥), fun p => ?_⟩
      rw [CutTilt.refMap_cons, payoff_cons, ih, payoff_cons]
      simp only
      rw [← hi, hr, mul_add, EReal.coe_add, EReal.coe_add]
      ac_rfl
  have hb : B.d (f ⊥) ≠ ⊥ := by rw [hd, d_bot, add_zero]; simp
  obtain ⟨q,hq,hqi,hqe⟩ := h.optimum_Icc hbot htop (hm bot_le) hb
    (J.refMap f) ((J.uses_refMap ..).mpr hJ) x
  obtain ⟨p,rfl⟩ := surj hqi
  refine ⟨p,hq,le_antisymm (le_iSup (A.payoff J x) _) (iSup_le fun z => ?_)⟩
  obtain ⟨d, e⟩ := shift
  change A.payoff _ _ _ ≤ _
  apply (EReal.addLECancellable_coe d).add_le_add_iff_right.mp
  simpa [e] using hqe (f z) ⟨hm bot_le, hm le_top⟩

variable [R.Coherent] {A B : R.Bundle} {s : Set B.Cut}

theorem KeepsOpt.push (h : B.KeepsOpt s) {f : Mor A.obj B.obj}
    (hf : f.SatMono) (hr : (A.map B f).range ∈ s) :
    A.KeepsOpt ((A.map B f).push ⁻¹' s) := by
  have hm := (A.monic_map_iff B f).mpr hf.monic
  refine h.interval _ hm.push_inf (Mor.push_sup _) (fun p => ?_)
    0 (fun p => by rw [A.d_push B hf, EReal.coe_zero, zero_add]) ?_ ?_ ?_
  · rw [Mor.push_bot, Sb.rk_bot, zero_add]
    exact (len R.G).sb_push_monic hm p
  · rintro p ⟨-,hp⟩
    rw [Mor.push_top] at hp
    exact ⟨_, (Mor.push_pull _ p).trans (inf_eq_left.mpr hp)⟩
  · rw [Mor.push_bot]
    exact h.bot
  · rwa [Mor.push_top]


theorem KeepsOpt.pull (h : B.KeepsOpt s) {f : Mor B.obj A.obj}
    (hf : f.Epic) (hr : (B.map A f).ker ∈ s) :
    A.KeepsOpt ((B.map A f).pull ⁻¹' s) := by
  have he := B.epic_map A hf
  refine h.interval _ (Mor.pull_inf _) he.pull_sup ?_
    (R.deg f.ker.obj) (fun p => by rw [B.d_pull A hf, (B.isSat_ker A f).d_eq]) ?_ ?_ ?_
  · intro p
    rw [Mor.pull_bot]
    rw [add_comm]
    change (len R.G).sb _ = _
    rw [Length.sb_pull, he.range, inf_top_eq]
    rfl
  · rintro p ⟨hp,-⟩
    rw [Mor.pull_bot] at hp
    exact ⟨_, (Mor.pull_push _ p).trans (sup_eq_left.mpr hp)⟩
  · rwa [Mor.pull_bot]
  · rw [Mor.pull_top]; exact h.top

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
