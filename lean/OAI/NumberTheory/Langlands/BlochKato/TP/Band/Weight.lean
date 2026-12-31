module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Partitions
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Mass

/-! # Sampling weights -/

@[expose] public section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Band

variable {I : Band}

/-- Sampling weight using the left endpoint. -/
def weight (I : Band) (d : ℕ) := I.lo ^ d * I.mass d

theorem weight_nonneg (h : I.Pos) (d : ℕ) : 0 ≤ I.weight d :=
  mul_nonneg (pow_nonneg I.lo_nonneg _) (mass_nonneg h _)

theorem weight_bound (h : I.Pos) (d : ℕ) : I.weight d ≤ I.mass 0 := by
  rw [weight, mass, mass, ← integral_const_mul]
  refine integral_mono (continuousOn_const.mul (h.continuousOn_inv_pow _))
    (h.continuousOn_inv_pow _) ?_
  intro r hr
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ I.lo_nonneg hr.1 _)
    (inv_nonneg.mpr (pow_nonneg (h.pos hr).le _))) ?_
  rw [pow_succ, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ (h.pos hr).ne')]
  simp

private theorem weight_lower (h : I.Pos) (d : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hle : a * I.hi ≤ I.lo) : a ^ d * I.mass 0 ≤ I.weight d := by
  rw [weight, mass, mass, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (continuousOn_const.mul (h.continuousOn_inv_pow _))
    (continuousOn_const.mul (h.continuousOn_inv_pow _)) ?_
  intro r hr
  have he := (mul_le_mul_of_nonneg_left hr.2 ha).trans hle
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg ha (h.pos hr).le) he _)
    (inv_nonneg.mpr (pow_nonneg (h.pos hr).le _)))
  rw [mul_pow, mul_assoc, pow_succ r d, mul_inv,
    mul_inv_cancel_left₀ (pow_ne_zero _ (h.pos hr).ne')]
  simp

theorem Tree.total_mass (t : Tree I) (h : I.Pos) (d : ℕ) :
    t.total (fun J => J.mass d) = I.mass d := by
  induction t with
  | tip => rfl
  | fork s _ _ ih jh => rw [Tree.total, ih (h.mono s.left), jh (h.mono s.right), ← s.mass h]

theorem tendsto_weight (h : I.Pos) (d : ℕ) :
    Tendsto (fun t : Tree I => t.total (fun J => J.weight d))
      (fine I) (𝓝 (I.mass 0)) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    have ht : Tendsto (fun a : ℝ => a ^ d * I.mass 0) (𝓝[<] 1) (𝓝 (I.mass 0)) := by
      simpa using (((continuousAt_id (x := (1 : ℝ))).pow d).mul_const
        (I.mass 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    have hp : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a := eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds one_pos)
    obtain ⟨a, hx', ha, ha1⟩ := ((ht.eventually (eventually_gt_nhds hx)).and
      (hp.and self_mem_nhdsWithin)).exists
    change x < a ^ d * I.mass 0 at hx'
    change a < 1 at ha1
    have low := eventually_fine (I := I) (P := fun J => a ^ d * J.mass 0 ≤ J.weight d)
      (mul_pos (sub_pos.mpr ha1) h) (fun J hJ hs =>
        weight_lower (h.mono hJ) d ha.le (by
          have := hs.trans (mul_le_mul_of_nonneg_left (hJ.1.trans J.lo_le_hi)
            (sub_nonneg.mpr ha1.le))
          unfold span at this
          linarith))
    refine low.mono fun t he => hx'.trans_le ?_
    rw [← t.total_mass h, ← Tree.total_mul]
    exact Tree.total_le he
  · intro y hy
    refine Eventually.of_forall (fun t => lt_of_le_of_lt ?_ hy)
    rw [← t.total_mass h]
    exact t.total_mono (fun _ hJ => weight_bound (h.mono hJ) d)

theorem tendsto_mul_weight (h : I.Pos) (d : ℕ) (c : ℝ) :
    Tendsto (fun t : Tree I => t.total (fun J => c * J.weight d))
      (fine I) (𝓝 (c * I.mass 0)) := by
  simp only [Tree.total_mul]
  exact tendsto_const_nhds.mul (tendsto_weight h d)

end OAI.NumberTheory.Langlands.BlochKato.TP.Band
