module

public import OAI.LinearAlgebra.Unitriangular.Norm
public import OAI.Analysis.Nonarchimedean.Reduction

/-!
# Successive approximation along the upper diagonals

* `EntriesIn s g`: matrix over the subring.
* `IntegralThrough d g`: integral through the (d−1)st upper diagonal.

The first `d` diagonals determine products and inverses to the same order.
Once the inner diagonals are integral, correcting the next diagonal reduces
to scalar approximation in the coefficient ring.
-/

@[expose] public section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean

variable {R R' 𝒮 𝒮' : Type*} {n d : ℕ}

section Ring
variable [CommRing R] [CommRing R'] [SetLike 𝒮 R] [SetLike 𝒮' R']

/-- Every entry of the matrix belongs to `s`. -/
def EntriesIn (s : 𝒮) (g : Unitriangular n R) : Prop := ∀ i j, g i j ∈ s

/-- Through upper diagonal `d-1` the entries belong to `s`. -/
def EntriesThrough (s : 𝒮) (d : ℕ) (g : Unitriangular n R) : Prop :=
  ∀ i j, j.val - i.val < d → g i j ∈ s

variable {s : 𝒮} {s' : 𝒮'} {g h : Unitriangular n R}

theorem EntriesIn.entriesThrough (hg : g.EntriesIn s) (d : ℕ) : g.EntriesThrough s d :=
  fun _ _ _ => hg _ _

theorem EntriesThrough.entriesIn (hg : g.EntriesThrough s n) : g.EntriesIn s :=
  fun i j => hg i j (by omega)

theorem EntriesThrough.mono (hg : g.EntriesThrough s d) {d' : ℕ} (hd : d' ≤ d) :
    g.EntriesThrough s d' :=
  fun _ _ hij => hg _ _ (hij.trans_le hd)

theorem EntriesIn.map (hg : g.EntriesIn s) (φ : R →+* R') (hφ : Set.MapsTo φ s s') :
    (map φ g).EntriesIn s' :=
  fun _ _ => hφ (hg _ _)

theorem mul_apply_between (g h : Unitriangular n R) {i j} (hij : i < j) :
    (g * h) i j = g i j + h i j + ∑ k ∈ Finset.Ioo i j, g i k * h k j := by
  rw [add_assoc, mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_univ _⟩),
    diag_one, diag_one, mul_one, one_mul]
  congr 2
  refine Eq.symm (Finset.sum_subset ?_ ?_)
  · intro k hk
    obtain ⟨ha, hb⟩ := Finset.mem_Ioo.mp hk
    simp [ha.ne', hb.ne]
  intro k hk hk'
  simp only [Finset.mem_erase, Finset.mem_Ioo] at hk hk'
  rcases lt_or_gt_of_ne hk.1 with ha | ha
  · rw [g.below_diag_zero ha, zero_mul]
  rw [h.below_diag_zero (by omega : j < k), mul_zero]

variable [SubringClass 𝒮 R]

theorem entriesIn_one : (1 : Unitriangular n R).EntriesIn s := by
  intro i j
  rw [one_apply]
  split
  · exact one_mem _
  · exact zero_mem _

/-- Entries on the next upper diagonal add modulo the subring. -/
theorem EntriesThrough.mul_sub (hg : g.EntriesThrough s d) (hh : h.EntriesThrough s d)
    {i j : Fin n} (hd : j.val - i.val ≤ d) :
    (g * h) i j - g i j - h i j ∈ s := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [mul_apply_between _ _ hij, sub_sub, add_sub_cancel_left]
    apply sum_mem
    intro k hk
    obtain ⟨ha, hb⟩ := Finset.mem_Ioo.mp hk
    exact mul_mem (hg _ _ (by omega)) (hh _ _ (by omega))
  · simp [neg_mem (one_mem s)]
  · rw [below_diag_zero _ hij, below_diag_zero _ hij, below_diag_zero _ hij, sub_self, sub_self]
    exact zero_mem _

theorem EntriesThrough.mul (hg : g.EntriesThrough s d) (hh : h.EntriesThrough s d) :
    (g * h).EntriesThrough s d := by
  intro i j hd
  simpa only [sub_add_cancel] using
    add_mem (add_mem (hg.mul_sub hh hd.le) (hh i j hd)) (hg i j hd)

theorem EntriesThrough.inv (hg : g.EntriesThrough s d) : g⁻¹.EntriesThrough s d := by
  induction d with
  | zero => exact fun _ _ hd => (Nat.not_lt_zero _ hd).elim
  | succ d ih =>
    intro i j hd
    have hg' := hg.mono (Nat.le_succ d)
    have hm := hg'.mul_sub (ih hg') (Nat.lt_succ_iff.mp hd)
    rw [mul_inv_cancel] at hm
    simpa only [sub_sub_cancel] using sub_mem (sub_mem (entriesIn_one i j) (hg i j hd)) hm

theorem EntriesIn.mul (hg : g.EntriesIn s) (hh : h.EntriesIn s) : (g * h).EntriesIn s :=
  ((hg.entriesThrough n).mul (hh.entriesThrough n)).entriesIn

theorem EntriesIn.inv (hg : g.EntriesIn s) : g⁻¹.EntriesIn s :=
  (hg.entriesThrough n).inv.entriesIn

theorem EntriesIn.div (hg : g.EntriesIn s) (hh : h.EntriesIn s) : (g / h).EntriesIn s :=
  div_eq_mul_inv g h ▸ hg.mul hh.inv

end Ring

section Norm

variable [NormedCommRing R] [NormedCommRing R'] {g h : Unitriangular n R}

/-- Integrality through the (d−1)st upper diagonal. -/
def IntegralThrough (d : ℕ) (g : Unitriangular n R) : Prop :=
  ∀ i j, j.val - i.val < d → ‖g i j‖ ≤ 1

theorem IntegralThrough.map (hg : g.IntegralThrough d) (φ : R →+* R')
    (hφ : ∀ x, ‖x‖ ≤ 1 → ‖φ x‖ ≤ 1) : (map φ g).IntegralThrough d :=
  fun _ _ hd => hφ _ (hg _ _ hd)

variable [NormOneLeOne R]

theorem integralThrough_of_norm_le_one (hg : ‖g‖ ≤ 1) (d : ℕ) : g.IntegralThrough d :=
  fun _ _ _ => norm_le_one_iff.mp hg _ _

theorem IntegralThrough.norm_le_one (hg : g.IntegralThrough n) : ‖g‖ ≤ 1 :=
  norm_le_one_iff.mpr (fun i j => hg i j (by omega))

variable [IsUltrametricDist R]

theorem IntegralThrough.entriesThrough (hg : g.IntegralThrough d) :
    g.EntriesThrough (UnitBall.subring R) d := hg

theorem IntegralThrough.norm_mul_sub (hg : g.IntegralThrough d) (hh : h.IntegralThrough d)
    {i j : Fin n} (hd : j.val - i.val = d) :
    ‖(g * h) i j - g i j - h i j‖ ≤ 1 :=
  hg.entriesThrough.mul_sub hh.entriesThrough hd.le

theorem IntegralThrough.mul (hg : g.IntegralThrough d)
    (hh : h.IntegralThrough d) : (g * h).IntegralThrough d :=
  hg.entriesThrough.mul hh.entriesThrough

theorem IntegralThrough.inv (hg : g.IntegralThrough d) : g⁻¹.IntegralThrough d :=
  hg.entriesThrough.inv

/-- Find a matrix `h` over one of the given subrings with `g / h` integral.
The hypothesis allows enlarging the subring to approximate one entry of the
ratio when all diagonals closer to the main diagonal are already integral. -/
theorem exists_integral_ratio_of_entries {α : Type*} (s : α → Subring R) (a₀ : α)
    (g : Unitriangular n R)
    (step : ∀ (a : α) (h : Unitriangular n R), h.EntriesIn (s a) →
      ∀ i j : Fin n, i < j → (g / h).IntegralThrough (j.val - i.val) →
        ∃ a', s a ≤ s a' ∧ ∃ x ∈ s a', ‖(g / h) i j - x‖ ≤ 1) :
    ∃ a h, EntriesIn (s a) h ∧ ‖g / h‖ ≤ 1 := by
  classical
  suffices aux : ∀ d, ∃ a h, EntriesIn (s a) h ∧ (g / h).IntegralThrough d by
    obtain ⟨a, h, hh, hl⟩ := aux n
    exact ⟨a, h, hh, hl.norm_le_one⟩
  intro d
  induction d with
  | zero => exact ⟨a₀, 1, entriesIn_one, fun i j hij => by omega⟩
  | succ d ih =>
    obtain ⟨a, h, hh, hl⟩ := ih
    -- Gather simultaneous scalar approximations, enlarging a finite number of times.
    have gather (c : Finset (UpperIndex n)) : ∃ b, h.EntriesIn (s b) ∧
        ∀ ij ∈ c, ∃ x ∈ s b,
          (ij.val.2.val - ij.val.1.val ≤ d →
            ‖(g / h) ij.val.1 ij.val.2 - x‖ ≤ 1) := by
      induction c using Finset.induction_on with
      | empty => exact ⟨a, hh, by simp⟩
      | @insert ij c _ ih =>
        obtain ⟨b, hb, hc⟩ := ih
        rcases ij with ⟨⟨i, j⟩, hij⟩
        obtain ⟨b', hb', hx⟩ : ∃ b', s b ≤ s b' ∧ ∃ x ∈ s b',
            (j.val - i.val ≤ d → ‖(g / h) i j - x‖ ≤ 1) := by
          by_cases hd : j.val - i.val ≤ d
          · obtain ⟨b', hb', x, hx, hnx⟩ := step b h hb i j hij
              (fun _ _ hlt => hl _ _ (hlt.trans_le hd))
            exact ⟨b', hb', x, hx, fun _ => hnx⟩
          · exact ⟨b, le_rfl, 0, zero_mem _, fun hd' => (hd hd').elim⟩
        refine ⟨b', fun _ _ => hb' (hb _ _), fun kl hkl => ?_⟩
        rcases Finset.mem_insert.mp hkl with rfl | hkl
        · exact hx
        obtain ⟨y, hy, hny⟩ := hc kl hkl
        exact ⟨y, hb' hy, hny⟩
    obtain ⟨b, hb, all⟩ := gather Finset.univ
    choose x hx hnx using fun ij => all ij (Finset.mem_univ _)
    let u := ofUpper x
    have hu (i j : Fin n) : u i j ∈ s b ∧
        (j.val - i.val ≤ d → (g / h) i j - u i j ∈ UnitBall.subring R) := by
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [ofUpper_apply _ hij]
        exact ⟨hx _, hnx ⟨(i, j), hij⟩⟩
      · simp
      · simp [below_diag_zero _ hij]
    have hul : u.EntriesThrough (UnitBall.subring R) d := by
      intro i j hd
      simpa only [sub_sub_cancel] using sub_mem (hl.entriesThrough i j hd) ((hu i j).2 hd.le)
    refine ⟨b, u * h, EntriesIn.mul (fun i j => (hu i j).1) hb, ?_⟩
    rw [show g / (u * h) = g / h / u by simp [div_eq_mul_inv, mul_assoc]]
    have hl' : (g / h / u).EntriesThrough (UnitBall.subring R) d := hl.entriesThrough.mul hul.inv
    intro i j hd
    have hd' : j.val - i.val ≤ d := Nat.lt_succ_iff.mp hd
    have hm := hl'.mul_sub hul hd'
    rw [div_mul_cancel, sub_right_comm] at hm
    have := sub_mem ((hu i j).2 hd') hm
    rw [sub_sub_cancel] at this
    exact this

end Norm

end OAI.LinearAlgebra.Unitriangular
