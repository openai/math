module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Triangle
import OAI.NumberTheory.BSD.RADCOM.MRP.PackAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Approximation with uniform rectangle count
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {T : Tower} {C : Sheet} {W : World T C} {R : ℕ}

theorem thin_exists {η : ℝ} (hη : 0 < η) :
    ∃ t, Thin t ∧ t ≤ η ∧ ∃ n : ℕ, 0 < n ∧ n * t = 8 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 8 (8/η))
  have hn8 : 8 < (n : ℝ) := (max_lt_iff.mp hn).1
  have hn0 : 0 < (n : ℝ) := by linarith
  refine ⟨8 / n, ⟨by positivity, (div_lt_one hn0).mpr hn8, ?_⟩,
    (div_le_iff₀' hn0).mpr ((div_lt_iff₀ hη).mp (max_lt_iff.mp hn).2).le,
    n, by exact_mod_cast hn0, by field_simp⟩
  simp

namespace Layout.Ready

variable [C.Tensor] [C.Length] [C.Linear KB] [W.Good] [C.Rectangle] {L : Layout R} (h : L.Ready W)
  (htri : TensorTriangles W.empty W.k W.pool) {t} (ht : Thin t)

include h htri ht

private theorem one_color (c : Bool) (k : ℤ) :
    ∃ U, (L.test W 4).pack.Simple 1 U ∧ (L.test W 4).T ≤ U ∧
      ∀ i j : Pos R, i.1 = c → j.1 = c → U i j = (L.pair i j).bars W k t := by
  let X (i : Pos R) := if i.1 = c then strip W (L.axis (i, false)) k t
    else ((L.test W 4).pack.l i).full
  let Y (j : Pos R) := if j.1 = c then strip W (L.axis (j, true)) (-k) (1-t)
    else ((L.test W 4).pack.r j).full
  have hx i : X i ≤ ((L.test W 4).pack.l i).full := by
    unfold X
    rw [pack_l]
    split
    · exact ht.le (h.mem _) _
    · exact le_rfl
  have hy j : Y j ≤ ((L.test W 4).pack.r j).full := by
    unfold Y
    rw [pack_r]
    split
    · exact ht.rest.le (h.mem _) _
    · exact le_rfl
  have d (i j : Pos R) (hi : i.1 = c) (hj : j.1 = c) :
      (L.test W 4).pack.cross X Y i j = (L.pair i j).bars W k t := by
    unfold Pack.cross X Y
    rw [ite_eq_left hi, ite_eq_left hj, pack_l, pack_r]; rfl
  refine ⟨_, .cross hx hy, ?_, d⟩
  intro i j
  by_cases hi : i.1 = c
  · by_cases hj : j.1 = c
    · have e := hi.trans hj.symm
      rw [d i j hi hj, T_eq _ _ _ e]
      exact (h.pair e).back_le_bars ht htri k
    · unfold Pack.cross Y
      rw [ite_eq_right hj, Ob.cross_full_right (hx i)]
      exact (h.test 4).T_le i j
  · unfold Pack.cross X
    rw [ite_eq_right hi, Ob.cross_full_left _ (hy j)]
    exact (h.test 4).T_le i j

private theorem many (n : ℕ) :
    ∃ U, (L.test W 4).pack.Simple (2*n) U ∧ (L.test W 4).T ≤ U ∧
      ∀ i j : Pos R, i.1 = j.1 →
        ∀ k : ℕ, k < n → U i j ≤ (L.pair i j).bars W k t := by
  induction n with
  | zero => exact ⟨_, .full _, (h.test 4).T_le, by simp⟩
  | succ n ih =>
    obtain ⟨U, su, hu, u⟩ := ih
    obtain ⟨V, sv, hv, v⟩ := h.one_color htri ht false n
    obtain ⟨Z, sz, hz, z⟩ := h.one_color htri ht true n
    rw [Nat.mul_succ]
    refine ⟨_, su.inf (sv.inf sz), le_inf hu (le_inf hv hz), ?_⟩
    intro i j e k hk
    change U i j ⊓ (V i j ⊓ Z i j) ≤ _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with g|rfl
    · exact inf_le_left.trans (u i j e k g)
    · refine inf_le_right.trans ?_
      cases c : j.1
      · exact inf_le_left.trans (v i j (e.trans c) c).le
      · exact inf_le_right.trans (z i j (e.trans c) c).le

variable [HMat.RegionTheory] [C.Ranked] [C.PureRects] [C.ProductLength]

theorem approx {η : ℝ} (hη : t ≤ η)
    {n : ℕ} (hn : 0 < n) (he : n * t = 8) :
    (L.test W 4).Approx (2*n) η := by
  have hη0 := ht.pos.le.trans hη
  constructor
  · exact (Pack.Simple.bot.mono (by omega)).approx hη0
  obtain ⟨U, s, hu, u⟩ := h.many htri ht n
  refine ⟨U, s, hu, ?_⟩
  intro i j
  by_cases e : i.1 = j.1
  · have d := hu i j
    rw [T_eq _ _ _ e] at *
    refine ((h.pair e).excess htri ht he d (u i j e)).trans (add_le_add le_rfl ?_)
    rw [h.rk_pair e]
    linarith
  · have d : (L.test W 4).T i j = (L.test W 4).pack.full i j := ite_eq_right e
    rw [d]
    exact (len_mono (s.le_full i j)).trans
      (le_add_of_nonneg_right (mul_nonneg hη0 (Cut.len_nonneg _)))

end Layout.Ready
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
