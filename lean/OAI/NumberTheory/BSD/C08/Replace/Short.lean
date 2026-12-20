module
public import OAI.NumberTheory.BSD.C03.Place.Bare
import OAI.NumberTheory.BSD.C03.Place.Prefix

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} (v : A.BarePlace)

variable {s t : ℝ} {X Y Z : A.C.Obj}

private theorem deg_rexact {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.RExact g) :
    A.degree Y = A.degree Z + A.dlen f.range := by
  rw [← A.dlen_range_add_ker g, Hom.range_eq_top.mpr h.2, A.dlen_top, ← h.1]

theorem degree_red_add_le (hs : 0 ≤ s) (ht : 0 ≤ t) (X : A.C.Obj) :
    A.degree ((v.red (s+t)).obj X) ≤ A.degree ((v.red s).obj X) + A.degree ((v.red t).obj X) := by
  let f := v.earlier hs ht rfl X
  have e : f.RExact (v.shorter (le_add_of_nonneg_right ht) X) :=
    ⟨v.earlier_exact .., v.shorter_surjective _ _⟩
  rw [deg_rexact e]
  have v0 : len f.ker = 0 :=
    le_antisymm (f.ker.len_le_vol.trans (by rw [vol_SH, vol_red])) f.ker.len_nonneg
  refine add_le_add le_rfl ((le_add_of_nonneg_right (A.dlen_nonneg v0)).trans ?_)
  rw [A.dlen_range_add_ker, degree_SH, vol_red, mul_zero, add_zero]

open Filter Topology

theorem degree_red_le_of_small (X : A.C.Obj) {c : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), A.degree ((v.red t).obj X) ≤ t * c)
    (t : ℝ) :
    A.degree ((v.red t).obj X) ≤ max t 0 * c := by
  have nonpos (u : ℝ) (hu : u ≤ 0) : A.degree ((v.red u).obj X) = 0 :=
    A.degree_zero (v.subsingleton_red hu X)
  rcases le_or_gt t 0 with ht|ht
  · rw [nonpos t ht, max_eq_right ht, zero_mul]
  rw [max_eq_left ht.le]
  obtain ⟨δ,hδ,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt (t / δ)
  have hn0 : (0:ℝ) < n := lt_trans (div_pos ht hδ) hn
  let s := t / n
  have hs : 0 < s := div_pos ht hn0
  have hsd : s < δ := (div_lt_iff₀' hn0).mpr ((div_lt_iff₀ hδ).mp hn)
  have bd (k : ℕ) : A.degree ((v.red (k*s)).obj X) ≤ (k*s) * c := by
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul, zero_mul, nonpos _ le_rfl]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_mul]
      exact (v.degree_red_add_le (by positivity) hs.le X).trans
        (add_le_add ih (hsmall ⟨hs,hsd⟩))
  simpa only [s, mul_div_cancel₀ _ hn0.ne'] using bd n

theorem degree_red_coker (f : X ⟶ₒ Y) (t : ℝ) :
    A.degree ((v.red t).obj f.range.quot) =
      A.degree ((v.red t).obj Y) - A.dlen ((v.red t).map f).range :=
  eq_sub_of_add_eq (deg_rexact ((v.red t).map_rexact f.rexact_range)).symm

theorem degree_red_quot (U : X.Cut) (t : ℝ) :
    A.degree ((v.red t).obj U.quot) =
      A.degree ((v.red t).obj X) - A.dlen ((v.red t).cut U) :=
  eq_sub_of_add_eq (deg_rexact ((v.red t).map_rexact U.short.rexact)).symm

variable {ι : Type} [Finite ι] {B : ι → A.C.Obj}

theorem degree_red_coker_pi (f : ∀ i, X ⟶ₒ B i) (t : ℝ) :
    A.degree ((v.red t).obj (Hom.pi f).range.quot) =
      A.degree (A.C.pi fun i => (v.red t).obj (B i)) -
        A.dlen (Hom.pi fun i => (v.red t).map (f i)).range := by
  let e := (v.red t).piIso B
  have g : (Hom.pi fun i => (v.red t).map (f i)) =
      e.hom ∘ₒ (v.red t).map (Hom.pi f) := by
    ext x
    funext i
    exact DFunLike.congr_fun ((v.red t).map_comp (Obj.eval B i) (Hom.pi f)) x
  rw [degree_red_coker, g, Hom.range_comp, A.dlen_iso_map, A.degree_iso e]

end OAI.NumberTheory.BSD.AC.BarePlace
