module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Cost

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open Band

section
variable [M : World] [Arith M] [BandRules M] {e : ★ Engine} (b : Base e)

private def room (Y : b.Orb Unit) (K : Band) :=
  size (⊤ : b.Obj (K.line Unit)) - size (band K Y)

private theorem rinse {d : ★ ℝ} (hd : Limited d)
    (Y : b.Orb Unit)
    (h : ∀ K : Band, K.hi ≤ 0 → K.right (r e) - (K.left (r e) + K.left (r e)) < d →
      band K Y = ⊤)
    (K : Band) (hi : K.hi ≤ 0) (lo : -d ≤ K.left (r e)) : band K Y = ⊤ := by
  have top (J : Band) : size (⊤ : b.Obj (J.line Unit)) =
      2 * (J.right (r e) - J.left (r e)) := by
    simp [mass_line,r]
  have lm := level_mono b.huge.nonneg
  have estimate (n : ℕ) : n * room b Y K ≤ 6 * (K.right (r e) - K.left (r e)) := by
    induction n generalizing K with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (K.left_le_right b.huge.nonneg))
    | succ n ih =>
      let l := K.left (r e)
      let u := K.right (r e)
      have cheap : room b Y K ≤ 2 * (u-l) := by
        rw [room,top]
        exact sub_le_self _ (size_nonneg _)
      have lu : l ≤ u := K.left_le_right b.huge.nonneg
      change _ ≤ 6 * (u - l)
      change -d ≤ l at lo
      rcases lu.eq_or_lt with eq | lt
      · rw [eq,sub_self,mul_zero] at cheap ⊢
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) cheap
      let m := (l + u + u) / 3
      have lm' : l < m := by dsimp only [m]; linarith only [lt]
      have mu : m < u := by dsimp only [m]; linarith only [lt]
      have sum : m + m + m = l + u + u := by dsimp only [m]; ring
      have tm : trim m = m := by
        have a := congrArg trim sum
        rw [map_add,map_add,map_add,map_add] at a
        rw [show trim l = l by exact trim_left _, show trim u = u by exact trim_right _] at a
        linarith only [a,sum]
      obtain ⟨m₀,t⟩ := exists_level (show Huge (r e) from b.huge) m
      rw [tm] at t
      obtain ⟨L,ll,lr⟩ := exists_mk (lm.reflect_lt (show level (r e) K.lo < level (r e) m₀ from
        lm'.trans_eq t.symm)).le
      obtain ⟨R,rl,rr⟩ := exists_mk (lm.reflect_lt (show level (r e) m₀ < level (r e) K.hi from
        t.trans_lt mu)).le
      have split : K.Split L R := ⟨ll.symm,lr.trans rl.symm,rr⟩
      have ll' : L.left (r e) = l := congrArg (level (r e)) ll
      have lr' : L.right (r e) = m := (congrArg (level (r e)) lr).trans t
      have rl' : R.left (r e) = m := (congrArg (level (r e)) rl).trans t
      have rr' : R.right (r e) = u := congrArg (level (r e)) rr
      have hot := h R (rr.le.trans hi) (by rw [rl',rr']; linarith only [lm',lo,sum,mu])
      have eq : room b Y K = room b Y L := by
        rw [room, room, ← band_split split, hot, top, top, top, rl', rr', ll', lr']
        change 2 * (u-l) - _ = _
        ring
      rw [Nat.cast_succ,add_mul,one_mul]
      have save := ih L ((hi_mono split.left).trans hi) (ll'.symm ▸ lo)
      rw [← eq, ll', lr'] at save
      linarith only [save,sum,cheap]
  refine eq_of_size_le le_top ?_
  rw [← sub_nonpos]
  change room b Y K ≤ 0
  by_contra! cost
  have tp : ¬ Tiny (room b Y K) := by
    rw [← trim_zero_iff,room,map_sub,size_trim,size_trim]
    exact cost.ne'
  obtain ⟨n,hn⟩ := (((Limited.ofNat 6).mul hd).div tp).exists_nat_gt
  have t := (div_lt_iff₀ cost).mp hn
  have u : K.right (r e) ≤ 0 := (lm hi).trans (map_zero _).le
  linarith only [t,estimate n,lo,u]
end

theorem flood : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e) {β}, Listen β →
    ∀ Y, b.Z ≤ Y →
    scale (pulse (engineK e) β) b.V ≤ Y →
    scale (pulse (engineK e) β) (conj b.V) ≤ Y →
    ∃ K, K.left (r e) = -(1 - trim β) ∧ K.right (r e) = 0 ∧
      band K b.Z = ⊥ ∧ band K Y = ⊤ ∧
      2 * (1 - trim β) ≤ tally Y := by
  eventually M =>
  intro _ e b β p Y lo le le'
  obtain ⟨i,li⟩ := exists_level (show Huge (r e) from b.huge) (-(1-β))
  rw [map_neg,map_sub,trim_one] at li
  have neg : -(1 - trim β) < 0 := by
    rw [neg_lt_zero,sub_pos,trim_of_limited p.limited]
    exact (Limited.map_real ..).lt_of_st_lt Limited.one (by rw [st_map_real,st_one]; exact p.upper)
  have neg₀ : i < 0 := (level_mono b.huge.nonneg).reflect_lt
    (lt_of_lt_of_eq (li.trans_lt neg) (map_zero _).symm)
  obtain ⟨K,l,u⟩ := exists_mk neg₀.le
  have a : K.left (r e) = _ := (congrArg (level (r e)) l).trans li
  have z : K.right (r e) = _ := (congrArg (level (r e)) u).trans (map_zero _)
  have c := ‡chunk b p.nonneg Y lo le le'
  have h := ‡heart b
  have hot := rinse b (Limited.one.sub (limited_trim.mpr p.limited)) Y c K u.le a.ge
  have cold := h.focus.cold (K:=K) (by rw [neg_zero]; exact z.le)
  refine ⟨K,a,z,cold,hot,?_⟩
  have d := gap_band K Y b.Z
  rw [hot,cold,gap_of_le lo,h.ht_z,ValuedLattice.gap_top,size_bot,mass_line,z,a] at d
  simpa using d

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
