module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Shatter

/-!
Slide extraction indices to absorb arriving powers on the bank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

open MvPolynomial

namespace Pane

variable (P : Pane) (M : Osc p L)

private def row (t : Ix) : Ix :=
  (keep P.bank t).filter (fun o ↦ (M.port o).rowFirst = P.low)

private def col (t : Ix) : Ix :=
  (keep P.bank t).filter (fun o ↦ (M.port o).rowFirst ≠ P.low)

private theorem parts (t) : P.row M t + P.col M t + P.rest t = t := by
  rw [add_comm _ (P.rest t), row, col, Finsupp.filter_add_filter_not, P.rest_add]

private theorem bank_row (t) {o} (ho : o ∈ (P.row M t).support) :
    o ∈ P.bank ∧ (M.port o).rowFirst = P.low := by
  rw [row,Finsupp.support_filter] at ho
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp ho
  exact ⟨by by_contra hx; exact Finsupp.mem_support_iff.mp h (by simp [hx]), h'⟩

private theorem bank_col (t) {o} (ho : o ∈ (P.col M t).support) :
    o ∈ P.bank ∧ (M.port o).rowFirst ≠ P.low := by
  rw [col,Finsupp.support_filter] at ho
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp ho
  exact ⟨by by_contra hx; exact Finsupp.mem_support_iff.mp h (by simp [hx]), h'⟩

variable {P M}

theorem coord_edge (M : Osc p L) (low) {o} (h : (M.port o).Good) (l : L) :
    M.coord ((M.port o).time low) false o l =
      if (M.port o).rowFirst = low then X o else M.power o l := by
  cases low <;> simp [Osc.coord, Port.time, h.shifted_lo, h.shifted_hi]
  all_goals cases (M.port o).rowFirst <;> rfl

private theorem factor (hm : M.Valid) (h : P.bank ⊆ M.dom) {v}
    (hv : P.At M v) (l : L) (t) (z : QpBar p) :
    M.fromChart v l (monomial t z) =
      monomial (P.row M t) 1 * M.powers l (P.col M t) *
        M.fromChart v l (monomial (P.rest t) z) := by
  have split : monomial t z = monomial (P.row M t) 1 * monomial (P.col M t) 1 *
      monomial (P.rest t) z := by rw [monomial_mul_monomial,monomial_mul_monomial,P.parts,one_mul,one_mul]
  rw [split,map_mul,map_mul]
  congr 1
  unfold Osc.fromChart Osc.fromSide
  congr 1
  · rw [bind₁_monomial,monomial_eq]
    congr 1
    refine Finset.prod_congr rfl fun o ho ↦ ?_
    obtain ⟨ho',hr⟩ := P.bank_row M t ho
    rw [← hv o ho', coord_edge _ _ (hm.good _ (h ho')), ite_eq_left hr]
  · rw [bind₁_monomial,map_one,one_mul]
    unfold Osc.powers
    refine Finset.prod_congr rfl fun o ho ↦ ?_
    obtain ⟨ho',hr⟩ := P.bank_col M t ho
    rw [← hv o ho', coord_edge _ _ (hm.good _ (h ho')), ite_eq_right hr]

private theorem ex_shift (l : L) (M : Osc p L) (i j a b : Ix)
    (Q R : Poly p Var) :
    M.ex l i j (Q * (monomial a 1 * M.powers l b * R)) =
      if a ≤ i then M.ex l (i-a) (j+b) (Q * R) else 0 := by
  rw [Osc.ex_apply, show _ * _ = Q * R * M.powers l (j+b) * monomial a 1 by
    rw [Osc.powers_add]; ring,
    coeff_mul_monomial', mul_one]
  rfl

private theorem Moves.index_shift {Y X b t}
    (e : P.Moves M (P.oldIx Y X) b t) :
    M.rowIx (P.newY Y b) (P.newX X b) + P.row M t = M.rowIx Y X ∧
    M.powerIx (P.newY Y b) (P.newX X b) = M.powerIx Y X + P.col M t := by
  constructor <;> ext o
  all_goals
    by_cases ho : o ∈ P.bank
    · have he := e o ho
      cases h₁ : P.low <;> cases h₂ : (M.port o).rowFirst <;>
        simp [oldIx,newY,newX,row,col,Osc.rowIx_apply,
          Osc.powerIx_apply,h₁,h₂,ho] at he ⊢
      all_goals exact he
    · cases h₁ : P.low <;>
        simp [newY,newX,row,col,Finsupp.filter_apply,Osc.rowIx_apply,Osc.powerIx_apply,h₁,ho]

variable (f : Frame s)

private theorem move_exists (P : Pane) (M : Osc p L) (i) (Y X t)
    (cap : ∀ o ∈ P.bank, P.oldIx Y X o + t o ≤ P.cap * f.k i)
    (row : P.row M t ≤ M.rowIx Y X) :
    ∃ z : P.seats f i, P.Moves M (P.oldIx Y X) (P.index f z) t := by
  let a := P.oldIx Y X
  let b (o) := if (M.port o).rowFirst = P.low then a o - t o else a o + t o
  have hb (o) : b o ≤ P.oldIx Y X o + t o := by dsimp [b,a]; split <;> omega
  refine ⟨fun o ↦ ⟨b o, Nat.lt_succ_of_le ((hb _).trans (cap o o.2))⟩, ?_⟩
  intro o ho
  rw [index, f.foot_apply,dite_eq_left ho]
  split
  · rename_i hr
    have he := row o
    rw [show P.row M t o = t o by simp [Pane.row,hr,ho], Osc.rowIx_apply,hr] at he
    change b o + t o = _
    unfold b
    rw [ite_eq_left hr,Nat.sub_add_cancel]
    cases hh : P.low <;> simpa [a,oldIx,hh,ho] using he
  · rename_i hr
    exact ite_eq_right hr

private theorem Moves.unique {i} {a t} {z z' : P.seats f i}
    (h : P.Moves M a (P.index f z) t)
    (h' : P.Moves M a (P.index f z') t) :
    z = z' := by
  funext o
  apply Fin.ext
  have x := h o o.2
  have y := h' o o.2
  rw [index,f.foot_slot] at x y
  split at x
  · rw [ite_eq_left ‹_›] at y
    exact add_right_cancel (x.trans y.symm)
  · rw [ite_eq_right ‹_›] at y
    exact x.trans y.symm

section

variable (hm : M.Valid) (h : P.bank ⊆ M.dom) {v} (hv : P.At M v) (l : L)
    (Q : Poly p Var) (i : s.ι) (Y X : Ix)

include hm h hv

open Classical in
private theorem term (t) (z : QpBar p)
    (cap : ∀ o ∈ P.bank, P.oldIx Y X o + t o ≤ P.cap * f.k i)
    [Fintype (P.seats f i)] :
    M.extract l Y X (Q * M.fromChart v l (monomial t z)) =
      ∑ j : P.seats f i,
        let b := P.index f j
        if P.Moves M (P.oldIx Y X) b t then
          M.extract l (P.newY Y b) (P.newX X b)
            (Q * M.fromChart v l (monomial (P.rest t) z))
        else 0 := by
  dsimp only
  rw [factor hm h hv,Osc.extract_apply,ex_shift]
  split
  · obtain ⟨j,hj⟩ := move_exists f P M i Y X t cap ‹_›
    rw [Finset.sum_eq_single j _ (by simp), ite_eq_left hj, Osc.extract_apply,
      hj.index_shift.2, ← hj.index_shift.1, add_tsub_cancel_right]
    exact fun k _ ne ↦ ite_eq_right fun hk ↦ ne (Moves.unique f hk hj)
  · rename_i hn
    symm
    refine Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun hk ↦ hn ?_
    rw [← hk.index_shift.1]
    exact le_add_self

omit hm h hv in
theorem index_le_degree {σ : Type} {R : Poly p σ} {t} (ht : t ∈ R.support)
    (o) : t o ≤ R.totalDegree := by
  refine le_trans ?_ (le_totalDegree ht)
  by_cases ho : t o = 0
  · rw [ho]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := t) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr ho)

theorem displace (R : Poly p Var)
    (cap : ∀ o ∈ P.bank, P.oldIx Y X o + R.totalDegree ≤ P.cap * f.k i) :
    M.extract l Y X (Q * M.fromChart v l R) =
      ∑ᶠ j : P.seats f i,
        let b := P.index f j
        M.extract l (P.newY Y b) (P.newX X b)
          (Q * M.fromChart v l (P.shard M (P.oldIx Y X) b R)) := by
  classical
  let := Fintype.ofFinite (P.seats f i)
  conv_lhs => rw [R.as_sum]
  rw [finsum_eq_sum_of_fintype]
  simp only [shard, map_sum, Finset.mul_sum]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t ht ↦ term f hm h hv _ _ _ _ _ _ _
    (fun o ho ↦ (Nat.add_le_add_left (index_le_degree ht o) _).trans (cap o ho))

end
end Pane
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
