module

public import OAI.Geometry.PlaneColoring.Carrier

/-! Periodic spoke indexing helpers. -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Post.Star

open Set
variable {P : Post} {c : P.Token} (s : P.Star c)

lemma period_ge : 3 ≤ s.period := by
  rcases s.period_cases with h|h <;> omega

lemma le_n : 3 ≤ s.n := s.period_ge.trans (Nat.le_of_dvd s.odd.pos s.period_dvd)

/-- Label of a spoke. -/
abbrev label (i : ℤ) : Color := P.color (s.spoke i)

lemma spoke_color_add_one_ne (i : ℤ) : P.color (s.spoke (i+1)) ≠ P.color (s.spoke i) := by
  intro h
  have := s.color_eq.mp h
  rcases s.period_cases with e|e <;> rw [e] at this <;> simp [Int.ModEq] at this <;> omega

lemma spoke_color_add_two_ne (i : ℤ) : P.color (s.spoke (i+2)) ≠ P.color (s.spoke i) := by
  intro h
  have := s.color_eq.mp h
  rcases s.period_cases with e|e <;> rw [e] at this <;> simp [Int.ModEq] at this <;> omega

lemma spoke_color_add_n (i : ℤ) : P.color (s.spoke (i+s.n)) = P.color (s.spoke i) := by
  rw [s.color_eq, Int.modEq_iff_dvd, show i - _ = -(s.n : ℤ) by omega, dvd_neg]
  exact_mod_cast s.period_dvd

lemma spoke_add_two_n (i : ℤ) : s.spoke (i + 2*s.n) = s.spoke i := by
  rw [s.spoke_eq, Int.modEq_iff_dvd, show i - _ = -(2*(s.n : ℤ)) by omega, dvd_neg]

lemma opposite_eq (hc : P.Center c) {i t} (he : P.Edge c t)
    (hl : P.color t = P.color (s.spoke i)) (hn : P.nu (s.spoke i) t = false) :
    t = s.spoke (i+s.n) :=
  (P.spoke_opposite hc (s.edge i)).unique ⟨he,hl,hn⟩ ⟨s.edge _,s.spoke_color_add_n _,s.opposite i⟩

def reverse : P.Star c where
  n := s.n
  odd := s.odd
  period := s.period
  period_cases := s.period_cases
  period_dvd := s.period_dvd
  spoke i := s.spoke (-i)
  edge i := s.edge _
  full h := by
    obtain ⟨i, rfl⟩ := s.full h
    exact ⟨-i, congrArg _ (neg_neg i)⟩
  spoke_eq := s.spoke_eq.trans Int.neg_modEq_neg
  color_eq := s.color_eq.trans Int.neg_modEq_neg
  opposite i := by
    rw [← s.spoke_add_two_n (-(i+s.n)), show -(i+(s.n:ℤ)) + _ = -i+s.n by omega]
    exact s.opposite _

lemma Adapted.reverse {s : P.Star c} {pal} (h : s.Adapted pal) :
    s.reverse.Adapted pal where
  pair _ _ _ hc ht hu hct hcu htu := by
    obtain ⟨i,h'⟩ := h.pair hc ht hu hct hcu htu
    refine ⟨-(i+1), ?_⟩
    change (_ = s.spoke (- -(i+1)) ∧ _ = s.spoke (-(-(i+1)+1))) ∨
      (_ = s.spoke (- -(i+1)) ∧ _ = s.spoke (-(-(i+1)+1)))
    rw [neg_neg, show -(-(i+1)+1) = i by omega]
    rcases h' with h'|h' <;> [right; left] <;> exact h'.symm
  junction i := by
    change ∃! x, _ ∧ s.spoke (-i) ∈ pal x ∧ s.spoke (-(i+1)) ∈ pal x
    have := h.junction (-(i+1))
    rw [show -(i+1)+1 = -i by omega] at this
    simpa only [and_comm] using this
  shield hp _ _ ht i j hj hI := by
    apply h.shield hp ht (-(i+2)) (-j) hj.neg
    rw [show -(i+2)+1 = -(i+1) by omega, show -(i+2)+2 = -i by omega]
    intro a ha
    apply hI
    change a ∈ ({s.label (-i), s.label (-(i+1)), s.label (-(i+2))} : Finset Color)
    simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc, label] using ha
end OAI.Geometry.PlaneColoring.Post.Star
