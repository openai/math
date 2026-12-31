module

public import OAI.NumberTheory.Langlands.ED.Width

/-! # Clearing denominators over the Gaussian rationals -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.GaussRat

lemma clear (x : GaussRat) : ∃ n : ℕ, 0 < n ∧ ∃ a, ofInt a = (n : GaussRat) * x := by
  refine ⟨x.re.den * x.im.den, by positivity,
    ⟨x.re.num * x.im.den, x.im.num * x.re.den⟩, ?_⟩
  ext
  · simp
    rw [← Rat.den_mul_eq_num]
    ring
  · simp
    rw [← Rat.den_mul_eq_num]
    ring

lemma clear_of_dvd {x : GaussRat} {n m : ℕ} (h : n ∣ m)
    (hx : ∃ a, ofInt a = (n : GaussRat) * x) :
    ∃ a, ofInt a = (m : GaussRat) * x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨a, ha⟩ := hx
  exact ⟨k * a, by rw [map_mul, map_natCast, ha, Nat.cast_mul]; ring⟩

lemma clear_pi {ι : Type*} [Finite ι] (x : ι → GaussRat) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : ι → GaussianInt, ∀ i, ofInt (a i) = (n : GaussRat) * x i := by
  let := Fintype.ofFinite ι
  choose n hn hx using fun i => clear (x i)
  refine ⟨∏ i, n i, Finset.prod_pos fun i _ => hn i, ?_⟩
  exact Classical.skolem.mp fun i => clear_of_dvd
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (hx i)

lemma clear_matrix {d d' : Type*} [Finite d] [Finite d']
    (T : Matrix d d' GaussRat) :
    ∃ n : ℕ, 0 < n ∧ ∃ S : Matrix d d' GaussianInt, S.map ofInt = n • T := by
  obtain ⟨n, hn, a, ha⟩ := clear_pi (fun p : d × d' => T p.1 p.2)
  refine ⟨n, hn, Matrix.of fun i j => a (i, j), ?_⟩
  ext i j : 1
  simp [ha, nsmul_eq_mul]

end OAI.NumberTheory.Langlands.ED.GaussRat
