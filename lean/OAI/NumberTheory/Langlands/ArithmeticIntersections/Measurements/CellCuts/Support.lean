module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
# Support lemmas for products
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace CellCuts

variable {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A : Type*} [CommRing A]

lemma mul_disjoint_aux {P : CellCuts E A} {c d e : Cell E} {x y : A}
    (hx : P.On c x) (hy : P.On d y)
    (h : ∀ z ∈ c, ∀ w ∈ d, z+w ∉ e) :
    P.proj e (x*y) = 0 := by
  have hc (i : Bool) : P.proj (cond i c d) (cond i x y) = cond i x y := by
    cases i
    · exact hy
    · exact hx
  have := P.prod_disjoint Finset.univ (fun i _ => hc i) (d := e)
  simpa using this (fun z hz => by
    simpa using h _ (hz true (Finset.mem_univ _)) _ (hz false (Finset.mem_univ _)))


variable {P : CellCuts E A} {c d : Cell E} {x y : A}

lemma on_of_disjoint (h : ∀ d, Disjoint c d → P.proj d x = 0) :
    P.On c x := by
  obtain ⟨s,hs,hc⟩ := Cell.exists_isSubdivision_mem (show c ≤ ⊤ from le_top)
  have eq := P.sum_proj hs x
  rw [Finset.sum_eq_single_of_mem c hc, proj_top] at eq
  · exact eq
  · exact fun d hd ne => h d (hs.disjoint hc hd ne.symm)

lemma On.mul {e : Cell E} (hx : P.On c x) (hy : P.On d y)
    (h : ∀ z ∈ c, ∀ w ∈ d, z+w ∈ e) :
    P.On e (x*y) :=
  on_of_disjoint fun _ hd => mul_disjoint_aux hx hy fun z hz w hw =>
    Cell.disjoint_iff_notMem.mp hd (h z hz w hw)

lemma on_prod {ι : Type} {s : Finset ι} {c : ι → Cell E} {x : ι → A}
    (hx : ∀ i ∈ s, P.On (c i) (x i))
    (h : ∀ z : ι → E, (∀ i ∈ s, z i ∈ c i) → (∑ i ∈ s, z i) ∈ d) :
    P.On d (∏ i ∈ s, x i) :=
  on_of_disjoint fun _ hd => P.prod_disjoint s hx fun z hz =>
    Cell.disjoint_iff_notMem.mp hd (h z hz)

lemma On.pow_dilate (hx : P.On c x) {n : ℕ} (hn : 0 < n) :
    P.On (c.dilate n) (x ^ n) := by
  suffices P.On (c.dilate n) (∏ _i ∈ Finset.range n, x) from by simpa
  refine on_prod (fun _ _ => hx) (fun z hz => ?_)
  rw [Cell.mem_dilate, Finset.smul_sum]
  refine c.convex.sum_mem (fun _ _ => by positivity) ?_ hz
  have ne : (n : ℝ) ≠ 0 := by positivity
  simp [ne]

lemma on_one (P : CellCuts E A) (hc : c.IsCentral) : P.On c 1 :=
  on_of_disjoint fun _ hd => P.proj_one (Cell.disjoint_iff_notMem.mp hd hc)

lemma On.natCast_mul (hx : P.On c x) (n : ℕ) : P.On c (n * x) := by
  rw [On, ← nsmul_eq_mul, map_nsmul, hx.proj_eq]

end CellCuts
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
