module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Grades
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-!
# Swell transfer by equality of grades
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Supply PIT Cuisine Filter

open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I} {a b : Batch M.N}
    {x : Qty} {y : I → Qty} {m : I → Marker} {c : ℝ}

/-- To transfer "swell", it suffices to know that the grades appearing
are (literally) the same and that the limiting mass is right. -/
lemma swell_grades (h : Swell M s x a y m c) (g : grades b = grades a)
    (ha : Tendsto (fun i => weight M b i * s.unit m i) s.U.f (𝓝 c)) :
    Swell M s x b y m c := by
  have u : b.use = a.use := funext fun i => grades_use (congrFun g i)
  have grade (i) (j) : ∃ k, ((a i).term k).g = ((b i).term j).g :=
    show _ ∈ grades a i from g ▸ (show _ ∈ grades b i from ⟨j, rfl⟩)
  refine { white := h.white, mass := ha, marked := ?_ }
  refine {
    approaches := h.marked.approaches
    allowed := show Allowed _ _ _ b.use from u.symm ▸ h.marked.allowed
    regular := show s.Open b.use from u.symm ▸ h.marked.regular
    term := ?_
    badge := ?_
    mass := ⟨c+1, ha.eventually (ge_mem_nhds (lt_add_one c))⟩
  }
  · filter_upwards [h.marked.term] with i hi j
    obtain ⟨k, hk⟩ := grade i j
    simpa only [word,hk] using hi k
  · filter_upwards [h.marked.badge] with i hi
    refine ⟨fun j => ?_, hi.2⟩
    obtain ⟨k, hk⟩ := grade i j
    simpa only [word,hk] using hi.1 k

lemma swell_equal (h : Swell M s x a y m c) (g : grades b = grades a)
    (w : weight M b = weight M a) :
    Swell M s x b y m c :=
  swell_grades h g (by simpa only [w] using h.mass)

lemma swell_ratio (h : Swell M s x a y m c) (g : grades b = grades a)
    {r : I → ℝ} (hr : Tendsto r s.U.f (𝓝 1))
    (hw : ∀ᶠ i in s.U.f, weight M b i = r i * weight M a i) :
    Swell M s x b y m c := by
  apply swell_grades h g
  have t := hr.mul h.mass
  rw [one_mul] at t
  refine t.congr' ?_
  filter_upwards [hw] with i hi
  rw [hi,mul_assoc]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
