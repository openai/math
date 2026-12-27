module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Project.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Page

/-! Matching both literal genres of Gauss lengths. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Project

open BSD Common.Hodge P3 Jump Marker
open scoped Classical

variable {p : Nat.Primes} {ι M α : Type} [Fintype ι]
  (τ : Tuning) {w : M → ℝ} {κ : Marker → M} {a : ι → Ori}

lemma limitMass_eq (ha : Function.Injective (marks κ a))
    (hw : ∀ i, w (marks κ a i) = (a i).aperture)
    (d : ℝ) (g : α → Jump.Gauss p ι) (F : Finset (Test (Cp p) M))
    (e : (F : Set _) = Set.range (score κ a ∘ g)) :
    limitMass τ.u a d (gaussLat g) =
      bill τ w (insert (.tail d) F) - bill τ w F := by
  let b := marks κ a
  have cov : ∀ T ∈ F, T.On b := by
    intro T hT
    obtain ⟨i, rfl⟩ := Set.ext_iff.mp e T |>.mp hT
    exact score_on ..
  have cov' : ∀ T ∈ insert (.tail d) F, T.On b := by
    simpa [Test.On, Test.tail] using cov
  refine Tendsto.limUnder_eq (((tendsto_bill τ w b ha cov').sub
    (tendsto_bill τ w b ha cov)).congr' ?_)
  filter_upwards [exact_width τ.u τ.dvd a] with k hk
  rw [← sub_div, Jump.mass, ← vLength_exchange]
  apply congrArg₂ (· / ·)
  swap
  · simp [Box, deg, b, hw, boxCount]
  let L := cube p a k ⊓ gaussLat g k
  let P := page w b k F
  let q := page w b k (insert (.tail d) F)
  have qi : q = ballLat p _ (k * d) ⊓ P := by
    ext x
    rw [mem_page, Submodule.mem_inf, mem_page]
    simp [Test.tail, Function.comp_def, testLat_unit, and_left_comm]
  have add := vLength_add p (show q ≤ P by rw [qi]; exact inf_le_right)
    (page_le_cube w b k F)
  have fin := (page_length_lt_top w b k (insert (.tail d) F)).ne
  rw [← add] at fin ⊢
  obtain ⟨n1, n2⟩ := ENNReal.add_ne_top.mp fin
  rw [ENNReal.toReal_add n1 n2, add_sub_cancel_right, qi]
  symm; congr 1
  obtain ⟨f, hf, h⟩ := bridge p k a (n := deg w b k) (fun i => by simpa [deg, b, hw] using hk i)
  have eq x (hx : x ∈ cube p a k) : x ∈ L ↔ f x ∈ P := by
    rw [Submodule.mem_inf, gaussLat, Submodule.mem_iInf, and_iff_right hx,
      mem_page, and_iff_right (show f x ∈ ballLat p _ 0 from hf.1 hx)]
    simp only [← Finset.mem_coe, e, Set.forall_mem_range, price,
      Function.comp_def, b, score_ball ha, (h x hx).2]
  apply le_antisymm
  · refine vLength_le_detect p (f.restrictScalars _) inf_le_right inf_le_right
      (fun x hx => (eq x hx.1).mp hx) ?_
    intro x hx he
    exact ⟨((h x hx.1).1 d).mpr he.1, hx⟩
  · apply vLength_le_lift p (f.restrictScalars _) inf_le_right inf_le_right
    · intro x hx
      exact ⟨((h x hx.2.1).1 d).mp hx.1, (eq x hx.2.1).mp hx.2⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hf.surjOn (page_le_cube w b k F hy)
      exact ⟨x, (eq x hx).mpr hy, by simp⟩

end Project
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
