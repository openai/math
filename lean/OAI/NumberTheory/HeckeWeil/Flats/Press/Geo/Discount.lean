module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Shrink
import OAI.NumberTheory.HeckeWeil.Flats.Euc.Tools

/-! # CAT midpoint discount -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Shrink

open Euc
open OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

variable [Laws]

/-- Approximate midpoint of near-diameter pair is close to everyone. -/
lemma waist {S : Type} [Fintype S] (p : Price ℚ S) (a b c y : S)
    (bd : ∀ x z, p.d x z ≤ 1) (far : 999 / 1000 ≤ p.d a b)
    (ac : p.d a c ≤ 1 / 2) (bc : p.d b c ≤ 1 / 2) :
    p.d c y ≤ 99 / 100 := by
  have : Nonempty S := ⟨a⟩
  let : Geometry ℚ := geometry (Rat.castHom ℂ)
  obtain ⟨q, eq, mid⟩ := addSite p a b (t := 1 / 2) (by constructor <;> norm_num)
  have same (x z) : q.d (some x) (some z) = p.d x z := by rw [← Price.d_pull, eq]
  have far2 := pow_le_pow_left₀ (by norm_num) far 2
  have short (x : S) := d_mid q mid (some x)
  simp_rw [same] at short
  have qc : q.d none (some c) ≤ 1 / 20 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith only [short c, far2,
      pow_le_pow_left₀ (d_nn ..) ac 2, pow_le_pow_left₀ (d_nn ..) bc 2]
  have qy : q.d none (some y) ≤ 9 / 10 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith only [short y, far2, pow_le_pow_left₀ (d_nn ..) (bd a y) 2,
      pow_le_pow_left₀ (d_nn ..) (bd b y) 2]
  rw [← same]
  refine (d_tri q _ none _).trans ?_
  rw [d_comm q _ none]
  linarith only [qc, qy]

variable {D : Type} [Fintype D]

/-- Every price within cap provides discounts as needed for `Cost`. -/
theorem discount (p : Price ℚ (Site D))
    (hp : ∀ x y, p.d x y ≤ cap (x, y)) :
    ∃ C : Cost D, C.c = (fun d x y => p.d (none, x) (some d, y)) := by
  let far (d : D) := 999 / 1000 ≤ p.d center (some d, none)
  let w (x : Option D) : ℝ := x.elim 0 (fun d => if far d then 1 / 100 else 0)
  have bd x y : p.d x y ≤ 1 := (hp x y).trans (by unfold cap; split <;> norm_num)
  have cheap m x y (h : place m x = place m y) : p.d x y ≤ 1 / 2 := (hp x y).trans (by
    rw [cap, ite_eq_left ⟨m, h⟩]
    norm_num)
  refine ⟨⟨_, w, fun d x y => ⟨d_nn .., bd ..⟩, ?_, rfl, ?_, ?_⟩, rfl⟩
  · rintro (_ | d)
    · exact le_rfl
    · simp only [w, Option.elim_some]; split <;> norm_num
  · rintro d (_ | e) y
    · simpa [w] using bd (none, none) (some d, y)
    · simp only [w, Option.elim_some]
      split
      · rename_i h
        -- `(none, some e)` shares a placement path with the center in one mode,
        -- with `(some e, none)` in the other mode; thus an approximate midpoint
        -- when these two are far.
        have := waist p center (some e, none) (none, some e) (some d, y)
          bd h (cheap false _ _ rfl) (cheap true _ _ rfl)
        linarith
      · rw [add_zero]
        exact bd ..
  · intro d
    unfold rate
    simp only [w, Option.elim_some]
    split
    · linarith [bd (none, none) (some d, none)]
    · rename_i h
      unfold far center at h
      linarith

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Shrink
