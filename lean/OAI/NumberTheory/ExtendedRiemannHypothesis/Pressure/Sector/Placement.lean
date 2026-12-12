module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Defs

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Presentation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Convex

/-!
# Placement of degree legs

Joint convexity and translation invariance follow sectorwise. Keep
placements of classical label information fixed.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K S L X I : Type} [Finite X] [Finite I]

/-- As in `sectorView`, temporarily with abstract sites. -/
private def placed (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I) :
    View S ((Fin n → L) × Word n d) :=
  let loc (J : Type) [Finite J] (a : J → S) : View S (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (a j) ℕ)).comap (fun f => f)
  (V.pow n).prod ((((loc X r).prod (loc I t)).pow n).comap Word.val)

private theorem placed_map (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I)
    (a : Graded K L X I) (f : S → Plane) (hV : V.map f = a.label.center)
    (hr : ∀ x, f (r x) = a.row x) (ht : ∀ i, f (t i) = a.tap i) :
    (placed V r t n d).map f = a.sectorView n d := by
  simp only [placed, sectorView, degreeView, View.map_prod, View.map_pow, ← View.comap_map,
    View.map_pi, View.map_atom, hr, ht, hV]

variable [Finite L] [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)

theorem pressure_translate [Subsingleton L] (a : Graded K L X I) (c : Plane) :
    ({ a with row := fun x => a.row x + c, tap := fun i => a.tap i + c }).pressure p =
      a.pressure p := by
  refine pressure_eq_of_cost_eq p _ _ (.refl _) (fun n d => ?_) (fun _ => rfl)
  rw [cost, ← placed_map a.label.center a.row a.tap _ _ _ (· + c), p.cost_translation]
  · rfl
  · ext s x y
    rw [Subsingleton.elim x y]
    exact iff_of_true (View.refl ..) (View.refl ..)
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem pressure_convex (a b c : Graded K L X I)
    (hc₁ : c.coeff = a.coeff)
    (hc₂ : c.coeff = b.coeff)
    (hl₁ : c.label = a.label)
    (hl₂ : c.label = b.label)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hr : ∀ x, c.row x = s • a.row x + t • b.row x)
    (ha : ∀ i, c.tap i = s • a.tap i + t • b.tap i)
    (hscore : ∀ d, c.score d ≤ s * a.score d + t * b.score d) :
    c.pressure p ≤ s * a.pressure p + t * b.pressure p := by
  refine pressure_le _ (fun n hn d h => ?_)
  have he₁ : c.sector n d = a.sector n d := by funext _; simp only [sector, hc₁]
  have he₂ : c.sector n d = b.sector n d := by funext _; simp only [sector, hc₂]
  let V := placed (c.label.center.map (fun z => (z, z))) (fun x => (a.row x, b.row x))
    (fun i => (a.tap i, b.tap i)) n d
  have hV₁ : V.map Prod.fst = a.sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map, hl₁]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have hV₂ : V.map Prod.snd = b.sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map, hl₂]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have hV : V.map (s • Prod.fst + t • Prod.snd) = c.sectorView n d := by
    refine placed_map _ _ _ _ _ _ _ ?_ (fun x => (hr x).symm) (fun i => (ha i).symm)
    rw [View.map_map]
    simp only [Function.comp_def, Pi.add_apply, Pi.smul_apply, ← add_smul, hst, one_smul]
    exact View.map_id _
  have hrate : c.rate p n d ≤ s * a.rate p n d + t * b.rate p n d := by
    rw [rate, rate, rate, cost, cost, cost, ← he₁, ← he₂, ← hV₁, ← hV₂, ← hV,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_add, mul_add,
      add_add_add_comm (s * _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add ((p.convexOn_cost V _).2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst)
      (hscore d)
  refine (EReal.coe_le_coe hrate).trans ?_
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (a.rate_le_pressure p hn (he₁ ▸ h)) (by exact_mod_cast hs))
    (mul_le_mul_of_nonneg_left (b.rate_le_pressure p hn (he₂ ▸ h)) (by exact_mod_cast ht))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
