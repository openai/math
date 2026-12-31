module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens.Upper
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens.Quad
import OAI.NumberTheory.Langlands.CAT0FourPointComparison

/-!
# Slot rigidity
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

namespace Lens

open NumberTheory.Langlands

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} (l : Lens f)

theorem single (a b : E) : l.d (stroke a b)^2 = f (b-a) :=
  le_antisymm ((l.upper (stroke a b)).trans_eq (mass_stroke ..)) (l.lower a b)

private theorem reflect {X : Type} [MetricSpace X] [CAT0 X]
    (x y z w : X) (F T : ℝ)
    (hxy : dist x y ^ 2 = F) (hzy : dist z y ^ 2 = F)
    (hxz : dist x z ^ 2 = 4 * F)
    (hy : dist y w ^ 2 = T)
    (hz : dist z w ^ 2 ≤ F + T) :
    F + T ≤ dist x w ^ 2 := by
  obtain ⟨p, hp⟩ := CAT0.comparison x z (1/2) (by norm_num) (by norm_num)
  have : dist p y ^ 2 = 0 := by
    linarith [hp y, sq_nonneg (dist p y)]
  have e := dist_eq_zero.mp (sq_eq_zero_iff.mp this)
  subst p
  linarith [hp w]

private theorem add_one (m : Profile E) (ih : l.d m ^ 2 = mass f m) (a b : E) :
    f (b-a) + mass f m ≤ l.d (stroke a b + m)^2 := by
  let c := b + (b-a)
  have fc : f (b-c) = f (b-a) := by
    rw [l.symm b c, show c-b = b-a by dsimp [c]; abel]
  have fac : f (c-a) = 4 * f (b-a) := by
    rw [show c-a = (2:ℝ) • (b-a) by dsimp [c]; rw [two_smul]; abel, l.scale _ _ (by norm_num)]
    norm_num
  let head (i : Fin 4) := if i=0 then a else if i=2 then c else b
  let M : Multiset (Fin 4 → E) := {head} + m.map (fun z i => if i=3 then z.2 else z.1)
  obtain ⟨X, _, _, _, p, hp⟩ := l.cloud M
  have start (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) :
      dist (p i) (p j) ^ 2 = f (head j-head i) := by
    rw [← l.single]
    simp only [hp, M, Multiset.map_add, Multiset.map_singleton, Multiset.map_map,
      Function.comp_def, ite_eq_right hi, ite_eq_right hj, l.idle, energy_diagonal, stroke]
  have last (i : Fin 4) (hi : i ≠ 3) : dist (p i) (p 3) = l.d (stroke (head i) b + m) := by
    simp only [hp, M, Multiset.map_add, Multiset.map_singleton, Multiset.map_map,
      Function.comp_def, ite_eq_right hi, ↓reduceIte, Prod.mk.eta, Multiset.map_id']
    rfl
  rw [show stroke a b = stroke (head 0) b by rfl, ← last 0 (by decide)]
  apply reflect (p 0) (p 1) (p 2)
  · exact start 0 1 (by decide) (by decide)
  · exact (start 2 1 (by decide) (by decide)).trans fc
  · exact (start 0 2 (by decide) (by decide)).trans fac
  · rw [last 1 (by decide), l.idle_first _ _ (by simp [energy, head])]
    exact ih
  · rw [last 2 (by decide)]
    exact (l.upper _).trans_eq (by rw [mass_add, mass_stroke, show head 2 = c by rfl, fc])

theorem rigid (m : Profile E) : l.d m ^ 2 = mass f m := by
  induction m using Multiset.induction with
  | empty => simp [l.d_zero]
  | cons p m ih =>
    obtain ⟨a,b⟩ := p
    refine le_antisymm (l.upper _) ?_
    rw [← Multiset.singleton_add, ← stroke, mass_add, mass_stroke]
    exact l.add_one _ ih _ _

include l

private theorem chart {ι : Type} [Finite ι] (g : ι → E) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT0 X) (p : ι → X),
      ∀ i j, dist (p i) (p j) ^ 2 = f (g j-g i) := by
  obtain ⟨X, _, _, _, p, hp⟩ := l.cloud {g}
  exact ⟨X, inferInstance, inferInstance, p, fun i j => by
    rw [hp, Multiset.map_singleton]; exact l.single ..⟩

theorem subadd (x y : E) : √(f (x+y)) ≤ √(f x) + √(f y) := by
  let g (i : Fin 3) := if i=0 then 0 else if i=1 then x else x+y
  obtain ⟨X, _, _, p, hp⟩ := l.chart g
  have e i j : dist (p i) (p j) = √(f (g j-g i)) := by rw [← hp, Real.sqrt_sq dist_nonneg]
  have h := dist_triangle (p 0) (p 1) (p 2)
  rw [e, e, e] at h
  simpa [g] using h

private theorem para_le (x y : E) : f (x+y) + f (x-y) ≤ 2 * (f x + f y) := by
  let g (i : Fin 4) := if i=0 then 0 else if i=1 then y else if i=2 then x+y else x
  obtain ⟨X, _, _, p, hp⟩ := l.chart g
  have h := CAT0.squared_diagonals (p 0) (p 1) (p 2) (p 3)
  rw [dist_comm (p 2) (p 3), dist_comm (p 3) (p 0)] at h
  simp only [hp] at h
  simp [g] at h
  linarith

theorem para (x y : E) : f (x+y) + f (x-y) = 2 * (f x + f y) := by
  have h := l.para_le (x+y) (x-y)
  rw [show x+y+(x-y) = (2:ℝ) • x by rw [two_smul]; abel,
      show x+y-(x-y) = (2:ℝ) • y by rw [two_smul]; abel,
      l.scale _ _ (by norm_num), l.scale _ _ (by norm_num)] at h
  linarith [l.para_le x y]

theorem origin : f 0 = 0 := by
  have h := l.scale 2 0 (by norm_num)
  rw [smul_zero] at h
  linarith

theorem even (x : E) : f (-x) = f x := by simpa using l.symm 0 x

theorem scales (t : ℝ) (x : E) : f (t • x) = t^2 * f x := by
  rcases lt_trichotomy 0 t with h | h | h
  · exact l.scale _ _ h
  · subst t
    simp [l.origin]
  · simpa [l.even] using l.scale (-t) x (neg_pos.mpr h)

end Lens
end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
