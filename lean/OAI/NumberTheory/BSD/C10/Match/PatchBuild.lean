module
public import OAI.NumberTheory.BSD.C10.Match.Numbers
public import OAI.NumberTheory.BSD.C10.Variation.Hessian

/-!
# Patch assembly from normalized mass germs

Generalized Hessians at all pair counts with shared averaging conventions.
For coordinate probes the mixed derivatives are actual and computable
on a plane of matrices diagonal in pairs; these plane restrictions
reduce to the one-pair data.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10

open Filter
open scoped Topology Matrix Matrix.Norms.Frobenius

namespace Match

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {n : X → ℝ} {m : Y → ℝ} {x y : X} {u v : Y} {a b : ℝ}

private theorem plane_outer (h : Mixed n x y a) :
    HasDerivAt (fun s : ℝ => fderiv ℝ n (s • y) x) a 0 := by
  obtain ⟨g,hg,rfl⟩ := h
  simpa only [HasLineDerivAt, zero_add] using hg.self_of_nhds.1

private theorem plane_inner (h : GoodRank n) (x y : X) :
    ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => n (s • y + t • x))
      (fderiv ℝ n (s • y) x) 0 := by
  have hs : Tendsto (fun s : ℝ => s • y) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.tendsto (0:ℝ)).smul_const y
  exact (hs.eventually h.eventually_diff).mono fun _ h => h.hasFDerivAt.hasLineDerivAt x

private theorem plane_same (hn : GoodRank n) (hm : GoodRank m)
    (h : ∀ᶠ s : ℝ in 𝓝 0, ∀ᶠ t : ℝ in 𝓝 0, n (s • y + t • x) = m (s • v + t • u))
    (hn' : Mixed n x y a) (hm' : Mixed m u v b) :
    a = b := by
  refine (plane_outer hn').unique ((plane_outer hm').congr_of_eventuallyEq ?_)
  filter_upwards [plane_inner hn x y, plane_inner hm u v, h] with s hx hu he
  exact hx.unique (hu.congr_of_eventuallyEq he)

private theorem plane_axis (h : GoodRank n) (x : X) :
    HasDerivAt (fun t : ℝ => n (t • x)) (fderiv ℝ n 0 x) 0 := by
  simpa using (plane_inner h x x).self_of_nhds

private theorem plane_diff (hn : GoodRank n) (hm : GoodRank m)
    (h : ∀ᶠ s : ℝ in 𝓝 0, ∀ᶠ t : ℝ in 𝓝 0, n (s • y + t • x) = m (t • u) * m (s • v))
    (hn' : Mixed n x y a) :
    a = fderiv ℝ m 0 u * fderiv ℝ m 0 v := by
  refine (plane_outer hn').unique
    (((plane_axis hm v).const_mul (fderiv ℝ m 0 u)).congr_of_eventuallyEq ?_)
  filter_upwards [plane_inner hn x y, h] with s hx he
  exact hx.unique (((plane_axis hm u).mul_const (m (s • v))).congr_of_eventuallyEq he)

open QHerm

/-- Coordinate diagonal direction. -/
abbrev axis {ι : Type} [DecidableEq ι] (i : ι) : QHerm ι :=
  rankOne (QCol.e i)

/-- Normalized rank germs for each number of pairs. -/
structure Counts where
  norm (P : Type) [Fintype P] [DecidableEq P] : QHerm (P × Bool) → ℝ
  good (P : Type) [Fintype P] [DecidableEq P] : GoodRank (norm P)
  reindex {P P' : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
    (e : P ≃ P') :
    ∀ᶠ Z in 𝓝 0, norm P' Z = norm P (Z.submatrix (e.prodCongr (.refl Bool)))

/-- Plane restrictions and regularity needed for patch-close. -/
structure Counts.Compatible (C : Counts) (f : QHerm Bool → ℝ) : Prop where
  mixed {P : Type} [Fintype P] [DecidableEq P] (u v : P × Bool) :
    ∃ r, Mixed (C.norm P) (axis u) (axis v) r
  same {P : Type} [Fintype P] [DecidableEq P] (i : P) (b c : Bool) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ᶠ t : ℝ in 𝓝 0,
      C.norm P (s • axis (i,c) + t • axis (i,b)) = f (s • axis c + t • axis b)
  diff {P : Type} [Fintype P] [DecidableEq P] {i j : P} (h : i ≠ j) (b c : Bool) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ᶠ t : ℝ in 𝓝 0,
      C.norm P (s • axis (j,c) + t • axis (i,b)) = f (t • axis b) * f (s • axis c)

namespace Counts

variable {L : ShaFiniteness.Stage} [L.Tensor] {D E : L.Obj}
    {P I R : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype R]
    (C : Counts)

/-- Rank germ represented by a layout, from the pair counts. -/
def layout (d : Layout D E R P I) (tiny : ℝ) (Z : QHerm I) : ℝ :=
  ∑ r, d.weight tiny r * C.norm P (Z.submatrix (d.ribbon r).order)

theorem good_layout (d : Layout D E R P I) (tiny : ℝ) :
    GoodRank (C.layout d tiny) := by
  unfold layout
  exact GoodRank.sum fun r _ =>
    ((C.good P).submatrix (d.ribbon r).order).const_mul _

/-- The coordinated second forms. -/
def patch (q : QHerm Bool) : Patch where
  q := q
  hess P _ _ := generalized (C.norm P)
  hess_symm := generalized_symm _
  hess_equiv {P P'} _ _ _ _ e X Y := by
    rw [generalized_congr (C.reindex e), generalized_reindex (C.good P)]
    rfl

theorem patch_layout (d : Layout D E R P I) (tiny : ℝ) (q : QHerm Bool) :
    generalized (C.layout d tiny) = d.hess tiny (C.patch q) := by
  unfold layout Layout.hess
  rw [generalized_sum (fun r _ => ((C.good P).submatrix (d.ribbon r).order).const_mul _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [generalized_const_mul ((C.good P).submatrix _), generalized_reindex (C.good P)]
  rfl

variable {C} {f : QHerm Bool → ℝ} {q : QHerm Bool} {a δ : ℝ}

theorem Compatible.close (h : C.Compatible f)
    (hf : GoodRank f) (hd : ∀ b, fderiv ℝ f 0 (axis b) = q.diag b)
    (hm : ∀ b c, ∃ r, Mixed f (axis b) (axis c) r ∧
      |r - contract a q (axis b) (axis c)| ≤ δ) :
    (C.patch q).Close a δ where
  same {P} _ _ i b c := by
    obtain ⟨s,hs⟩ := h.mixed (i,b) (i,c)
    obtain ⟨r,hr,hr'⟩ := hm b c
    change |generalized _ (axis (i,b)) (axis (i,c)) - _| ≤ _
    rw [generalized_mixed (C.good P) hs,
      plane_same (C.good P) hf (h.same i b c) hs hr]
    exact hr'
  diff {P} _ _ {i j} hij b c := by
    obtain ⟨s,hs⟩ := h.mixed (i,b) (j,c)
    change generalized _ (axis (i,b)) (axis (j,c)) = _
    rw [generalized_mixed (C.good P) hs,
      plane_diff (C.good P) hf (h.diff hij b c) hs, hd, hd]
    rfl

end Counts
end Match
end OAI.NumberTheory.BSD.C10
