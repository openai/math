module

public import OAI.Geometry.PlaneColoring.Sea.Triangles
public import OAI.Geometry.PlaneColoring.GridAtlas

/-!
Degree one mod two via sector crossings on the grid.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Atlas

open Sea Grid Finset CharTwo

variable (A : Atlas)

/-- Positions of representative vertices, relative to chosen center. -/
def loc (c : ℂ) (u : A.Tile) := A.pos (A.base u) - c

lemma near_loc (c : ℂ) (v : V) :
    dist (A.loc c (A.tile v)) (A.pos v - c) ≤ 2 := by
  rw [loc, dist_sub_right]
  exact (A.tile_dist (A.tile_base _)).trans (by linarith [A.δ_small])

private def origin : Face := ⟨(-1,-1),false⟩
private def quadrant (v : V) : Fin 3 :=
  if v.1 < 0 then 0 else if v.2 < 0 then 1 else 2

private lemma sector_pos (v : V) : sector (A.pos v) = quadrant v := by
  obtain ⟨t,ht,h⟩ := A.h_radial (pt v)
  rw [sector, Paving.pos, h]
  simp [pt, quadrant, mul_neg_iff, ht, not_lt.mpr ht.le]

private lemma quadrant_repeat (f : Face) (hf : f ≠ origin) :
    ¬ Function.Injective (fun i => quadrant (f.vert i)) := by
  intro h
  have h01 := h.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h12 := h.ne (show (1 : Fin 3) ≠ 2 by decide)
  rcases f with ⟨⟨x,y⟩,b⟩
  cases b
  · simp only [quadrant, Face.vert, offset, Prod.fst_add, Prod.snd_add, add_zero] at h01 h12
    have hx : x = -1 := by
      by_contra ne
      have hx' : x+1 < 0 ↔ x < 0 := by omega
      exact h01 (by simp only [hx'])
    have hy : y = -1 := by
      by_contra ne
      have hy' : y+1 < 0 ↔ y < 0 := by omega
      exact h12 (by simp only [hy'])
    exact hf (by rw [hx,hy]; rfl)
  · simp only [quadrant, Face.vert, offset, Prod.fst_add, Prod.snd_add, add_zero] at h01 h12
    by_cases hx : x < 0
    · exact h12 (by simp only [hx,ite_true])
    · exact h01 (by simp only [hx, show ¬ x+1 < 0 by omega, ite_false]; rfl)

private lemma degree_pos (z : Finset Face) (h : origin ∈ z) :
    (∑ f ∈ z, cir W (fun i => A.pos (f.vert i))) = 1 := by
  simp only [cir, W, sector_pos]
  change (∑ f ∈ z, cir (cross 0) (fun i => quadrant (f.vert i))) = 1
  rw [sum_eq_single_of_mem origin h]
  · rw [cir_eq]; decide
  · exact fun f _ n =>
      cir_zero _ (cross_diag 0) (cross_symm 0) _ (quadrant_repeat f n)

variable (c : ℂ)

/-- Sector degree for any bounded displacement of grid positions
and any sufficiently large finite set of triangles. -/
private lemma displaced (p : V → ℂ) (D : ℝ) (hD : 1 ≤ D)
    (hp : ∀ v, dist (A.pos v) (p v) ≤ D)
    (z : Finset Face) (ho : origin ∈ z)
    (hz : ∀ f : Face, ∀ i, ‖A.pos (f.vert i)‖ ≤ 4 * D → f ∈ z) :
    (∑ f ∈ z, cir W (fun i => p (f.vert i))) = 1 := by
  let d u v :=
    W (A.pos u) (A.pos v) + W (A.pos u) (p u) + W (A.pos v) (p v) + W (p u) (p v)
  have sym (u v) : d u v = d v u := by
    unfold d
    rw [W_symm (A.pos u) (A.pos v), W_symm (p u) (p v)]
    ac_rfl
  have far {u v} (l : Adj u v) (h : 4 * D < ‖A.pos u‖) : d u v = 0 := by
    have h' : 2 * (2 * D) < ‖A.pos u‖ := by linarith
    have huv : dist (A.pos u) (A.pos v) ≤ D :=
      (A.adj_dist l).le.trans (by linarith [A.δ_small])
    have hv : dist (A.pos u) (p v) ≤ 2 * D :=
      (dist_triangle _ _ _).trans ((add_le_add huv (hp v)).trans (by linarith))
    have r : D ≤ 2 * D := by linarith
    unfold d
    rw [W_far _ h' ((hp u).trans r) hv, W_far _ h' (huv.trans r) hv]
    grind only
  have hz' : (∑ f ∈ z, cir d f.vert) = 0 := by
    apply cancel z (fun ⟨f,i⟩ => d (f.vert i) (f.vert (i+1)))
      (fun ⟨f,i⟩ => (f.rev i,i))
    · rintro ⟨f,i⟩; simp
    · rintro ⟨f,i⟩ h
      have : (!f.upper) = f.upper := congrArg (fun p => p.1.upper) h
      simp at this
    · rintro ⟨f,i⟩
      simpa using sym (f.vert (i+1)) (f.vert i)
    · rintro ⟨f,i⟩ _ hf
      exact far (f.adj i) (lt_of_not_ge fun h => hf (hz (f.rev i) (i+1) (by simpa using h)))
  rw [← A.degree_pos z ho, ← CharTwo.add_eq_zero, ← sum_add_distrib]
  apply Eq.trans _ hz'
  apply sum_congr rfl
  intro f _
  simp only [cir_eq, d]
  grind only

theorem degree (z : Finset A.J)
    (hz : ∀ j : A.J, cir W (fun i => A.loc c (A.corner j i)) ≠ 0 → j ∈ z) :
    (∑ j ∈ z, cir W (fun i => A.loc c (A.corner j i))) = 1 := by
  classical
  let D := ‖c‖ + 2
  let p v := A.loc c (A.tile v)
  let q (f : Face) := cir W (fun i => p (f.vert i))
  have hp v : dist (A.pos v) (p v) ≤ D := by
    apply (dist_triangle _ (A.pos v - c) _).trans
    apply add_le_add
    · rw [dist_eq_norm, sub_sub_cancel]
    · rw [dist_comm]
      exact A.near_loc c v
  have hf := Face.finite_incident (A.finite_pos
    (Metric.isBounded_closedBall (x := 0) (r := 4 * D)))
  let y := z.image Subtype.val
  let Z := y ∪ insert origin hf.toFinset
  have big (f : Face) (i : Fin 3) (h : ‖A.pos (f.vert i)‖ ≤ 4 * D) : f ∈ Z := by
    apply mem_union_right
    apply mem_insert_of_mem
    exact hf.mem_toFinset.mpr ⟨i, by simpa [Metric.mem_closedBall] using h⟩
  calc
    _ = ∑ f ∈ y, q f := by
      unfold y
      rw [sum_image Subtype.val_injective.injOn]; rfl
    _ = ∑ f ∈ Z, q f := by
      apply sum_subset (subset_union_left)
      intro f _ hf
      by_cases t : A.Tri f
      · by_contra n
        exact hf (mem_image.mpr ⟨⟨f,t⟩, hz _ n, rfl⟩)
      · obtain ⟨i,j,e,d⟩ := Function.not_injective_iff.mp t
        apply cir_zero _ W_self W_symm
        intro inj
        exact d (inj (congrArg (A.loc c) (A.tile_eq (f.adj_any d) e)))
    _ = 1 :=
      A.displaced p D (by unfold D; linarith [norm_nonneg c]) hp Z
        (mem_union_right _ (mem_insert_self ..)) big
