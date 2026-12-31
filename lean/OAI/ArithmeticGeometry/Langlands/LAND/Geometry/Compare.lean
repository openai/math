module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Room
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Filler

/-!
# Uniformity from joint profiles
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open Equiv (Perm)

variable {E I : Type} [NormedAddCommGroup E] [Fintype I]

private def cost (x y : I → E) := energy (hist (fun i => (x i, y i)))

private theorem cost_sum (x y : I → E) : cost x y = ∑ i, ‖y i - x i‖^2 := by
  simp [cost,energy,mass]
  rfl

private theorem cost_cross (x y z : I → E) :
    cost x y ≤ 2 * (cost z x + cost z y) := by
  rw [cost_sum, cost_sum, cost_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := dist_triangle (y i) (z i) (x i)
  rw [dist_comm (z i)] at h
  simp only [dist_eq_norm] at h
  nlinarith [norm_nonneg (y i - x i), sq_nonneg (‖x i - z i‖ - ‖y i - z i‖)]

private theorem predict (x y : I → E) (m t : Profile E)
    (h : hist (fun i => (x i, y i)) = m + t) :
    ∃ z : I → E, cost z y = energy t ∧
      hist (fun i => (x i,z i)) = m + (t.map Prod.fst).map (fun a => (a,a)) := by
  let p : Multiset ((E×E)×E) := m.map (fun a => (a,a.2)) + t.map (fun a => (a,a.1))
  obtain ⟨v,hv,hi⟩ := histogram_lift p Prod.fst (fun i => (x i,y i))
    (by rw [h]; simp [p])
  let z := fun i => (v i).2
  have hv' : hist (fun i => ((x i,y i), z i)) = p := by simpa [← hi,z] using hv
  refine ⟨z, ?_, ?_⟩
  · have g := congrArg (Multiset.map (fun a => (a.2, a.1.2))) hv'
    simp [p] at g
    rw [cost,g,energy_add,energy_diagonal,zero_add]
  · simpa [p,Function.comp_def] using congrArg (Multiset.map (fun a => (a.1.1,a.2))) hv'

private theorem matchEnds (x y x' y' : I → E) (m t u : Profile E)
    (h : hist (fun i => (x i, y i)) = m + t)
    (h' : hist (fun i => (x' i, y' i)) = m + u) (hx : hist x = hist x') :
    ∃ ρ : Perm I, (∀ i, x' (ρ i) = x i) ∧
      cost y (fun i => y' (ρ i)) ≤ 2 * (energy t + energy u) := by
  have g : t.map Prod.fst = u.map Prod.fst := by
    suffices q : (m+t).map Prod.fst = (m+u).map Prod.fst by simpa using q
    rw [← h, ← h', map_hist, map_hist, hx]
  obtain ⟨z,hz,hp⟩ := predict x y m t h
  obtain ⟨z',hz',hp'⟩ := predict x' y' m u h'
  rw [g, ← hp'] at hp
  obtain ⟨ρ,hρ⟩ := align hp
  simp only [Prod.mk.injEq] at hρ
  refine ⟨ρ, fun i => (hρ i).1, (cost_cross _ _ z).trans ?_⟩
  rw [hz, ← hz', show z = (fun i => z' (ρ i)) from funext fun i => (hρ i).2.symm]
  unfold cost
  rw [hist_equiv ρ (fun i => (z' i,y' i))]

namespace Room.Shows

variable [NormedSpace ℝ E] {b : Bar E} {R : Room b} {m : Profile E}
variable {σ τ σ' τ' : Perm R.I} {δ δ' : ℝ}

theorem compare (h : R.Shows m σ τ δ) (h' : R.Shows m σ' τ' δ') :
    dist (R.d σ τ) (R.d σ' τ') ≤ R.e + (b.C * √(2 * (δ + δ')) + R.e) := by
  obtain ⟨t,ht,H⟩ := h
  obtain ⟨u,hu,H'⟩ := h'
  let f (σ : Perm R.I) (i : R.I) := R.y (σ i)
  obtain ⟨ρ,hρ,hc⟩ := matchEnds (f σ) (f τ) (f σ') (f τ') m t u H H'
    ((hist_equiv σ R.y).trans (hist_equiv σ' R.y).symm)
  unfold Room.d
  rw [← R.invari σ' τ' ρ]
  refine (dist_dist_dist_le ..).trans (add_le_add ((R.bound ..).trans ?_) ((R.bound ..).trans ?_))
  · change b.C * √(cost (f σ) (fun i => f σ' (ρ i))) + _ ≤ _
    rw [funext hρ]
    simp [cost_sum]
  · exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hc.trans (by linarith))) b.cnn) _

theorem bound (h : R.Shows m σ τ δ) :
    R.d σ τ ≤ b.C * √(energy m + δ) + R.e := by
  obtain ⟨t,ht,H⟩ := h
  refine (R.bound ..).trans ?_
  rw [H,energy_add]
  have := b.cnn
  gcongr

end Room.Shows
end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
