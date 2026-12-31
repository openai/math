module

public import OAI.Geometry.PlaneColoring.Sea.Five.ThreeArmObstruction

/-!
Five-color correction theorem.
-/

@[expose] public section

noncomputable section
namespace OAI.Geometry.PlaneColoring.Sea.Five
open CharTwo

variable {V : Type*} (G : Five V)

private theorem directed :
    ∃ d : V → V → F₂,
      (∀ t : G.Face, d t.a t.b + d t.b t.c = d t.a t.c) ∧
      (∀ u v, G.far u v → d u v = W (G.pos u) (G.pos v)) := by
  obtain ⟨p,hp,he⟩ := G.collapse
  let P : G.Place := ⟨p,hp,he⟩
  obtain ⟨f, hf, hq⟩ := triangle_dual Face.a Face.b Face.c G.far P.q
    (fun _ => P.noObstruction)
  -- Add the correction and also two connector costs from actual
  -- to collapsed positions.
  refine ⟨fun u v => f u v + P.w 0 u v + W (G.pos u) (p u) + W (G.pos v) (p v), ?_, ?_⟩
  · intro t
    have h := (hq t).trans (P.dq t 0).symm
    grind only
  · intro u v hv
    have vu := G.short (G.symm hv.1)
    have vpu : dist (G.pos v) (p u) ≤ 300 :=
      (dist_triangle _ _ _).trans ((add_le_add vu (hp u)).trans (by norm_num))
    have farV : 2 * 300 < ‖G.pos v‖ := by linarith only [hv.2]
    change f u v + W (p u) (p v) + W (G.pos u) (p u) + W (G.pos v) (p v) = _
    rw [hf u v hv, W_far 300 farV vpu ((hp v).trans (by norm_num)),
      W_far 300 farV (vu.trans (by norm_num)) vpu, W_symm (G.pos v) (G.pos u)]
    grind only

/-- On links we can correct W near the origin so that every
triangle sums to zero. -/
theorem correction :
    ∃ f : V → V → F₂,
      (∀ u, f u u = 0) ∧
      (∀ u v, f u v = f v u) ∧
      (∀ u v w, G.link u v → G.link v w → G.link u w → f u v + f v w = f u w) ∧
      (∀ u v, G.link u v → 5000 < ‖G.pos u‖ → f u v = W (G.pos u) (G.pos v)) := by
  classical
  obtain ⟨d, hd, far_d⟩ := G.directed
  let f u v :=
    if G.link u v then
      if G.T u → G.T v then d u v else d v u
    else 0
  have up {u v} (l : G.link u v) (h : G.T u → G.T v) : f u v = d u v := by
    rw [show f u v = _ from ite_eq_left l, ite_eq_left h]
  have diag u : d u u = 0 := by
    have := hd ⟨u,u,u,G.refl u,G.refl u,G.refl u,id,id⟩
    simpa using this.symm
  have down {u v} (l : G.link u v) (h : G.T u → G.T v) : f v u = d u v := by
    unfold f
    rw [ite_eq_left (G.symm l)]
    split
    · rename_i hv
      exact CharTwo.add_eq_zero.mp
        ((hd ⟨v,u,v,G.symm l,l,G.refl v,hv,h⟩).trans (diag v))
    · rfl
  have sym u v : f u v = f v u := by
    by_cases l : G.link u v
    · by_cases h : G.T u → G.T v
      · rw [up l h, down l h]
      · have h' : G.T v → G.T u := by tauto
        rw [up (G.symm l) h', down (G.symm l) h']
    · unfold f
      rw [ite_eq_right l, ite_eq_right (mt G.symm l)]
  refine ⟨f, fun u => (up (G.refl u) id).trans (diag u), sym, ?_, ?_⟩
  · have sorted (t : G.Face) :
        f t.a t.b + f t.b t.c + f t.c t.a = 0 := by
      rw [up t.ab t.tab, up t.bc t.tbc, down t.ac (t.tbc ∘ t.tab), hd,
        CharTwo.add_self_eq_zero]
    intro u v w uv vw uw
    rw [← CharTwo.add_eq_zero, sym u w]
    let r x y := G.T x → G.T y
    have : r u v ∧ r v w ∨ r v w ∧ r w u ∨ r w u ∧ r u v := by
      unfold r; grind only
    rcases this with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact sorted ⟨u,v,w,uv,vw,uw,a,b⟩
    · rw [add_assoc, add_comm]
      exact sorted ⟨v,w,u,vw,G.symm uw,G.symm uv,a,b⟩
    · rw [add_comm, ← add_assoc]
      exact sorted ⟨w,u,v,G.symm uw,uv,G.symm vw,a,b⟩
  · intro u v uv far
    have fv : 4000 < ‖G.pos v‖ := by
      linarith [norm_sub_norm_le (G.pos u) (G.pos v),
          show ‖G.pos u - G.pos v‖ ≤ 100 by simpa [dist_eq_norm] using G.short uv]
    unfold f
    rw [ite_eq_left uv]
    split
    · exact far_d u v ⟨uv,fv⟩
    · rw [far_d v u ⟨G.symm uv, by linarith only [far]⟩, W_symm]
