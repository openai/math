module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Ticket

/-! Torque coordinates. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model


open Laurent Laurent.Grid Forms

variable {K A : Type} [Field K] [CommRing A] {f : K →+* A} {d : ℕ}
  {v : Fin d → A}

/-- Blueprint for a panel before toric restriction is given. -/
structure Still (f : K →+* A) (J : Set (Fin d)) (j : Fin d) (v r : Fin d → A) : Prop where
  hj : j ∈ J
  eq (i : Fin d) : v j * r i = v i
  rj : r j = 1
  cubic : Cubic f (chartCoords j v r) (J \ {j})

structure Torque (f : K →+* A) (v : Fin d → A) (ρ : A →+* Laurent K (Fin d)) : Prop where
  comm (a) : ρ (f a) = algebraMap K (Laurent K (Fin d)) a
  val (i) : ρ (v i) = x K i

lemma torque_empty (h : Cubic f v ∅) : ∃! ρ, Torque f v ρ := by
  obtain ⟨ρ,g,w⟩ := h.lift (algebraMap K (Laurent K (Fin d))) (x K) (by simp)
  exact ⟨ρ,⟨g,w⟩,fun _ p => h.ext _ _
    (fun a => (p.comm a).trans (g a).symm) (fun i => (p.val i).trans (w i).symm)⟩

namespace Still

variable {j : Fin d} {J : Set (Fin d)} {r : Fin d → A} (h : Still f J j v r)

include h

lemma panel {ρ} (p : Torque f v ρ) : Panel f J j v r ρ :=
  ⟨h.hj,h.eq,h.rj,h.cubic,p.comm,p.val⟩

lemma torque : ∃! ρ, Torque f v ρ := by
  obtain ⟨ρ,g,w⟩ := h.cubic.lift (algebraMap K (Laurent K (Fin d)))
    (chartCoords j (x K) (ratio K j)) (fun i _ => (cubic_chart j).unit i trivial)
  refine ⟨ρ,⟨g,?_⟩,fun _ p => h.cubic.ext _ _
    (fun a => (p.comm a).trans (g a).symm)
    (fun i => ((h.panel p).val_coords i).trans (w i).symm)⟩
  intro i
  have k : ρ (v j) = x K j := by simpa [chartCoords] using w j
  by_cases e : i = j
  · exact e ▸ k
  have : ρ (r i) = ratio K j i := by simpa [chartCoords,e] using w i
  rw [← h.eq i,map_mul,k,this,x_ratio]

end Still
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model
