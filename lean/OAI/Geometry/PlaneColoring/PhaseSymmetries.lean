module
public import OAI.Geometry.PlaneColoring.OrdinaryPhases
public import OAI.Geometry.PlaneColoring.Cover.BeamSymmetry

/-! # Ordinariness under symmetries -/

public section

namespace OAI.Geometry.PlaneColoring
open Filter
open scoped ComplexConjugate InnerProductSpace

lemma Words.Split.mirror {P Q : ℝ → Prop} {d : ℝ} (h : Split P (-d - 3))
    (e : ∀ s, Q s ↔ P (-s)) : Split Q d := by
  intro hd
  have hp : P (-d - 3 + 3 / 2) := by
    rw [show -d - 3 + 3 / 2 = -(d + 3 / 2) by ring]
    exact (e _).mp hd
  obtain ⟨⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩⟩ := h hp
  rw [ray_sub_three, inner_neg_right, neg_neg_iff_pos] at hu
  rw [ray_sub_three, inner_neg_right, Left.neg_pos_iff] at hv
  have eq (x) : ⟪ray (-x), ray d⟫_ℝ = ⟪ray x, ray (-d)⟫_ℝ := by
    rw [inner_ray_abs, inner_ray_abs, show -x-d = -(x - -d) by ring, abs_neg]
  exact ⟨⟨-v, by rwa [eq], by rwa [e, neg_neg]⟩, ⟨-u, by rwa [eq], by rwa [e, neg_neg]⟩⟩

namespace Cover

variable (H : Cover) (σ : Equiv.Perm Color) (x : ℂ) (a b : Color)

lemma tangent_relabel (t) :
    (H.relabel σ).Tangent x a t ↔ H.Tangent x (σ.symm a) t := Iff.rfl

lemma tangent_reflect (t) :
    H.reflect.Tangent x a t ↔ H.Tangent (conj x) a (-t) := by
  rw [Tangent, Tangent, ← map_conj_beam, frequently_map]
  rfl

lemma R_relabel : (H.relabel σ).R x a b ↔ H.R x (σ.symm a) (σ.symm b) := by
  unfold R
  conv_rhs =>
    enter [2, 1, t]
    rw [σ.symm.surjective.forall]
  simp [tangent_relabel]

lemma R_reflect : H.reflect.R x a b ↔ H.R (conj x) a b := by
  simp only [R, tangent_reflect]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨-(t+3), fun c => by rw [show -(t+3)+3 = -t by ring, or_comm, ht]⟩
  · rintro ⟨t,ht⟩
    exact ⟨-(t+3), fun c => by rw [show -(t+3)+3 = -t by ring, neg_neg, neg_neg, or_comm, ht]⟩

variable {H x} {θ : ℝ}

lemma Ordinary.relabel (h : H.Ordinary x θ) : (H.relabel σ).Ordinary x θ := by
  intro k
  exact ⟨fun c => (h k).tangent (σ.symm c), fun c => (h k).through (σ.symm c), by
    intro a b he hr
    rw [R_relabel] at hr
    exact (h k).noR _ _ ((H.edge_relabel σ _ _ _).mp (by simpa using he)) hr⟩

lemma Ordinary.reflect (h : H.Ordinary x θ) : H.reflect.Ordinary (conj x) (-θ) := by
  intro k
  have hm : H.OrdinaryDir x (-(-θ + k)-3) := by
    convert h (-k-3) using 1
    push_cast
    ring
  have hp : H.OrdinaryDir x (-(-θ + k)) := by simpa [add_comm] using h (-k)
  constructor
  · exact fun c => (hm.tangent c).mirror fun _ => by simp [tangent_reflect]
  · exact fun c => (hm.through c).mirror fun _ => by simp
  · intro a b he hr
    simp only [edge_reflect, starRingEnd_self_apply] at he
    rw [R_reflect, map_add, starRingEnd_self_apply, ← ray_neg] at hr
    exact hp.noR _ _ he hr

end Cover
end OAI.Geometry.PlaneColoring
