module

public import OAI.Geometry.PlaneColoring.Fan.StrictBeamCuts

/-! # Semicircle hints -/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology
open scoped InnerProductSpace

namespace Frame

open FiniteModel

variable {H : Cover} {l : Lot} (f : Frame H l)
variable {x y : ℂ} {a : Color} {d : D} {k : Bin}

private lemma missing (hp : 1 ≤ h l) {P : ℝ → Prop} {θ : ℝ}
    (hs : ∀ φ, P φ → 0 ≤ ⟪ray φ, ray θ⟫_ℝ) :
    ∃ k : Bin, k.ok l ∧ ¬ f.InInner k P := by
  obtain ⟨k,hk,t,ht,e⟩ := f.exists_bin hp (θ+3/2)
  use k,hk
  rintro ⟨b,hb,hin,φ,hφ,h⟩
  have ne := f.inner_arc_of_bin hk hb hin ht hφ
  rw [ray_sub,e,← ray_sub,add_sub_cancel_right] at ne
  exact ne.not_ge (hs _ h)

lemma tame_missing (hp : 1 ≤ h l) (ht : H.Tame x a) :
    ∃ k : Bin, k.ok l ∧ ¬ f.InInner k (H.Tangent x a) := by
  obtain ⟨-,θ,hs⟩ := ht
  exact f.missing (θ := θ) hp (fun φ h => by rw [real_inner_comm]; exact hs _ h)

lemma contact_missing (hp : 1 ≤ h l) (hc : H.Contact x y a) :
    ∃ k : Bin, k.ok l ∧ ¬ f.InInner k (H.ThroughTangent x a) := by
  obtain ⟨θ,e⟩ := exists_ray_eq hc.hnorm
  by_cases hn : H.Near x y a
  · apply f.missing hp (θ := θ)
    intro φ h
    rw [e]
    exact not_lt.mp fun neg => hn.not_far (hc.far h neg)
  · apply f.missing hp (θ := θ+3)
    intro φ h
    rw [ray_add_three,e,inner_neg_right,neg_nonneg]
    exact not_lt.mp fun pos => hn (hc.near h pos)

lemma tame_of_missing (hd : d.ok l) (hm : a ∈ H.M x) :
    f.InInner d.even (H.Tangent x a) ∨ H.Tame x a := by
  rw [f.inInner_iff hd (fun _ _ e h => h.congr e)]
  refine or_iff_not_imp_left.mpr fun hn => ⟨hm,f.angle d,fun t h => ?_⟩
  rw [real_inner_comm]; exact not_lt.mp fun neg => hn ⟨_,neg,h⟩

lemma solid_inner (hk : k.ok l) (ht : f.InBin k (H.ThroughTangent x a))
    (hi : f.InInner k (H.ThroughTangent x a)) : H.Solid x a := by
  obtain ⟨θ,hθ,ht⟩ := ht
  obtain ⟨b,hb,hin,φ,hφ,h⟩ := hi
  have neg := f.inner_arc_of_bin hk hb hin hθ hφ
  have eq := inner_ray_quarter (θ-3/2)
  rw [sub_add_cancel] at eq
  refine ⟨_,_,h,ht,?_,?_⟩ <;> intro e
  · rw [e] at neg; linarith
  · rw [e,inner_neg_left] at neg; linarith

lemma solid_cover (hd : d.ok l) (hs : H.Solid x a) :
    f.InInner d.even (H.ThroughTangent x a) ∨
    f.InInner d.opp.even (H.ThroughTangent x a) := by
  obtain ⟨t,ht,ne⟩ := hs.transverse (norm_ray (f.angle d))
  rw [f.inInner_iff hd (fun _ _ e h => h.congr e),
    f.inInner_iff hd.opp (fun _ _ e h => h.congr e), f.ray_angle_opp hd]
  rcases ne.lt_or_gt with lt|gt
  · exact .inl ⟨_,lt,ht⟩
  · exact .inr ⟨_,by rwa [inner_neg_right,neg_neg_iff_pos],ht⟩

end Frame
end OAI.Geometry.PlaneColoring.Fan
