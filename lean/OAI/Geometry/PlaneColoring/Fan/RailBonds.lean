module

public import OAI.Geometry.PlaneColoring.Fan.ArcLaw

/-! # Rail bonds -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology
open scoped InnerProductSpace

def approach (x : ℂ) (φ : ℝ) (t : Bool) :=
  map (walk x φ t) (𝓝[>] 0)

instance (x φ t) : (approach x φ t).NeBot := by unfold approach; infer_instance

variable {H : Cover} {x y : ℂ} {φ ψ : ℝ} {t u : Bool} {a : Color}

lemma Rail.Y.seen (h : Rail.Y H x φ t a) : Seen H (approach x φ t) a := h.freq

lemma Rail.Core.runs (h : Rail.Core H x φ t a) :
    Runs H (x+ray φ) (approach x φ t) a := h.component.frequently

/-- Points along the first rail have distance-one mates arbitrarily
close in the iterated sense specified here. -/
def Bond (x : ℂ) (φ : ℝ) (t : Bool) (y : ℂ) (ψ : ℝ) (u : Bool) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] 0, ∃ η ∈ Ioo 0 δ, dist (walk x φ t ε) (walk y ψ u η) = 1

lemma Bond.direct (hd : dist x y = 1) : Bond x φ t y φ t := by
  intro δ hδ
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  exact ⟨_,hε,by rwa [walk,walk,dist_add_right]⟩

lemma Twist.bond (h : Twist (approach x φ t) (approach y ψ u)) : Bond x φ t y ψ u := by
  intro δ hδ
  let K := walk y ψ u '' Ioo 0 δ
  have hk : K ∈ approach y ψ u :=
    show walk y ψ u ⁻¹' K ∈ 𝓝[>] 0 from
      mem_of_superset (Ioo_mem_nhdsGT hδ) (fun _ he => ⟨_,he,rfl⟩)
  have hc : IsPreconnected K :=
    isPreconnected_Ioo.image _ (continuous_walk ..).continuousOn
  have he : ∀ᶠ ε in 𝓝[>] 0, ∃ z ∈ K, dist z (walk x φ t ε) = 1 := h.crosses hk hc
  filter_upwards [he] with ε hε
  obtain ⟨_,⟨η,hη,rfl⟩,d⟩ := hε
  exact ⟨_,hη,(dist_comm ..).trans d⟩

private lemma avoids (y ψ u x) :
    ∀ᶠ η in 𝓝[>] 0, walk y ψ u η ≠ x := by
  filter_upwards [ray_shift_eventually_ne ψ u (x-y)] with η h
  intro e
  exact h (by rw [← e,walk,add_sub_cancel_left])

private lemma avoids_two (x y ψ u) :
    ∀ᶠ η in 𝓝[>] 0, ∀ θ, walk y ψ u η ≠ x + (2 : ℝ) • ray θ := by
  let A := Metric.sphere x 2 ∩ Metric.sphere y 1
  have hf : A.Finite := by
    by_cases e : x = y
    · exact finite_empty.subset (by rintro _ ⟨a,b⟩; rw [Metric.mem_sphere,e,b] at a; norm_num at a)
    exact sphere_inter_finite e _ _
  have he : ∀ᶠ η in 𝓝[>] 0, ∀ z ∈ A, walk y ψ u η ≠ z :=
    (eventually_all_finite hf).mpr fun _ _ => avoids ..
  filter_upwards [he] with η h
  intro θ e
  apply h _ _ e
  refine ⟨?_,by rw [← e]; exact dist_walk ..⟩
  rw [Metric.mem_sphere,dist_eq_norm,add_sub_cancel_left,two_smul,← two_mul,norm_mul]
  norm_num

lemma Bond.miss (h : Bond x φ t y ψ u) {p : Palette} (hp : Cluster H x φ t p) :
    ∃ q, Cluster H y ψ u q ∧ Disjoint p q := by
  by_contra! hn
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((rail_covered hn).and (avoids y ψ u x)).and (avoids_two x y ψ u))
  obtain ⟨ε,hr,η,hη,d⟩ := (hp.and_eventually (h δ hδ)).exists
  obtain ⟨⟨bad,ne⟩,ne'⟩ := hs hη
  exact bad (hr.disjoint d ne (ne' _))

lemma Bond.excludes (h : Bond x φ t y ψ u) (hy : Rail.Y H x φ t a) :
    ¬ Rail.Core H y ψ u a := by
  obtain ⟨p,hp,ha⟩ := hy
  obtain ⟨q,hq,d⟩ := h.miss hp
  exact fun hc => Finset.disjoint_left.mp d ha (hc q hq)

end OAI.Geometry.PlaneColoring.Fan
