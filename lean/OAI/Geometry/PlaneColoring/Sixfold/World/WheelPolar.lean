module

public import OAI.Geometry.PlaneColoring.Sixfold.WheelCandidate
import OAI.Geometry.PlaneColoring.Cover.BeamPairs

/-!
# Diameters witnessing binary beams and residues
-/

public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

open Words
open Filter _root_.Topology
open scoped InnerProductSpace

namespace World
variable (W : World) {p : Palette} {θ : ℝ}

structure Polar (p : Palette) (θ : ℝ) : Prop where
  tang (c) : W.H.Tangent W.x c (θ + 3/2) ∨ W.H.Tangent W.x c (θ + 3/2 + 3) → c ∈ p
  cross : p ∈ W.r → ∀ c ∉ p, c ∈ W.H.M (W.x + ray θ) ∨ c ∈ W.H.M (W.x + ray (θ+3))

lemma polar_res (h : p ∈ W.r) : ∃ s, ∀ᶠ θ in 𝓝 s, W.Polar p θ := by
  obtain ⟨_,⟨s,v,hv,rfl⟩,_,k,rfl⟩ := h
  let t := s + k.val
  have hz : W.H.Reading W.x (t+3) (v (k+3)) := by
    refine (hv _).congr_ray ?_
    symm; simpa [t] using ray_hex_add s k 3
  refine ⟨t, ?_⟩
  filter_upwards [(hv k).eventually,
    (continuous_add_const _).continuousAt.eventually hz.eventually] with θ h1 h2
  have claim c (hc : c ∉ (W.project v k ∪ W.project v (k+3))ᶜ) :
      c ∈ v k ∨ c ∈ v (k+3) := by
    simp only [Finset.mem_compl, Finset.mem_union, not_not] at hc
    exact hc.imp (fun ha => (W.law _ h1.letter).1 ha) (fun ha => (W.law _ h2.letter).1 ha)
  constructor
  · intro c h
    by_contra hc
    rcases claim c hc with ha|ha
    · rcases h with ht|ht <;> apply h1.dot_ne ha ht <;>
        simp only [ray_add_three, inner_neg_left, inner_ray_quarter, neg_zero]
    · rcases h with ht|ht <;> apply h2.dot_ne ha ht <;>
        simp only [ray_add_three, inner_neg_right, inner_neg_left, inner_ray_quarter, neg_zero]
  · intro _ c hc
    rw [h1.eq,h2.eq]
    exact claim c hc

lemma polar_R {a b} (h : W.H.R W.x a b) :
    ∃ s, ∀ᶠ θ in 𝓝 s, W.Polar {a,b} θ := by
  by_cases hr : ({a,b} : Palette) ∈ W.r
  · exact W.polar_res hr
  obtain ⟨_,t,h⟩ := h
  let s := t - 3/2
  have claim c : ∀ᶠ θ in 𝓝 s,
      W.H.Tangent W.x c (θ + 3/2) ∨ W.H.Tangent W.x c (θ + 3/2 + 3) →
      c ∈ ({a,b} : Palette) := by
    have eq : s + 3/2 = t := sub_add_cancel ..
    have cl := W.H.isClosed_tangent W.x c
    by_contra! hf
    have union := (cl.preimage (continuous_add_const (3/2))).union
      (cl.preimage ((continuous_add_const (3/2)).add_const 3))
    have tf : W.H.Tangent W.x c (s + 3/2) ∨ W.H.Tangent W.x c (s + 3/2 + 3) :=
      isClosed_iff_frequently.mp union s (hf.mono fun _ hh => hh.1)
    rw [eq,h] at tf
    exact hf.exists.choose_spec.2 (by simpa using tf)
  exact ⟨s,(eventually_all.mpr claim).mono fun _ h => ⟨h,fun hc => (hr hc).elim⟩⟩

variable {W : World}

private lemma Polar.match_aux (h : W.Polar p θ) :
    ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧
      W.H.Tangent W.x a (θ+3/2) ∧ W.H.Tangent W.x b (θ+3/2+3) := by
  by_contra! hn
  obtain ⟨a,ha⟩ := W.H.exists_tangent W.x (θ+3/2)
  obtain ⟨b,hb⟩ := W.H.exists_tangent W.x (θ+3/2+3)
  have e (a b : Color) (ha : W.H.Tangent W.x a (θ+3/2))
      (hb : W.H.Tangent W.x b (θ+3/2+3)) : a = b := by
    by_contra hab
    exact hn a (h.tang _ (.inl ha)) b (h.tang _ (.inr hb)) hab ha hb
  obtain rfl := e a b ha hb
  have bad : W.H.R W.x a a := by
    refine W.hard.r_eq_pair (t := θ + 3/2) fun c hc => ?_
    exact hc.imp (fun hc => e _ _ hc hb) (fun hc => (e _ _ ha hc).symm)
  exact bad.1 rfl

private lemma eventually_noboth (W : World) (s : ℝ) :
    ∀ᶠ θ in 𝓝[≠] s, ∀ a, W.H.Tame W.x a →
      W.H.Tangent W.x a (θ+3/2) → ¬ W.H.Tangent W.x a (θ+3/2+3) := by
  refine eventually_all.mpr fun a => ?_
  by_cases ha : W.H.Tame W.x a
  · obtain ⟨_,u,h⟩ := ha
    have ht : Tendsto (· + (3/2)) (𝓝[≠] s) (𝓝[≠] (s+3/2)) :=
      ((Homeomorph.addRight (3/2)).map_punctured_nhds_eq s).le
    filter_upwards [ht.eventually (Cover.avoid_orth _ (norm_ray u))] with θ hn _ h1 h2
    have h' := h _ h2
    rw [ray_add_three, inner_neg_right, neg_nonneg] at h'
    exact hn (real_inner_comm .. |>.trans (le_antisymm h' (h _ h1)))
  · exact .of_forall fun _ h => (ha h).elim

private lemma through {a : Color}
    (h : ∀ c, W.H.Tangent W.x c θ → c = a) : W.H.ThroughTangent W.x a θ := by
  have ha : ∀ᶠ y in beam W.x θ, W.H.M y ⊆ {a} :=
    Cover.eventually_beam_subset fun c hc => Finset.mem_singleton.mpr (h c hc)
  apply Cover.throughTangent_of_beam
  filter_upwards [ha] with y hy
  obtain ⟨c,hc⟩ := W.H.M_nonempty y
  obtain rfl := Finset.mem_singleton.mp (hy hc)
  exact hc

lemma eventually_match (hs : p.card = 2) (W : World) (s : ℝ) :
    ∀ᶠ θ in 𝓝[≠] s, W.Polar p θ →
      ∃ a b : Color, p = {a,b} ∧ a ≠ b ∧
        W.H.Tangent W.x a (θ+3/2) ∧ W.H.Tangent W.x b (θ+3/2+3) ∧
        (W.H.Tame W.x b → W.H.ThroughTangent W.x a (θ+3/2)) ∧
        (W.H.Tame W.x a → W.H.ThroughTangent W.x b (θ+3/2+3)) := by
  filter_upwards [eventually_noboth W s] with θ hn h
  obtain ⟨a,ha,b,hb,hne,ta,tb⟩ := h.match_aux
  have e : p = {a,b} := by
    symm
    exact Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,ha,hb]) (by simp [hs,hne])
  refine ⟨a,b,e,hne,ta,tb, fun ht => through (fun c tc => ?_), fun ht => through (fun c tc => ?_)⟩
  · have ha := h.tang c (.inl tc)
    simp only [e, Finset.mem_insert, Finset.mem_singleton] at ha
    exact ha.resolve_right (by rintro rfl; exact hn _ ht tc tb)
  · have ha := h.tang c (.inr tc)
    simp only [e, Finset.mem_insert, Finset.mem_singleton] at ha
    exact ha.resolve_left (by rintro rfl; exact hn _ ht ta tc)

private lemma no_split {c : Color} {u v : ℝ} (hc : c ∈ W.H.M (W.x + ray θ))
    (hu : W.H.ThroughTangent W.x c u) (hv : W.H.ThroughTangent W.x c v)
    (hu' : ⟪ray u, ray θ⟫_ℝ < 0) (hv' : 0 < ⟪ray v, ray θ⟫_ℝ) : False := by
  have ct : W.H.Contact W.x (W.x + ray θ) c := ⟨by simp, by simp [W.full],hc⟩
  exact (ct.near hv (by rwa [add_sub_cancel_left])).not_far
    (ct.far hu (by rwa [add_sub_cancel_left]))

lemma Polar.no_split (h : W.Polar p θ) (hr : p ∈ W.r) {c : Color} (hc : c ∉ p)
    {u v : ℝ} (hu : W.H.ThroughTangent W.x c u) (hv : W.H.ThroughTangent W.x c v)
    (hu' : ⟪ray u, ray θ⟫_ℝ < 0) (hv' : 0 < ⟪ray v, ray θ⟫_ℝ) : False := by
  rcases h.cross hr c hc with h|h
  · exact World.no_split h hu hv hu' hv'
  · exact World.no_split h hv hu
      (by rwa [ray_add_three,inner_neg_right,neg_neg_iff_pos])
      (by rwa [ray_add_three,inner_neg_right,Left.neg_pos_iff])

lemma r_R {a b : Color} (hr : ({a,b} : Palette) ∈ W.r) : W.H.R W.x a b := by
  obtain ⟨s,h⟩ := W.polar_res hr
  exact W.hard.r_eq_pair (t := s+3/2) fun c hc => by simpa using h.self_of_nhds.tang c hc
