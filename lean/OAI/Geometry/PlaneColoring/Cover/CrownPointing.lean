module

public import OAI.Geometry.PlaneColoring.Cover.CrownInterfaceCycle
public import OAI.Geometry.PlaneColoring.Cover.Polar.HexagonContinuum
public import OAI.Geometry.PlaneColoring.Cover.BeamTangents

/-!
# In the full pentagon: through neighbors and pointing
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

open Polar

lemma cb_exclude [H.Good] (h : H.Blocker x {a,b}) (ha : H.Through x a) (hb : H.Through x b) :
    ∀ᶠ y in 𝓝[≠] x, ¬(a ∈ H.M y ∧ b ∈ H.M y) := by
  rw [← not_frequently]
  simp only [mem_M]
  intro hf
  obtain ⟨t,ht⟩ := freq_beam_of_nhdsNE hf
  exact h.hull_disjoint ha hb (t := t) (Tangent.hull (ht.mono fun _ => And.left))
    (Tangent.hull (ht.mono fun _ => And.right))

/-- Two weak colors cannot be on the respective sides of such a disjoint
split along an approaching continuum. -/
private lemma weak_split {K : Set ℂ} (hc : IsPreconnected K) (hx : x ∈ closure K)
    (hnt : (closure K).Nontrivial)
    (hsub : ∀ y ∈ K, ((a ∈ H.M y ∧ b ∈ H.M y) ∨ (c ∈ H.M y ∧ d ∈ H.M y)) ∧
      ¬(b ∈ H.M y ∧ d ∈ H.M y)) :
    H.Through x a ∨ H.Through x c := by
  simp only [mem_M] at hsub
  have aux {a} (ha : K ⊆ H a) : H.Through x a :=
    through_iff.mpr (hnt.mono (hc.closure.subset_connectedComponentIn hx
      (closure_minimal ha (H.closed a))))
  by_cases ha : K ⊆ H a
  · exact .inl (aux ha)
  by_cases hc' : K ⊆ H c
  · exact .inr (aux hc')
  obtain ⟨y,hy,hy'⟩ := not_subset.mp ha
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hc'
  obtain ⟨w,hw,h⟩ := isPreconnected_closed_iff.mp hc _ _ (H.closed b) (H.closed d)
    (fun w hw => (hsub w hw).1.imp And.right And.right)
    ⟨_,hz,((hsub _ hz).1.resolve_right fun h => hz' h.1).2⟩
    ⟨_,hy,((hsub _ hy).1.resolve_left fun h => hy' h.1).2⟩
  exact ((hsub _ hw).2 h).elim

private def rayOnly (H : Cover) (x : ℂ) (t : ℝ) (p : Palette) :=
  ∀ᶠ y in beam x t, H.M y ⊆ p

private lemma rayOnly.tan (h : rayOnly H x t p) (hb : H.Tangent x b t) : b ∈ p := by
  obtain ⟨_,hby,hp⟩ := (Frequently.and_eventually hb h).exists
  exact hp (H.mem_M.mpr hby)

private lemma rayOnly.through (h : rayOnly H x t {a}) : H.Through x a := by
  refine ⟨t, throughTangent_of_beam ?_⟩
  filter_upwards [h] with y hy
  obtain ⟨b,hb⟩ := H.M_nonempty y
  obtain rfl := Finset.mem_singleton.mp (hy hb)
  exact hb

private lemma rayOnly.polar (h : rayOnly H x t p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), H.M (atRay x r t) ⊆ p :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually h

namespace Circuit

variable (C : Circuit H x) {i : ℤ}
local notation "f" => C.color

private lemma separate_beam
    (h : H.Reading x s {f (i-1), f (i+1)}) (ht : ⟪ray t, ray s⟫_ℝ = 0) :
    rayOnly H x t {f i} ∨ rayOnly H x t {f (i+2), f (i-2)} := by
  obtain ⟨ε,hε,hsub⟩ := (beam_basis x t).eventually_iff.mp ((h.beam ht).and
    (((eventually_edge_local H x).and (H.eventually_M_subset x)).filter_mono (beam_le_nhds x t)))
  let U := sector x t ε
  have hu : ∀ᶠ y in beam x t, y ∈ U := sector_mem_beam x t hε
  by_cases hm : f i ∈ H.used U
  · left
    refine hu.mono fun y hy b hb => Finset.mem_singleton.mpr ?_
    by_contra hn
    obtain ⟨_,_,_,_,⟨z,hz,he⟩,rfl,_⟩ := cut
      (H.used_edge_connected (isOpen_sector x t ε) (isPreconnected_sector x t ε))
      (· = f i) ⟨_,hm,rfl⟩ ⟨_,H.M_subset_used hy hb,hn⟩
    refine Finset.disjoint_left.mp (hsub hz).1 ?_ he.right
    rcases C.neighbors ((hsub hz).2.1 _ _ he) with rfl|rfl <;> simp
  right
  refine hu.mono fun y hy b hb => ?_
  have hd := Finset.disjoint_right.mp (hsub hy).1 hb
  rcases C.positions i ((hsub hy).2.2 hb) with rfl|rfl|rfl|rfl|rfl
  · exact (hm (H.M_subset_used hy hb)).elim
  all_goals simp at hd ⊢

variable [H.Good] (full : ∀ i, H.Blocker x {C.color i, C.color (i+2)})
include full

omit [H.Good] in
private lemma across (i) : H.Blocker x {f (i-1), f (i+1)} := by
  rw [show i+1 = i-1+2 by omega]
  exact full _

private lemma split (i) : H.R x (f (i+2)) (f (i-2)) ∨
    ∃ t s, rayOnly H x t {f i} ∧ rayOnly H x s {f (i+2),f (i-2)} := by
  have hb := C.across full i
  obtain ⟨s,hs⟩ := hb.letter
  let t := s+3/2
  have hp : ⟪ray t, ray s⟫_ℝ = 0 := inner_ray_quarter _
  have hp' : ⟪ray (t+3), ray s⟫_ℝ = 0 := by rw [ray_add_three, inner_neg_left, hp, neg_zero]
  rcases C.separate_beam hs hp with h|h <;>
    rcases C.separate_beam hs hp' with h'|h'
  · have := hb.hard.beams t h h'
    simp at this
  · exact .inr ⟨_,_,h,h'⟩
  · exact .inr ⟨_,_,h',h⟩
  left
  refine hb.hard.r_eq_pair (t := t) ?_
  intro b ht
  simpa using ht.elim h.tan h'.tan

private lemma weakOpposite (h : ¬ H.Through x (f i)) : H.R x (f (i+2)) (f (i-2)) := by
  rcases C.split full i with hr|⟨_,_,ht,-⟩
  · exact hr
  exact (h ht.through).elim

-- Two colors across a diagonal cannot both be weak.
private lemma independent (i) : H.Through x (f i) ∨ H.Through x (f (i+2)) := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  apply h₁
  apply Solid.through
  refine (alternating ?_).1
  refine .tail (.single ⟨_, ?_, (C.weakOpposite full h₁).symm⟩)
    ⟨_, (full _).other, ?_⟩
  · simpa using (full (i-2)).other.symm
  · simpa using C.weakOpposite full h₂

-- Nor can the two colors blocking the same vertex both be weak.
private lemma exceptional (hc : C.n = 5) (i) :
    H.Through x (f (i+2)) ∨ H.Through x (f (i-2)) := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  have e : f (i+2+2) = f (i-1) :=
    C.eq_iff.mpr (by rw [hc, Int.modEq_iff_dvd]; omega)
  have e' : f (i+1+2) = f (i-2) :=
    C.eq_iff.mpr (by rw [hc, Int.modEq_iff_dvd]; omega)
  have hm := (C.independent full (i+2)).resolve_left h₁
  rw [e] at hm
  have hp := C.independent full (i+1)
  rw [e'] at hp
  replace hp := hp.resolve_right h₂
  rcases C.split full i with hr|⟨t,s,ht,hs⟩
  · have hb := full (i+2)
    rw [e] at hb
    exact h₂ (hr.solid ((Blocker.pair_reverse hb).pointed hm).tame).through
  let p := ({f (i+2), f (i-2)} : Palette)
  let Q y :=
    ((f (i+2) ∈ H.M y ∧ f (i+1) ∈ H.M y) ∨ (f (i-2) ∈ H.M y ∧ f (i-1) ∈ H.M y)) ∧
    ¬(f (i+1) ∈ H.M y ∧ f (i-1) ∈ H.M y)
  have ht' : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ H.M (atRay x r t), a ∉ p := by
    filter_upwards [ht.polar] with r hr a ha
    obtain rfl := Finset.mem_singleton.mp (hr ha)
    simp only [p,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨C.distinct (by omega) (by omega), (C.distinct (by omega) (by omega)).symm⟩
  refine (hex (H := H) (s := s) (fun _ a => a ∈ p) Q hs.polar ht' ?_).elim
    (fun _ ⟨hK,hx,hnt,hQ⟩ => (weak_split hK hx hnt hQ).elim h₁ h₂)
  have excl := cb_exclude (Blocker.pair_reverse (C.across full i)) hp hm
  filter_upwards [eventually_polar (excl.and ((eventually_edge_local H x).filter_mono nhdsWithin_le_nhds))]
    with r hr u
  obtain ⟨hexcl,he⟩ := hr u
  refine ⟨fun _ _ => Eventually.of_forall fun _ => Iff.rfl,
    fun a b edge ha hb => ⟨?_,hexcl⟩⟩
  simp only [p,Finset.mem_insert,Finset.mem_singleton,not_or] at ha hb
  rcases ha with rfl|rfl <;> rcases C.neighbors (he _ _ edge) with rfl|rfl
  · exact (hb.2 (by rwa [show i+2+1=i+1+2 by omega])).elim
  · rw [show i+2-1=i+1 by omega] at edge
    exact .inl ⟨edge.left,edge.right⟩
  · rw [show i-2+1=i-1 by omega] at edge
    exact .inr ⟨edge.left,edge.right⟩
  · exact (hb.1 (C.eq_iff.mpr (by rw [hc, Int.modEq_iff_dvd]; omega))).elim

end Circuit

variable [H.Good] [H.HasParity]

lemma D.pair_R (h : H.D x) (hb : H.Blocker x {a,b}) : H.R x a b := by
  obtain ⟨q,hq,-,he⟩ := h.other_pair hb
  apply hq.opposite
  rw [← he]
  intro c hc
  obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hc
  exact (Finset.mem_union.mp h).resolve_right h'

theorem Crown.pointed (h : H.Crown x) (ha : a ∈ H.M x) : H.Pointed x a := by
  obtain ⟨C⟩ := h.circuit
  obtain ⟨i,rfl⟩ := C.mem_iff.mp ha
  obtain ⟨b,hb⟩ := C.blocker i
  rcases h with h|h
  · exact (Blocker.pair_reverse hb).pointed ((h.pair_R hb).solid_of_nonedge (Blocker.pair_nonedge hb)).through
  by_cases full : ∀ i, H.Blocker x {C.color i, C.color (i+2)}
  · rcases C.exceptional full (C.n_eq.trans h) i with ht|ht
    · exact (Blocker.pair_reverse (full i)).pointed ht
    simpa using (full (i-2)).pointed ht
  obtain ⟨j,hj⟩ := not_forall.mp full
  obtain ⟨-,-,-,hs⟩ := C.missing j hj
  exact (Blocker.pair_reverse hb).pointed (hs _ (hb.subset (by simp))).through

end OAI.Geometry.PlaneColoring.Cover
