module

public import OAI.Geometry.PlaneColoring.Cover.ThroughTangentSectors

/-!
# Local finiteness of crowns
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

variable [H.Good] [H.HasParity]

private lemma drops (h : H.Crown x) :
    ∀ᶠ y in 𝓝[≠] x, (H.M y).card + 2 ≤ (H.M x).card := by
  obtain ⟨C⟩ := h.circuit
  have one {i : ℤ} (hi : 0 < i) (hi' : i < C.n) :
      ∀ᶠ y in 𝓝[≠] x, ∃ j, (j = i ∨ j = i+2) ∧ C.color j ∈ H.M x \ H.M y := by
    have hb : H.Blocker x {C.color i, C.color (i+2)} := by
      by_contra hn
      exact C.distinct hi (by omega) (C.missing i hn).2.1.symm
    have ht (i) := (h.solid (C.mem i)).through
    filter_upwards [cb_exclude hb (ht _) (ht _)] with y hy
    rcases not_and_or.mp hy with h|h
    · exact ⟨_,.inl rfl,Finset.mem_sdiff.mpr ⟨C.mem _,h⟩⟩
    · exact ⟨_,.inr rfl,Finset.mem_sdiff.mpr ⟨C.mem _,h⟩⟩
  have hc := C.card
  filter_upwards [one (i := 1) (by decide) (by omega),one (i := 2) (by decide) (by omega),
    (H.eventually_M_subset x).filter_mono nhdsWithin_le_nhds]
    with y ⟨i,hi,h₁⟩ ⟨j,hj,h₂⟩ hsub
  have hne : C.color i ≠ C.color j := by
    rw [Ne,C.eq_iff]
    rcases hc with h|h <;> rw [h,Int.modEq_iff_dvd] <;> omega
  have := Finset.one_lt_card.mpr ⟨_,h₁,_,h₂,hne⟩
  rw [Finset.card_sdiff_of_subset hsub] at this
  omega

theorem Crown.punctured (h : H.Crown x) : ∀ᶠ y in 𝓝[≠] x, (H.M y).card ≤ 3 := by
  have := h.card
  exact (drops h).mono fun _ _ => by omega

theorem D.punctured_two (h : H.D x) : ∀ᶠ y in 𝓝[≠] x, (H.M y).card ≤ 2 := by
  have := h.1
  exact (drops h.crown).mono fun _ _ => by omega

private lemma r_probe_d (h : H.R x a b) :
    ∀ᶠ y in 𝓝 x, H.D y → H.Blocker y {a,b} → x = y := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ z ∈ Metric.sphere (0:ℂ) 1,
      H.Edge (y+z) a b → dist x (y+z) = 1 := by
    apply (isCompact_sphere ..).eventually_forall_of_forall_eventually
    intro z hz
    have hd : dist x (x+z) = 1 := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
      simpa using hz
    exact (continuous_fst.add continuous_snd).continuousAt.eventually (h.probe hd)
  filter_upwards [hev] with y hy hD hb
  obtain ⟨t,ht⟩ := hb.letter
  have he := H.edge_of_pair h.1 ht.eq
  exact h.unique (hy _ (by simp) he) he (hD.pair_R hb) (dist_add_ray y t)

private lemma punctured_no_crown (H : Cover) [H.Good] [H.HasParity] (x : ℂ) :
    ∀ᶠ y in 𝓝[≠] x, ¬ H.Crown y := by
  by_cases hc : (H.M x).card = 5
  · filter_upwards [(show H.Crown x from .inr hc).punctured] with y hy h
    have := h.card
    omega
  have hev : ∀ᶠ y in 𝓝 x, ∀ a b, H.R x a b → H.D y → H.Blocker y {a,b} → x = y := by
    simp only [eventually_all]
    exact fun _ _ h => r_probe_d h
  rw [eventually_nhdsWithin_iff]
  filter_upwards [H.eventually_M_subset x,eventually_edge_local H x,hev]
    with y hs he hp hne h
  have h4 : (H.M x).card = 4 := by
    have := Finset.card_le_card hs
    have := h.card
    have := HasParity.card_le H x
    omega
  have hd := h.resolve_right (by have := Finset.card_le_card hs; omega)
  have hm := Finset.eq_of_subset_of_card_le hs (by rw [h4,hd.1])
  obtain ⟨p,hb⟩ := HasParity.four_exists H x h4
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (HasParity.four_pair H x h4 p hb)
  have hs : ({a,b}:Palette) ⊆ H.M y := hm.symm ▸ hb.subset
  have hb' := (hd.blocker_iff hab (hs (by simp)) (hs (by simp))).mpr
    (fun he' => Blocker.pair_nonedge hb (he _ _ he'))
  obtain ⟨q,hq,-,hu⟩ := hd.other_pair hb'
  obtain ⟨c,d,-,rfl⟩ := Finset.card_eq_two.mp (HasParity.four_pair H y hd.1 q hq)
  refine hne (hp _ _ (hb.opposite ?_) hd hq).symm
  rw [← hm, ← hu]
  intro i hi
  obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hi
  exact (Finset.mem_union.mp h).resolve_left h'

theorem Crown.finite (H : Cover) [H.Good] [H.HasParity] {K : Set ℂ} (hK : IsCompact K) :
    Set.Finite {x | H.Crown x ∧ x ∈ K} := by
  by_contra hn
  obtain ⟨x,_,hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hn hK fun _ => And.right
  obtain ⟨y,⟨hne,h,_⟩,hy⟩ := ((accPt_iff_frequently.mp hx).and_eventually
    (eventually_nhdsWithin_iff.mp (punctured_no_crown H x))).exists
  exact hy hne h

end OAI.Geometry.PlaneColoring.Cover
