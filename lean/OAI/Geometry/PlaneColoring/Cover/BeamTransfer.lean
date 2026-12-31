module

public import OAI.Geometry.PlaneColoring.Cover.BeamSigns

/-!
# Opposite beams: binary transfer
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

theorem R.symm (h : H.R x a b) : H.R x b a := by
  obtain ⟨hne, t, ht⟩ := h
  exact ⟨hne.symm, t, fun c => (ht c).trans or_comm⟩

theorem R.left_mem (h : H.R x a b) : a ∈ H.M x := by
  obtain ⟨-, t, ht⟩ := h
  exact ((ht a).mpr (.inl rfl)).elim Tangent.mem Tangent.mem

theorem R.right_mem (h : H.R x a b) : b ∈ H.M x := h.symm.left_mem

theorem O.symm (h : H.O x a b) : H.O x b a := by
  obtain ⟨ha, hb, y, hd, hr⟩ := h
  exact ⟨hb, ha, y, hd, hr.symm⟩

theorem O.ne (h : H.O x a b) : a ≠ b := by
  obtain ⟨-, -, _, -, hr⟩ := h
  exact hr.1

theorem eventually_beam_subset (h : ∀ a, H.Tangent x a t → a ∈ p) :
    ∀ᶠ y in beam x t, H.M y ⊆ p := by
  change ∀ᶠ y in beam x t, ∀ a, a ∈ H.M y → a ∈ p
  rw [eventually_all]
  intro a
  by_contra hn
  rw [not_eventually] at hn
  simp only [Classical.not_imp, mem_M] at hn
  exact hn.exists.elim fun _ hy => hy.2 (h _ (hn.mono fun _ => And.left))

/-- Opposite beams confined to a palette. -/
@[expose] def Binary (H : Cover) (x : ℂ) (p : Palette) (t : ℝ) : Prop :=
  (∀ᶠ y in beam x t, H.M y ⊆ p) ∧ (∀ᶠ y in beam x (t+3), H.M y ⊆ p)

theorem Binary.eventually (h : H.Binary x p t) : ∀ᶠ s in 𝓝 t, H.Binary x p s :=
  (eventually_beam_change h.1).and
    ((continuous_id.add continuous_const).continuousAt.eventually
      (eventually_beam_change h.2))

theorem R.binary' (h : H.R x a b) :
    ∃ t, H.Binary x {a,b} t ∧ (H.Tangent x b t ∨ H.Tangent x b (t+3)) := by
  obtain ⟨-, t, ht⟩ := h
  refine ⟨t, ⟨eventually_beam_subset ?_, eventually_beam_subset ?_⟩,
    (ht b).mpr (.inr rfl)⟩
  · intro c hc
    simpa using (ht c).mp (.inl hc)
  · intro c hc
    simpa using (ht c).mp (.inr hc)

theorem R.binary (h : H.R x a b) : ∃ t, H.Binary x {a,b} t :=
  h.binary'.imp fun _ => And.left

theorem R.solid (h : H.R x a b) (ha : H.Tame x a) : H.Solid x b := by
  obtain ⟨t, ht⟩ := h.binary
  obtain ⟨-, u, hu⟩ := ha
  obtain ⟨s, hs, hne⟩ := ((ht.eventually.filter_mono nhdsWithin_le_nhds).and
    (avoid_orth t (norm_ray u))).exists
  rw [real_inner_comm] at hne
  have aux {s} (hs : ∀ᶠ y in beam x s, H.M y ⊆ {a,b}) (hd : ⟪ray u, ray s⟫_ℝ < 0) :
      H.Solid x b := by
    apply solid_of_beam (t := s)
    have he : ∀ᶠ y in beam x s, y ∉ H a :=
      not_frequently.mp fun hf => hd.not_ge (hu s hf)
    filter_upwards [hs, he] with y hy hn
    obtain ⟨c,hc⟩ := H.M_nonempty y
    rcases (by simpa using hy hc : c = a ∨ c = b) with rfl|rfl
    · exact (hn (H.mem_M.mp hc)).elim
    · exact hc
  rcases lt_or_gt_of_ne hne with hd|hd
  · exact aux hs.1 hd
  · apply aux hs.2
    rwa [ray_add_three, inner_neg_right, neg_lt_zero]

theorem Contact.tame_of_solid (h : H.Contact x y a) (ha : H.Solid y a) : H.Tame x a := by
  obtain ⟨_, ht, he⟩ := ha.transverse h.symm.hnorm
  exact h.tame ht he

theorem O.tame (h : H.O x a b) (ha : H.Solid x a) : H.Tame x b := by
  obtain ⟨hma, hmb, y, hd, hr⟩ := h
  have hca : H.Contact x y a := ⟨hd, hma, hr.left_mem⟩
  have hcb : H.Contact x y b := ⟨hd, hmb, hr.right_mem⟩
  exact hcb.tame_of_solid (hr.solid (hca.symm.tame_of_solid ha))

theorem beam_monochrome (hne : ¬ H.Edge x a b)
    (he : ∀ᶠ y in beam x t, H.M y ⊆ {a,b}) (hb : H.Tangent x b t) :
    ∀ᶠ y in beam x t, b ∈ H.M y := by
  have hn : ∀ᶠ y in beam x t, ¬ H.Edge y a b :=
    ((H.isClosed_edge a b).isOpen_compl.eventually_mem hne).filter_mono (beam_le_nhds x t)
  obtain ⟨ε, hε, hs⟩ := (beam_basis x t).eventually_iff.mp (he.and hn)
  let U := sector x t ε
  have hu : ∀ᶠ y in beam x t, y ∈ U := sector_mem_beam x t hε
  have hbu : b ∈ H.used U := by
    obtain ⟨y, hby, hy⟩ := (Frequently.and_eventually hb hu).exists
    exact H.mem_used.mpr ⟨_, hy, H.mem_M.mpr hby⟩
  filter_upwards [hu] with y hy
  obtain ⟨c, hc⟩ := H.M_nonempty y
  suffices c = b by rwa [← this]
  by_contra hcb
  have hc' : c ∈ H.used U \ {b} :=
    Finset.mem_sdiff.mpr ⟨H.M_subset_used hy hc, by simpa⟩
  obtain ⟨b', hb', d, hd, z, hz, hedge⟩ :=
    H.used_edge_connected (isOpen_sector x t ε) (isPreconnected_sector x t ε)
      {b} (by simpa using hbu) (by simp) ⟨_, hc'⟩
  obtain rfl := Finset.mem_singleton.mp hb'
  have hda : d = a := by
    have : d = a ∨ d = b' := by simpa using (hs hz).1 hedge.right
    exact this.resolve_right hedge.ne.symm
  subst d
  exact (hs hz).2 hedge.symm

theorem R.solid_of_nonedge (h : H.R x a b) (hne : ¬ H.Edge x a b) : H.Solid x b := by
  obtain ⟨t, ht, hb|hb⟩ := h.binary'
  · exact solid_of_beam (beam_monochrome hne ht.1 hb)
  · exact solid_of_beam (beam_monochrome hne ht.2 hb)

end OAI.Geometry.PlaneColoring.Cover
