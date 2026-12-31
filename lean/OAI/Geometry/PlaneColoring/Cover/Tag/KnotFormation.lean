module

public import OAI.Geometry.PlaneColoring.Cover.TieTable

/-!
# Forming a knot

From a payment by narrow arcs we have regular readings in the appropriate
slot. By interpolation if a slot is used at all, it is completely
filled with narrow readings densely. The true switching angles are
the endpoints. The resulting short arc is a knot.
-/

public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.Tag.Valid
open Pipes

variable {H : Cover} [H.Good] [H.HasParity] [H.SignatureRules]
  {s : Score H} (v : Valid s H.wide)
  {x : ℂ} (k : H.Seat x) {t : ℝ}

/-- A regular narrow reading near the slot occurs inside the slot. -/
private theorem localize (ht : t ∈ k.slot.box) :
    ∀ᶠ u in 𝓝 t, H.Reading x u (H.narrow x) → u ∈ k.slot.box := by
  filter_upwards [k.slot.localize ht] with u h hr
  apply h
  simpa using k.slots (dist_add_ray x u) (le_of_eq hr.eq.symm)

private theorem outward (s : Score H) (b : Bool) :
    s.letter x (k.slot.tip b) b ≠ H.narrow x := by
  intro eq
  have h := s.frequently_one_sided x (k.slot.tip b) b
  rw [eq] at h
  have h' := localize k (k.slot.tip_mem b)
  cases b <;>
    obtain ⟨u,hu,h₁,h₂⟩ := (h.and_eventually ((h'.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin))).exists
  · exact (h₁ hu).1.not_gt h₂
  · exact (h₁ hu).2.not_gt h₂

include v

omit [H.SignatureRules] in
/-- Triple with a tip and a tie from the same crown. -/
theorem spacing {a a' : Ang}
    (hx : H.Crown x) (ha : Tip s x (H.wide x) a)
    (ha' : s.active x a') (hc : H.Crown (x+dir a')) :
    dist (x+dir a) (x+dir a') ≠ 1 :=
  (v.node _ hx).spacing a a' (v.tip_active hx ha) ha
    (v.ntie_of_tip hx ha).rightC ha' hc

omit [H.SignatureRules] in
private theorem make
    (tips : ∀ b, Tip s x (H.wide x) (k.slot.tip b))
    (cover : ∀ y, y-x ∈ k.slot.ran → H.narrow x ⊆ H.M y)
    (ht : ray t ∈ k.slot.ran) :
    ∃ K : H.Knot, K.x = x ∧ x + ray t ∈ K.trace := by
  have tc (b) : H.Crown (x + ray (k.slot.tip b)) :=
    (v.ntie_of_tip k.crown (tips b)).rightC
  have d : dist (ray k.slot.hi) (ray k.slot.lo) < 1 := by
    rw [← dist_add_left x]
    apply lt_of_le_of_ne _
      (v.spacing k.crown (tips true) (v.tip_active k.crown (tips false)) (tc false))
    have conn : IsPreconnected ((fun u => x + ray u) '' k.slot.box) :=
      isPreconnected_Icc.image _ (continuous_const.add continuous_ray).continuousOn
    apply H.dist_le_one (a := k.A) conn _ ⟨_,k.slot.tip_mem true,rfl⟩
      ⟨_,k.slot.tip_mem false,rfl⟩
    rintro _ ⟨u,hu,rfl⟩
    exact H.mem_M.mp (cover _ ⟨_,hu,(add_sub_cancel_left ..).symm⟩ k.Amem)

  have bound := k.slot.width (k.slot.tip_mem true) (k.slot.tip_mem false)
  obtain ⟨arc,ha⟩ := k.slot.exists_arc (abs_lt.mp ((dist_ray_lt_one bound.le).mp d)).2
  exact ⟨⟨x,arc,k.crown,fun _ hy => cover _ (ha.trace.mp hy),
    fun b => by simpa [ShortArc.tip,ha.ends] using tc b⟩,
    rfl, ha.trace.mpr (by simpa)⟩

variable [H.TieRules]

private theorem no_switch (ht : t ∈ Ioo k.slot.lo k.slot.hi) :
    (s.letter x t false = H.narrow x) = (s.letter x t true = H.narrow x) := by
  apply not_tip_switch
  intro tip
  have nt := v.ntie_of_tip k.crown tip
  have hz : x + dir t - x ∈ k.slot.ran := by
    simpa using (show ray t ∈ k.slot.ran from ⟨_,Ioo_subset_Icc_self ht,rfl⟩)
  obtain ⟨b,hb⟩ := k.pin nt hz
  have e := hb.at_tip
  rw [add_sub_cancel_left,dir_coe] at e
  obtain rfl := k.slot.inj (k.slot.tip_mem b) (Ioo_subset_Icc_self ht) e
  cases b
  · exact (lt_irrefl _ ht.1)
  · exact (lt_irrefl _ ht.2)

private theorem form_here (hp : H.Pay x t (H.narrow x)) (ht : ray t ∈ k.slot.ran) :
    ∃ K : H.Knot, K.x = x ∧ x + ray t ∈ K.trace := by
  -- Interpolation up to either an interior angle or the far endpoint.
  have bt (u : ℝ) (h : k.slot.lo < u) (h' : u ≤ k.slot.hi) :
      (s.letter x k.slot.lo true = H.narrow x) = (s.letter x u false = H.narrow x) :=
    s.between (fun p => p = H.narrow x) h
      (fun _ hw => v.no_switch k ⟨hw.1,hw.2.trans_le h'⟩)
  have left : s.letter x k.slot.lo true = H.narrow x := by
    obtain ⟨t',ht',eq⟩ := ht
    rw [← ray_eq_ray_iff_coe.mp eq] at hp
    obtain ⟨u,hu,h⟩ := ((pay_iff.mp hp).2.and_eventually (localize k ht')).exists
    rcases (h hu).1.eq_or_lt with rfl|lt
    · exact s.letter_reading true hu
    · exact (bt _ lt (h hu).2).mpr (s.letter_reading false hu)
  have right := (bt _ k.slot.lt le_rfl).mp left
  apply v.make k _ _ ht
  · intro b
    cases b
    · exact ⟨⟨true,left⟩,fun e => outward k s false (e.trans left)⟩
    · exact ⟨⟨false,right⟩,fun e => outward k s true (e.symm.trans right)⟩

  · rintro y ⟨u,hu,e⟩
    rw [show y = x + dir u by rw [dir_coe,e,add_sub_cancel]]
    rcases hu.1.eq_or_lt with rfl|lt
    · rw [← left]; exact s.letter_subset ..
    · rw [← (bt _ lt hu.2).mp left]; exact s.letter_subset ..

theorem form (hx : H.Crown x) (hr : ∃ᶠ u in 𝓝 t, H.Reading x u (H.narrow x)) :
    ∃ K : H.Knot, K.x = x ∧ x + ray t ∈ K.trace := by
  have hp := pay_iff.mpr ⟨hx.narrow_card,hr⟩
  have sub : H.narrow x ⊆ H.M (x + ray t) :=
    (H.isClosed_locus _).mem_of_frequently_of_tendsto
      (hr.mono fun _ hu => le_of_eq hu.eq.symm)
      (continuous_const.add continuous_ray).continuousAt
  obtain ⟨k⟩ := hx.seated
  rcases k.slots (dist_add_ray ..) sub with h|h
  · exact v.form_here k hp (by simpa using h)
  · exact v.form_here k.flip hp (k.opposite.ran.mpr (by simpa using h))

end OAI.Geometry.PlaneColoring.Cover.Tag.Valid
