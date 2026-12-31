module

public import OAI.Geometry.PlaneColoring.Cover.ThroughTangentSectors
public import OAI.Geometry.PlaneColoring.Cover.BeamSigns

/-!
# Freedom in a sector
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

namespace Freedom

-- Compactness along contacts
lemma lift_pair {P : ℂ → ℂ → Prop} {l : Filter ℂ} (h : ∃ᶠ z in l, ∃ w, P z w) :
    ∃ (u : Ultrafilter ℂ) (g : ℂ → ℂ), Tendsto id u l ∧ ∀ᶠ z in u, P z (g z) := by
  choose! g hg using (show ∀ z, (∃ w, P z w) → ∃ w, P z w from fun _ => id)
  let l' := l ⊓ 𝓟 {z | ∃ w, P z w}
  have : l'.NeBot := frequently_iff_neBot.mp h
  exact ⟨Ultrafilter.of l',g,tendsto_id.mono_right ((Ultrafilter.of_le l').trans inf_le_left),
    (Ultrafilter.of_le l') (mem_inf_principal.mpr (Eventually.of_forall hg))⟩

variable {u : Ultrafilter ℂ} {f g : ℂ → ℂ}

private lemma unit (h : ∀ᶠ z in u, ‖f z‖ = 1) : ∃ v, ‖v‖ = 1 ∧ Tendsto f u (𝓝 v) := by
  obtain ⟨v,hv,ht⟩ := (isCompact_sphere (0:ℂ) 1).ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr (show ∀ᶠ z in u, f z ∈ Metric.sphere 0 1 by simpa))
  exact ⟨_,by simpa using hv,ht⟩

lemma neighbor (hf : Tendsto f u (𝓝 x)) (hd : ∀ᶠ z in u, dist (f z) (g z) = 1) :
    ∃ y, dist x y = 1 ∧ Tendsto g u (𝓝 y) := by
  simp only [dist_eq_norm] at hd
  obtain ⟨v,hv,ht⟩ := unit hd
  exact ⟨x-v,by rwa [dist_eq_norm,sub_sub_cancel],by simpa using hf.sub ht⟩

lemma direction (hf : Tendsto f u (𝓝 x)) (hn : ∀ᶠ z in u, f z ≠ x) :
    ∃ t, Tendsto f u (beam x t) := by
  have h : ∀ᶠ z in u, ‖NormedSpace.normalize (f z - x)‖ = 1 := by
    simpa only [NormedSpace.norm_normalize_eq_one_iff,sub_ne_zero]
  obtain ⟨v,hv,ht⟩ := unit h
  obtain ⟨t,rfl⟩ := exists_ray_eq hv
  exact ⟨_,tendsto_beam_iff.mpr ⟨hf,ht⟩⟩

lemma clash (hf : Tendsto f u (beam x t)) (hg : Tendsto g u (𝓝 y))
    (hd : ∀ᶠ z in u, dist (f z) (g z) = 1) (hm : ∀ᶠ z in u, a ∈ H.M (g z)) :
    (H.Near x y a → ⟪ray t,y-x⟫_ℝ ≤ 0) ∧ (H.Far x y a → 0 ≤ ⟪ray t,y-x⟫_ℝ) := by
  have h := (hd.and hm).and (dist_compare hf hg)
  constructor <;> intro hc <;> by_contra! hn <;>
    obtain ⟨_,⟨⟨hd,hm⟩,h₁,h₂⟩,he⟩ := (h.and (hg.eventually hc.eventually)).exists
  · exact (h₁ hn).not_ge ((he hm).trans_eq hd.symm)
  · exact (h₂ hn).not_ge (hd.trans_le (he hm))

end Freedom
open Freedom

variable [H.Good] [H.HasParity]

theorem Sectors.free (S : H.Sectors x) (i : ℤ) (ht : t ∈ Ioo (S.angle i) (S.angle (i+1))) :
    ∀ᶠ y in beam x t, ∀ z, dist y z = 1 → S.color i ∉ H.M z := by
  by_contra! hn
  obtain ⟨u,g,hf,h⟩ := lift_pair hn
  have hd := h.mono fun _ => And.left
  have hm := h.mono fun _ => And.right
  obtain ⟨y,hy,hg⟩ := neighbor (tendsto_beam_iff.mp hf).1 hd
  obtain ⟨h₁,h₂⟩ := clash hf hg hd hm
  simp only [mem_M] at hm
  have hc : H.Contact x y (S.color i) :=
    ⟨hy,S.mem i,H.mem_M.mpr ((H.closed _).mem_of_tendsto hg hm)⟩
  have hor {z} (hz : ‖z‖ = 1)
      (h : ∀ s, H.ThroughHull x (S.color i) s → 0 ≤ ⟪ray s,z⟫_ℝ) : 0 < ⟪ray t,z⟫_ℝ :=
    (dot_short hz ht.1.le ht.2.le (S.short i)
      (h _ (S.inHull i _ (left_mem_Icc.mpr (ht.1.trans ht.2).le)))
      (h _ (S.inHull i _ (right_mem_Icc.mpr (ht.1.trans ht.2).le)))).2 ht.1 ht.2
  rcases S.crown.signed hc with ha|ha
  · exact (hor hc.hnorm (fun _ => ha.dot)).not_ge (h₁ ha)
  · specialize hor hc.symm.hnorm
    simp only [← neg_sub y x, inner_neg_right, neg_nonneg, neg_pos] at hor
    exact (hor fun _ => ha.dot).not_ge (h₂ ha)

end OAI.Geometry.PlaneColoring.Cover
