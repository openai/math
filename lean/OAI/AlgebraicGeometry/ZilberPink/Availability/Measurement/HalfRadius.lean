module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.VaryingFlag

/-! Disk rule on half-radius by approximate filling. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

namespace OrientationData

open OAI.NumberTheory.Transcendence.Schanuel.CAT

section

variable [M : World] {a : ★ Arena} {t : Temp} {i : Ix}

abbrev encircle (u : Belt a t i) (z : ★ℂ) : Roll a t i := ☆(fill u z)

variable [Arith M] [BandRules M]
variable {ρ : ★ℝ} {b : RegisterModel ρ a t} {A : Wire}

-- adapted from Grid/GrowthBounds/Pivot.diskRep_unit
lemma disk_half {x : ★ℂ → b.Obj A}
    (h : ∀ z, cnorm z ≤ 1/2 →
      b.Centers (fun w => x (w.pivot z).z) (x z)) :
    b.DiskRep (1/2) x := by
  obtain ⟨u,k,_⟩ := h 0 (by simp)
  simp only [PivotKit.pivot_zero] at k
  obtain ⟨v,d,g⟩ := PivotKit.disk_rescale _ (1/2) _ 1 (PivotKit.film_w u) (by rw [ComplexAPI.cnorm_one]; norm_num)
  refine ⟨v,d,fun z hz => ?_⟩
  obtain ⟨_,m,l⟩ := PivotKit.hub_pivot u z
  rw [g,one_mul,← l]
  exact (h z hz).rep_hub (fun w => by rw [m]; exact k _)

end

lemma turn : ∀ᵂ M, ∀ {a t i} (u : Belt a t i), u.Tight →
    ∀ z : ★ℂ, ∃ v : Belt a t i, v.Tight ∧ v.hub = encircle u z ∧
      ∀ w, v w = u (w.pivot z) := by
  eventually M =>
  transfer
  rintro a t i u ⟨b,S,r⟩ z
  exact ⟨u.comp (pivotCircle z),⟨b,S,fun _ => r _⟩,(fill_pivot u z).symm,fun _ => rfl⟩

lemma half_filled : ∀ᵂ M, ∀ [BandRules M] {k β a c} (e : OrientationData k β a c)
    {I : Type} [FrameIx I] [Finite I]
    {K : Band} {L H : e.Orb I}, Valid k K → Resolved K L H →
    ∀ (x : ★ℂ → e.Orb I) (s : ★ℂ → Roll a rig (ixOf I)),
    (∀ z, cnorm z ≤ 1 → e.Sound (s z) (x z) ∧ x z ∈ Set.Icc L H) →
    ∀ u : Belt a rig (ixOf I), u.Tight → (∀ w, u w = s w.z) →
    (∀ z, cnorm z ≤ 1/2 → (encircle u z).rd (s z) ≤ 1) →
    e.DiskRep (1/2) (fun z => band K (x z)) := by
  eventually M =>
  intro _ k β a c e I _ _ K L H w r x s h u t p g
  apply disk_half
  intro z hz
  obtain ⟨v,t,m,f⟩ := ‡turn u t z

  have a (q : CircleFactor) := h _ (RimKit.spoke_norm (q.pivot z)).le
  refine r.centers_of_near w t (fun q => ?_) (fun q => (a q).2)
    (h z (hz.trans (by norm_num))).1 ?_
  · rw [f,p]; exact (a q).1
  · rw [m]
    exact (Limited.one.of_le (by transfer; exact dist_nonneg) (g z hz)).div_huge
      e.huge_k.log.sqrt

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
