module

public import OAI.NumberTheory.BSD.Cat.Form.Metric
public import OAI.NumberTheory.BSD.C03.Form.Join

/-!
# Form intervals and torsion completeness

On an interval of forms, extended distance agrees with mass distance.
Every torsion subobject lattice is such an interval, by choosing a bundle cover.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

namespace OAI.NumberTheory.BSD.AC

variable {A : AC}

namespace Form

variable {X : A.G.Obj} {L M : A.Form X} {k : ℝ}

lemma paid_iff_lower :
    L.bundle.Paid M.bundle X.id k ↔ ∃ N, N ≤ L ∧ N ≤ M ∧ L.mass - k ≤ N.mass := by
  rw [Bundle.paid_iff_span]
  constructor
  · rintro ⟨S,i,j,hi,hj,hk⟩
    let e : S.fiber ≅ₒ X := ⟨i.fiber,hi⟩
    refine ⟨S.form.transport e, ?_, ?_, ?_⟩
    · rw [transport_le_iff]
      simpa only [bundle_form] using i.formIntegral
    · rw [transport_le_iff]
      have h := j.formIntegral
      rw [← hj, bundle_form] at h
      exact h
    · rw [mass_transport, Bundle.form_mass]
      exact hk
  · rintro ⟨N,h,g,hk⟩
    exact ⟨N.bundle,(le_def.mp h).lift,(le_def.mp g).lift,bijective_id,rfl,hk⟩

lemma edist_ne_top_iff_lower :
    edist L M ≠ ∞ ↔ ∃ N, N ≤ L ∧ N ≤ M := by
  rw [edist_ne_top_iff_rational, Bundle.rational_iff_paid]
  simp only [paid_iff_lower]
  exact ⟨fun ⟨_,_,h,g,_⟩ => ⟨_,h,g⟩,
    fun ⟨N,h,g⟩ => ⟨L.mass - N.mass,N,h,g,(sub_sub_cancel ..).le⟩⟩

namespace Close
variable (h : L.Close M)
include h

lemma edist_ne_top : edist L M ≠ ∞ :=
  edist_ne_top_iff_lower.mpr ⟨_,h.meet_le_left,h.meet_le_right⟩

lemma paid_iff :
    L.bundle.Paid M.bundle X.id k ↔ L.mass - (L.meet M).mass ≤ k := by
  rw [paid_iff_lower, sub_le_comm]
  exact ⟨fun ⟨_,h₁,h₂,h₃⟩ => h₃.trans (mass_mono (h.le_meet_iff.mpr ⟨h₁,h₂⟩)),
    fun g => ⟨_,h.meet_le_left,h.meet_le_right,g⟩⟩

lemma charge_toReal :
    (L.charge M).toReal = L.mass - (L.meet M).mass := by
  refine le_antisymm ?_
    (h.paid_iff.mp (edist_ne_top_iff_rational.mp h.edist_ne_top).paid)
  have hp := h.paid_iff.mpr le_rfl
  rw [← ENNReal.toReal_ofReal hp.nonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hp.pole_le

lemma edist_mass :
    edist L M = ENNReal.ofReal ((L.join M).mass - (L.meet M).mass) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal h.edist_ne_top]
  rw [edist_toReal h.edist_ne_top, charge_swap h.edist_ne_top, h.charge_toReal]
  congr 1
  linarith only [h.mass_val]

end Close
end Form

namespace Bundle

lemma edist_ddist_observe {B : A.Bundle} {L M : A.Form B.fiber}
    (hL : L ≤ B.form) (hM : M ≤ B.form) :
    edist L M = ENNReal.ofReal (A.ddist (B.observe L) (B.observe M)) := by
  have h : L.Close M := ⟨_,hL,hM⟩
  rw [h.edist_mass, ddist, ← observe_join hL hM, ← observe_meet hL hM,
    B.dlen_observe (Form.join_le hL hM), B.dlen_observe (h.meet_le_left.trans hL)]

lemma edist_reflect (B : A.Bundle) (U V : B.obj.Cut)
    (hU : B.generic U = ⊤) (hV : B.generic V = ⊤) :
    edist (B.reflect U hU) (B.reflect V hV) = ENNReal.ofReal (A.ddist U V) := by
  rw [edist_ddist_observe (B.reflect_le ..) (B.reflect_le ..), observe_reflect, observe_reflect]

end Bundle

lemma ddist_comap_of_surjective {X Y : A.C.Obj} {p : X ⟶ₒ Y} (hp : Surjective p)
    (U V : Y.Cut) :
    A.ddist (p.comap U) (p.comap V) = A.ddist U V := by
  rw [ddist, ddist, ← Hom.comap_sup_map, Hom.map_comap_of_surjective hp, ← Hom.comap_inf,
    A.dlen_comap_of_surjective hp, A.dlen_comap_of_surjective hp, add_sub_add_right_eq_sub]

theorem torsionComplete_of_form (h : ∀ X, CompleteSpace (A.Form X)) :
    A.TorsionComplete := by
  constructor
  intro T hT U hc
  obtain ⟨B,p,hp⟩ : ∃ (B : A.Bundle) (p : B.obj ⟶ₒ T), Surjective p := by
    obtain ⟨X,hX,p,hp⟩ := A.exists_cover T
    exact ⟨.mkObj A X hX,p,hp⟩
  have hk : B.generic p.ker = ⊤ := by
    rw [B.generic_eq_top_iff_len, ← B.vol_obj]
    simpa [Hom.range_eq_top.mpr hp, hT] using p.rank ⊤
  let L := B.reflect p.ker hk
  let M (V : T.Cut) :=
    B.reflect (p.comap V) (B.generic_eq_top_mono hk (p.comap_mono bot_le))
  have he (V W : T.Cut) : edist (M V) (M W) = ENNReal.ofReal (A.ddist V W) := by
    rw [B.edist_reflect, ddist_comap_of_surjective hp]
  have hm : CauchySeq fun n => M (U n) := by
    refine EMetric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨a,-,ha,ha'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨N,hN⟩ := hc _ (ENNReal.ofReal_pos.mp ha)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [he]
    exact (ENNReal.ofReal_le_ofReal (hN m hm n hn).le).trans_lt ha'
  let := h B.fiber
  obtain ⟨R,hR⟩ := cauchySeq_tendsto_of_complete hm

  have hl : L ≤ R := ge_of_tendsto hR (Eventually.of_forall fun _ =>
    (Bundle.reflect_le_reflect ..).mpr (p.comap_mono bot_le))
  have hu : R ≤ B.form := le_of_tendsto hR (Eventually.of_forall fun _ => B.reflect_le ..)
  let V := p.map (B.observe R)
  have hker := (Bundle.observe_le_observe (B.reflect_le ..) hu).mpr hl
  rw [B.observe_reflect] at hker
  have hv : M V = R := by
    rw [← Bundle.observe_inj (B.reflect_le ..) hu, B.observe_reflect,
        Hom.comap_map, sup_eq_right.mpr hker]
  rw [← hv] at hR
  refine ⟨V,fun ε hε => eventually_atTop.mp ?_⟩
  filter_upwards [EMetric.tendsto_nhds.mp hR _ (ENNReal.ofReal_pos.mpr hε)] with n hn
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (by rwa [← he])

end OAI.NumberTheory.BSD.AC
