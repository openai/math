module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.ChartRoot
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Measure

/-!
# Constructing common age charts on a page
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace Page
variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : Page T E ι} {w : ℝ} {A B : Box} {C : Set T.Color} {P Q : Labels T E ι}
    {D : EventChart (p.L w) (Age.law B p.span)}

namespace Rooted

variable (hr : p.Rooted w B C P Q D) (h : p.Geometry) (hw : B.mass ≤ w)
include hr h hw

lemma half_left (hA : A ≤ B) :
    ∃ x, D.Has {r | r.x ≤ A.hi} x ∧ p.packet w A C ≤ x := by
  rcases hA.1.2.eq_or_lt with he|hlt
  · rw [he]
    refine ⟨_, D.univ.congr ?_, ?_⟩
    · filter_upwards [Age.ae_rectangle B p.span] with r h
      exact iff_of_true trivial h.1.2
    · rw [hr.hi]
      exact h.packet_mono hw hA Subset.rfl
  · let n : Notch B := ⟨A.hi, hA.1.1.trans_lt A.lo_lt_hi, hlt⟩
    exact ⟨_, hr.left n, h.packet_mono ((Box.mass_le_mass n.l_le).trans hw)
      ⟨⟨hA.1.1, le_rfl⟩, hA.2⟩ Subset.rfl⟩

lemma half_right (hA : A ≤ B) :
    ∃ x, D.Has {r | r.x ≤ A.lo}ᶜ x ∧ p.packet w A C ≤ x := by
  rcases hA.1.1.eq_or_lt with he|hlt
  · rw [← he]
    refine ⟨_, D.univ.congr ?_, ?_⟩
    · filter_upwards [Age.ae_rectangle B p.span] with r h
      exact iff_of_true trivial h.1.1.not_ge
    · rw [hr.hi]
      exact h.packet_mono hw hA Subset.rfl
  · let n : Notch B := ⟨A.lo, hlt, A.lo_lt_hi.trans_le hA.1.2⟩
    exact ⟨_, hr.right n, h.packet_mono ((Box.mass_le_mass n.r_le).trans hw)
      ⟨⟨le_rfl, hA.1.2⟩, hA.2⟩ Subset.rfl⟩

lemma packet (hP : Named T P) (hA : A ≤ B) :
    D.Has (Age.rectangle A p.span) (p.packet w A C) := by
  obtain ⟨x, hx, leX⟩ := hr.half_left h hw hA
  obtain ⟨y, hy, leY⟩ := hr.half_right h hw hA
  have has : D.Has (Age.rectangle A p.span)
      (x ⊓ y ⊓ p.event w B C P (ageTest A.h)) := by
    refine ((hx.inter hy).inter (hr.event (lower_ageTest A.h))).congr ?_
    filter_upwards [Age.ae_rectangle B p.span] with r hm
    exact ⟨fun ⟨⟨hl,hr⟩, hu⟩ => ⟨⟨lt_of_not_ge hr, hl⟩, ⟨hm.2.1.1, hu⟩, hm.2.2⟩,
      fun hn => ⟨⟨hn.1.2, hn.1.1.not_ge⟩, hn.2.1.2⟩⟩
  rw [← h.packet_ageTest hw C hP hA.2] at has
  have e : p.packet w A C = x ⊓ y ⊓ p.packet w (B.band.box A.h) C := by
    apply eq_of_len_eq
    · exact le_inf (le_inf leX leY) (h.packet_mono
        ((Box.mass_le_mass (Box.band_box_le hA.2)).trans hw)
        ⟨hA.1, le_max_left _ _⟩ Subset.rfl)
    · rw [has.len_eq, h.len_packet ((Box.mass_le_mass hA).trans hw), hr.lo,
        len_bot, zero_add, hr.scale, Measure.real,
        ← Measure.restrict_apply_univ, Age.law_restrict_rectangle hA,
        ← Measure.real, Age.law_real_univ A h.valid.pos]
  rw [e]
  exact has

lemma spec (hP : Named T P) : p.ChartSpec w B C P Q D where
  lo := hr.lo
  scale := hr.scale
  event {A} hA {U} hU := by
    rw [← h.event_restrict hw hA Subset.rfl hP hU, inf_comm]
    exact (hr.packet h hw hP hA).inter (hr.event hU)
  rear {i} hne {d} hd := by
    let m : Axis p C P Q :=
      ⟨i, p.span i - d, ⟨sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩, hne⟩
    simpa [Axis.right, m, compl_ofPred] using hr.rear m

end Rooted

theorem Geometry.charts (h : p.Geometry) : p.HasCharts := by
  intro _ _ hw C _ _ hP hQ
  obtain ⟨D, hr⟩ := h.rooted hw C hP hQ
  exact ⟨D, hr.spec h hw hP⟩

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
