module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hinge
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.Solid

/-!
# Compensating pair in any color with some span

Two peaks at ±4T give mass growth like exp(2T) at both ends, while the size seminorm
cost grows only like exp(T). Thus here no actual compensation (b=0).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Packets

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {P : Packets G} {K : OpenNormalSubgroup G} {g : G} {B C : ℝ}

theorem Hinge.mono (h : P.Hinge K g B) (hle : B ≤ C) : P.Hinge K g C := by
  obtain ⟨_, _, ha, hb, hs, e⟩ := h
  exact ⟨_, _, ha, hb, hs.mono hle, e⟩

theorem Hinge.same (h : P.Hinge K g B) {g' : G} (hk : g⁻¹ * g' ∈ K) :
    P.Hinge K g' B := by
  have iff (x : G) : g⁻¹ * x ∈ K ↔ g'⁻¹ * x ∈ K := by
    let k : Subgroup G := K.toOpenSubgroup.toSubgroup
    change _ ∈ k ↔ _ ∈ k
    change _ ∈ k at hk
    rw [← QuotientGroup.eq (s := k), ← QuotientGroup.eq (s := k),
      QuotientGroup.eq.mpr hk]
  have sol {p : Seam G} (hp : p.Solid K g) : p.Solid K g' :=
    ⟨hp.nonneg, hp.compact, hp.level, fun z hz => (iff _).mp (hp.mono z hz)⟩
  obtain ⟨_, _, ha, hb, hs, gain, l, r, c, lr, hc, e⟩ := h
  exact ⟨_, _, sol ha, sol hb, hs, gain, l, r, c, lr, hc,
    fun z hz hx => e z hz ((iff _).mpr hx)⟩

variable (P K)

theorem exists_hinge (g : G) : ∃ B, P.Hinge K g B := by
  obtain ⟨p, hp, e⟩ := Seam.canopy K g zero_le_one
  have h : 0 < p := by
    refine lt_of_le_of_ne hp.nonneg ?_
    rintro rfl
    have := e (1, g) (show |(0:ℝ)| ≤ 1 by simp) (by simp)
    exact zero_ne_one this
  have hm := Seam.mass_pos h
  have hm' : 0 < p.flip.mass := by
    apply Seam.mass_pos
    refine lt_of_le_of_ne (Seam.flip_nonneg.mpr hp.nonneg) (fun he => h.ne ?_)
    rw [← p.flip_flip, ← he, map_zero]
  obtain ⟨k, C, hn, H⟩ := P.quantitative K
  let D := C * (2 * p.size (1/4) k)
  obtain ⟨T, hT, ht⟩ : ∃ T : ℝ, 0 ≤ T ∧ D < exp T * min p.mass p.flip.mass :=
    ((Filter.eventually_ge_atTop (0 : ℝ)).and
      ((Real.tendsto_exp_atTop.atTop_mul_const (lt_min hm hm')).eventually
        (Filter.eventually_gt_atTop D))).exists
  let a := p.translate (-(4*T)) + p.translate (4*T)
  have ha : a.Solid K g := (hp.translate _).add (hp.translate _)
  have hq := H 1 le_rfl a ha.level
  rw [div_one, one_pow, one_mul] at hq
  have hlt : C * a.size (1/4) k < exp (-(-(4*T)/2)) * min p.mass p.flip.mass := by
    have hw : (1:ℝ)/4 ≤ 4 := by norm_num
    have hub := add_le_add
      (p.size_translate (by norm_num) hw (-(4*T)) k)
      (p.size_translate (by norm_num) hw (4*T) k)
    simp only [cone, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 4*T),
      show 1/4 * (4*T) = T by ring] at hub
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((Seam.size_add_le _ _ hw k).trans hub) hn) ?_
    rw [show -(-(4*T)/2) = T+T by ring, Real.exp_add, mul_assoc (exp T)]
    exact lt_of_eq_of_lt (show _ = exp T * D by dsimp [D]; ring)
      (mul_lt_mul_of_pos_left ht (Real.exp_pos _))
  obtain ⟨B, hB⟩ := Seam.exists_short ha.compact
  refine ⟨B, a, 0, ha, Seam.Solid.zero, hB, ?_, ?_⟩
  · rw [sub_zero, zero_sub]
    refine ⟨_, _, hq.neg, hlt.trans_le ?_, hlt.trans_le ?_⟩
    · simp only [a, map_add, Seam.mass_translate]
      exact (mul_le_mul_of_nonneg_left (min_le_left ..) (Real.exp_pos _).le).trans
        (le_add_of_nonneg_right (by positivity))
    · simp only [a, map_add, Seam.flip_translate, Seam.mass_translate]
      exact (mul_le_mul_of_nonneg_left (min_le_right ..) (Real.exp_pos _).le).trans
        (le_add_of_nonneg_left (by positivity))
  · refine ⟨4*T, 4*T+1, _, by linarith, Real.exp_pos (-(4*T/2)), ?_⟩
    rintro z ⟨h1, h2⟩ hz
    rw [show a = _ + p.translate (4*T) by rfl, Seam.add_apply, p.translate_apply (4*T),
      e (advance (-(4*T)) z) (by
        rw [advance_time]; exact abs_le.mpr ⟨by linarith, by linarith⟩) hz, mul_one]
    exact ⟨le_add_of_nonneg_left ((hp.translate _).nonneg z), rfl⟩

theorem hinges : ∃ B : ℝ, 0 < B ∧ ∀ g : G, P.Hinge K g B := by
  choose b hb using P.exists_hinge K
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun q : G ⧸ K.toOpenSubgroup.toSubgroup => b q.out)).bddAbove
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right ..), fun g => ?_⟩
  let q : G ⧸ K.toOpenSubgroup.toSubgroup := QuotientGroup.mk g
  have hk := QuotientGroup.eq.mp (show QuotientGroup.mk q.out = QuotientGroup.mk g
    from Quotient.out_eq q)
  exact ((hb q.out).mono ((hB ⟨q, rfl⟩).trans (le_max_left ..))).same hk

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
