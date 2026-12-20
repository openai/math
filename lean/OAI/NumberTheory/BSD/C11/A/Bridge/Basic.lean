module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Defs
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.C05.Flags.Push

/-!
# Scalar Bridge: basic energy consequences
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD
variable {L M : Type*} [RankLat L] [RankLat M]

/-- Objective in the Moreau envelope of a degree. -/
def Degree.gain (D : Degree L) (u : ℝ) (A J : F L) : ℝ :=
  D.spread J - dist J A ^ 2 / (2 * u)


lemma Degree.gain_dil_zero (D : Degree L) {u : ℝ} (hu : 0 < u) (P) :
    D.gain u 0 (dil u P) = u * D.obj P := by
  rw [gain, D.spread_dil _ hu.le]
  change _ - size _ ^ 2 / _ = _
  rw [size_dil hu.le, obj]
  field_simp

lemma Degree.gain_one_zero (D : Degree L) (P) : D.gain 1 0 P = D.obj P := by
  rw [gain, obj, size, mul_one]

namespace C11.Bridge

variable {i : L → M} {vis : L → Prop} {D : Degree L} {H : Degree M} {β c : ℝ}

lemma on_iff {A} : On D.reg A ↔ D.Simple A :=
  ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.1,h.2⟩⟩

/-- The side depending on the horizontal competitor. -/
def target (i : L → M) (D : Degree L) (H : Degree M) (β c t : ℝ)
    (A T : F L) (U : F M) : ℝ :=
  t * D.spread A + H.gain (2*β*t) (pushF i T) U +
    t * c - dist A T ^ 2 / (2 * (1 - t))

lemma iff_competitor :
    Bridge i vis D H β c ↔
      ∀ A, D.Simple A → ∀ T, On vis T → ∀ U, H.Simple U →
      ∀ t, 0 < t → t < 1 →
      ∀ ε, 0 < ε → ∃ J, D.Simple J ∧
        target i D H β c t A T U ≤ (1 + t) * D.gain 1 A J + ε := by
  simp only [Bridge, target, Degree.gain, Degree.spread, on_iff, mul_one,
    ← mul_assoc, show (4:ℝ)=2*2 by norm_num]

variable (h : Bridge i vis D H β c)
include h

lemma competitor {A T U} (hA : D.Simple A) (hT : On vis T) (hU : H.Simple U)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J, D.Simple J ∧ target i D H β c t A T U ≤ (1 + t) * D.gain 1 A J + ε :=
  iff_competitor.mp h A hA T hT U hU t ht ht' ε hε

lemma target_le {A T U} (hA : D.Simple A) (hT : On vis T) (hU : H.Simple U)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {b : ℝ} (hb : ∀ J, D.Simple J → D.gain 1 A J ≤ b) :
    target i D H β c t A T U ≤ (1 + t) * b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨J,hJ,e⟩ := h.competitor hA hT hU ht ht' hε
  exact e.trans (add_le_add (mul_le_mul_of_nonneg_left (hb J hJ) (by positivity)) le_rfl)

/-- Comparing visible candidates to vertical gain by taking t to zero.
No finiteness assumption. -/
lemma visible_le {A T} (hA : D.Simple A) (hT : On vis T)
    (hU : H.Simple (pushF i T))
    {b : ℝ} (hb : ∀ J, D.Simple J → D.gain 1 A J ≤ b) :
    H.spread (pushF i T) - dist A T ^ 2 / 2 ≤ b := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have l := ((((ht.mul_const (D.spread A)).add_const (H.spread (pushF i T))).add
     (ht.mul_const c)).sub (tendsto_const_nhds (x := dist A T ^ 2) |>.div
       ((ht.const_sub 1).const_mul 2) (by norm_num)))
  have r := (ht.const_add 1).mul_const b
  simp only [zero_mul, zero_add, add_zero, sub_zero, one_mul, mul_one] at l r
  refine le_of_tendsto_of_tendsto l r ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht'
  simpa only [Pi.div_apply, target, Degree.gain, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero] using
    h.target_le hA hT hU ht'.1 ht'.2 hb

omit h in
lemma energy (h : Bridge i D.reg D H β c)
    (hi : Embed 1 i) (hβ : 0 < β) (hf : D.Finite) :
    H.Finite ∧ c + β * (2 * H.energy) ≤ 2 * D.energy := by
  have hb : H.Bound ((2 * D.energy - c) / (2 * β)) := by
    intro P hP
    have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have e := le_of_tendsto_of_tendsto
      (((ht.const_mul (2*β)).mul_const (H.obj P)).add (ht.mul_const c))
      ((ht.const_add 1).mul_const D.energy)
      (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht'
        have hu : 0 < 2 * β * t := mul_pos (by positivity) ht'.1
        simpa only [target, D.spread_zero, mul_zero, zero_add,
          hi.toPush.pushF_zero, H.gain_dil_zero hu, dist_self, sq, zero_div, sub_zero] using
          h.target_le D.simple_zero (on_iff.mpr D.simple_zero)
            (hP.dil (2 * β * t)) ht'.1 ht'.2 (by simpa only [D.gain_one_zero, Degree.Bound] using hf.bound))
    rw [le_div_iff₀ (by positivity)]
    linarith only [e]
  refine ⟨hb.finite, ?_⟩
  have e := (le_div_iff₀ (by positivity)).mp hb.energy_le
  linarith only [e]

end C11.Bridge
end OAI.NumberTheory.BSD
