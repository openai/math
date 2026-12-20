module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Basic
public import OAI.NumberTheory.BSD.C11.A.Bridge.Graded
public import OAI.NumberTheory.BSD.C11.A.Bridge.EscortTilt
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.C05.Energy.Grad.Tilt
import OAI.NumberTheory.BSD.C11.A.Bridge.FullEnergy

/-!
# Transfer through embeddings

On the horizontal side, new competitors are allowed. We need only
that there is no *gain* in the relevant Moreau supremum. This follows
from preservation of tilted calls and the energy integral.
-/

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]

namespace Degree

variable (D : Degree L)

public lemma gain_dil (A) {u : ℝ} (hu : 0 < u) {J} (hJ : D.Simple J) :
    D.gain u A (dil u J) =
      u * (D.tilt (dil u⁻¹ A)).obj J - size A ^ 2 / (2*u) := by
  rw [gain, D.spread_dil _ hu.le, dist_sq_eq, size_dil hu.le,
    obj, D.spread_tilt hJ.regular, pair_dil_left hu.le,
    pair_dil_right (inv_nonneg.mpr hu.le)]
  field_simp
  ring

public lemma gain_one (A) {J} (hJ : D.Simple J) :
    D.gain 1 A J = (D.tilt A).obj J - size A ^ 2 / 2 := by
  simpa using D.gain_dil A zero_lt_one hJ

public lemma gain_le_iff (A) {u : ℝ} (hu : 0 < u) (b : ℝ) :
    (∀ J, D.Simple J → D.gain u A J ≤ b) ↔
      (D.tilt (dil u⁻¹ A)).Bound ((b + size A ^ 2 / (2*u))/u) := by
  simp only [Bound, simple_tilt, le_div_iff₀' hu, ← sub_le_iff_le_add]
  constructor
  · intro h J hJ
    rw [← D.gain_dil A hu hJ]
    exact h _ (hJ.dil _)
  · intro h J hJ
    have r := h _ (hJ.dil u⁻¹)
    rwa [← D.gain_dil A hu (hJ.dil _), dil_dil hu.le (inv_nonneg.mpr hu.le),
      mul_inv_cancel₀ hu.ne', dil_one] at r

end Degree

namespace C11.Escort

variable {D : Degree L} {E : Degree M} {f : L → M}
    (h : Escort f D E)
include h

public lemma bound_iff {b} : E.Bound b ↔ D.Bound b :=
  ⟨fun e => e.of_call_le h.call.ge h.put.ge, fun d => d.of_call_le h.call.le h.put.le⟩

public lemma gain_le_iff {u : ℝ} (hu : 0 < u) {A} (hA : Simple A) (b : ℝ) :
    (∀ K, E.Simple K → E.gain u (pushF f A) K ≤ b) ↔
      ∀ J, D.Simple J → D.gain u A J ≤ b := by
  rw [E.gain_le_iff _ hu, D.gain_le_iff _ hu, ← h.embed.toPush.pushF_dil,
    h.embed.toGrade.size_pushF_sq, one_mul]
  exact (h.tilt (hA.dil u⁻¹)).bound_iff

public lemma gain_competitor {u : ℝ} (hu : 0 < u) {A} (hA : Simple A)
    {K} (hK : E.Simple K) {ε : ℝ} (hε : 0 < ε) :
    ∃ J, D.Simple J ∧ E.gain u (pushF f A) K ≤ D.gain u A J + ε := by
  by_contra! hu'
  exact (sub_lt_self _ hε).not_ge
    ((h.gain_le_iff hu hA _).mpr (fun J hJ => le_sub_iff_add_le.mpr (hu' J hJ).le) K hK)

end C11.Escort

namespace C11.Bridge

public theorem transfer
    {A B A' B' : Type*}
    [RankLat A] [RankLat B] [RankLat A'] [RankLat B']
    {D : Degree A} {H : Degree B} {D' : Degree A'} {H' : Degree B'}
    {β c : ℝ}
    {i : A → B} {i' : A' → B'} {f : A → A'} {j : B → B'}
    (hb : Bridge i D.reg D H β c) (hi : Embed 1 i) (hi' : Embed 1 i')
    (hβ : 0 < β)
    (hf : D.FullEmbedding D' f) (hj : Escort j H H')
    (sq : ∀ x, D.reg x → j (i x) = i' (f x)) :
    Bridge i' D'.reg D' H' β c := by
  rw [iff_competitor]
  intro R' hR' T' hT' U hU t ht ht' ε hε
  obtain ⟨R,hR,rfl⟩ := hf.simple_surj hR'
  obtain ⟨T,hT,rfl⟩ := hf.simple_surj (on_iff.mp hT')
  have eq : pushF i' (pushF f T) = pushF j (pushF i T) := by
    refine cut_ext fun s => ?_
    rw [hi'.toPush.cut_pushF, hf.embed.toPush.cut_pushF,
      hj.embed.toPush.cut_pushF, hi.toPush.cut_pushF, sq _ (hT.reg s)]
  obtain ⟨K,hK,e⟩ := hj.gain_competitor (show 0 < 2*β*t by positivity)
    (hT.simple.pushF hi.toPush) hU (half_pos hε)
  obtain ⟨J,hJ,r⟩ := hb.competitor hR (on_iff.mpr hT) hK ht ht' (half_pos hε)
  refine ⟨pushF f J, hf.simple_pushF hJ, ?_⟩
  have m : D'.gain 1 (pushF f R) (pushF f J) = D.gain 1 R J := by
    rw [Degree.gain, Degree.gain, hf.spread, hf.embed.dist_pushF_sq, one_mul]
  rw [m, target, eq, hf.spread, hf.embed.dist_pushF_sq, one_mul]
  unfold target at r
  linear_combination e + r

end C11.Bridge

namespace C11

public theorem bridgeGrade : BridgeGrade where
  grade hb := Bridge.grade hb
  transfer hb := Bridge.transfer hb

end C11
end OAI.NumberTheory.BSD
