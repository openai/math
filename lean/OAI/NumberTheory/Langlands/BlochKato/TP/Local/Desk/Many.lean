module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.PairSplit

/-! # Many-point marker interpolation -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

/-- Cost per width for isolating center b from the finite set S. -/
def manyFare (b : Intpt) (S : Finset Intpt) : Pin :=
  ∑ e ∈ S, (pairFare b e + readFee e • Pin.H)

theorem manyFare_nonneg (b S) : 0 ≤ manyFare b S :=
  Finset.sum_nonneg fun _ _ =>
    add_nonneg (pairFare_nonneg _ _) (smul_nonneg (readFee_nonneg _) Pin.H_nonneg)

variable {D : Desk} {x : Q} {I : Band} {a c : D.U} {w s t : ℝ}
  {b e : Intpt} {v : D.R}

/-- After satisfying b and e, peel off order t at e. -/
private theorem fork (diag : D.HasPairs) (hi : I.Pos) (hp : D.Plate x a)
    (hw : D.wid x c = w) (hv : v ∈ D.B.ribbon I a c)
    (hne : b ≠ e) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ w) :
    ∃ u ∈ D.B.ribbon I a (c +
        w • D.fare x.1 (pairFare b e + readFee e • Pin.H) -
        t • D.rod (stamp x e)),
      v - D.mon (stamp x e) t * u ∈ D.may (stamp x b) s (D.lo x c) := by
  have hw' : s ≤ w-t := le_sub_iff_add_le.mpr hst
  obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp
    (pair_split diag hne hi hp hw (hs.trans hw') ht (sub_add_cancel ..) hv)
  obtain ⟨u,hu,rfl⟩ := mem_divImage.mp
    (panel_div_bleed hi (p := stamp x e) hp ht (w := w) (by simp [hw]) hz)
  rw [jet,panel_div hi (p := stamp x b) hp.lo (hs.trans hw')] at hy
  refine ⟨u,D.rmono ?_ hu,?_⟩
  · rw [map_add,map_smul,fare_H,smul_add,← add_assoc]
    exact sub_le_sub (add_le_add le_rfl
      (smul_le_smul_of_nonneg_left (D.waste_stamp x e) ((add_nonneg hs ht).trans hst))) le_rfl
  · rw [add_sub_cancel_right]
    exact D.may_mono _ hs hw' (by simp) hy.2

theorem isolate (diag : D.HasPairs) (hi : I.Pos) (hp : D.Plate x a)
    (hw : D.wid x c = w) (hv : v ∈ D.B.ribbon I a c)
    (S : Finset Intpt) (hb : b ∉ S) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + S.card * t ≤ w) :
    ∃ u ∈ D.B.ribbon I a (c + w • D.fare x.1 (manyFare b S)),
      v-u ∈ D.may (stamp x b) s (D.lo x c) ∧
      ∀ e ∈ S, u ∈ D.may (stamp x e) t (D.lo x c) := by
  classical
  induction S using Finset.induction_on generalizing w c v with
  | empty =>
    exact ⟨v,by simpa [manyFare],by simp,by simp⟩
  | @insert e S he ih =>
    simp only [Finset.mem_insert,not_or] at hb
    rw [Finset.card_insert_of_notMem he,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hst
    have hl : 0 ≤ S.card * t := by positivity
    obtain ⟨y,hy,hm⟩ := fork diag hi hp hw hv hb.1 hs ht (by linarith)
    obtain ⟨u,hu,hb',hm'⟩ := ih (w := w-t) (by
      have hr : D.wid x (D.rod (stamp x e)) = 1 := D.wid_rod _
      simp [hw,hr]) hy hb.2 (by linarith)
    simp only [map_sub,map_add,map_smul,lo_fare,lo_rod,smul_zero,add_zero,sub_zero]
      at hb' hm'
    let m := D.mon (stamp x e) t
    have hmc : m ∈ D.curb x 0 := D.curb_mon _ _ ht
    refine ⟨m*u,?_,?_,?_⟩
    · refine D.rmono ?_ ((D.mon_ok (stamp x e) ht).ribbon hu)
      unfold manyFare
      rw [← add_assoc, add_sub_cancel, Finset.sum_insert he,
        map_add (D.fare _) (_ + _) _, smul_add, ← add_assoc]
      exact add_le_add le_rfl (smul_le_smul_of_nonneg_right (sub_le_self _ ht)
        (D.fare_nonneg _ (manyFare_nonneg b S)))
    · have := may_left (p := stamp x b) hmc hb'
      rw [zero_add, mul_sub] at this
      simpa [m] using AddSubgroup.add_mem _ hm this
    · rw [Finset.forall_mem_insert]
      exact ⟨D.may_mon _ _ (by simpa using curb_ribbon hp.lo hu),
        fun e he => by simpa using may_left (p := stamp x e) hmc (hm' e he)⟩


section Mask

variable (D x) (S : Finset Intpt)

def allCenters := Shape.meetAll fun e : S => D.jet x e

/-- Mask: common order of vanishing at the centers in S, scaled so
order t means total order t for S nonempty. -/
def mask := (D.allCenters x S).change (fun t => t / S.card)

theorem rate_mask : Shape.Rate (fun t : ℝ => t / S.card) := by
  simp only [div_eq_mul_inv]
  exact Shape.rate_smul (a := (S.card:ℝ)⁻¹) (by positivity)

theorem allCenters_regular : (D.allCenters x S).Regular :=
  Shape.meetAll_regular D.closed fun _ => D.jet_regular _ _

theorem mask_regular : (D.mask x S).Regular := (D.allCenters_regular x S).change (rate_mask S)

end Mask

theorem panel_mask (hi : I.Pos) (hp : D.Plate x a) (ht : 0 ≤ t) (S) :
    v ∈ panel (D.mask x S) I a c t ↔ v ∈ D.B.ribbon I a c ∧
      ∀ e ∈ S, v ∈ D.may (stamp x e) (t / S.card) (D.lo x c) := by
  rw [panel,mask,(D.allCenters_regular x S).change_family (rate_mask S) _ (I.lip_const t),
    allCenters, Shape.meetAll_family, AddSubgroup.mem_inf, AddSubgroup.mem_iInf,
    posPart_of_nonneg ht]
  change (v ∈ _ ∧ ∀ e : S, v ∈ panel (D.div (stamp x e)) _ _ _ _) ↔ _
  constructor
  · intro h
    refine ⟨h.1,fun e he => ?_⟩
    have he' := h.2 ⟨e,he⟩
    rw [panel_div hi (p := stamp x _) hp.lo (by positivity)] at he'
    exact he'.2
  · intro h
    refine ⟨h.1,fun e => ?_⟩
    rw [panel_div hi (p := stamp x _) hp.lo (by positivity)]
    exact ⟨h.1,h.2 _ e.prop⟩

/-- Triangle certifying isolation from the mask. -/
theorem many (diag : D.HasPairs) (hi : I.Pos) (hp : D.Plate x a)
    (S : Finset Intpt) (hb : b ∉ S) (hw : D.wid x c = w) (h0 : 0 ≤ w) :
    D.B.ribbon I a c ≤ panel ((D.jet x b).triangle (D.mask x S))
      I a (c + w • D.fare x.1 (manyFare b S)) w := by
  intro v hv
  let d := c + w • D.fare x.1 (manyFare b S)
  have hv' : v ∈ D.B.ribbon I a d :=
    D.rmono (le_add_of_nonneg_right
      (smul_nonneg h0 (D.fare_nonneg _ (manyFare_nonneg b S)))) hv
  refine panel_triangle (D.jet_regular x b) (D.mask_regular x S) hv' ?_
  intro s t hs ht hst
  have ht' : s + S.card * (t / S.card) ≤ w := by
    rw [← hst]
    apply add_le_add le_rfl
    by_cases h : (S.card:ℝ) = 0
    · simpa [h]
    · rw [mul_div_cancel₀ _ h]
  obtain ⟨u,hu,hb',hm⟩ := isolate diag hi hp hw hv S hb hs (by positivity) ht'
  refine AddSubgroup.mem_sup.mpr ⟨v-u,?_,u,(panel_mask hi hp ht _).mpr
    ⟨hu,fun e he => by simpa [d] using hm e he⟩,sub_add_cancel ..⟩
  rw [jet,panel_div hi (p := stamp x b) hp.lo hs]
  exact ⟨AddSubgroup.sub_mem _ hv' hu,by simpa [d] using hb'⟩

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
