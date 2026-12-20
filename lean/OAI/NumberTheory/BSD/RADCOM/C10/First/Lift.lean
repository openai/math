module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Service
import OAI.NumberTheory.BSD.RADCOM.C10.First.Turn
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# The two-step hypothesis suffices

Choosing test penalties for integrated rotor secants.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Wing Filter Topology Set

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
variable [Fintype D] (S : Stage s Ω a)

lemma chooseWing (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ (3:ℝ), ∃ c ∈ Ioc (0:ℝ) 1,
      let L := R ^ (s.a * Fintype.card D)
      (1+c)*(K + (2*L-1)*(Fintype.card D*c)) + (1+L)*c + 2*c*S.total ≤
        (1-R⁻¹)*(K+ε) := by
  have h : Tendsto (fun R : ℝ => (1-R⁻¹)*(K+ε)) atTop (𝓝 (K+ε)) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1).mul_const (K+ε)
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop 3).and
    (h.eventually (lt_mem_nhds (lt_add_of_pos_right K hε)))).exists
  let L := R ^ (s.a * Fintype.card D)

  have hc : Continuous (fun c : ℝ =>
      (1+c)*(K + (2*L-1)*(Fintype.card D*c)) + (1+L)*c + 2*c*S.total) := by fun_prop
  have ht := hc.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  simp only [add_zero,mul_zero,one_mul,zero_mul] at ht
  exact ⟨R,hR,(Eventually.and (Ioc_mem_nhdsGT zero_lt_one) (ht.eventually (ge_mem_nhds hR'))).exists⟩

lemma cost_combo (V : S.Tpl) (k : D → ℝ) {L t u c : ℝ} (hl : 1 ≤ L)
    (hlo : ∀ i, k i - c ≤ S.F 0 (QMat.unitCol i) V t t)
    (hhi : ∀ i, S.F 0 (QMat.unitCol i) V u u ≤ k i + c) :
    L * Wing.cost S V u - (L-1) * Wing.cost S V t ≤
      (∑ i, k i) + (2*L-1)*(Fintype.card D*c) := by
  have lo : ∑ i, (k i - c) ≤ Wing.cost S V t := Finset.sum_le_sum fun i _ => hlo i
  have hi : Wing.cost S V u ≤ ∑ i, (k i + c) := Finset.sum_le_sum fun i _ => hhi i
  refine (sub_le_sub (mul_le_mul_of_nonneg_left hi (zero_le_one.trans hl))
    (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hl))).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

variable [s.Law]

lemma dist_small (U : S.Tpl) (R c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      2 * (S.ρ 0 U - S.ρ ((δ/R) • 1) U) + δ*c*S.total ≤ ε := by
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs : Tendsto (fun δ : ℝ => (δ/R) • (1 : HMat D)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.div_const R).smul_const (1 : HMat D)
  have h := (((S.continuousAt_ρ S.zero_mem_dom U).tendsto.comp hs).const_sub
    (S.ρ 0 U)).const_mul 2 |>.add ((hid.mul_const c).mul_const S.total)
  exact h.eventually (ge_mem_nhds (by simpa))

lemma wingLift [s.RotorLaw] [s.WingReturn] : s.WingLift := by
  constructor
  intro Ω D C inst a S U j k _ _ ready ε hε
  let K := ∑ i, k i
  obtain ⟨R,hR,c,hc,bound⟩ := chooseWing S K hε
  obtain ⟨t,ht,getV⟩ := ready c hc.1
  obtain ⟨δ,small₁,hd,small₂⟩ := ((small D hc.1 t).and
    (Eventually.and (Ioo_mem_nhdsGT hε) (dist_small S U R c hε))).exists
  let p : Params D := ⟨δ,t,c,R,δ*c,hd.1,ht.le,hc.1,hc.2,hR,mul_pos hd.1 hc.1,small₁⟩
  obtain ⟨T,e,V,hV,getV'⟩ := getV p.ε p.ε_pos
  obtain ⟨u,hu,h⟩ := returned_secant T p V
  obtain ⟨T',e',V',hV',lo,hi⟩ := getV' u hu
  obtain ⟨A,f,Y,hY,drop⟩ := h e' V'
  refine ⟨A,e.trans f,Y,?_,p.δ - p.z,⟨sub_pos.mpr p.z_lt,
    (sub_lt_self _ p.z_pos).trans hd.2⟩,?_⟩

  · rw [e.trans_lift]
    refine (hY _).trans ?_
    rw [e.ρ_lift T.zero_mem_dom, e.ρ_lift (T.smul_one_mem_dom p.z_pos.le),
      e.total_eq, add_assoc]
    exact add_le_add hV small₂
  · rw [neg_mul, neg_le, neg_sub]
    rw [e.total_eq, T'.dist_comm] at drop
    refine (drop.trans (add_le_add_left (add_le_add
      (mul_le_mul_of_nonneg_left (cost_combo T' V' k p.bound_ge lo hi)
        (mul_nonneg p.δ_pos.le (add_nonneg zero_le_one p.c_pos.le)))
      (mul_le_mul_of_nonneg_left hV' (add_nonneg zero_le_one
        (zero_le_one.trans p.bound_ge)))) _)).trans ?_
    dsimp [Params.bound, Params.z, p]
    unfold K at bound
    have hmul := mul_le_mul_of_nonneg_left bound hd.1.le
    linear_combination hmul

public theorem wingLiftService [h : RotorService] : WingLiftService where
  out s _ _ := by
    let := h.out s
    exact wingLift

end OAI.NumberTheory.BSD.RADCOM.C10
