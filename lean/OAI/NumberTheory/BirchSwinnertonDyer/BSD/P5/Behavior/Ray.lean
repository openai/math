module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.ZeroFree

/-!
# Arriving: positive branch and uniqueness of the modulus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior

open Common Set Filter Metric Chart Real
open scoped Topology unitInterval

variable {L : ℂ → ℂ} {r : ℕ} {v : ℝ} (h : Arriving L (1/2) r v)

open scoped ComplexOrder in
include h in
theorem Arriving.positive (hz : ZeroFree L)
    (hp : ∀ x : ℝ, 1/2 < x → 0 < L x) : HasLead L r v := by
  let R := {z : ℂ | 0 < z.re}
  have Ro : IsOpen R := isOpen_half _
  have Rc : Convex ℝ R := convex_halfSpace_gt Complex.reLm.isLinear _
  obtain ⟨F,hF,hne,he⟩ := hz
  obtain ⟨ε,hε,ha⟩ := h.arrives
  let b := ((ε/2:ℝ):ℂ)
  have hb : b ∈ R := show 0 < ε/2 by positivity
  have hb' : b ∈ ball 0 ε := by
    rw [mem_ball, dist_zero_right, Complex.norm_real,norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨γ,hγ⟩ := (Rc.isPathConnected ⟨b,hb⟩).joinedIn 1
    (by simp [R]) b hb
  have hi : 1/2 < (1:ℂ).re := by norm_num
  have hf : Branch L γ (fun _ => F) :=
    ⟨(isOpen_half (1/2)).eventually_mem hi |>.mono (fun _ hx => he hx),
      fun t => hF _ (hγ t),fun _ => Eventually.of_forall fun _ => .rfl⟩
  obtain ⟨u,hu,hun,hv,huF⟩ := ha γ _ hi hb' hf
  have e : EqOn F (fun z => z^r * u z) (R ∩ ball 0 ε) :=
    (hF.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (((analyticOnNhd_id.pow _).mul hu).mono inter_subset_right)
      (Rc.inter (convex_ball ..)).isPreconnected ⟨hb,hb'⟩ huF
  have nz {z} (hz : z ∈ R) : z^r ≠ 0 := pow_ne_zero _ (Complex.ne_zero_of_re_pos hz)
  classical
  let g z := if (z : ℂ) ∈ R then F z / z^r else u z
  have gb : EqOn g u (ball 0 ε) := by
    intro z hz
    by_cases hr : z ∈ R
    · rw [show g z = F z / z^r from _root_.ite_eq_left hr, e ⟨hr,hz⟩, mul_div_cancel_left₀ _ (nz hr)]
    · exact _root_.ite_eq_right hr
  have gr : EqOn g (fun z => F z / z^r) R := fun _ hz => _root_.ite_eq_left hz
  have h0 := mem_ball_self (x := (0:ℂ)) hε
  have hl : HasLead L r (u 0) := by
    refine ⟨g, ?_, ?_, gb h0⟩
    · rintro z (hz|rfl)
      · exact ⟨((hF z hz).div (analyticAt_id.pow _) (nz hz)).congr
          (gr.symm.eventuallyEq_of_mem (Ro.mem_nhds hz)), by
          rw [gr hz]; exact div_ne_zero (hne z hz) (nz hz)⟩
      · exact ⟨(hu _ h0).congr (gb.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)), by
          rw [gb h0]; exact hun _ h0⟩
    · intro z hz
      have hr : z ∈ R := show 0 < z.re by linarith
      rw [← he hz, zpow_natCast, gr hr,mul_div_cancel₀ _ (nz hr)]
  rw [← hv, show (‖u 0‖:ℂ) = u 0 from RCLike.norm_of_nonneg' (hl.pos hp).le]
  exact hl

/-- Discrepancy rule in its own right: can trim to chart paths
avoiding a given finite set and ending *off* the center. -/
def Rule (L : ℂ → ℂ) (r : ℕ) (B d : ℝ) : Prop :=
  ∃ (E : Set ℂ) (ε : ℝ), E.Finite ∧ 0 < ε ∧
    ∀ {a b} (γ : Path a b) (F), 1/2 < a.re →
      (∀ t, γ t ∈ region (1/2) \ E) → b ∈ ball 0 ε → b ≠ 0 → Branch L γ F →
        ∃ (R : ℝ) (u : ℂ → ℂ), b ∈ ball 0 R ∧ AnalyticOnNhd ℂ u (ball 0 R) ∧ u 0 ≠ 0 ∧
          F 1 =ᶠ[𝓝 b] (fun z => z^r * u z) ∧ Real.log (‖u 0‖/B) = d

private lemma path_approach {E : Set ℂ} (hE : E.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a b : ℂ) (γ : Path a b), 1/2 < a.re ∧ b ∈ ball 0 ε ∧
      ∀ t, γ t ∈ region (1/2) \ E := by
  -- A horizontal version of path_chart in Behavior.
  have hhalf : 0 ≤ (1/2 : ℝ) := by norm_num
  have hfin : {z : ℂ | 1/2 < z.re ∧ phi z ∈ E}.Finite :=
    Set.Finite.of_finite_image (hE.subset (image_subset_iff.mpr fun _ h => h.2))
      ((injOn_phi hhalf).mono fun _ h => h.1)
  let y (t : ℝ) : ℂ := ⟨1,t⟩
  have hy : Continuous y := by
    change Continuous (fun t => Complex.equivRealProdCLM.symm (1,t))
    fun_prop
  have h0 : 0 < (y 0).re := zero_lt_one
  have hb : {t | phi (y t) ∈ ball 0 ε} ∈ 𝓝 (0:ℝ) :=
    ((analyticAt_phi h0).continuousAt.comp hy.continuousAt)
      (isOpen_ball.mem_nhds (by
        change phi 1 ∈ ball (0:ℂ) ε
        rw [phi_one]
        exact mem_ball_self hε))
  obtain ⟨t,ht,hnot⟩ := (infinite_of_mem_nhds _ hb).exists_notMem_finite
    (hfin.image Complex.im)
  let p (r : I) : ℂ := ⟨5-4*r,t⟩
  have hp (r : I) : 1/2 < (p r).re := by
    change 1/2 < 5-4*(r:ℝ)
    linarith [r.prop.2]
  have cont : Continuous p := by
    change Continuous (fun r : I => Complex.equivRealProdCLM.symm (5-4*(r:ℝ),t))
    fun_prop
  have p1 : p 1 = y t := by norm_num [p,y]
  let γ : Path (phi (p 0)) (phi (y t)) :=
    ⟨⟨phi ∘ p, (analyticOnNhd_phi hhalf).continuousOn.comp_continuous cont hp⟩,
      rfl, congrArg phi p1⟩
  refine ⟨_,_,γ, lt_of_lt_of_le ?_ (re_phi_lower _), ht, fun r => ⟨phi_mem (hp r), ?_⟩⟩
  · norm_num [p]
  exact fun he => hnot ⟨p r,⟨hp r,he⟩,rfl⟩

include h in
lemma Arriving.rule_iff {B d} : Rule L r B d ↔ d = log (v / B) := by
  obtain ⟨ε,hε,hr⟩ := h.arrives
  refine ⟨?_, ?_⟩
  · rintro ⟨E,δ,hE,hδ,hd⟩
    obtain ⟨S,hS,-,hc⟩ := h.continues
    obtain ⟨a,b,γ,ha,hb,hp⟩ := path_approach ((hE.union hS).insert 0) (lt_min hε hδ)
    rw [mem_ball,lt_min_iff] at hb
    obtain ⟨F,hf⟩ := hc γ ha fun t =>
      ⟨(hp t).1,fun ht => (hp t).2 (.inr (.inr ht))⟩
    obtain ⟨u,hu,-,huB,hue⟩ := hr γ F ha hb.1 hf
    have hb0 : b ≠ 0 := γ.target ▸ show γ 1 ≠ 0 from fun h => (hp 1).2 (.inl h)
    obtain ⟨R,v,hR,hv,-,hve,hvd⟩ := hd γ F ha
      (fun t => ⟨(hp t).1,fun ht => (hp t).2 (.inr (.inl ht))⟩) hb.2 hb0 hf
    have hvu : v 0 = u 0 := by
      refine (hv.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
        (hu.mono inter_subset_right)
        ((convex_ball ..).inter (convex_ball ..)).isPreconnected
        (show b ∈ ball 0 R ∩ ball 0 ε from ⟨hR,hb.1⟩) ?_
        ⟨mem_ball_self (dist_nonneg.trans_lt hR),mem_ball_self hε⟩
      filter_upwards [hve.symm.trans hue, eventually_ne_nhds hb0] with z he hz
      exact mul_left_cancel₀ (pow_ne_zero _ hz) he
    rw [← hvd,hvu,huB]
  · intro hd
    refine ⟨∅,ε, finite_empty,hε,?_⟩
    intro a b γ F ha _ hb _ hf
    obtain ⟨u,hu,hn,huB,hue⟩ := hr γ F ha hb hf
    exact ⟨ε,u,hb,hu,hn 0 (mem_ball_self hε),hue,
      by rw [huB,hd]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior
