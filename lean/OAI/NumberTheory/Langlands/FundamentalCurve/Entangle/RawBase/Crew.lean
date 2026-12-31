module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.RawBase.Beats
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyAPI

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

namespace RawBase
open Gap
variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {n : ℕ}
variable {κ : Fin 2 → ℝ} {K ε : ℝ}


variable (R : RawBase C)

structure Crew (n : ℕ) where
  m : Sample R.I n → ℕ
  G : ∀ ω, FlagChain (Sb (bipro R.X)) (m ω)
  good : ∀ ω, R.P.chart.Good (G ω)

namespace Crew
variable {R} (c : R.Crew n) (κ : Fin 2 → ℝ)

def ticket (ω : Sample R.I n) : State (Test R.ι) :=
  R.P.chart.state κ R.P.e (c.G ω)

def state : SS (Fin n) :=
  R.mass⁻¹ • 𝔼 ω, via (R.jack ω) (c.ticket κ ω)

def paid (α : ℝ) : Prop := Anomaly R.M R.P.chart R.P.slope κ R.P.e c.G α

lemma state_w (x) (hx : x ∈ tests (Signed (Fin n))) :
    (c.state κ).w x = R.mass⁻¹ * 𝔼 ω, (c.ticket κ ω).w (substitute (R.jack ω) x) := by
  simp only [state, State.w_scale,State.w_expect,via_def,State.w_pull _ _ hx]

lemma state_r (x) (hx : x ∈ tests (Signed (Fin n))) :
    (c.state κ).r x = R.mass⁻¹ * 𝔼 ω, (c.ticket κ ω).r (substitute (R.jack ω) x) := by
  simp only [state, State.r_scale,State.r_expect,via_def,State.r_pull _ _ hx]

lemma state_g (x y) :
    (c.state κ).g x y = R.mass⁻¹ * 𝔼 ω,
      (c.ticket κ ω).g (substitute (R.jack ω) x) (substitute (R.jack ω) y) := by
  rw [state,State.g_scale,Form.smul_app,State.g_expect,Form.expect_app]; rfl

end Crew

def crewBank (κ : Fin 2 → ℝ) (n : ℕ) (α : ℝ) : Set (SS (Fin n)) :=
  {s | ∃ c : R.Crew n, c.paid κ α ∧ c.state κ = s}

def rest (κ : Fin 2 → ℝ) (p : Set (Sb (bipro R.X))) : Set (State (Test R.ι)) :=
  {s | ∃ d, ∃ G : FlagChain _ d, R.P.chart.Good G ∧ p ⊆ Set.range G.cut ∧
    R.P.chart.state κ R.P.e G = s}

namespace Raw

variable {R} (h : R.Raw κ K n ε) {α : ℝ}
include h

lemma crew_gap (c : R.Crew n) (hc : c.paid κ α)
    (x : Fin n → ℝ) (hx : x ⬝ᵥ x = 1) :
    α ≤ anomaly 2 (c.state κ) (probe 1 (atSign 0 x)) (probe 1 (atSign 1 x)) := by
  let f ω := substitute (R.jack (n:=n) ω)
  let p := probe 1 (atSign 0 x)
  let q := probe 1 (atSign 1 x)
  have bound : α*R.mass ≤ (𝔼 ω, ((c.ticket κ ω).g (f ω p + f ω q) (f ω p + f ω q) +
      2*((c.ticket κ ω).r (f ω p) + (c.ticket κ ω).r (f ω q) + (c.ticket κ ω).w (f ω p) +
      (c.ticket κ ω).w (f ω q) - 2 * R.mass))) :=
    hc c.G c.good (fun _ => Subset.rfl) x hx _ _
      (fun _ => substitute_mem _ (probe_mem _ _)) (fun _ => substitute_mem _ (probe_mem _ _))
      (fun ω _ hs => h.cal.beat_plus hs x ω) (fun ω _ hs => h.cal.beat_minus hs x ω)
  rw [← mul_inv_cancel_right₀ h.pos.ne' α]
  refine (mul_le_mul_of_nonneg_right bound (inv_nonneg.mpr h.pos.le)).trans ?_
  apply le_of_eq
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
    Fintype.expect_const, anomaly]
  simp only [c.state_w _ _ (probe_mem _ _), c.state_r _ _ (probe_mem _ _),
    c.state_g,map_add,Finset.expect_add_distrib]
  linear_combination -4 * mul_inv_cancel₀ h.pos.ne'

lemma rest_stamped [EnergyTheory.{0}] [GapTheory] (p) :
    Stamped κ R.P.cov (R.rest κ p) where
  graded := by
    constructor
    · rintro _ ⟨_,_,hg,-,rfl⟩; exact EnergyTheory.legal h.regular.ax hg
    · rintro _ x d ⟨_,_,hg,hp,rfl⟩ hx hd
      obtain ⟨_,_,hg',hp',r,w,hr⟩ := EnergyTheory.refine h.regular.ax h.regular.closed hg hx hd
      exact ⟨_,⟨_,_,hg',hp.trans hp',rfl⟩,r,w.le.trans (le_add_of_nonneg_right hd.le),hr⟩
  stamp := by
    rintro _ ⟨d,G,hg,-,rfl⟩
    refine ⟨⟨rfl,h.regular.ax.sym,?_⟩,h.sees,h.regular.e_eq,?_⟩
    · change SeesSym (R.P.chart.g G)
      intro x y
      have hi (i) : R.P.chart.θ G i (sym x) = R.P.chart.θ G i x := by
        simp only [Chart.θ,LinearMap.smul_apply,LinearMap.sub_apply,
          FlagChain.hi, FlagChain.lo, R.P.chart.deg_sym (hg.reg _)]
      simp [Chart.g_apply,hi]
    · intro x hx
      rw [Placard.cov_apply]
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by rw [mul_comm, ←sq]))
        (GapTheory.calibration h.regular.ax h.regular.sectors hg hx)

lemma patch [EnergyTheory.{0}] [GapTheory] {s} (hs : s ∈ R.crewBank κ n α) :
    ∃ S, s ∈ S ∧ S ⊆ R.crewBank κ n α ∧ Stamped κ (R.baseCov n) S := by
  obtain ⟨c,hc,rfl⟩ := hs
  have stam := (Stamped.expect fun ω =>
      (h.rest_stamped (Set.range (c.G ω).cut)).via (R.jack ω)).smul (inv_pos.mpr h.pos)
  refine ⟨_, ?_, ?_, stam⟩
  · refine ⟨_,⟨fun ω => via (R.jack ω) (c.ticket κ ω),?_,rfl⟩,rfl⟩
    intro ω
    exact ⟨_,⟨_,_,c.good ω,Subset.rfl,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    choose y hy e using ht
    choose d G hG hg ey using hy
    let c' : R.Crew n := ⟨d,G,hG⟩
    refine ⟨c', fun H hH hH' => hc H hH (fun ω => (hg ω).trans (hH' ω)), ?_⟩
    have te : t = fun ω => via (R.jack ω) (c'.ticket κ ω) := by
      funext ω
      rw [← e ω, ← ey ω]; rfl
    rw [te]
    rfl

lemma crew_stamped [EnergyTheory.{0}] [GapTheory] (α) :
    Stamped κ (R.baseCov n) (R.crewBank κ n α) where
  graded := Graded.cover fun _ hs => by
    obtain ⟨_,a,b,c⟩ := h.patch hs; exact ⟨_,a,b,c.graded⟩
  stamp hs := by obtain ⟨_,a,-,c⟩ := h.patch hs; exact c.stamp a

lemma ready [EnergyTheory.{0}] [GapTheory] {η δ : ℝ} (law : GapLaw K α η δ)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 16*(170*ε) ≤ δ) (hn : (1+‖κ‖)*(170*ε) ≤ η) :
    Ready κ α 2 η (R.crewBank κ n α) := by
  refine (h.crew_stamped α).ready (by positivity) hn (h.small he he') ?_ ?_
  · obtain ⟨m,G,hG,hw,hc⟩ := h.pay law he he' hd
    let c : R.Crew n := ⟨m,G,hG⟩
    refine ⟨_,⟨c,hc,rfl⟩,?_⟩
    rw [c.state_w _ _ ((tests_cone _).smul (by positivity) (interior_subset one_interior)),
      inv_mul_le_iff₀ h.pos, mul_comm R.mass]
    exact hw
  · rintro _ ⟨c,hc,rfl⟩; exact h.crew_gap c hc

end Raw
end RawBase
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
