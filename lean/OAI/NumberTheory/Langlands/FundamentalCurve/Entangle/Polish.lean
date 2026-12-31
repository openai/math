module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.SplitFuel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Ledger.RefineBasics
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Models
public import OAI.NumberTheory.Langlands.FlagChain.FuelReward

/-! Refinement via scalar HN meshes. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open Ledger

universe u

/-- Scalar input: tight mesh with reward near fuel, for genuine degrees. -/
class ScalarMesh : Prop where
  mesh {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
      {p : L → Prop} {d : L → ℝ} {D : Degree L}
      (h : Models p d D) (hf : fuel p d ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ G : FlagChain L n, All G p ∧ (∃ s, Adapts G d s) ∧
      G.chainFuel p d = fuel p d ∧ (fuel p d).toReal - gram G d d ≤ ε

namespace Ledger

variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
  {p : L → Prop} {d f : L → ℝ} {n : ℕ} {G : FlagChain L n}

namespace Usable

variable {m : Fin n → ℕ} {F : ∀ i, FlagChain (G.Cell i) (m i)}

lemma rewards (h : Usable G p d)
    (hall : ∀ i, All (F i) (dom G p i))
    {s : ∀ i, Fin (m i) → ℝ} (hs : ∀ i, Antitone (s i)) :
    ∑ i, (F i).reward (part G d i) (s i) ≤ total G p d := by
  rw [h.total_sum]
  apply Finset.sum_le_sum
  intro i _
  have hr := (F i).reward_le_fuel (h.cell i).base (hall i) (hs i)
  rwa [fuel_coe (h.cell i).finite,EReal.coe_le_coe_iff] at hr

lemma test (hf : Usable G p f) (hall : ∀ i, All (F i) (dom G p i))
    {s : ∀ i, Fin (m i) → ℝ} (hs : ∀ i, Adapts (F i) (part G d i) (s i))
    {t : ℝ} (ht : 0 ≤ t) :
    2*t*(gram (G.flatten F) d f - gram G d f) -
      t^2*(gram (G.flatten F) d d - gram G d d) ≤ rest G p f := by
  rw [rest,le_sub_iff_add_le,←reward_flatten G F d f hs]
  exact hf.rewards hall (fun i _ _ hj => add_le_add
    (mul_le_mul_of_nonneg_left ((hs i).1 hj) ht) le_rfl)

lemma project (h : Usable G p d) {x} (hx : p x) {t : ℝ} (ht : 0 ≤ t) :
    2*t*(d x - gram G d (Ledger.ticket x)) - t^2*rk x ≤ rest G p d := by
  have hall (i) : All (FlagChain.two (RankIcc.cut (G.le i) x)) (dom G p i) := by
    intro k
    simp only [FlagChain.two]
    split_ifs
    · exact (h.cell i).raw.bot
    · exact h.raw.sup (h.raw.inf hx (h.all _)) (h.all _)
    · exact (h.cell i).raw.top
  have hr := h.rewards hall (fun i => anti_twoRate (avg G d i) ht)
  rw [reward_project] at hr
  have hl : d x ≤ ∑ i, part G d i (RankIcc.cut (G.le i) x) :=
    G.le_sum_cellD h.raw h.all hx
  unfold rest
  linear_combination hr + 2*t*hl

lemma major (h : Usable G p d) {t ε : ℝ} (ht : 0 < t)
    (ha : t * rk (⊤:L) ≤ ε) (hb : rest G p d ≤ t*ε)
    {x} (hx : p x) : d x ≤ gram G d (Ledger.ticket x) + ε := by
  apply (mul_le_mul_iff_right₀ (show 0 < 2*t by positivity)).mp
  linear_combination (h.project hx ht.le) + hb + t*ha + t^2*(rk_mono (le_top (a:=x)))

end Usable

lemma polish_mesh [ScalarMesh.{u}] {D : Degree L}
    (hm : Models p d D) (hd : Usable G p d) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : Fin n → ℕ, ∃ F : ∀ i, FlagChain (G.Cell i) (m i),
      (∀ i, All (F i) (dom G p i)) ∧ Polish G (G.flatten F) p d ε := by
  have hr := rk_nonneg (⊤:L)
  let t := ε / (rk (⊤:L)+1)
  have ht : 0 < t := by unfold t; positivity
  have ha : t*rk (⊤:L) ≤ ε :=
    calc
      _ ≤ t*(rk (⊤:L)+1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      _ = ε := div_mul_cancel₀ _ (by positivity)
  let δ := min ε (t*ε) / (n+1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : (∑ _ : Fin n, δ) ≤ min ε (t*ε) :=
    calc
      _ = n*δ := by simp
      _ ≤ (n+1:ℝ)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  choose E hE using hm.cell G hd.all
  choose m F hall hadapt heq herr using (fun i =>
    ScalarMesh.mesh (hE i) (hd.cell i).finite hδ)
  choose s hs using hadapt
  have hex : (G.flatten F).chainFuel p d = G.chainFuel p d := by
    rw [chain_flatten,chain_cells G]
    simp_rw [heq]
  have hu : Usable (G.flatten F) p d :=
    ⟨hd.raw,G.flatten_all F hd.raw.bot hall, by rw [hex]; exact hd.finite⟩
  have he : rest (G.flatten F) p d ≤ min ε (t*ε) := by
    have ht : total (G.flatten F) p d = total G p d := congrArg ENNReal.toReal hex
    rw [rest,ht,hd.total_sum,gram_flatten, ← Finset.sum_sub_distrib]
    exact le_trans (Finset.sum_le_sum (fun i _ => herr i)) hb
  rw [le_min_iff] at he
  exact ⟨m,F,hall,{
    all := hu.all
    exact := hex
    error := (abs_of_nonneg hu.rest_nonneg).trans_le he.1
    test := fun hf _ => hf.test hall hs
    major := hu.major ht ha he.2
  }⟩

lemma Usable.mono (h : Usable G p d) {m : Fin n → ℕ}
    {F : ∀ i, FlagChain (G.Cell i) (m i)}
    (hall : ∀ i, All (F i) (dom G p i)) :
    G.chainFuel p d ≤ (G.flatten F).chainFuel p d := by
  rw [chain_flatten,chain_cells G]
  exact Finset.sum_le_sum fun i _ => (F i).fuel_le_chainFuel (h.cell i).raw (hall i)

end Ledger

open Chart

variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L] {ι : Type} [Fintype ι]
  {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)}
  {n} {G : FlagChain L n}

lemma BaseAX.refines_flatten (h : BaseAX c κ e) (hg : c.Good G)
    {m : Fin n → ℕ} {F : ∀ i, FlagChain (G.Cell i) (m i)}
    (hall : ∀ i, All (F i) (dom G c.reg i))
    (hf : c.Good (G.flatten F)) :
    Refines (tests ι) (c.state κ e G) (c.state κ e (G.flatten F)) where
  e_eq := rfl
  w_le X := by
    by_cases hx : X ∈ tests ι
    · rw [state_w _ _ _ _ hx,state_w _ _ _ _ hx]
      exact ENNReal.toReal_mono (hf.finite _ hx) ((hg.usable hx).mono hall)
    · simp [state,State.mk,State.w,hx]
  g_le X := gram_le G F (c.d X)
  h_le hx hy := cross_mono h.nonneg (f:=c.g G) (g:=c.g (G.flatten F))
    (fun X => gram_le G F (c.d X)) hx hy

lemma AX.refinement [ScalarMesh.{u}]
    (h : AX c κ e) (hc : c.Closed) (hg : c.Good G)
    {X : Test ι} (hX : X ∈ interior (tests ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∃ F : FlagChain L m, c.Good F ∧ Set.range G.cut ⊆ Set.range F.cut ∧
      Refines (tests ι) (c.state κ e G) (c.state κ e F) ∧
      (c.state κ e F).w X = (c.state κ e G).w X ∧ (c.state κ e F).r X ≤ ε := by
  have hx := interior_subset hX
  obtain ⟨_,hm⟩ := hc _ hX
  obtain ⟨m,F,hall,hp⟩ := polish_mesh hm (hg.usable hx) hε
  have he : c.gW (G.flatten F) X = c.gW G X := hp.exact
  have hf := h.good_of_finite hp.all hX (he.trans_ne (hg.finite _ hx))
  refine ⟨_,_,hf,G.flatten_sub F,h.toBaseAX.refines_flatten hg hall hf,?_,?_⟩
  · rw [state_w _ _ _ _ hx,state_w _ _ _ _ hx,he]
  · rw [state_r _ _ hx]
    exact le_of_abs_le hp.error
