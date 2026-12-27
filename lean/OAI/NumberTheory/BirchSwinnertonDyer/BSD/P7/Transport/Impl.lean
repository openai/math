module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Diagram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Shift.Shift

/-!
# Finishing the transport
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport
open Cube Filter Topology

universe u

def err (p : Plan) (n : ℕ) := 2 * noise (p.score n) (p.cap n)

variable (p : Plan)

lemma err_nonneg (n : ℕ) : 0 ≤ err p n :=
  mul_nonneg (by norm_num) (noise_nonneg ..)

lemma err_tendsto : Tendsto (err p) atTop (𝓝 0) := by
  unfold err noise
  simp only [div_right_comm _ (Real.log 2)]
  have c : Tendsto (fun n => Real.log (p.cap n) / p.score n) atTop (𝓝 0) := by
    have := p.cap_small.mul_const (Real.log p.q)
    simpa only [mul_comm (Real.log _) (p.score _), ← div_div, zero_mul,
      div_mul_cancel₀ _ p.log_pos.ne'] using this
  simpa using ((c.div_const (Real.log 2)).sqrt.const_mul 2).const_mul 2

variable {d : Type} [Fintype d] (e : Arch p.E ≃L[ℝ] (d → ℝ))

def grid (n : ℕ) : Grid (Arch p.E) d := ⟨e, ⌈p.score n⌉₊, Nat.ceil_pos.mpr (p.score_pos n)⟩

lemma deficit : Tendsto (fun n => (grid p e n).deficit) atTop (𝓝 0) := by
  unfold Grid.deficit
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => by
    dsimp [grid]
    linarith [p.score_pos n, Nat.le_ceil (p.score n)]) p.score_tendsto)

def movement (h : ℝ) (n : ℕ) :=
  (40*h * p.farErr n) * ((grid p e n).lip * p.vel n)

lemma movement_tendsto (h : ℝ) : Tendsto (movement p e h) atTop (𝓝 0) := by
  have hf : Tendsto (fun n => (⌈p.score n⌉₊ : ℝ) / (p.score n * p.B n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by have := p.score_pos n; have := p.B_pos n; positivity) _
      (p.B_tendsto.const_div_atTop 2)
    intro n
    rw [← div_div]
    gcongr
    · exact (p.B_pos n).le
    · exact (div_le_iff₀ (p.score_pos n)).mpr (by
        linarith [p.score_ge n, Nat.ceil_lt_add_one (p.score_pos n).le])
  let k := (40*h * Fintype.card d * 4 * ‖e.toContinuousLinearMap‖)
  rw [← mul_zero k]
  apply (hf.const_mul k).congr
  intro n
  simp only [movement, Grid.lip, grid, k]
  rw [div_eq_mul_inv, ← p.farErr_vel]
  ring

def bound (h : ℝ) (n : ℕ) :=
  p.u * (2 * (2*h * (grid p e n).deficit + err p n) + movement p e h n)

lemma far [Nonempty d] (n : ℕ) (h ε : ℝ)
    (good : p.Good n) (he : ‖e.symm.toContinuousLinearMap‖ ≤ p.B n)
    (hf : p.farErr n ≤ 1) (hb : bound p e h n ≤ ε) :
    TransportBound.{u} p n h ε := by
  intro Y Z _ _ X _ _ _ S g G D A t ht
  let q : Cut := ⟨h,t,ht⟩
  have compat : Shift.Compatible p n g (act q A D.S)
      (fun z => act q A (D.incident (0,z))) (40*h * p.farErr n) (err p n) :=
    ⟨fun z => D.pay_incident_inv q A (0,z),
     fun o k => D.distribution_first q A o k ⟨(p.farErr_pos n).le,hf⟩,
     fun o o' => D.cost_close q A hf o o' (p.cap n)⟩
  have hd : 0 ≤ 40*h * p.farErr n :=
    mul_nonneg (mul_nonneg (by norm_num) q.nonneg) (p.farErr_pos n).le
  change |cost q.h q.t (A.bySide q.h _ _) - cost q.h q.t (A.bySide q.h _ _)| ≤ ε
  rw [← pay_univ, ← pay_univ]
  apply (Shift.transport (grid p e n) G compat good he hd (err_nonneg p n)).trans
  refine le_trans ?_ hb
  unfold bound movement
  have : 0 ≤ (grid p e n).deficit := by unfold Grid.deficit; positivity
  gcongr
  exact D.budget_source q A hf

lemma far_eventually [Nonempty d] (e : Arch p.E ≃L[ℝ] (d → ℝ))
    (h ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, TransportBound.{u} p n h ε := by
  have hb : Tendsto (bound p e h) atTop (𝓝 0) := by
    unfold bound
    simpa only [mul_zero, add_zero] using
      (((((deficit p e).const_mul (2*h)).add (err_tendsto p)).const_mul 2).add
        (movement_tendsto p e h)).const_mul (p.u : ℝ)
  filter_upwards [p.eventually_good,
    p.B_tendsto.eventually (eventually_ge_atTop ‖e.symm.toContinuousLinearMap‖),
    p.farErr_tendsto.eventually (ge_mem_nhds one_pos),
    hb.eventually (ge_mem_nhds hε)] with n good he hf heps
  exact far p e n h ε good he hf heps

public theorem result (h ε : ℝ) (_ : 0 < h) (hε : 0 < ε) :
    ∀ᶠ n in atTop, TransportBound.{u} p n h ε := by
  have : NeZero (deg p.E) := ⟨Module.finrank_pos.ne'⟩
  exact far_eventually p (Arch.coords _) h ε hε

lemma near (n : ℕ) (h ε : ℝ) (good : p.Good n)
    (hf : p.nearErr n ≤ 1) (hb : 2*h * p.nearErr n + 2 * err p n ≤ ε) :
    ShearBound.{u} p n h ε := by
  intro Y Z _ _ X _ _ _ S g G D A t ht
  let q : Cut := ⟨h,t,ht⟩
  have hδ := (p.nearErr_pos n).le
  constructor
  · change |cost q.h q.t (A.bySide q.h _ _) - cost q.h q.t (A.bySide q.h _ _)| ≤ ε
    rw [← pay_univ, ← pay_univ]
    apply (D.cost_close q A hf _ _ _ (fun y => (close_reference good S y).fst)).trans
    change err p n ≤ ε
    have : 0 ≤ h := q.nonneg
    linarith only [hb, mul_nonneg this hδ, err_nonneg p n]
  let o (f : Fin p.N × Y → Obs (p.Active n)) (y) : Obs (p.Strings n) := (f y).fst
  have h₁ : |D.localSum q A 0 (o S.reference) - D.localSum q A 0 (o G.spare)| ≤ err p n :=
    D.cost_close_local q A hf 0 _ _ _
      (fun z => ⟨(Shear.perm G z).prodCongr (Equiv.refl _),
        fun y hy => (Shear.close G z y good hy).fst⟩)
  have h₂ : |D.localSum q A 0 (o G.spare) - D.localSum q A 0 (o G.ideal)| ≤ err p n :=
    D.cost_close_local q A hf 0 _ _ _ (fun _ => ⟨Equiv.refl _, fun y _ => (close_ideal G y).fst⟩)
  have hr := D.edge_local q A hδ 0 (o S.reference)
  have hi := D.edge_local q A hδ 0 (o G.ideal)
  change |A.edgeCost q.h q.t D 0 (o S.reference) - A.edgeCost q.h q.t D 0 (o G.ideal)| ≤ ε
  change 2*q.h * p.nearErr n + 2 * err p n ≤ ε at hb
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,hr,hi,hb]

public theorem shear_result (h ε : ℝ) (_ : 0 < h) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ShearBound.{u} p n h ε := by
  have hb : Tendsto (fun n => 2*h * p.nearErr n + 2 * err p n) atTop (𝓝 0) := by
    simpa using (p.nearErr_tendsto.const_mul (2*h)).add ((err_tendsto p).const_mul 2)
  filter_upwards [p.eventually_good, p.nearErr_tendsto.eventually (ge_mem_nhds one_pos),
    hb.eventually (ge_mem_nhds hε)] with n good hf he
  exact near p n h ε good hf he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport
