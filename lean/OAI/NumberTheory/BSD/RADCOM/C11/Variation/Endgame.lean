module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Plan
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Hard
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Path
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Restricted
import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivBasic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective

/-!
# Knot boundaries and the limiting divergence inequality

Pass the centered changes to the limit and regroup by strike boundary.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

universe u
variable {L : Type u} [RankLat L] {D : Type}


namespace Plan
variable (s : Plan L D)

def smooth (p : Position D) (i : s.Bin) :=
  (s.inc i).quad p.1 + p.2 * s.mass i

def hard (p : Position D) (i : s.Bin) (j : s.Edge) :=
  s.c.hard (s.A i) (s.B i) p.1 (p.2 - s.z i j)

def jump (p : Position D) (i : s.Bin) (j : s.Knot) :=
  Fin.cons (α := fun _ => ℝ) (s.smooth p i) (s.hard p i) j - Fin.snoc (α := fun _ => ℝ) (s.hard p i) 0 j

def interiorDir (i : s.Bin) (j : s.Edge) : Position D :=
  ((2:ℝ)⁻¹ • s.x, -s.z i j)

section
/-- Finite-N boundary excess. -/
private def raw (N : ℝ) (p : Position D) (i : s.Bin) (z : ℝ) :=
  (s.c.h p.1).P ⟨s.state N i z, s.node⟩ (N+p.2) -
    s.c.anchor (s.A i) p.1 (N+p.2)

private lemma raw_eq (N p i z) :
    s.raw N p i z =
      s.c.barrier (s.A i) (s.B i) p.1 (p.2-z) (N+z) (N-z) := by
  rw [raw, Cell.barrier, show p.2-z+(N+z) = N+p.2 by ring]
  congr 1
  apply Deg.P_loss_congr
  intro V _
  rw [state, loss_add_w, loss_single_w, loss_single_w, Pens.loss_push, Pens.loss_single]

private lemma raw_hi (N p i) :
    s.raw N p i N = s.c.barrier (s.A i) (s.A i) p.1 p.2 N N := by
  rw [raw_eq, Cell.barrier, Cell.barrier, show p.2-N+(N+N) = p.2+N by ring]
  congr 1
  apply Deg.P_loss_congr
  intro V _
  rw [Pens.loss_push, Pens.loss_single, Pens.loss_push, Pens.loss_single]
  ring

private lemma raw_lo (N p i) :
    s.raw N p i (-N) - N * s.mass i =
      s.c.barrier (s.B i) (s.B i) p.1 p.2 N N + s.smooth p i := by
  rw [raw_eq, Cell.barrier, Cell.barrier, show p.2- -N+(N+ -N) = p.2+N by ring]
  have e : (s.c.h p.1).P
      ((Pens.single (N+ -N) (s.A i)).push (N - -N) (s.B i)) (p.2+N) =
      (s.c.h p.1).P ((Pens.single N (s.B i)).push N (s.B i)) (p.2+N) :=
    Deg.P_loss_congr _ (fun _ _ => by simp; ring)
  rw [e, Cell.anchor, Cell.anchor, smooth, mass, inc, HMat.sub_quad]
  ring

private lemma centered_raw (N p i j) :
    s.centered N p i j =
      (s.raw N p i (lower N (s.z i) j) - if j = 0 then N * s.mass i else 0)
        - s.raw N p i (higher N (s.z i) j) := by
  rw [centered, changeAt, delta, deltaAt, P_move, P_move,
    state_hi, state_lo, raw, raw, translate]
  dsimp only
  ring

end

namespace Valid
variable {s} (h : s.Valid)
include h

private lemma limit {α : Type*} {l : Filter α}
    {N : α → ℝ} {P : α → Position D} {p : Position D}
    (hN : Tendsto N l atTop) (hp : Tendsto P l (𝓝 p)) (i j) :
    Tendsto (fun a => s.centered (N a) (P a) i j) l (𝓝 (s.jump p i j)) := by
  have ha := h.label.reg (s.lo i)
  have hb := h.label.reg (s.hi i)
  have lim (k : s.Edge) : Tendsto (fun a => s.raw (N a) (P a) i (s.z i k)) l
      (𝓝 (s.hard p i k)) := by
    simp_rw [raw_eq]
    exact h.base.barrier_joint ha hb (s.ordered i) hp.fst_nhds (hp.snd_nhds.sub_const _)
      (tendsto_atTop_add_const_right _ _ hN)
      (tendsto_atTop_add_const_right _ _ hN)
  simp_rw [centered_raw]
  apply Tendsto.sub
  · cases j using Fin.cases with
    | zero =>
      simp only [lower, Fin.cons_zero, ↓reduceIte, raw_lo]
      have ct : Continuous (fun p => s.smooth p i) := by unfold smooth; fun_prop
      simpa only [h.base.hard_self hb, zero_add] using!
        (h.base.barrier_joint hb hb le_rfl hp.fst_nhds hp.snd_nhds hN hN).add ((ct.tendsto p).comp hp)
    | succ k => simpa [lower] using lim k
  · cases j using Fin.lastCases with
    | last =>
      simp_rw [higher, Fin.snoc_last, raw_hi]
      simpa only [h.base.hard_self ha] using
        h.base.barrier_joint ha ha le_rfl hp.fst_nhds hp.snd_nhds hN hN
    | cast k => simpa [higher] using lim k

private lemma jump_balance [Finite D] (fin : FiniteBalance.{u}) (N) :
    s.Balance (s.Zone N) s.jump := by
  have ev : ∀ᶠ r in atTop, s.Balance (s.Zone N) (s.centered r) := by
    filter_upwards [eventually_gt_atTop s.R, eventually_ge_atTop N] with r hr hr'
    apply DivBound.restrict (fin s h r hr)
    intro p hp
    simp only [Zone, translate, Set.mem_preimage, region, Set.mem_ofPred] at hp ⊢
    constructor <;> linarith [hp.1,hp.2]
  have tp (p) : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝[s.Zone N] p) (𝓝 p) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  apply DivBound.of_tendsto ev
  · intro p _
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (h.limit tendsto_fst (tp p) i j).smul tendsto_const_nhds
  · intro p _
    have ct : Continuous s.due := by have := h.cont; unfold due; fun_prop
    exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (h.limit tendsto_fst (tp p) i j).mul_const _).sub ((ct.tendsto _).comp (tp p))

lemma flow₁ (i j) :
    (s.flow i j).1 = s.offset i + s.k j • ((2:ℝ)⁻¹ • s.x) := by
  change s.Y.mat * (s.v i + s.k j • s.u) = _
  rw [QMat.mul_add, QMat.mul_smul, h.direction]; rfl

omit h in
private lemma flow₂ (i j) :
    (s.flow i j).2 = -(s.curve * (s.k j)^2 + s.drift i * s.k j + s.fee i) := by
  change -s.a * s.Y.quad (_ + _) = _
  rw [add_comm, HMat.quad_add, real_inner_smul_left, HMat.quad_smul,
    curve, drift, fee, offset]
  ring

lemma flow₀ (i) :
    (s.flow i 0).2 = -(s.curve * s.k.lo^2 + s.fee i) := by
  have e : s.drift i * s.k.lo = 0 := by
    by_cases ht : s.twisting
    · rw [h.low ht, mul_zero]
    · simp [drift, offset, h.twists i ht]
  rw [flow₂]
  rw [← Levels.lo, e, add_zero]

private lemma flow_jump (i) (j : s.Edge) :
    s.flow i j.succ - s.flow i j.castSucc =
      s.k.jump j • s.interiorDir i j := by
  apply Prod.ext
  · rw [Prod.fst_sub, h.flow₁, h.flow₁, add_sub_add_left_eq_sub, ← sub_smul]
    rfl
  · rw [Prod.snd_sub, flow₂, flow₂]
    simp only [Prod.smul_snd, interiorDir, Levels.jump, z, secant, smul_eq_mul]
    ring

omit h in
private lemma parts (p i) {G : Type*} [AddCommGroup G] [Module ℝ G] (b : s.Knot → G) :
    (∑ j, s.jump p i j • b j) = s.smooth p i • b 0 +
      ∑ j : s.Edge, s.hard p i j • (b j.succ - b j.castSucc) := by
  simp only [jump, sub_smul]
  rw [regroup]
  simp [smul_sub]

lemma domain [Finite D] (fin : FiniteBalance.{u}) :
    ∃ Ω, (s.x,0) ∈ interior Ω ∧ DivBound Ω
      (fun p => (∑ i, s.smooth p i • s.flow i 0) +
        ∑ i, ∑ j, (s.k.jump j * s.hard p i j) • s.interiorDir i j)
      (fun p => (∑ i, s.smooth p i * s.rent i 0) +
        (∑ i, ∑ j, s.k.jump j * s.hard p i j) - s.due p) := by
  refine ⟨s.Zone (s.a * ‖s.x‖^2 + 1), ?_, ?_⟩
  · have ho (N) : IsOpen (s.Zone N) := by
      unfold Zone
      apply IsOpen.preimage (by unfold translate; fun_prop)
      rw [region, Set.ofPred_and]
      exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (by fun_prop))
    rw [(ho _).interior_eq]
    simp only [Zone, translate, region, Set.mem_preimage, Set.mem_ofPred]
    constructor <;> linarith
  apply DivBound.congr (h.jump_balance fin _)
  · intro p _
    simp_rw [parts, h.flow_jump, smul_smul, mul_comm _ (s.k.jump _), Finset.sum_add_distrib]
  · intro p _
    have r (i : s.Bin) (j : s.Edge) :
        s.rent i j.succ - s.rent i j.castSucc = s.k.jump j := by
      unfold rent; rw [add_sub_add_right_eq_sub]; rfl
    have e (i : s.Bin) := parts p i (s.rent i)
    simp only [smul_eq_mul, r] at e
    simp_rw [e, Finset.sum_add_distrib, mul_comm _ (s.k.jump _)]

end Valid
end Plan
end OAI.NumberTheory.BSD.RADCOM.Variation
