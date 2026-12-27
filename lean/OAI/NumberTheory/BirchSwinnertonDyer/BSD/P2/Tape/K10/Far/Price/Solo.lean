module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Price.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Ledger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Song

/-!
# Payment for one low cell

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Filter Topology Set Film SharedCat H

set_option autoImplicit false
namespace Tape.K10.Far
namespace Price

open Ledger Real MeasureTheory

variable {A : Arith} [Shifts A] [H.Good A]
variable (T : Tape A) [T.Good] (w : ℝ)
variable {X : A.C} [Neutral X] {U : Cut X} {u : ℝ → Cut X}
variable {p q : Profile} {t h δ D : ℝ}


def ceiling (p : Profile) (U : Cut X) :=
  box (T.kernel w p) U

def trap (q : Profile) (u : ℝ → Cut X) (n : ℝ) :=
  box (T.kernel w (q.right (low n))) (u n)

omit [H.Good A] [Neutral X] in
lemma trap_zero (u : ℝ → Cut X) : trap T w 0 u = ⊤ := by
  funext n
  simp [trap]

lemma stair (hq : 0 ≤ q) (hu : Cheap u) :
    Stair (fun t => trap T w (t • q) u) := by
  constructor
  · exact fun t ht => (T.cheap_kernel w (smul_nonneg ht hq)).box hu
  · intro t t' ht le n
    have h : t • q ≤ t' • q := fun z => mul_le_mul_of_nonneg_right le (hq z)
    exact box_mono (T.kernel_antitone _
      (by rw [Profile.right_nonneg]; exact smul_nonneg ht hq)
      (by rw [Profile.right_le_right]; exact h)) le_rfl
  · simpa using trap_zero T w u

def MonoHeight (q : Profile) := ∀ z, q z ≠ 0 → q z = 1

lemma MonoHeight.nonneg (one : MonoHeight q) : 0 ≤ q := by
  intro z
  change 0 ≤ q z
  by_cases h : q z = 0
  · exact h.ge
  · rw [one z h]; exact zero_le_one

private lemma approach (G : Germ) (hp : 0 ≤ p) (hq : 0 ≤ q) (qp : q ≤ p)
    (hU : Visible U) (hu : Cheap u) (b) :
    dirDist (G.bar b (fun _ => ceiling T w p U))
      (G.bar b (fun n => ceiling T w q (u n))) ≤
        q.mu * dirDist (G.bar b (fun _ => U)) (G.bar b u) := by
  have vp := T.visible_kernel w hp
  have vq := T.visible_kernel w hq
  unfold ceiling
  refine (dirDist_mono
    (G.bar_mono b (fun _ => vp.box hU) (fun _ => vq.box hU)
      (fun _ => box_mono (T.kernel_antitone w hq qp) le_rfl)) le_rfl).trans ?_
  rw [G.dir_bar_box_right b (fun _ => vq) (fun _ => hU) hu.visible]
  refine mul_le_mul_of_nonneg_right ?_ (dirDist_nonneg ..)
  rw [tendsto_nhds_unique (lim_rank ..) tendsto_const_nhds, T.size_kernel w hq, T.mass_obj]
  rw [sub_le_iff_le_add]
  exact sup_le (by linarith only [le_posPart (w - q.mu)])
    (add_nonneg (Profile.mu_nonneg hq) (posPart_nonneg _))

private lemma bridge (G : Germ) {d b α : ℝ}
    (one : MonoHeight q) (hu : Cheap u)
    (hd : 0 ≤ d) (h : d ≤ b) (ha : 0 ≤ α)
    (bounds : ∀ y, q y ≠ 0 →
      (t + α) * (y * G.θ).R ≤ b ∧ d ≤ (α - δ) * (y * G.θ).R) :
    Bridges (fun s => trap T w (s • q) u) t δ G h
      (G.bar b (fun n => ceiling T w ((α • q).right G.θ) (u n))) := by
  intro s s' hs le hop ht
  have hq := one.nonneg
  have l := smul_nonneg hs hq
  have r := smul_nonneg (hs.trans le) hq
  have aq : 0 ≤ (α • q).right G.θ := by rw [Profile.right_nonneg]; exact smul_nonneg ha hq
  have lq : 0 ≤ (s • q).right G.θ := by rwa [Profile.right_nonneg]
  have rq : 0 ≤ (s' • q).right G.θ := by rwa [Profile.right_nonneg]
  unfold trap ceiling
  rw [inf_comm]
  refine G.π_inf_box h (fun _ => T.visible_kernel _ aq) (T.cheap_kernel _ l).visible
    (T.cheap_kernel _ r).visible hu.visible ?_
  suffices R : Rings G T w h ((α • q).right G.θ) ((s • q).right G.θ) ((s' • q).right G.θ) by
    simpa only [ringAt, after_right] using R .low
  apply interpolation G T w hd h aq lq rq
  intro z hz
  simp only [Profile.right_apply, Profile.smul_apply] at hz ⊢
  have ne : q (z * G.θ⁻¹) ≠ 0 := by intro e; rw [e,mul_zero] at hz; exact lt_irrefl _ hz
  rw [one _ ne,mul_one,mul_one,mul_one]
  obtain ⟨long,short⟩ := bounds _ ne
  rw [inv_mul_cancel_right] at long short
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith only [ht,le]) (TimeType.R_pos _).le)
    long, short.trans (mul_le_mul_of_nonneg_right (by linarith only [hop]) (TimeType.R_pos _).le)⟩

variable {F : Level} {I : Stripe F} {x : TimeAxis}

lemma solo (hp : p.Lsc) (pf : p.AtLevel F) (bound : ∀ z, p z ≤ h)
    (ht : 0 ≤ t) (one : MonoHeight q) (sub : Function.support q ⊆ I.set)
    (hx : q x ≠ 0) (len : I.len ≤ δ)
    (hU : Visible U) (hu : Cheap u) (hd : 0 ≤ D)
    (quote : ∀ (G : Germ) (α b : ℝ), 0 < α → α ≤ p (x * G.θ) →
      (t + α) * (x * G.θ).R ≤ b →
      b ≤ exp δ * ((t + α) * (x * G.θ).R) →
        dirDist (G.bar b (fun _ => U)) (G.bar b u) ≤ b * D) :
    Pay (ceiling T w p U) (∫ z, soft p δ z) (trap T w (t • q) u)
      ((t+h) * q.mu * (p.nu * exp δ * D)) := by
  have hδ := I.len_pos.trans_le len
  let V := closure (Function.support q)
  have m : V ⊆ closure I.set := closure_mono sub
  have c : IsCompact V := I.cell.isCompact_closure_set.of_isClosed_subset isClosed_closure m
  have vx : x ∈ V := subset_closure hx
  obtain ⟨C⟩ := clockwork hp pf bound ht c vx m len
  have nn := mul_nonneg (Profile.mu_nonneg one.nonneg) hd
  have vis : Visible (ceiling T w p U) := (T.visible_kernel _ hp.nonneg).box hU
  let err θ := C.loss θ * (q.mu * D)
  refine Pay.raise (Pay.lower
    ((stair T w one.nonneg hu).pay ht hδ vis C.d err C.d_int C.d_cpt C.d_bound
      (C.loss_int.mul_const _) C.loss_cpt.mul_right
      (fun θ => mul_nonneg (C.loss_nn θ) nn) ?step) C.short_total) ?cost
  case cost =>
    unfold err
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right C.loss_total nn).trans_eq (by ring)
  case step =>
    intro G pos
    obtain ⟨α,b,ha,bd,e,h,hi⟩ := C.data _ pos
    have a0 := hδ.trans ha
    refine ⟨b,bd,_,bridge T w G one hu pos.le bd a0.le
      (fun y hy => (h y (subset_closure hy)).2),?_⟩
    let r := (α • q).right G.θ
    have rn : 0 ≤ r := by
      unfold r
      rw [Profile.right_nonneg]
      exact smul_nonneg a0.le one.nonneg
    have rp : r ≤ p := by
      intro z
      change α * q (z * G.θ⁻¹) ≤ p z
      by_cases hz : q (z * G.θ⁻¹) = 0
      · rw [hz,mul_zero]
        exact hp.nonneg _
      rw [one _ hz,mul_one]
      simpa using (h _ (subset_closure hz)).1
    refine (approach T w G hp.nonneg rn rp hU hu b).trans ?_
    refine (mul_le_mul_of_nonneg_left (quote _ _ _ a0 (h x vx).1 (h x vx).2.1 hi)
      (Profile.mu_nonneg rn)).trans_eq ?_
    unfold err r
    rw [e, Profile.mu_right, Profile.mu_smul]
    ring

end Price
end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
