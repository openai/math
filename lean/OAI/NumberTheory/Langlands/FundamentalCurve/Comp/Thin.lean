module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Warp.Drop
import Mathlib.Tactic.Linarith

/-! Thin-grid generation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter
variable {C : Ac} [Abel C] {X : C}
variable {σ : Type*} {b : BaseGeo X}
namespace Reel

variable (r : Reel b σ)

def single : Warp b σ Unit where
  pair _ := r
  across := fun _ _ h => (h (Subsingleton.elim ..)).elim

variable [Measured C] [LengthComplete C]

lemma single_box (u s) : r.single.box u s = r.rect u (s ()) := by
  simp only [Warp.box,cell,iInf_unique]
  rfl

lemma single_cone (e) : r.single.cone e = r.diag e := by
  refine le_antisymm (r.single.cone_le ?_) (r.diag_le ?_)
  · intro u hu s h
    rw [single_box]
    exact r.rect_diag hu (by simpa using h)
  · intro u hu s h
    rw [← r.single_box u (fun _ => s)]
    exact r.single.box_cone hu (by simpa using h)

/-- Any grid of stations generating at cost shift `a`. -/
def Grid (G : Set σ) (a : ℝ) :=
  ∀ e U, (∀ u, 0 ≤ u → ∀ s : Stamp σ, s.p ∈ G →
    u + s.cost b.L < e + a → r.rect u s ≤ U) → r.diag e ≤ U

/-- Inductively reduce to stamps of small vertical depth.

The grid hypothesis need only be supplied for the particular target U.
At low thresholds this may be automatic (already known to contain
the diagonal). -/
lemma thin_of (sp : r.Spreads) (h : r.Homogeneous) {G : Set σ} {a : ℝ} {U}
    (hg : ∀ e, (∀ u, 0 ≤ u → ∀ s : Stamp σ, s.p ∈ G →
      u + s.cost b.L < e + a → r.rect u s ≤ U) → r.diag e ≤ U)
    {d} (hd : a < b.L * d)
    (e) (take : ∀ u, 0 ≤ u → ∀ s : Stamp σ,
      s.p ∈ G → s.y ≤ d → u + s.z < e + a → r.rect u s ≤ U) :
    r.diag e ≤ U := by
  let m := b.L * d - a
  obtain ⟨n,hn⟩ := exists_nat_gt (e/m)
  have hp : 0 < m := sub_pos.mpr hd
  rw [div_lt_iff₀ hp] at hn
  induction n generalizing e with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    simp [r.diag_bot hn.le]
  | succ n ih =>
    have prev : r.single.cone (e-m) ≤ U := by
      rw [single_cone]
      apply ih
      · intro u hu s k l hs
        exact take u hu s k l (by linarith only [hs,hp])
      rw [Nat.cast_succ] at hn; linarith only [hn]
    refine hg _ (fun u hu s k l => ?_)
    rw [← r.single_box u (fun _ => s)]
    refine r.single.drop _ (fun _ => sp) (fun _ => h) prev (r:=b.L*(s.y-d)) hu ?_ ?_
    · simp only [Fintype.sum_unique]
      unfold Stamp.cost at l
      dsimp only [m]
      linarith only [l]
    · intro f _ hf
      rw [single_box]
      refine take _ hu _ k ?_ l
      change f () ≤ d
      simpa only [Fintype.sum_unique,mul_le_mul_iff_right₀ b.pos, sub_le_sub_iff_left] using hf

lemma thin (sp : r.Spreads) (h : r.Homogeneous) {G a} (hg : r.Grid G a)
    {d} (hd : a < b.L * d)
    (e U) (take : ∀ u, 0 ≤ u → ∀ s : Stamp σ,
      s.p ∈ G → s.y ≤ d → u + s.z < e + a → r.rect u s ≤ U) :
    r.diag e ≤ U := by
  exact r.thin_of sp h (fun e => hg e U) hd e take

end Reel

variable [Measured C] [LengthComplete C] {ι : Type*} [Fintype ι]

/-- Upper replacement (thin grid). -/
lemma Warp.thin (w : Warp b σ ι) (sp : ∀ i, (w.pair i).Spreads)
    (h : ∀ i, (w.pair i).Homogeneous)
    {G : ι → Set σ} {a : ι → ℝ} (hg : ∀ i, (w.pair i).Grid (G i) (a i))
    {d : ι → ℝ} (hd : ∀ i, a i < b.L * d i)
    {e U} (take : ∀ u, 0 ≤ u → ∀ s : ι → Stamp σ,
      (∀ i, (s i).p ∈ G i) → (∀ i, (s i).y ≤ d i) →
      u + ∑ i, (s i).z < e + ∑ i, a i → w.box u s ≤ U) :
    w.cone e ≤ U := by
  refine w.replace (fun i s => s.p ∈ G i ∧ s.y ≤ d i) (fun i s => s.z - a i) ?_ ?_
  · intro i t V k
    refine (w.pair i).thin (sp i) (h i) (hg i) (hd i) t V ?_
    intro u hu s p y l
    apply k u hu s ⟨p,y⟩
    rwa [←add_sub_assoc,sub_lt_iff_lt_add]
  · intro u hu s k l
    apply take u hu s (fun i => (k i).1) (fun i => (k i).2)
    rwa [Finset.sum_sub_distrib,←add_sub_assoc,sub_lt_iff_lt_add] at l

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
