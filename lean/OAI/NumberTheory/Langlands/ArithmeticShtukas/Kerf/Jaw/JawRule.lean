module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Jaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Negative
import OAI.NumberTheory.Langlands.RankBand

/-!
# Guarding a jaw

Criteria in terms of station seam and lease washings.
Authority of a recipe over the open strait suffices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {A : I → Cloud} [∀ i, QLinear (A i).C] {U : UFrame I} {M : Type}

namespace Jaw

variable (j : Jaw K S A U M)

variable [GeneralizedBooleanAlgebra M]

/-- Seam activation over one strait. -/
structure Latch : Prop extends j.Cash where
  sound : j.σ.Sound
  axis : j.center ∈ j.t.fy.cone.tube
  validity : ∃ (p : (j.x.years W₁).Buttons) (s : ℕ → ℕ), ∀ w, (j.h w).ValidAt p s
  funded : ∃ fee, ∀ w, (j.recipe w).Good (j.m.station U j.t.face) j.σ.Wide fee
  cross {h k : Win} (e : h ≤ k) :
    Cross (j.x.regular U e) j.m j.t.face j.σ.Wide (j.recipe k) (j.recipe h)

abbrev Tape.stock {j : Jaw K S A U M} (e : j.Tape)
    (p : ∀ w, e.Pull w) : e.d.Stock := fun w => (p w).reel

variable {j}

-- Same argument as Freight.graft, avoiding Freight.Sounding import.
omit [Serre.Available] [Wires.ExtensionKit] in
private lemma graft {t : Stereo.Twin} (g : t.Good) : t.fx.Graft t.fy t.face :=
  ⟨by rw [g.left, g.right]; simpa using g.ne, rfl⟩

omit [Serre.Available] [Wires.ExtensionKit] in
private lemma threshold {t : Stereo.Twin} {σ : Tide.Strait t} {x : Qty}
    (h : σ.Sound) (u : Open σ.left x) :
    ∃ b : ℚ, ∀ y : Qty, t.fy.White y → (∀ i ∈ t.fy, b ≤ y i) →
      Open σ.right y ∧ σ.Wide (x + y) := by
  obtain ⟨b,hb⟩ := exists_rat_gt σ.bound
  refine ⟨b,?_⟩
  intro y v p
  have bp : 0 < b := Rat.cast_pos.mp (h.nonneg.trans_lt hb)
  have gt := hb.trans_le (Rat.cast_le.mpr (p _ h.right))
  refine ⟨⟨⟨v,gt⟩,fun i hi => bp.trans_le (p i hi)⟩,
    (graft h.good).white_add u.1.1 v,
    u.1.2.trans_le (Rat.cast_le.mpr ?_),gt.trans_le (Rat.cast_le.mpr ?_)⟩
  · exact le_add_of_nonneg_right (v.nonneg _)
  · exact le_add_of_nonneg_left (u.1.1.nonneg _)

lemma Latch.press (h : j.Latch) (c : j.Clearance) (e : j.Tape)
    (p : ∀ w, e.Pull w) : e.d.Press (e.stock p) where
  ready := by
    obtain ⟨bt,s,hv⟩ := h.validity
    obtain ⟨fee,hf⟩ := h.funded
    exact ⟨bt,s,_,_,_,hv,graft h.sound.good,e.hot.1.1,
      fun _ => threshold h.sound e.hot,hf,h.cross⟩
  axis := h.axis
  slim w a :=
    Cuts.Icc.widen (P := (j.price w).toCuts)
      (c.slim w _ (e.d.loaded a).1.2 e.width) (by norm_num) (by norm_num)
  slender w :=
    Cuts.Icc.widen (P := (j.price w).toCuts)
      (p w).slender (by norm_num) (by norm_num)
  charge := h.charge
  transfer := h.transfer

structure Polish (j : Jaw K S A U M) (a : j.R.thread U) : Prop where
  pos (e : j.Tape) (p : ∀ w, e.Pull w) :
    Washed (fun w => (e.stock p w).badge a)
  neg (e : j.Tape) (p : ∀ w, e.Pull w) :
    Washed (fun w => ((e.stock p w).neg).badge a)

variable [Brew]

lemma Latch.guard (h : j.Latch) (go : BrakeLaw)
    (cash : ∀ b : ℝ, ∃ a, b ≤ (U.brew A).W.rank a ∧ (j.Clearance → j.Polish a)) :
    j.Guard := by
  classical
  intro b
  obtain ⟨a,u,k⟩ := cash b
  refine ⟨a,u,?_⟩
  intro c e avail w q
  let p : ∀ w, e.Pull w := Function.update (fun t => (avail t).some) w q
  have eq : q = p w := (Function.update_self ..).symm
  rw [eq]
  exact Spindle.run_both go (e.stock p) (h.press c e p) a ((k c).pos e p) ((k c).neg e p) w

end Jaw
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
