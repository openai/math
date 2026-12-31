module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Pantry
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure

/-! # Stock for recognition at constant depth

The peel requires sharp velocity oscillation prices per slot, and
deformation costs. Here we express what's needed from the leaf motion
as *angle differences* and bulk prices on position and velocity
(`Rings`). We ask for these prices on temporal rays, not just
pointwise. We gain the other estimates for free:

* Velocity oscillation costs, including analyticity, follow on taking
  slot averages.
* Deformation cost follows by summing fast parts.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField MovingDomain SymbolAlgebra DifferentialLayer
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {w : World I} {l : Pantry w}

namespace Pantry

/-- Simplest setting: no stars, no constraints, zero weights. -/
structure Dry (l : Pantry w) : Prop where
  ok : l.OK
  r : ∀ t ∈ w.U, l.r t = 0
  q : l.q0 = 0
  blank : l.stars = ∅
  all : ∀ a, l.tame a

/-- At constant depth. -/
abbrev raw (l : Pantry w) := l.stock.test 0 0

namespace Dry

variable (h : l.Dry)
include h

lemma ledger : l.ledger.OK := h.ok.epoch.ok

lemma mem {p} : p ∈ l.ledger.dom ↔ p ∈ w.S := by rw [h.ok.dom]

lemma price {t a b c} (ht : t ∈ w.U) : l.price a b c t = Real.exp c := by
  simp [Pantry.price, weight, Pantry.q, h.q, h.r t ht]

variable [PantryAPI]

lemma test {a b f c} : (l.stock.test a b).B f c ↔
    MovingDomain.LineExtensionBound l.ledger (fun p => f (w.here p)) (Real.exp c) := by
  rw [h.ok.kit.test]
  refine ⟨fun hf => .of_patches h.ledger (Real.exp_pos _).le hf.filed.ni fun p hp => ?_,
    fun hf => ⟨⟨h.all _, by rw [h.blank]; simp, hf.filed⟩, fun t ht => ?_⟩⟩
  · have ht := (h.mem.mp hp).1
    exact ((h.price ht) ▸ hf.day _ ht : LineExtensionBound _ _ (Real.exp c)).restrict
      (l.ledger.patch_day p)
  · rw [h.price ht]
    exact hf.day t

omit h [Scale] [PantryAPI] in
private lemma stock_ext {A : Type} [AddCommGroup A] {s t : LayerSplice.Stock A}
    (he : ∀ a b f c, (s.test a b).B f c ↔ (t.test a b).B f c) : s = t := by
  have aux (x y : Gauge A) : x.B = y.B → x = y := by cases x; cases y; simp
  have eq : s.test = t.test := funext fun a => funext fun b =>
    aux _ _ (funext fun f => funext fun c => propext (he a b f c))
  cases s; cases t; congr

lemma flat : l.stock = LayerSplice.Stock.flat l.raw :=
  stock_ext fun _ _ _ _ => h.test.trans h.test.symm

lemma testV {f c} : l.raw.vec.B f c ↔
    MovingDomain.LineExtensionBound l.ledger (fun p => A.vec (w.here p) f) (Real.exp c) :=
  ⟨fun hf => .pi (Real.exp_pos _).le fun i => h.test.mp (hf i),
    fun hf i => h.test.mpr (hf.apply i)⟩

end Dry
end Pantry

variable {J : ℕ} {s : Score w J}

namespace Score

open Set

/-- Price for taking off the average, along one (time) ray. -/
lemma ray_osc (hw : w.OK) (i) {f : w.Sym}
    {t d : 𝓡} {x : AsymptoticVector3} {θ : I → 𝓡} {c : ℝ}
    (hm : ∀ z ∈ MovingDomain.slit, (t + z * d, x, θ) ∈ w.S)
    (price : ∀ φ : I → 𝓡, (∀ k, s.slot k < i → φ k = θ k) →
      Fare (fun z => f (w.here (t + z * d, x, θ)) - f (w.here (t + z * d, x, φ))) c) :
    Fare (fun z => (s.cell i).osc f (w.here (t + z * d, x, θ))) c := by
  let b z := f (w.here (t + z * d, x, θ))
  let P (g : w.Sym) := ∀ φ : I → 𝓡, (∀ k, s.slot k < i → φ k = θ k) →
    Fare (fun z => b z - g (w.here (t + z * d, x, φ))) c
  refine avg_induction (P := P) (s := s) (i := i) ?_ price θ (fun _ _ => rfl)
  intro k hk g hg φ hφ
  let a z : Pt I := (t + z * d, x, φ)
  let G z (r : 𝓡) := g (w.here (a z + r • ea k))
  have hb : NearlyInternalOn b MovingDomain.slit := (hw.reg f).ni.comp
    (((NearlyInternalOn.const _).add (NearlyInternalOn.id.mul (.const _))).prod (.const _))
      (fun _ hz => hm _ hz)
  have mem φ' : ∀ z ∈ MovingDomain.slit, (t + z * d, x, φ') ∈ w.S :=
    fun z hz => ⟨(hm _ hz).1, (hm _ hz).2.1, trivial⟩
  have add (z r : 𝓡) : a z + r • ea k = (t + z * d, x, φ + r • (Pi.single k 1 : I → 𝓡)) := by
    simp [a, ea]
  have gn : NearlyInternalOn (fun p => G p.1 p.2) (MovingDomain.slit ×ˢ uIcc 0 1) :=
    (hw.reg g).ni.comp
      ((((NearlyInternalOn.const _).add (NearlyInternalOn.id.fst.mul (.const _))).prod (.const _)).add
        (NearlyInternalOn.id.snd.smul (.const _)))
      (fun ⟨z, r⟩ hp => (add z r) ▸ mem _ z hp.1)
  have ray (r) : Fare (fun z => b z - G z r) c := by
    simp_rw [G, add]
    apply hg
    intro j hj
    have ne : j ≠ k := by rintro rfl; exact hj.ne hk
    simp [ne, hφ _ hj]
  have fare : Fare (fun z => intervalIntegral 0 1 (fun r => b z - G z r)) c :=
    LineExtensionBound.avg
      ((hb.comp NearlyInternalOn.id.fst (fun _ h => h.1)).sub gn) (fun _ _ => ray _)
  apply fare.congr
  intro z hz
  have hg' : NearlyInternalOn (G z) (uIcc 0 1) :=
    gn.comp (f := (z, ·)) ((NearlyInternalOn.const _).prod NearlyInternalOn.id) (fun _ hr => ⟨hz, hr⟩)
  dsimp only
  rw [hw.avg k g (mem _ z hz),
    intervalIntegral_sub (.const _) hg',
    intervalIntegral_const, sub_zero, one_smul]

/-- Off the core. -/
lemma seal_osc (hw : w.OK) (i) {f : w.Sym}
    (blind : ∀ t x θ φ, (t, x, θ) ∈ w.S → x ∉ s.core →
      f (w.here (t, x, φ)) = f (w.here (t, x, θ))) :
    s.Seal ((s.cell i).osc f) := by
  intro p hp hx
  refine sub_eq_zero.mpr (avg_local hw i (O := s.coreᶜ) ?_ p hp hx).symm
  rintro ⟨t, x, θ⟩ hm hO k _ r
  simpa [ea] using blind t x θ (θ + r • Pi.single k 1) hm hO

end Score

lemma Pantry.OK.avg_slot [PantryAPI] (h : l.OK) (i) {f r} (hf : l.raw.B f r) :
    l.raw.B ((s.cell i).avg f) r :=
  Score.avg_induction (P := (l.raw.B · r))
    (fun k _ _ hg => (h.kit.avg _ _ k hg).mono (by rw [add_zero])) hf

namespace Pantry.Dry

lemma stays (h : l.Dry) {t x θ d} (hp : (t, x, θ) ∈ w.S)
    (hd : d ∈ l.ledger.clock.width t) :
    ∀ z ∈ MovingDomain.slit, (t + z * d, x, θ) ∈ w.S := by
  intro z hz
  simpa using h.mem.mp ((h.ledger.time_ray (h.mem.mpr hp) hd).stays z hz)

/-- Gauge price for one slot's oscillation via temporal prices on pairs
of angles agreeing up to that slot. -/
lemma osc [PantryAPI] (h : l.Dry) (i)
    {f : w.Sym} {r c} (budget : l.raw.B f r)
    (price : ∀ t x θ, (t, x, θ) ∈ w.S → ∀ d ∈ l.ledger.clock.width t,
      ∀ φ : I → 𝓡, (∀ k, s.slot k < i → φ k = θ k) →
      Fare (fun z => f (w.here (t + z * d, x, θ)) - f (w.here (t + z * d, x, φ))) (Real.exp c)) :
    l.raw.B ((s.cell i).osc f) c := by
  have coarse : l.raw.B ((s.cell i).osc f) r :=
    budget.sub (h.ok.avg_slot _ budget)
  refine h.test.mpr ((h.test.mp coarse).filed.improve h.ledger (Real.exp_pos _).le ?_)
  rintro ⟨t, x, θ⟩ hp d hd
  exact Score.ray_osc h.ok.world i (h.stays (h.mem.mp hp) hd) (price _ _ _ (h.mem.mp hp) _ hd)

end Pantry.Dry

namespace Score

/-- With velocity-sized oscillations through each slot, we can price the
full frame by summing slot-fast parts. -/
lemma OK.full_of_osc [PantryAPI] (hs : s.OK) (depth : s.d0 = 1)
    (pantry : l.OK) {p g} (cell : ∀ i, CellLaw l.stock (s.cell i) p g)
    (j) (dx : ‖w.dx j‖ ≤ Real.exp p)
    {f r} (budget : l.raw.B f r)
    (osc : ∀ i, l.raw.B ((s.cell i).osc ((s.ell i.castSucc)⁻¹ • f)) r) :
    l.raw.B (s.full j f) (r + p) := by
  have cheap (i) (b) (hb : l.raw.B b r) : l.raw.B (s.fast i j b) (r + p) := by
    have law := cell i
    have gap := (law.gap_cost _ _ j hb).mono
      (s := r + p) (by linarith only [law.nn, law.pos])
    simpa only [sub_sub_cancel] using! (law.d_cost _ _ j hb).sub gap
  have diag : s.diag j = 1 := by simp [Score.diag, depth]
  rw [full_phase, diag, one_smul, ← (s.early_last f).through]
  suffices ∀ n, l.raw.B ((s.through n).d j f) (r + p) from this _
  intro n
  induction n using Fin.induction with
  | zero =>
      rw [Score.through, Phase.mask_d]
      simpa using pantry.kit.dx _ _ j dx budget
  | succ i ih =>
      have fee := cheap i _ (osc i)
      rw [Cell.osc, map_sub, fast_slow (s.slow_avg ..), sub_zero,
        (hs.curved_fast _ _).real] at fee
      have e := congrArg ((s.ell i.castSucc)⁻¹ • ·) (s.partials_sub_fast_through i j f)
      simp only [partials_through, diag, mul_one, smul_sub,
        inv_smul_smul₀ (hs.ell _).ne'] at e
      rw [sub_eq_iff_eq_add.mp e]
      exact ih.add fee

/-- Price certificate for a leaf vector field at depth one (position or
velocity). Through temporal arcs also on the angular oscillations. -/
structure Rings (s : Score w J) (l : Pantry w) (u : Pt I → AsymptoticVector3) (r : ℝ) : Prop where
  cost : MovingDomain.LineExtensionBound l.ledger u (Real.exp r)
  oscillation (i) : ∀ t x θ, (t, x, θ) ∈ w.S → ∀ d ∈ l.ledger.clock.width t,
    ∀ φ : I → 𝓡, (∀ k, s.slot k < i → φ k = θ k) →
    Fare (fun z => u (t + z * d, x, θ) - u (t + z * d, x, φ))
      (Real.exp r * ‖s.ell i.castSucc‖)
  blind : ∀ t x θ φ, (t, x, θ) ∈ w.S → x ∉ s.core → u (t, x, φ) = u (t, x, θ)

namespace Rings

variable {u : Pt I → AsymptoticVector3} {r : ℝ} (hu : s.Rings l u r)
variable {b : Vec w.Sym} (he : ∀ p ∈ w.S, A.vec (w.here p) b = u p)
include hu he

lemma core (hw : w.OK) (i) :
    VPred s.stack.core ((s.cell i).osc ∘ (s.stack.ei i.castSucc • b)) := by
  intro j
  change s.Seal ((s.cell i).osc ((s.ell i.castSucc)⁻¹ • b j))
  apply seal_osc hw
  intro t x θ φ hm hx
  rw [A.smul_apply, A.smul_apply, ← A.vec_apply, ← A.vec_apply _ b j,
    he _ hm, he (_, _, φ) ⟨hm.1, hm.2.1, trivial⟩, hu.blind _ _ _ _ hm hx]

variable [PantryAPI]

lemma fee (h : l.Dry) : l.raw.vec.B b r :=
  h.testV.mpr (hu.cost.congr fun _ hp => he _ (h.mem.mp hp))

lemma osc (h : l.Dry) (hs : s.OK) (i) :
    l.raw.vec.B ((s.cell i).osc ∘ (s.stack.ei i.castSucc • b)) r := by
  intro j
  change l.raw.B ((s.cell i).osc ((s.ell i.castSucc)⁻¹ • b j)) _
  have pos := norm_pos_iff.mpr (hs.ell i.castSucc).ne'
  refine h.osc i (h.ok.kit.stockOK.smul
    (Real.exp_log (by rw [norm_inv]; exact inv_pos.mpr pos)).symm.le
    (hu.fee he h j)) ?_
  intro t x θ hm d hd φ hφ
  have p := (hu.oscillation i t x θ hm d hd φ hφ).apply j
  refine (((LineExtensionBound.const _ (s.ell i.castSucc)⁻¹).smul p).mono (by
    rw [norm_inv, mul_comm (Real.exp r), inv_mul_cancel_left₀ pos.ne'])).congr ?_
  intro z hz
  have hm' := h.stays hm hd z hz
  dsimp only [smul_eq_mul, Pi.sub_apply]
  rw [A.smul_apply, A.smul_apply, ← A.vec_apply, ← A.vec_apply _ b j,
    he _ hm', he (_, _, φ) ⟨hm'.1, hm'.2.1, trivial⟩, mul_sub]

lemma frame (h : l.Dry) (hs : s.OK) (depth : s.d0 = 1)
    {p g} (cell : ∀ i, CellLaw l.stock (s.cell i) p g)
    (dx : ∀ j, ‖w.dx j‖ ≤ Real.exp p) :
    l.raw.mat3.B (jacobian s.stack.dx b) (r + p) :=
  fun j k => hs.full_of_osc depth h.ok cell k (dx _) (hu.fee he h j)
    (fun i => hu.osc he h hs i j)

end Rings

end Score

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
