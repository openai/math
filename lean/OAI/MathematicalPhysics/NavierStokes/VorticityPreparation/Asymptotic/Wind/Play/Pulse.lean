module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Request.UniquenessOfFlow
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Assemble
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed
import OAI.Analysis.AsymptoticField.Offset

/-!
# Synthesis yields pulses

The spatial and temporal radii are *different*, and need to be
sharp even when probing both simultaneously. We obtain the joint
test from separate tests by diagonal restriction of a bidisc.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Hyperfinite OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace VorticityPreparation.Asymptotic.Wind.Play

open Set Metric AsymptoticSynthesis
open Real
open Function (uncurry)
open scoped FastCol

variable [Scale]

/-! ## The anisotropic estimate -/

lemma diagonal {f : 𝓡 → 𝓡 → AsymptoticVector3} {r : ℝ}
    (h : ∀ a, ‖a‖ < 1 → WDisc (f a 0) r (f a))
    (g : ∀ b, ‖b‖ < 1 → WDisc (f 0 b) r (fun a => f a b)) :
    WDisc (f 0 0) r (fun z => f z z) := by
  have bnd {a b} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖f a b - f 0 0‖ ≤ r :=
    um_trans ((g b hb).width ha) ((h 0 (by simp)).width hb)
  exact .of_sub (BDisc.diag (g := fun a b => f a b - f 0 0)
    (fun b hb => ((g b hb).disc.sub (.const _)).bdisc fun _ ha => bnd ha hb)
    (fun a ha => ((h a ha).disc.sub (.const _)).bdisc fun _ hb => bnd ha hb)) rfl

lemma of_rate {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : X → Y} {a} (reg : Regular f) {x}
    (h : ∀ y, Rate a f y) {p} (hp : WDisc x (exp (-a)) p) :
    BDisc (fun z => f (p z)) (exp a) := by
  refine hp.bdisc_of_cjet (exp_pos _) (reg.mono (subset_univ _)) ?_
  rw [show closedBall (0 : X) (exp (-a)) = _ from Set.ext fun _ => mem_closedBall_zero_iff]
  exact fun y _ => h y

variable {T a : ℝ}

/-- Lose a second factor in the width to pay for the amplitude. -/
lemma maps_joint {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (reg : Regular (uncurry f))
    (joint : ∀ y, Rate a (fun z : 𝓡 × AsymptoticVector3 => f z.1 z.2 - z.2) y)
    (ha : 0 ≤ a) (ht : T ≤ exp (-(2 * a))) (t x) : Maps T T f t x := by
  intro d hd hd' p q hp hq
  rw [two_mul, neg_add, exp_add] at ht
  have l : exp (-a) ≤ 1 := by simpa
  have s := mul_le_mul_of_nonneg_right ht hd.le
  rw [mul_assoc] at s
  have v := scale_plot (f := fun z => uncurry f z - z.2) (exp_pos _)
    (fun _ g => .of_bdisc (of_rate (reg.sub RegularOn.id.snd) joint g) (by rw [g.center]))
    (ProductBound.le_one l hd.le hd') ((hp.prodMk hq).mono s)
  rw [mul_comm _ d, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at v
  have u := ht.trans (ProductBound.le_one l (exp_pos _).le l)
  simpa [Function.uncurry] using v.add (hq.mono (mul_le_of_le_one_left hd.le u))

/-- Recover the full spatial width in the core by diagonal restriction. -/
lemma maps_core {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (all : ∀ t x, Maps T T f t x)
    (space : ∀ t, MapsSpatial 1 (f t)) (t) {x} (hx : ‖x‖ ≤ 1) :
    Maps T 1 f t x := by
  intro d hd hd' p q hp hq
  rw [← hp.center, ← hq.center]
  apply diagonal (f := fun a b => f (p a) (q b))
  · rintro a -
    rw [hq.center]
    exact (space _).maps zero_lt_one le_rfl hd' hx hq
  · rintro b -
    rw [hp.center]
    exact all _ _ hd hd' hp (.const _ hp.nonneg)

lemma spatial {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {C : ℝ} (reg : Regular (uncurry f))
    (space : ∀ t, ∀ {x}, ‖x‖ ≤ exp 0 → Rate (C * 0) (f t) x)
    (t) : MapsSpatial 1 (f t) := by
  simp only [mul_zero, Rate, neg_zero, exp_zero] at space
  exact ⟨reg.after ((RegularOn.const t).prod .id), fun hx => (space t hx).toOffset⟩

/-! ## One elementary pulse -/

lemma norm_output {m r} (req : Request 0 r m) (rn : ‖r‖ ≤ 1)
    {C h A g} (s : Success C 0 h r A m g) (hh : 0 ≤ h) (t x) :
    max 1 ‖g.f t x‖ = max 1 ‖x‖ := by
  have p : max 1 ‖m.f t x‖ = max 1 ‖x‖ :=
    norm_foot (req.left_inv t).injective
      (fun hx => req.support t (col_lt (clen_nonneg _)
        ((rn.trans_lt hx).trans_eq (norm_clen _).symm))) x
  have e := um_max_eq ((s.radial_sharp t x).trans (show exp (-h) ≤ 1 by simpa))
  rw [← p, max_comm, max_comm 1]
  simpa only [norm_clen] using e

variable {W ε h : ℝ}

lemma good (b : Budget W ε T h) {r A} (rn : ‖r‖ ≤ 1) (a : 0 < A) (w : W < ‖A‖)
    {m g} (req : Request 0 r m) (s : Success cost 0 h r A m g) :
    (justPlay g).Good W ε T 1 univ := by
  have c := mul_nonneg (zero_le_one.trans cost_ge) b.pos.le
  have ht : T ≤ exp (-(2 * (cost * h))) := by simpa only [← mul_assoc] using b.time_le
  have ht' := ht.trans (exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left c one_le_two)))
  have f := maps_joint s.regular_f s.joint_f c ht
  have v := maps_joint s.regular_b s.joint_b c ht
  refine {
    workspace := b.one_le
    error := (exp_pos _).le.trans b.error
    time_pos := b.time_pos
    space_pos := zero_lt_one
    time_le := ht'.trans (by simpa)
    space_le := le_rfl
    ni_f := s.regular_f.ni.mono (subset_univ _)
    ni_b := s.regular_b.ni.mono (subset_univ _)
    ni_cmd := s.regular_cmd.ni
    at' := ?_
  }
  intro t _
  have e := norm_output req rn s b.pos.le t
  have bound {x : AsymptoticVector3} (hx : ‖x‖ ≤ W) : clen x ≤ A :=
    (col_lt a.le ((norm_clen _).trans_lt (hx.trans_lt w))).le
  refine {
    left := s.left_inv t
    right := s.right_inv t
    norm := e
    det := fun _ => s.det _ _
    ode := ?_
    twist := ?_
    on_cmd := ?_
    on_f := maps_core f (spatial s.regular_f (s.space_f le_rfl)) t
    on_b := fun hx => by
      rw [mul_one]
      exact maps_core v (spatial s.regular_b (s.space_b le_rfl)) t hx
    out_f := fun _ => f _ _
    out_b := fun _ => v _ _
  }
  · intro x hx
    have he := bound (shell_le (e _) b.one_le hx)
    change HasDerivAt _ (VJet.ceval (g.cmd t) (g.f t x)) t
    rw [s.wave _ he]
    exact s.ode t x
  · obtain ⟨k, hk, hk'⟩ := s.exterior t
    refine ⟨k, hk, fun x hx hx' => (hk' (col_lt (clen_nonneg _) ?_).le (bound hx')).trans b.error⟩
    rw [norm_clen, norm_mul]
    simpa using rn.trans_lt hx
  · intro p hp
    refine (of_rate s.regular_cmd s.rate_cmd (hp.mono ht')).weaken ?_
    rw [le_inv_comm₀ (exp_pos _) b.time_pos, ← exp_neg]
    exact ht'

variable [Laws]

/-- Reading off a pulse in a given successful synthesis. -/
public lemma pulse (b : Budget W ε T h) {r A} (rn : ‖r‖ ≤ 1) (a : 0 < A) (w : W < ‖A‖)
    {m} (req : Request 0 r m) {g} (s : Success cost 0 h r A m g) :
    (pulsePlay g).Pulse W ε T (m.f 1) where
  good := (good b rn a w req s).inTime _ b.time_pos le_rfl (by simp)
  before {t} ht := by
    have l : -1 + 3 * t ≤ 0 := by linarith only [ht]
    exact Rest.inTime ⟨s.before l, s.quiet (fun p => l.not_gt p.1)⟩
  after {t} ht := by
    have l : 1 ≤ -1 + 3 * t := by linarith only [ht]
    exact Rest.inTime ⟨(s.after l).trans s.endpoint, s.quiet (fun p => l.not_gt p.2)⟩

/-- Pulses for a family of requests, jointly nearly internal. -/
public lemma exists_family {I : Type} {I₀ : ℕ → Type} [Model I I₀]
    {r : 𝓡} {S : Set I} {m : I → Travel}
    (b : Budget W ε T h) (r1 : 1 ≤ r) (rn : ‖r‖ ≤ 1) (ks : KSet S)
    (req : ∀ i ∈ S, Request 0 r (m i))
    (ni : NearlyInternalOn (fun p : I × 𝓡 × AsymptoticVector3 => (m p.1).v p.2.1 p.2.2) (S ×ˢ univ)) :
    ∃ P : I → Play, Play.Family P (S ×ˢ univ) ∧ ∀ i ∈ S, (P i).Pulse W ε T ((m i).f 1) := by
  let A := cpowN h
  have w := b.workspace.trans_eq (norm_cpowN h).symm
  have a := cpowN_pos h
  have rw := (col_lt a.le ((rn.trans b.one_le).trans_lt w)).le
  have f : AsymptoticSynthesis.Family 0 h r A S m :=
    ⟨le_rfl, b.pos.le, r1, rw, by simpa, (norm_cpowN _).le, .inl ks, req, ni⟩
  obtain ⟨g, s⟩ := synthesize f
  refine ⟨fun i => pulsePlay (g i), family_inTime ?_ (.const _) (.const _),
    fun i hi => pulse b rn a w (req i hi) (s.success i hi)⟩
  let D := ((S ×ˢ (univ : Set 𝓡)) ×ˢ (univ : Set AsymptoticVector3))
  have v := show NearlyInternalOn id D from NearlyInternalOn.id
  have u := v.fst.fst.prod (v.fst.snd.prod v.snd)
  exact ⟨s.ni_f.comp u (fun _ h => ⟨h.1.1, trivial⟩),
    s.ni_b.comp u (fun _ h => ⟨h.1.1, trivial⟩), s.ni_cmd⟩

public lemma exists_pulse {r : 𝓡} {m} (b : Budget W ε T h) (r1 : 1 ≤ r) (rn : ‖r‖ ≤ 1)
    (req : Request 0 r m) :
    ∃ p : Play, p.Pulse W ε T (m.f 1) := by
  obtain ⟨_, -, hp⟩ := exists_family (m := fun _ : Hyper ℕ => m) b r1 rn Hyper.kSet_univ
    (fun _ _ => req) (req.regular_v.ni.after NearlyInternalOn.id.snd)
  exact ⟨_, hp 0 trivial⟩

end VorticityPreparation.Asymptotic.Wind.Play

end OAI.MathematicalPhysics.NavierStokes
