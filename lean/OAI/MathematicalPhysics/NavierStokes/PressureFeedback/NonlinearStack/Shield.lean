module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Shield.CupMask
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.Analysis.AsymptoticField.MovingDomain.KernelBoundsOnDiscs
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
import OAI.Analysis.AsymptoticField.VectorOps

/-!
# Short lines behind a shield
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Set
open scoped FastCol Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

open MovingDomain
open Real (exp)
namespace Shield
variable {y : 𝓡 → AsymptoticVector3} {a b c : ℝ}

theorem RayBound.project (h : RayBound y c) (hc : 1 ≤ c) :
    Fare (fun t => Stroke.projector (y t)) c := by
  obtain ⟨a, b, yf, inv, le⟩ := h
  apply ((LineExtensionBound.const MovingDomain.solo (1 : AsymptoticMatrix3)).sub
    (inv.smul (yf.vecMulVec yf))).mono
  exact max_le (by simpa) (by rw [mul_comm b, ← pow_two]; exact le)

/-- Restrict to a strict subdisc when a radial square root and
its inverse are admissible there. Here it suffices to know that
some real point in the interior already attains the maximum size in
the interior: then the center does too, giving a sharp BDisc bound. -/
theorem circle (h : Fare y a) {z r : 𝓡} (hz : ‖z‖ < 1)
    (attains : ∀ t : 𝓡, ‖t‖ < 1 → ‖y t‖ ≤ ‖y z‖) (hr : ‖r‖ < 1) :
    RayBound (fun t => y (r * t)) 1 := by
  have d : BDisc y ‖y z‖ := { h.bdisc with norm_le := attains _ }
  have u := IsUltrametricDist.norm_add_le_max (y z - y 0) (y 0)
  have eq : ‖y z‖ = ‖y 0‖ := by
    apply le_antisymm _ (d.norm_le (by simp))
    by_contra! hn
    have diff := d.norm_sub_le hz (y := 0) (by simp)
    rw [sub_zero] at diff
    rw [sub_add_cancel] at u
    exact (max_lt (diff.trans_lt (mul_lt_of_lt_one_left
      ((norm_nonneg _).trans_lt hn) hz)) hn).not_ge u

  rw [eq] at d
  refine ⟨_, _, BDisc.fare d hr, (Keel.of_bdisc d hr).dot_inv, ?_⟩
  rw [mul_zero]
  by_cases e : ‖y 0‖ ^ 2 = 0
  · simp [e]
  · exact (mul_inv_cancel₀ e).le

end Shield


/-!
## Making a masked projector
-/

namespace Shield

variable {l : Pantry w} {c : ℝ} {χ : w.Sym} {K : Vec w.Sym}
variable (hl : l.OK) (h : Guards χ K l c)
include hl h

/-- NI by regularization using a buffer masked inverse square. -/
theorem ni : NearlyInternalOn (value χ K) w.S := by
  obtain ⟨ψ, in_mem, sound⟩ := h.buffer
  have r : RegularOn (atPt K) w.S := hl.world.reg_vec _
  have d := (r.dot r).add (((RegularOn.const 1).sub (hl.world.reg ψ)).pow 2)
  have u := d.inv fun p hp => by
    by_cases e : ψ (w.here p) = 1
    · simpa [e] using (asymptoticVector_dot_self_pos (sound p hp e)).ne'
    · exact (add_pos_of_nonneg_of_pos (asymptoticVector_dot_self_nonneg _)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm e)))).ne'
  apply ((hl.world.reg χ).smul ((RegularOn.const 1).sub
    (u.smul (r.vecMulVec r)))).ni.congr
  intro p hp
  by_cases e : χ (w.here p) = 0
  · simp [value, e]
  · simp [in_mem p hp e, value, Stroke.projector]

omit hl h in
theorem pref {s : Score w J} {n} (hs : s.OK)
    (ev : ∀ p ∈ w.S, A.mat (w.here p) (project χ K) = value χ K p)
    (m : s.stack.pref n χ) (v : VPred (s.stack.pref n) K) :
    MPred (s.stack.pref n) (project χ K) := by
  intro i j
  have e {p q} (hp : p ∈ w.S) (hq : q ∈ w.S)
      (he : ∀ f, s.stack.pref n f → f (w.here p) = f (w.here q)) :
      project χ K i j (w.here p) = project χ K i j (w.here q) := by
    have y : atPt K p = atPt K q := funext fun k => he _ (v k)
    change A.mat (w.here p) (project χ K) i j = A.mat (w.here q) (project χ K) i j
    rw [ev p hp, ev q hq, value, value, he _ m, y]
  constructor
  · intro k hk
    refine hs.world.indep_iff.mpr fun p hp t => e ?_ hp fun f hf =>
      hs.world.indep_iff.mp (hf.1 k hk) p hp t
    simpa [ea] using hp
  · intro p hp k a g
    exact e ⟨hp.1, hp.2.1, trivial⟩ hp fun f hf => hf.2 p hp k a g

theorem space {p : Pt I} (hp : p ∈ l.ledger.dom)
    {v} (hv : v ∈ (Ledger.pet l.ledger) p.1) {y} (hy : y ∈ MovingDomain.slit)
    (mem : (p.1, p.2 + y • v) ∈ w.S) (hm : χ (w.here (p.1, p.2 + y • v)) ≠ 0)
    {a} (hf : ∀ x ∈ (Ledger.pet l.ledger) p.1, Fare (fun t => atPt K (p.1, p.2 + t • x)) a) :
    RayBound (fun t => atPt K (p.1, p.2 + t • v)) 1 := by
  have cap := hl.epoch.ok.linear (hl.epoch.ok.time hp)
  obtain ⟨d, hd, dv⟩ := MovingDomain.cap_dilates cap v hv
  have ne := norm_pos_iff.mp (zero_lt_one.trans hd)
  have u : ‖d⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hd
  have z : ‖d⁻¹ * y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (MovingDomain.norm_le_of_slit hy)).trans_lt u
  have eq (t : 𝓡) : (d⁻¹ * t) • d • v = t • v := by
    rw [mul_comm, mul_smul, inv_smul_smul₀ ne]
  suffices ∀ t : 𝓡, ‖t‖ < 1 →
      ‖atPt K (p.1, p.2 + t • d • v)‖ ≤ ‖atPt K (p.1, p.2 + (d⁻¹ * y) • d • v)‖ by
    simpa only [eq] using circle (hf _ dv) z this u
  intro t ht
  have sub : t - d⁻¹ * y ∈ MovingDomain.slit := by
    rw [sub_eq_add_neg]
    exact MovingDomain.slit_add_small (MovingDomain.slit_of_norm_lt ht) (by rwa [norm_neg])
  have b := h.space _ mem hm _ (MovingDomain.cap_move cap dv sub)
  rw [sub_smul, eq, add_assoc, add_sub_cancel] at b
  rwa [eq]

omit hl h in
theorem mask_fare {q : 𝓡 → Pt I}
    (hf : Fare (fun t => χ (w.here (q t))) 1)
    (wide : ∀ y ∈ MovingDomain.slit, χ (w.here (q y)) ≠ 0 →
      Fare (fun t => Stroke.projector (atPt K (q t))) (exp c)) :
    Fare (fun t => value χ K (q t)) (exp c) := by
  by_cases e : ∃ y ∈ MovingDomain.slit, χ (w.here (q y)) ≠ 0
  · obtain ⟨y, hy, ne⟩ := e
    exact (hf.smul (wide y hy ne)).mono (one_mul _).le
  · push Not at e
    exact ((LineExtensionBound.zero _).mono (Real.exp_nonneg _)).congr fun t ht => by
      simp [value, e t ht]

omit hl h in
theorem value_apply (p : Pt I) (i j) :
    value χ K p i j = χ (w.here p) * (1 : AsymptoticMatrix3) i j -
      mu χ K p * (atPt K p i * atPt K p j) := by
  simp [value, Stroke.projector, mu, mul_sub, mul_assoc, Matrix.vecMulVec]

variable [PantryAPI]

theorem loan : MovingDomain.LineExtensionBound l.ledger (value χ K) (exp c) := by
  have ok := hl.epoch.ok
  have dom : l.ledger.dom ⊆ w.S := hl.dom.le
  have m : MovingDomain.LineExtensionBound l.ledger (fun p => χ (w.here p)) 1 := by
    have mask := hl.kit.test.mp h.mask
    refine LineExtensionBound.of_patches ok zero_le_one mask.filed.loan.ni fun p hp => ?_
    simpa [Pantry.price, Pantry.weight] using
      (mask.day p.1 (dom hp).1).restrict (l.ledger.patch_day p)
  have one := Real.one_le_exp h.nn
  refine LineExtensionBound.of_both ok (Real.exp_nonneg _)
    (by rw [hl.dom]; exact ni hl h) ?_ ?_
  · intro p hp v hv
    refine mask_fare (m.time_fare ok hp hv) ?_
    intro y hy ne
    have mem : (p.1 + y * v, p.2) ∈ l.ledger.dom := by
      rcases p with ⟨_, _⟩
      simpa [Ledger.sheet] using (ok.time_ray hp hv).stays y hy
    rw [← h.fixed, hl.world.initial _ (dom mem)] at ne
    refine (h.time p (dom hp) ?_ v hv).project one
    rw [← h.fixed, hl.world.initial _ (dom hp)]
    exact ne
  · intro p hp v hv
    have f : MovingDomain.HasLineExtensionBound l.ledger (atPt K) :=
      (LineExtensionBound.pi_jetMax fun i => (h.ready i).filed.loan).filed
    obtain ⟨a, f⟩ := f
    refine mask_fare (m.space_fare ok hp hv) ?_
    intro y hy ne
    have vm := MovingDomain.cap_move (ok.linear (ok.time hp)) hv hy
    exact ((space hl h hp hv hy (dom (ok.add_mem hp vm)) ne
      (fun _ vx => f.space_fare ok hp vx)).project le_rfl).mono one

public theorem result : Result χ K l c := by
  have loops : w.Loops (value χ K) := by
    intro k p hp
    unfold value atPt
    exact congrArg₂ (· • ·) (hl.world.loops χ k p hp)
      (congrArg Stroke.projector (hl.world.loops_vec K k p hp))
  have f := loan hl h
  have ev : ∀ p ∈ w.S, A.mat (w.here p) (project χ K) = value χ K p :=
    fun _ => hl.world.writeM_apply (hl.kit.nice f.filed loops)
  refine ⟨ev, fun hs => pref hs ev, ?_⟩
  intro tame i j
  have e : EqOn (fun p => project χ K i j (w.here p)) (fun p => value χ K p i j) l.ledger.dom :=
    fun _ hp => Matrix.ext_iff.mpr (ev _ (hl.dom.le hp)) i j
  have g := (f.entry i j).congr e
  refine hl.kit.test.mpr ⟨⟨tame i j, ?_, g.filed⟩, ?_⟩
  · intro s hs
    have m := (hl.kit.test.mp h.mask).lit _ hs
    have kv (k) : Lit s (fun p => atPt K p k) := (h.ready k).lit _ hs
    exact ((m.mul (.const _)).sub ((h.lit _ hs).mul ((kv i).mul (kv j)))).congr
      (hl.epoch.stable hs) fun _ hp => (e ((hl.epoch.fit hs).sub hp)).trans (value_apply ..)
  · intro t _
    simpa [Pantry.price, Pantry.weight] using g.day t

end Shield
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
