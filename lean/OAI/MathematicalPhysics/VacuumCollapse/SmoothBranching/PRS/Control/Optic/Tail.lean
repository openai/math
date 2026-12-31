module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.OpticFilm

/-!
# Negligible corrections of WKB histories

In rebasing the construction on a new station (for synchronizing, as
part of adapting PRS III.E to a path as in IV.D–E),
the effect of a negligible perturbation can itself need to be corrected.
This file specifies corrections of a single field over the cylinder. These are
finite polynomial-logarithmic in the auxiliary parameter, with coefficients
smaller (in all cylindrical norms) than every power of the wavelength.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A negligible smooth echoed field. -/
def Fleck (w : Theater) (f : Hy (V 4 → E)) : Prop :=
  Ev (Echo w.site.ticks f ∧ f 0 = 0) ∧
  ∀ x : Hy (V 4), Ev (x ∈ X) → ∀ n : ℕ, CJ w.scale.sub (w.scale.a ^ n) f x

/-- A finite correction beginning at or above the given order.
Use `Tail w n @u` (no implicit lambda) for induction. -/
inductive Tail (w : Theater) (n : ℕ) : Hist (V 4 → E) → Prop
  | zero : Tail w n 0
  | mon {m d : ℕ} (hm : n ≤ m) (he : Even m) {p : ℝ → ℝ} (hp : P1 d p)
      {f : Hy (V 4 → E)} (hf : Fleck w f) :
      Tail w n (fun b => b ^ m • p (Real.log b) • f)
  | add {u v : Hist (V 4 → E)} (hu : Tail w n @u) (hv : Tail w n @v) :
      Tail w n (u + v)
  | congr {u v : Hist (V 4 → E)} (hu : Tail w n @u) (e : Ev (u = v)) :
      Tail w n @v

open scoped FastInstances FastInstances.Normed

variable {w : Theater} {f g : Hy (V 4 → E)}

namespace Fleck

theorem zero : Fleck w (fun _ => (0 : E)) :=
  ⟨.of_forall ⟨fun _ => rfl, rfl⟩, fun _ _ _ => JAt.zero⟩

theorem add (hf : Fleck w f) (hg : Fleck w g) : Fleck w (f + g) := by
  refine ⟨?_, fun x hx n => (hf.2 x hx n).add (hg.2 x hx n)⟩
  filter_upwards [hf.1, hg.1] with _ h h'
  exact ⟨(h.1.prodMk h'.1).post (fun p => p.1 + p.2),
    by rw [Pi.add_apply, h.2, h'.2, add_zero]⟩

theorem smul (hf : Fleck w f) {c : Hy ℝ} (hc : c ≲[w.scale.sub] 1) :
    Fleck w (c • f) := by
  constructor
  · filter_upwards [hf.1] with _ h
    exact ⟨h.1.post (c • ·), by rw [Pi.smul_apply, h.2, smul_zero]⟩
  · intro x hx n
    have he : ‖c‖ ≲[w.scale.sub] 1 := by ugrow [hc]
    simpa only [one_mul, CJ, Pi.smul_apply] using (JAt.const he).smul (hf.2 x hx n)

theorem congr (hf : Fleck w f) (e : Ev (f = g)) : Fleck w g := by
  constructor
  · filter_upwards [hf.1, e] with _ h e
    rwa [← e]
  · intro x hx n
    refine (hf.2 x hx n).congr ?_
    filter_upwards [e] with _ e
    rw [e]

end Fleck

namespace Tail

variable {n k : ℕ} {u : Hist (V 4 → E)}

theorem mono (hu : Tail w n @u) (h : k ≤ n) : Tail w k u := by
  induction hu with
  | zero => exact .zero
  | mon hm he hp hf => exact .mon (h.trans hm) he hp hf
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | congr _ e ih => exact ih.congr e

private theorem poly_price {d : ℕ} {p : ℝ → ℝ} (hp : P1 d p) {b : Hy ℝ} {B : Budget}
    (hb : b ≲[B] 1) : p b ≲[B] 1 := by
  obtain ⟨c, hc⟩ := hp
  rw [funext hc]
  suffices ∀ k : ℕ, (∑ i ∈ Finset.range k, b ^ i • c i) ≲[B] 1 from this (d + 1)
  intro k
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact .const _
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    refine ih.add ?_
    simpa only [one_pow, mul_one, smul_eq_mul] using (hb.pow k).mul (.const (c k))

theorem eval_at (hu : Tail w n @u) {b : Hy ℝ} (hb : b ≲[w.scale.sub] 1)
    (hl : Real.log b ≲[w.scale.sub] 1) : Fleck w (u b) := by
  induction hu with
  | zero => exact .zero
  | @mon m d hm he p hp f hf =>
    exact (hf.smul (poly_price hp hl)).smul (by simpa only [one_pow] using hb.pow m)
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | congr _ e ih => exact ih.congr (e.mono fun e => congrFun e _)

theorem eval (hu : Tail w n @u) : Fleck w (u w.scale.a) := by
  refine hu.eval_at w.scale.a_sub.bound ?_
  have e : Ev (Real.log w.scale.a = (-1 / 4) * Real.log w.scale.K) := by
    filter_upwards [w.scale.K_pos] with _ hp
    rw [Scale.a, Real.log_rpow hp]
  ugrow [e, w.scale.huge.log_subpow]

end Tail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
