module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysZed
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Slow tests on a rail

These will be used for the variation of one tag. We want polynomial approximation
to any price. The domain in K (the "rail") is bounded and has a thick set of
interpolation nodes appropriate to the scale: in the application, integers
on a segment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra
open Polynomial

structure Rail [Zoom] where
  set : Set K
  wage : ℝ
  bound {t} : t ∈ set → Price (-wage) t
  dense : ∃ pts : ℝ → K, (∀ x, pts x ∈ set) ∧
    Pairwise (fun x y => Low (-wage) (pts x - pts y))

section
variable [Zoom]

/-- Approximation in the given coordinate. -/
def Trolley {α : Type} (set : Set α) (coord : α → K) (f : α → KC) : Prop :=
  ∀ q : ℝ, ∃ P : KC[X], ∀ t ∈ set, Price q (f t - P.eval ↑(coord t))

abbrev Rail.ok (r : Rail) (f : K → KC) : Prop :=
  Trolley r.set id f

namespace Trolley

variable {α : Type} {s : Set α} {z : α → K} {f g : α → KC}

theorem congr (hf : Trolley s z f) (h : Set.EqOn f g s) : Trolley s z g := by
  intro q
  obtain ⟨P, p⟩ := hf q
  exact ⟨P, fun t ht => h ht ▸ p t ht⟩

theorem eval (P : KC[X]) : Trolley s z (fun t => P.eval ↑(z t)) :=
  fun _ => ⟨P, fun _ _ => by rw [sub_self]; exact .zero⟩

theorem const (c : KC) : Trolley s z (fun _ => c) := by
  simpa using eval (s := s) (z := z) (Polynomial.C c)

theorem coord : Trolley s z (fun t => ↑(z t)) := by
  simpa using eval (s := s) (z := z) X

theorem add (hf : Trolley s z f) (hg : Trolley s z g) :
    Trolley s z (fun t => f t + g t) := by
  intro q
  obtain ⟨P, p⟩ := hf q
  obtain ⟨Q, a⟩ := hg q
  exact ⟨P + Q, fun t ht => by rw [eval_add, add_sub_add_comm]; exact (p t ht).add (a t ht)⟩

theorem neg (hf : Trolley s z f) : Trolley s z (fun t => -f t) := by
  intro q
  obtain ⟨P, p⟩ := hf q
  exact ⟨-P, fun t ht => by rw [eval_neg, neg_sub_neg]; exact (p t ht).sub_symm⟩

theorem close (h : ∀ q, ∃ g, Trolley s z g ∧ ∀ t ∈ s, Price q (f t - g t)) :
    Trolley s z f := by
  intro q
  obtain ⟨_, hg, a⟩ := h q
  obtain ⟨P, p⟩ := hg q
  exact ⟨P, fun t ht => by simpa using (a t ht).add (p t ht)⟩

variable {d : ℝ}

lemma eval_price (b : ∀ t ∈ s, Price d (z t)) (P : KC[X]) :
    ∃ q, ∀ t ∈ s, Price q (P.eval ↑(z t)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨_, p⟩ := hp
    obtain ⟨_, q⟩ := hq
    exact ⟨_, fun t h => by
      rw [eval_add]
      exact ((p t h).mono (min_le_left ..)).add ((q t h).mono (min_le_right ..))⟩
  | monomial n a =>
    obtain ⟨_, p⟩ := exists_price a
    exact ⟨_, fun t h => by rw [eval_monomial]; exact p.mul ((price_ofK_iff.mpr (b t h)).pow _)⟩

theorem priced (hf : Trolley s z f) (b : ∀ t ∈ s, Price d (z t)) :
    ∃ q, ∀ t ∈ s, Price q (f t) := by
  obtain ⟨P, p⟩ := hf 0
  obtain ⟨r, a⟩ := eval_price b P
  exact ⟨min 0 r, fun t ht => by
    simpa using ((p t ht).mono (min_le_left ..)).add ((a t ht).mono (min_le_right ..))⟩

theorem mul_of_bound (hf : Trolley s z f) (hg : Trolley s z g)
    (b : ∀ t ∈ s, Price d (z t)) : Trolley s z (fun t => f t * g t) := by
  intro q
  obtain ⟨r, pg⟩ := hg.priced b
  obtain ⟨P, p⟩ := hf (q - r)
  obtain ⟨v, pv⟩ := eval_price b P
  obtain ⟨Q, a⟩ := hg (q - v)
  refine ⟨P * Q, fun t ht => ?_⟩
  rw [eval_mul]
  have h := (p t ht).mul (pg t ht)
  have k := (pv t ht).mul (a t ht)
  rw [sub_add_cancel, sub_mul] at h
  rw [add_sub_cancel, mul_sub] at k
  simpa using h.add k

theorem conj (hf : Trolley s z f) : Trolley s z (fun t => starRingEnd KC (f t)) := by
  intro q
  obtain ⟨P, p⟩ := hf q
  refine ⟨P.map (starRingEnd KC), fun t ht => ?_⟩
  rw [← KC.conj_ofK (z t), eval_map_apply, ← map_sub]
  exact (p t ht).conj

end Trolley

lemma Rail.ok.mul {r : Rail} {f g} (hf : r.ok f) (hg : r.ok g) :
    r.ok (fun t => f t * g t) := hf.mul_of_bound hg (fun _ => r.bound)

end

class RailTheory : Prop where
  limit [Zoom] {r : Rail} {f : ℕ → K → KC} {g : K → KC} :
    (∀ n, r.ok (f n)) → (∀ t ∈ r.set, Convs (fun n => f n t) (g t)) → r.ok g
  integral [Zoom] {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Local] [μ.Exhaust]
      {r : Rail} {f : K → α → KC} :
    (∀ x ∈ μ.set, r.ok (fun t => f t x)) → (∀ t ∈ r.set, IntegrableZ (f t) μ) →
      r.ok (fun t => ∫ᶻ x, f t x ∂μ)
  inv [Zoom] {r : Rail} {f : K → KC} :
    r.ok f → ∀ c : KC, (∀ t ∈ r.set, High 0 (c * f t - 1)) → r.ok (fun t => (f t)⁻¹)

namespace Rail.ok
export RailTheory (limit integral inv)
end Rail.ok

variable [Zoom] {b : J.Zed}

/-- Slow condition on the finite tag set. -/
abbrev Delicious (f : b.set → KC) : Prop :=
  Trolley Set.univ (fun t => t.val.val) f

namespace Delicious

theorem mul {f g : b.set → KC} (hf : Delicious f) (hg : Delicious g) :
    Delicious (f * g) := by
  obtain ⟨_, p⟩ := exists_price b.val
  refine hf.mul_of_bound hg (fun t _ => p.of_abs_le ?_)
  refine le_trans ?_ (le_abs_self b.val)
  simpa only [J.Zed.val_abs] using J.Zed.val_le.mpr (J.Zed.mem_set.mp t.prop)

theorem «seal» {f : b.set → KC} (h : ∀ q, ∃ g, Delicious g ∧ Price q (f - g)) :
    Delicious f :=
  Trolley.close (fun q => let ⟨_, hg, p⟩ := h q; ⟨_, hg, fun t _ => p t⟩)

end Delicious

theorem Rail.ok.integral_finite [RailTheory]
    {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Finite] {r : Rail} {f : K → α → KC}
    (h : ∀ x ∈ μ.set, r.ok (fun t => f t x))
    (l : ∀ t ∈ r.set, LiftsOn (f t) μ.set) :
    r.ok (fun t => ∫ᶻ x, f t x ∂μ) :=
  RailTheory.integral h (fun t ht => (l t ht).integrableZ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
