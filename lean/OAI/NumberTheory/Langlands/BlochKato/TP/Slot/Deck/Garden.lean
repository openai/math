module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck.Square
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Grow the rectangles; use one extra wall sector
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck

open Fusion

variable {L Δ : Type} [CompleteLattice L]
variable (D : Length L)

/-- Pin width a. State consists of lower and upper rectangle. -/
structure Garden (ρ : Rate) (a : ℝ) (S : Rim → Deck L Δ → Deck L Δ → Prop) : Prop where
  pin : 0 ≤ a
  lo {r d e} : S r d e → d.Premium D r ρ
  hi {r d e} : S r d e → e.Premium D (r.add a 0) ρ
  link {r d e} : S r d e → d.Link D e
  grow {r d e} : S r d e → ∀ u v, 0 ≤ u → 0 ≤ v → u*v = 0 → (r.hy = 0 → v=0) →
    ∃ d₁ e₁ d₂ e₂ d₃,
      S (r.add u v) d₁ e₁ ∧ S (r.add u v) d₂ e₂ ∧
      Square D d d₁ d₂ d₃ ∧ d₃.Premium D (r.add (u+u) (v+v)) ρ ∧ e.Sub e₁ ∧ e.Sub e₂

namespace Garden
variable {D} {a : ℝ} {ρ : Rate} {S : Rim → Deck L Δ → Deck L Δ → Prop}
variable (g : Garden D ρ a S) {r : Rim} {d e : Deck L Δ}
include g

theorem expect (h : S r d e) :
    d.Expect D e (r.Admits ρ.τ) (r.f * (a*ρ.ν)) r.z r.hz :=
  (g.lo h).expect (g.hi h) (g.link h) g.pin

private theorem branch (h : S r d e)
    (η : Δ) {t : ℝ} (ht : 0 ≤ t) (ho : r.Admits ρ.τ t)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : u*v = 0)
    (hy : r.hy = 0 → v=0) {b : ℝ}
    (hb : ∀ d' e', S (r.add u v) d' e' → d'.defect D e' η t ≤ b) :
    d.defect D e η t ≤ 2*b := by
  obtain ⟨_,_,_,_,_,h₁,h₂,s,p,g₁,g₂⟩ := g.grow h u v hu hv hx hy
  rw [two_mul]
  exact ((g.link h).expand (g.link h₁) (g.link h₂) s.ab.toSub s.ac.toSub g₁ g₂
    (s.cut (g.lo h) (g.lo h₁) (g.lo h₂) p hu hv hx η ht ho)).trans
      (add_le_add (hb _ _ h₁) (hb _ _ h₂))

private theorem bound [Nontrivial Δ] (h : S r d e)
    (η : Δ) {t : ℝ} (ht : 0 ≤ t) (ho : r.Admits ρ.τ t)
    {s : ℝ} (hs : t ≤ s) (hz : s*r.hz < r.z) :
    d.defect D e η t ≤ 2 * (2 * (r.f * (a*ρ.ν) * (r.z - s*r.hz))) := by
  let u := max (Rim.bar r.z r.hz s r.hx) 0
  let v := max (Rim.bar r.z r.hz s r.hy) 0
  have hy : r.hy = 0 → v=0 := fun h => by simp [v,h]
  have hu : 0 ≤ u := le_max_right ..
  have hv : 0 ≤ v := le_max_right ..
  apply g.branch h η ht ho hu le_rfl (mul_zero _) (fun _ => rfl)
  intro _ _ h₁
  apply g.branch h₁ η ht (ho.add (g.lo h).good ht hu le_rfl) le_rfl hv (zero_mul _) hy
  intro _ _ h₂
  apply (g.expect h₂).bound η ht hs
  apply (g.lo h₂).wide.admits_high hz
  · simp only [Rim.add,add_zero]
    apply (le_max_left _ 0).trans_lt
    linear_combination ho.1.1
  · simp only [Rim.add,add_zero]
    apply (le_max_left _ 0).trans_lt
    linear_combination ho.1.2.1

open Filter Topology

theorem zero [Nontrivial Δ] (h : S r d e)
    (η : Δ) (t : ℝ) (ht : 0 ≤ t) (ho : r.Admits ρ.τ t) :
    d.defect D e η t = 0 := by
  have p := (g.lo h).good.hz
  let f := fun s => 2 * (2 * (r.f * (a*ρ.ν) * (r.z - s*r.hz)))
  have c : Continuous f := by unfold f; fun_prop
  have z : f (r.z/r.hz) = 0 := by simp [f, div_mul_cancel₀ _ p.ne']
  refine le_antisymm ?_ ((g.link h).nonneg ..)
  rw [← z]
  apply ge_of_tendsto (c.continuousAt (x := r.z/r.hz) |>.continuousWithinAt (s := Set.Iio (r.z/r.hz)))
  filter_upwards [Ioo_mem_nhdsLT ((lt_div_iff₀ p).mpr (ho.passive (g.lo h).good ht))]
    with s hs
  exact g.bound h η ht ho hs.1.le ((lt_div_iff₀ p).mp hs.2)

/-- With the pin, simultaneous sector costs have the simple
(saturated) formula. -/
theorem marked [Nontrivial Δ] (h : S (r.after a) d e) :
    Marked D.d e.W (d.W ⊔ e.Z) e.wall r (a*ρ.ν) ((r.after a).Admits ρ.τ) :=
  Expect.marked (r := r) (g.expect h) (g.zero h)

end Garden

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck
