module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Train
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim.Rim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Exterior pipes

API for a tube running forward forever. Coordinates `y` on a fixed half-infinite
box: first is exterior time; others are labels including the optical phase.
Truncate at given age by `cut`.

* `Pipe.Good`: geometry of the infinite tube; coordinates have the optical
  property for the given metric; the tube starts at large radius in the collar,
  proceeds strictly inward there in bounded time and stays inside the enlarged
  exterior with margin.
* `Short`: quantitative costs of truncated tube, including clearance from H.

See `Pipes` for existence and `Mount` for use in mounting the WKB construction.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open Set Filter
open scoped Topology
open Cyl ER Robust.Train

@[expose] public section

/-- Infinite tube. -/
structure Pipe where
  startTime : ℝ
  lower : X 3
  hi : X 3
  param : X 4 → X 4
  coord : X 4 → X 4

namespace Pipe

variable (p : Pipe)

def lo : X 4 := X.cons p.startTime p.lower

def lab (i : Fin 3) (x : X 4) := p.coord x i.succ

def margin (x : X 4) (δ : ℝ) : Prop :=
  ∀ i, p.lab i x ∈ Icc (p.lo i.succ + δ) (p.hi i - δ)

def labels := Icc p.lower p.hi

def box := {y : X 4 | p.startTime ≤ y 0 ∧ X.tail y ∈ p.labels}

def image := p.param '' p.box

def cut (T : ℝ) : Tube where
  lo := p.lo
  hi := X.cons (p.lo 0 + T) p.hi
  param := p.param
  coord := p.coord

structure Good (n : ℕ) (r : Rim) (g : TenF) : Prop where
  width (i) : p.lo i.succ < p.hi i
  reg : COn n p.param p.box
  reg' : COn n p.coord p.image
  left : ∀ y ∈ p.box, p.coord ∘ p.param =ᶠ[𝓝 y] id
  right : ∀ x ∈ p.image, p.param ∘ p.coord =ᶠ[𝓝 x] id
  time (y) : p.param y 0 = y 0
  null : ∀ y ∈ p.image, ∀ᶠ x in 𝓝 y, ∀ i,
    (tensor g x).inv.bil (grad4 (p.lab 0) x) (grad4 (p.lab i) x) = 0
  start : ∀ x ∈ p.image, x 0 = p.lo 0 → r.R + 0.5 * r.d < rad x
  radius : p.image ⊆ tube (r.R + 0.75 * r.d)
  age : ∃ C, ∀ x ∈ p.image, r.R - r.d ≤ rad x → x 0 ≤ C
  inward : ∃ δ > 0, ∀ y ∈ p.box, r.R - r.d ≤ rad (p.param y) →
    pd 0 (rad ∘ p.param) y ≤ -δ

lemma cut_box {p : Pipe} {D : ℝ} {x : X 4} :
    x ∈ (p.cut D).box ↔ x ∈ p.box ∧ x 0 ≤ p.lo 0 + D := /-impl-/ by
  change X.cons _ _ ≤ x ∧ x ≤ X.cons _ _ ↔ (_ ∧ _ ∧ _) ∧ _
  simp only [Pi.le_def, Fin.forall_fin_succ (n := 3), X.cons_zero, X.cons_succ, X.tail_apply]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, b, d⟩, c⟩, fun ⟨⟨a, b, d⟩, c⟩ => ⟨⟨a, b⟩, c, d⟩⟩

lemma cut_sub (p : Pipe) (D : ℝ) : (p.cut D).image ⊆ p.image := /-impl-/
  image_mono (fun _ h => (cut_box.mp h).1)

lemma Good.cut_image {p : Pipe} {D : ℝ} {x : X 4}
    {n r g} (h : p.Good n r g) (hx : x ∈ p.image) (ht : x 0 ≤ p.lo 0 + D) :
    x ∈ (p.cut D).image := /-impl-/ by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, cut_box.mpr ⟨hy, by rwa [h.time] at ht⟩, rfl⟩

end Pipe

/-- Bounds at truncation. -/
structure Short (n : ℕ) (p : Tube) (A : ℝ) (h : Horizon) : Prop where
  length : p.hi 0 - p.lo 0 ≤ A
  pjets : ∀ y ∈ p.box, Jets n p.param y A
  cjets : ∀ x ∈ p.image, Jets n p.coord x A
  room : ∀ x ∈ p.image, A⁻¹ < gap h x

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
