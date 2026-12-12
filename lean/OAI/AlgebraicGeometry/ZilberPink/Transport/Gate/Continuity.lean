module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.Descent
public import OAI.AlgebraicGeometry.ZilberPink.Transport.SingleBand
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Meter
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Meter
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CircleTransport
public import OAI.NumberTheory.Transcendence.Shared.TaylorShift
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Counter

/-!
Gate arithmetic and continuity language. Extends *Arithmetic estimates* machinery.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights Jet VolumeComparison Puiseux Grid
open OAI.NumberTheory.Transcendence.Schanuel Presentation
open Filter Real
open scoped Matrix.Norms.L2Operator _root_.Topology Alphabet
open Arith
open Port

abbrev PuiseuxField := Puiseux Bool qbar

abbrev Place := Bool → ℂ

/-- Arbitrary offsets (needn't have any scale bound). -/
abbrev Extras := Fare × Finset qbar × ℕ

scoped instance : Nonempty Fare := ⟨0⟩

-- Meter
scoped instance : IsDirectedOrder Fare :=
  ⟨fun a b => ⟨a+b, le_add_of_nonneg_right (totalCharge_nonneg _), le_add_of_nonneg_left (totalCharge_nonneg _)⟩⟩

/-- Mesh, ink and per mode multiplier can be fixed first. -/
structure Pool where
  e : ℕ+
  w : Ink
  tax : ℕ

variable (p : Pool) (o : Extras)

abbrev Pool.Wet (σ : qbar →+* ℂ) (x : Place) : Prop := DomainPoint p.w p.e σ (x true) (x false)

structure Fresh (d : ℕ) {X : Type} [Fintype X] [DecidableEq X] (g : Matrix X X PuiseuxField) : Prop where
  tag : Tag p.w p.e (o.1 + p.w.tick (p.tax*d)) g
  fixed {K : Type} [Field K] [NumberField K] (φ : K →+* qbar)
    (cover : ↑o.2.1 ⊆ Set.range φ) : OnM φ g
  clip (σ : qbar →+* ℂ) (γ : ℂ → Place) (an : AnalyticAt ℂ γ 0)
    (wet : p.Wet σ (γ 0)) (gen : Transcendental ℚ (γ 0 true))
    (t : ℕ) (z : ℂ) :
    d * (∑ i ∈ Finset.Icc 1 t, z^i • tcoeff (fun y => evalM σ (γ y) g) 0 i).rank ≤
      o.2.2 * (1+t) * Fintype.card X

namespace Pool

abbrev bits (d : ℕ) : Leaves PuiseuxField := Fresh p o d
abbrev MeshSubfield (n d : ℕ) : Leaves PuiseuxField := Knot (p.bits o d) n

abbrev rate (n : ℕ) := 2^n * p.tax

def fare (n : ℕ) : Fare := (2^n : ℕ) • (o.1 + p.w.tick 1)

end Pool

variable {p o} {X : Type} [Fintype X] [DecidableEq X] {d n : ℕ} {g : Matrix X X PuiseuxField}

lemma Fresh.mono {o' : Extras} (h : Fresh p o d g) (l : o ≤ o') :
    Fresh p o' d g where
  tag := h.tag.mono (add_le_add l.1 le_rfl)
  fixed φ cov := h.fixed φ (Set.Subset.trans l.2.1 cov)
  clip σ γ a w g t z := (h.clip σ γ a w g t z).trans (by gcongr; exact l.2.2)

namespace Pool

-- adapted Meter
lemma MeshSubfield.tag (h : p.MeshSubfield o n d g) :
    Tag p.w p.e (p.fare o n + p.w.tick (p.rate n * d)) g := by
  have t : p.w.tick (p.rate n * d) = (2^n : ℕ) • p.w.tick (p.tax*d) := by
    rw [rate, mul_assoc]
    exact Prod.ext (by simp [Ink.tick]) (mul_smul _ _ p.w.s)
  rw [t, fare, ← smul_add, add_right_comm]
  exact tag_knot (fun _ hg => hg.tag) h

lemma MeshSubfield.fixed (h : p.MeshSubfield o n d g) {K : Type} [Field K] [NumberField K]
    (φ : K →+* qbar) (cover : ↑o.2.1 ⊆ Set.range φ) : OnM φ g :=
  (onM_iff ..).mpr (Knot.mem h (up φ).range fun _ hg =>
    (onM_iff ..).mp (hg.fixed _ cover))

structure PuiseuxDomain (p : Pool) (σ : qbar →+* ℂ) (x : Place) : Prop where
  s : ‖x true‖ < exp (-p.w.s (arch σ))
  nz : x false ≠ 0
  z : ‖x false‖ ^ p.e.val < exp (-p.w.s (arch σ))

variable {σ : qbar →+* ℂ} {x : Place}

lemma PuiseuxDomain.eventually (h : p.PuiseuxDomain σ x) : ∀ᶠ y in 𝓝 x, p.PuiseuxDomain σ y := by
  have a := continuous_apply (A := fun _ => ℂ) true
  have b := continuous_apply (A := fun _ => ℂ) false
  filter_upwards [a.norm.continuousAt.eventually (gt_mem_nhds h.s),
    b.continuousAt.eventually_ne h.nz,
    (b.norm.pow p.e.val).continuousAt.eventually (gt_mem_nhds h.z)] with y hs hn hz
  exact ⟨hs,hn,hz⟩

lemma PuiseuxDomain.wet (h : p.PuiseuxDomain σ x) : p.Wet σ x :=
  ⟨h.s,h.nz,h.z.trans_le (exp_le_exp.mpr (neg_le_neg (p.w.zs _)))⟩

def pit (p : Pool) (x : Place) := -log (‖x false‖ ^ p.e.val)

abbrev cutback (p : Pool) (n : ℕ) := 2*p.rate n

def loss (p : Pool) (o : Extras) (σ : qbar →+* ℂ) (n : ℕ) (depth : ℝ) :=
  (p.fare o n).2 (arch σ) + depth * (p.fare o n).1

lemma MeshSubfield.read (h : p.MeshSubfield o n d g) (hx : p.PuiseuxDomain σ x) {D : ℝ} (le : p.pit x ≤ D) :
    AbsoluteM σ x g ∧
    ‖evalM σ x g‖ ≤ exp (p.loss o σ n D + d * (D * p.cutback n)) ∧
    ∀ i j, DifferentiableAt ℂ (fun y => evalM σ y g i j) x := by
  have r := level h.tag (Emb.ofCompleted none σ)
  rw [Emb.cHom_ofCompleted] at r
  have z := glow r hx.s hx.nz hx.z
  rw [show fuse (x true) (x false) = x from funext (by rintro (_|_) <;> rfl), opNorm_none] at z
  refine ⟨z.1,z.2.2.trans (exp_le_exp.mpr ?_),z.2.1⟩
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))).trans ?_
  simp only [arch,loss,cutback]
  push_cast
  exact (by ring : _ = _).le

end Pool
end OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter
