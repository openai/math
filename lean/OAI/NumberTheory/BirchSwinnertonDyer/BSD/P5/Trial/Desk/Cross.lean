module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Fork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error

/-!
# Crossing the bridge

Splice the inner iteration with the bridge to stock the outer loop.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

namespace Desk

/-- Input for the numerical schedule: choose inner route of the right weight.
Allow room for multiplicity in both cost and errors. -/
structure Plan (P : Motor) (J : Bounds) (v R a : ℝ) where
  r : Route
  n : ℕ
  δ : ℝ
  size : 1 ≤ v / 4
  start : r.a 0 = a
  fits : r.Fits P (v / 4) J.B n
  count : n ≤ v / 4
  shift : r.total P n ≤ P.G * a
  sparse : ∀ s ⊆ Finset.range n, s.Nonempty →
    ∃ i ∈ s, ∑ j ∈ s, P.shift (r.step j) ≤ 4 * P.shift (r.step i)
  delta : δ⁻¹ ≤ exp (v / 4)
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 2
  budget : exp (v / 2) + P.G * a ≤ exp v
  width : P.c ≤ J.B
  length : n + 1 ≤ J.L
  weight : r.weight P n = J.m
  terms : 512 ^ n * P.c * (a + a⁻¹) ≤ exp v
  many_error : 512 ^ n * P.c * (a + a⁻¹) *
    (2 * R * r.a n + (n + 1) * (2 * exp (-v))) ≤ J.η
  cutoff_error : R * (δ * a) ≤ J.η


variable {C : Type*} [Category* C] [Preadditive C] {K : Kit C}

namespace Request
variable {D : Desk K} {P : Motor} {J : Bounds}
  {s : Step} {b : K.Bg} {p t z : ℝ}

abbrev ask (_req : D.Request P J s b p t z)
    (g : Plan P J D.v K.r s.a) : Demand K where
  x := D.x
  y := D.y
  step := s
  b := b
  p := p
  t := t
  z := z
  δ := g.δ
  list := g.r.step
  n := g.n
  v := D.v

theorem ready (req : D.Request P J s b p t z) (g : Plan P J D.v K.r s.a) :
    (req.ask g).Ready P where
  pair := D.pair
  width := req.width
  β_le := req.beta
  shift_le := req.shift
  le := req.le
  δ_pos := g.δ_pos
  δ_lt := g.δ_lt
  size := g.size
  step := req.fits
  bg := req.bg
  left := req.left
  right := req.right
  delta := g.delta
  list := g.fits.step
  count := g.count
  total := g.shift
  sparse := g.sparse

end Request

variable [Price C] {D : Desk K} {P : Accelerator K} {J : Bounds}

/-- Primitives used by the pointwise iteration. -/
structure Primitives (D : Desk K) (P : Accelerator K) (B : ℝ) : Prop where
  outer : D.broad.Basics B
  inner : D.swap.Inner P B
  bridges : ∃ R : Radius .lin, (∀ t, R.fee D.v t ≤ D.cash t) ∧
    ∀ e : Demand K, e.Ready P.toMotor → ∃ f : P.Bridge e, f.Sound R

namespace Primitives
variable {s : Step} {b : K.Bg} {p t z : ℝ}
  {req : D.Request P.toMotor J s b p t z}
  {g : Plan P.toMotor J D.v K.r s.a}
  {R : Radius .lin}
  {f : P.Bridge (req.ask g)}

local notation "U" => P.G * s.a
local notation "err" => 2 * K.r * g.r.a g.n + (g.n + 1) * (2 * exp (-D.v))

private theorem outward
    (h : D.Primitives P J.B)
    (hf : f.Sound R) :
    D.Can (K.crop D.y f.q f.u' f.q f.u)
      (K.V D.y f.bg s.a f.q f.u')
      (P.run D.y g.r g.n f.q f.u')
      (K.V D.y (K.bump f.bg U) s.a f.q f.u')
      (16 * (g.n + 1)) err := by
  have ha := req.fits.pos
  have fits : K.Fits (D.v / 2) f.bg s.a f.q f.u' := hf.fits
  have hz : K.mass f.bg + s.a ≤ f.u' := by
    have k : K.mass f.bg + U + s.a ≤ f.u := hf.y_short
    linarith only [k, hf.y_long, mul_pos P.G_pos ha]
  have zone : K.Zone D.v J.B f.bg s.a f.q f.u' :=
    ⟨fits.mono (by linarith [D.large]), ha, hf.width_lo,
      hf.width_hi.trans (mul_le_mul_of_nonneg_right g.width ha.le), hz⟩
  have room : Inner.Room P D.swap J.B g.r g.n f.bg f.q f.u f.u' s.a U :=
    { fits := g.fits.mono D.quarter
      zone := by rw [g.start]; exact zone
      enough := by rw [g.start]; exact hf.y_short
      tz := hf.y_long
      shift := g.shift
      budget := (add_le_add_left fits.bg _).trans g.budget
      cutoff := g.start.le }
  have result := (h.inner.can room).unswap
  rw [g.start] at result
  exact result

private theorem lowering (hf : f.Sound R) :
    K.Error D.N f.S' (K.V D.x b s.a p f.t')
      (K.V D.x b s.next (p - P.h s) z) J.η := by
  have ha := req.fits.pos
  have hp : p ≤ K.mass b := by linarith only [req.width, ha]
  have ht : K.mass b + s.a ≤ f.t' :=
    (show K.mass b + s.a ≤ z by
      linarith only [req.shift, req.le, P.h_pos ha]).trans hf.x_long
  have hac : (1 - g.δ) * s.a ≤ s.a :=
    mul_le_of_le_one_left ha.le (by linarith only [g.δ_pos])
  have cost := D.laws.cutoff_error (N := D.N) D.x
    (mul_pos (by linarith only [g.δ_lt]) ha) hac hp ht
  rw [show s.a - (1 - g.δ) * s.a = g.δ * s.a by ring] at cost
  rw [← Category.id_comp f.S']
  exact (cost.mono g.cutoff_error).post hf.lowers

private theorem ticket {X Y : C} {u : X ⟶ Y}
    (cash : ∀ t, R.fee D.v t ≤ D.cash t)
    (hs : K.Supp D.x D.y u) (hu : R.For D.v u) :
    D.Ticket u 1 :=
  .of_price hs (fun t => price_mono (hu t) (cash t) le_rfl)

private theorem cross (h : D.Primitives P J.B)
    (cash : ∀ t, R.fee D.v t ≤ D.cash t)
    (hf : f.Sound R) :
    D.broad.HasFork P.toMotor s b p t z J.m (20 * J.L) J.η := by
  refine ⟨f.t', hf.x_long, f.S, f.S', (ticket cash hf.supp_S hf.price_S).broad,
    hf.shorten_S, lowering (D := D) (req := req) hf, ?_⟩
  let G (i : Fin f.count) := f.A' i ≫ P.run D.y g.r g.n f.q f.u' ≫ f.B i
  have part (i : Fin f.count) :
      D.Can (K.crop D.x p f.t' p t) (K.V D.x b s.a p f.t')
        (G i) (K.V D.x b s.a (p - P.h s) z)
        (1 + (16 * (g.n + 1) + 1)) err :=
    ((h.outward hf).post (ticket cash (hf.supp_B i) (hf.price_B i)) (hf.back i)).pre
      (ticket cash (hf.supp_A i) (hf.price_A i)) (hf.shorten_A i) (hf.there i)
  have hc : Fintype.card (Fin f.count) ≤ exp D.v := by
    rw [Fintype.card_fin]
    exact hf.bound.trans g.terms
  refine ((Can.sum (by positivity) part hc).congr_goal ?_).mono ?_ ?_
  · rw [← g.weight]
    exact eq_sub_iff_add_eq'.mpr hf.cancel
  · linarith only [g.length, J.length]
  · have ha := D.laws.r_nonneg
    have hz := g.r.apos g.n
    have nonneg : 0 ≤ err := by positivity
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right hf.bound nonneg).trans g.many_error

theorem stock (h : D.Primitives P J.B)
    (plan : ∀ a : ℝ, 0 < a → J.lo ≤ a → a ≤ J.hi →
      Nonempty (Plan P.toMotor J D.v K.r a))
    (weight : J.m ≤ exp (J.L * D.v)) :
    D.broad.Stock P.toMotor J where
  toBasics := h.outer
  weight := weight
  fork := by
    intro s' b' p' t' z' req'
    have req : D.Request P.toMotor J s' b' p' t' z' :=
      ⟨req'.lo, req'.hi, req'.width, req'.beta, req'.shift, req'.le, req'.fits, req'.bg,
        req'.left, req'.right⟩
    obtain ⟨R, cash, bridges⟩ := h.bridges
    obtain ⟨g⟩ := plan s'.a req.fits.pos req.lo req.hi
    obtain ⟨f,hf⟩ := bridges _ (req.ready g)
    exact h.cross (req := req) (g := g) cash hf

end Primitives
end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
