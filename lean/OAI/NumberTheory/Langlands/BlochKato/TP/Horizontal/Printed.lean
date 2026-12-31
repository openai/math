module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Tube
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Docket.Hum.Tune
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Strand
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dais
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Comb
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Swatch

import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Ridge

/-!
# A horizontal docket on a dais
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open ED Y Light Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {T d J : Type} [Fintype d]
    {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

/-- One table for Y at a fixed level. -/
structure Setting (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    (d : Type) [Fintype d] (E : Point) (T X : Type)
    [AddCommGroup X] [Module E.R X] where
  χ : Chime K d
  R : Rates K
  b : ℕ → ℝ
  z : ℕ
  m : ℕ
  boxes : (ℕ →₀ Pole K) → Submodule E.R X
  sm : ℝ → Set T
  lo : (ℕ →₀ Pole K) → ℝ → Set X

namespace Setting

variable (s : Setting K d E T X)

def table := dais s.χ s.R s.b s.z s.m s.boxes s.sm s.lo

structure Inked : Prop where
  pos : ∀ i, 0 < s.b i
  swatch : ∃ C, Swatch E s.b s.boxes s.m C s.lo
  mono : Monotone s.boxes
  stitch {x y : ℕ} (xy : x ≠ y) {c : Comb K} (hc : c.OK s.R)
    (side : c.side = false) (D)
    (wx : c.r < boxWidth s.b D x) (wy : c.r < boxWidth s.b D y) :
    ∀ f : c.I → X, (∀ i, f i ∈ s.boxes (D - Finsupp.single x (Pole.pin K c.fee))) →
      ∃ y' ∈ s.boxes D, ∀ i, y' - f i ∈ grate s.boxes (c.F i) x y D

variable {s} (h : s.Inked)
include h

lemma Inked.grate_mono (e : Profile K) (x y) : Monotone (grate s.boxes e x y) := by
  intro a b hab
  exact inf_le_inf (h.mono hab) (iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ =>
    sup_le_sup (h.mono (sub_le_sub hab le_rfl)) (h.mono (sub_le_sub hab le_rfl)))

lemma Inked.high {D : ℕ →₀ Pole K} (nn : 0 ≤ D) : BoxHigh s.b D :=
  fun i => add_nonneg (h.pos i).le (Pole.width_nonneg (nn i))

end Setting

variable [AddCommGroup T] [Module E.R T]
    {s : Setting K d E T X}

/-- Template for printing a docket. -/
structure Mold (s : Setting K d E T X) (J : Type) where
  Z : s.table.Moves
  pm : J → d → GaussRat
  i : J
  S : Finset (Place ℚ)
  amp : ℕ
  p : Tube K
  c : Comb K
  cap : ℝ
  trial : c.I → Trial J

namespace Mold

variable (m : Mold s J)

def docket : Docket s.table J where
  Z := m.Z
  x := m.p.x
  y := m.p.y
  p := m.pm m.i
  leaf := m.pm
  a := m.amp
  P := m.p.P
  Q := m.p.P
  fee := m.p.fee
  S := m.S
  α := m.p.α
  β := m.p.β
  d := m.p.branch
  cap := m.cap
  Tooth := m.c.I
  e := m.c.F
  trial := m.trial

instance : Fintype m.docket.Tooth := m.c.fin

/-- Ink readiness. -/
structure Prints : Prop where
  ink : s.Inked
  x : s.table.uses m.p.x
  y : s.table.uses m.p.y
  shape : m.p.Adequate
  width : m.c.r ≤ Pole.width m.p.P
  ok : m.c.OK s.R
  side : m.c.side = false
  fee : m.p.fee.1 = Finsupp.single m.p.x (Pole.pin K m.c.fee)
  cap : 1 ≤ m.cap
  mass (i) : (m.c.F i).moment ≤ m.p.M

variable {m}
namespace Prints

variable (h : m.Prints)
include h

lemma joins {C} (room : m.p.Roomy C) : m.docket.Joins C := by
  have room' := room.plus h.shape.fee
  intro f hf
  refine h.ink.stitch h.shape.ne h.ok h.side (C + m.p.fee).1
    ((h.width.trans room'.x).trans_lt (lt_add_of_pos_left _ (h.ink.pos _)))
    ((h.width.trans room'.y).trans_lt (lt_add_of_pos_left _ (h.ink.pos _))) f ?_
  intro i
  rw [← h.fee, Prod.fst_add, add_sub_cancel_right]
  exact hf i

lemma joins_v (v) : m.docket.Joins (m.p.branch v) :=
  h.joins (h.shape.ray v)

lemma honest : m.docket.Honest :=
  let sw := h.ink.swatch.choose_spec
  ⟨fun v _ => (sw.ball (h.ink.high (h.shape.branch_nn v).1)).zero h.cap,
   fun v _ => (sw.ball (h.ink.high (h.shape.branch_nn v).1)).stable h.cap⟩

lemma orderly : m.docket.Orderly where
  boxes _ _ le := h.ink.mono le.1
  kernels i _ _ le := h.ink.grate_mono _ _ _ le.1
  low := by
    intro C C' nn le r r' hr le' z hz
    obtain ⟨_,sw⟩ := h.ink.swatch
    exact (sw.ball (h.ink.high (nn.trans le).1)).mono hr le'
      (sw.larger (h.ink.high nn.1) le.1 hr hz)
  fee_nn := h.shape.fee
  grows v _ := h.shape.grows v
  pin_nn v := h.shape.pin_nn v
  fits i v _ := h.shape.covers v (Ridge.moment_nonneg (m.c.F i)) (h.mass i)
  joins := h.joins h.shape.core
  joins_less v _ := h.joins (h.shape.signed v)

lemma crew
    (thin : ∀ i, Thin (m.c.F i))
    (cover : ∀ i, ∀ v ∈ m.S, s.table.cover (m.c.F i) v m.p.α m.p.β) :
    m.docket.Crew :=
  let w := h.width.trans_lt (lt_add_of_pos_left _ zero_lt_one)
  ⟨h.x, h.y, h.shape.ne, h.shape.P, h.shape.P, h.shape.α, h.shape.β,
   fun i => ⟨_, ⟨h.ok.small i, thin i⟩, w,w⟩, cover⟩

lemma mem {k : ℕ} (plays : s.table.Plays k m.Z) (pitch : ∀ j, s.table.wt (m.pm j) = 1)
    (amp : 0 < m.amp) (v) (j : Option J) (t) :
    m.docket.source v j t ∈ s.table.W (m.p.branch v) := by
  cases j with
  | none =>
    exact h.ink.mono (h.shape.x_le v).1 (plays.mem h.x (pitch m.i) amp v h.shape.α t)
  | some j =>
    exact h.ink.mono (h.shape.y_le v).1 (plays.mem h.y (pitch j) amp v h.shape.β t)

/-- The criterion that will feed low readings in MUL. -/
lemma thin {v u} (t : m.docket.Thin v u) (i : m.c.I) :
    let d := (m.p.branch v + m.p.fee).1
    ∃ z ∈ s.lo d m.cap, u - z ∈ grate s.boxes (m.c.F i) m.p.x m.p.y d := by
  obtain ⟨z,hz,g⟩ := t i
  exact ⟨z, h.orderly.low (h.shape.branch_nn v)
    (le_add_of_nonneg_right h.shape.fee) h.cap le_rfl hz,g⟩

end Prints
end Mold

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
