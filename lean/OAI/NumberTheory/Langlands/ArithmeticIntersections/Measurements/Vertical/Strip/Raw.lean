module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip.Residue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Extract
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Stamp

/-!
# Entries with capped central powers, on a single wire
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip

open OC Oscillator Literal
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N : Type} (c : LocalScene p N)
variable (o : Var) (r : Port)

abbrev solo (p : ℕ) [Fact p.Prime] (o : Var) (r : Port) : Osc p Unit :=
  .single o r 0

abbrev pick {α : Type} (x y : α) := if r.rowFirst then x else y

abbrev slopeIn : ℝ := pick r (-r.bRow) r.bPower
abbrev slopeOut : ℝ := pick r r.bPower (-r.bRow)

structure AxisData {s : Scale} (f : Frame s) (t c : ℝ) (m : ℕ) (A : Bundle s) where
  grade : A.grade = 1
  time : A.At t
  idx (i) : A.Row i ≃ Axis f m i
  score (i) (x) : A.score i x = c * f.pos i (idx i x)

namespace Raw

variable (cps : Caps)

abbrev A₀ := c.frame.lhs (solo p o r) noPenalty cps
abbrev B₀ := c.frame.rhs (solo p o r) noPenalty cps

abbrev Slot (o : Var) := ↥({o} : Finset Var)

private lemma port : (solo p o r).port o = r := by simp [solo,Osc.single,Osc.make]

private lemma slotVal {o : Var} (v : Slot o) : v.val = o :=
  Finset.mem_singleton.mp v.property

abbrev coord (m : Var → ℕ) (i : c.s.ι) :=
  Equiv.piUnique (fun v : Slot o => Axis c.frame (m v) i)

def axisA₀ : AxisData c.frame r.lo (slopeIn r) (cps.1 o) (A₀ c o r cps) where
  grade := finsum_unique (fun _ : Slot o => 1)
  time v := by
    change ((solo p o r).port v).lo = _
    rw [slotVal v, port]
  idx i := coord c o cps.1 i
  score i x := by
    unfold Bundle.score
    let : Unique (A₀ c o r cps).Slot := inferInstanceAs (Unique (Slot o))
    rw [finsum_unique]
    change ((solo p o r).port o).inScore none (c.frame.pos i (coord c o cps.1 i x)) = _
    rw [port, Port.inScore, slopeIn, pick]
    split <;> rfl

def axisB₀ : AxisData c.frame r.hi (slopeOut r) (cps.2 o) (B₀ c o r cps) where
  grade := finsum_unique (fun _ : Slot o => 1)
  time v := by
    change ((solo p o r).port v).hi = _
    rw [slotVal v, port]
  idx i := coord c o cps.2 i
  score i x := by
    unfold Bundle.score
    let : Unique (B₀ c o r cps).Slot := inferInstanceAs (Unique (Slot o))
    rw [finsum_unique]
    change ((solo p o r).port o).outScore none (c.frame.pos i (coord c o cps.2 i x)) = _
    rw [port, Port.outScore, slopeOut, pick]
    split <;> rfl

abbrev A := A₀ c o r cps ⊗ᵦ (Rack.nil : Rack c.s p Unit).src
abbrev B := B₀ c o r cps ⊗ᵦ (Rack.nil : Rack c.s p Unit).dst

def carry {s : Scale} {f : Frame s} {t c : ℝ} {m : ℕ} {X Y : Bundle s}
    (a : AxisData f t c m X) (e : Iso Y .one) : AxisData f t c m (X ⊗ᵦ Y) :=
  let u := ((Iso.refl X).pair e).trans (.right _)
  { grade := u.grades.trans a.grade
    time := fun j => (u.symm.time j).symm.trans (a.time _)
    idx := fun i => (u.row i).trans (a.idx i)
    score := fun i x => (u.score i x).symm.trans (a.score i _) }

def axisA : AxisData c.frame r.lo (slopeIn r) (cps.1 o) (A c o r cps) :=
  carry (axisA₀ c o r cps) Rack.src_nil

def axisB : AxisData c.frame r.hi (slopeOut r) (cps.2 o) (B c o r cps) :=
  carry (axisB₀ c o r cps) Rack.dst_nil

private theorem foot (m : Var → ℕ) (i : c.s.ι) (x) :
    c.frame.foot (solo p o r).dom m i x = Finsupp.single o (coord c o m i x).val := by
  ext v
  rw [Frame.foot_apply]
  change (if _ : v ∈ ({o} : Finset Var) then _ else _) = _
  by_cases h : v = o
  · subst v; rw [dite_eq_left (Finset.mem_singleton_self _), Finsupp.single_eq_same]; rfl
  · rw [dite_eq_right (by simpa), Finsupp.single_eq_of_ne h]

private theorem rowIx (y x : ℕ) :
    (solo p o r).rowIx (.single o y) (.single o x) = .single o (pick r x y) := by
  ext v
  rw [Osc.rowIx_apply]
  by_cases h : v = o
  · subst v; simp [pick]
  · simp [Finsupp.single_eq_of_ne h]

private theorem powers (j : ℕ) :
    (solo p o r).powers () (.single o j) = MvPolynomial.X o ^ j := by
  simp [Osc.powers, Osc.power, solo, Osc.single, Osc.make]

variable (t d : ℝ) (q : ℚ≥0) (k : ℕ)

abbrev tag (N : Type) (t d : ℝ) (q : ℚ≥0) (k : ℕ) : Tag N :=
  .single (0,t) (fun e : Range k => (e.val : ℝ) * (q * d))

abbrev entries : Entries (QpBar p) Unit (A c o r cps) (B c o r cps) (tag N t d q k) :=
  c.frame.entries (solo p o r) cps ((offer c o t d q).powers k)

theorem formula (e : Range k) (i : c.s.ι) (y x) :
    entries c o r cps t d q k () e i y x =
      let a := ((axisA c o r cps).idx i x).val
      let b := ((axisB c o r cps).idx i y).val
      if pick r a b = pick r b a + c.frame.len q i * e.val then 1 else 0 := by
  unfold entries Frame.entries Frame.kernel
  rw [Stamp.tile_nil _ rfl, Osc.extract_apply, foot, foot, Osc.powerIx, rowIx, rowIx,
    Osc.ex_apply, powers]
  change AddMonoidAlgebra.coeff ((MvPolynomial.X o ^ c.frame.len q i) ^ e.val * _) _ = _
  rw [← pow_mul, mul_comm (MvPolynomial.X o ^ _), ← pow_add, MvPolynomial.coeff_X_pow]
  exact if_congr ((Finsupp.single_injective _).eq_iff.trans eq_comm) rfl rfl

theorem quote_eq :
    quote c o r t d q k = ⨆ cap,
      c.reader.read (A c o r cap) (B c o r cap) (tag N t d q k)
        (entries c o r cap t d q k) := rfl

end Raw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip
