module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Ticket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-! Box kernel cuts in the joined subsystem. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open ArithmeticIntersections Arith FundamentalCurve Tower

abbrev Note := Box (1/50)

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

structure Shade (d : Donor T.K) where
  area : Set T.K
  ms : MeasurableSet area
  steady : ∀ g ∈ d.good, ∀ x, x*g ∈ area ↔ x ∈ area

@[expose] def whole (d : Donor T.K) : Shade d :=
  ⟨_,.univ,fun _ _ _ => Iff.rfl⟩

variable {d : Donor T.K} (s : Shade d)

lemma Shade.right {g} (hg : g ∈ d.good) (i : Note) :
    (i.bar s.ms).right (1,g) = i.bar s.ms := by
  ext z
  rw [Profile.right_apply]
  let y := z*((1,g) : T.Z)⁻¹
  have e : (y.1.toAdd ∈ i.band.region ∧ y.2 ∈ s.area) ↔
      z.1.toAdd ∈ i.band.region ∧ z.2 ∈ s.area :=
    and_congr (by simp [y]) (s.steady _ (d.good.inv_mem hg) _)
  by_cases h : z.1.toAdd ∈ i.band.region ∧ z.2 ∈ s.area
  · exact (i.bar_mem s.ms (e.mpr h)).trans (i.bar_mem s.ms h).symm
  exact (i.bar_notMem s.ms (e.not.mpr h)).trans (i.bar_notMem s.ms h).symm

lemma Shade.mass (i : Note) : (i.bar s.ms).mass ≤ i.mass := by
  rw [Box.mass_bar]
  exact mul_le_of_le_one_right i.mass_pos.le MeasureTheory.measureReal_le_one

local notation "L" => Level.full (T := T)
variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]
  [HaveUnaryTape]

-- argument order
variable (A : T.Atlas) [A.Valid]

@[expose] def chord (A : T.Atlas) [A.Valid] (s : Shade d) (i : Note) (u : NNReal) :
    (Choir d).pred (A.isTape.wire u) :=
  ⟨A.isTape.kernel u (i.bar s.ms), by
    refine T.mem_atLevel.mpr fun g hg => (L).D.sub.incl.injective ?_
    change (L).D.sub.incl ((L).D.action.act (1,g) _) = _
    rw [← (L).D.eval_incl,A.isTape.onWires.incl_kernel]
    exact (A.isTape.eval_kernel u.property _ _).trans (congrArg _
      (s.right (d.joined_good hg) i))⟩

variable (i : Note) (u : NNReal)

lemma chord_hall :
    hall d (chord A s i u) = A.label.kernel u (i.bar s.ms) :=
  A.isTape.onWires.incl_kernel u _

variable [LengthComplete B.R.G]

lemma whole_hall :
    hall d (chord A (whole d) i u) = (A.tape.evG i u).ker :=
  (chord_hall _ _ _ _).trans (A.labelValid.kernel_profile A.tapeValid u.property i)

lemma chord_delta [A.Unit] {j : Note} (band : i.band = j.band) (age : i.age ≤ j.age) :
    rk (chord A s i u) - rk (chord A s j u) ≤ j.mass - i.mass := by
  rw [← (hall d).rk_app, ← (hall d).rk_app (chord A s j u),chord_hall,chord_hall]
  have h := (A.labelValid.kernel_laws A.tapeValid u.property).gap_le
    (i.bar s.ms) (j.bar s.ms)
  rw [A.mult,one_mul,Profile.mass_sub_of_le
    (Box.bar_mono s.ms s.ms ⟨band.le,age⟩ le_rfl),
    Box.mass_bar,Box.mass_bar,← sub_mul] at h
  have p : i.mass ≤ j.mass := by
    rw [Box.mass, Box.mass,band]
    exact mul_le_mul_of_nonneg_right age j.band.len_pos.le
  exact (sub_le_sub_left (rk_mono inf_le_right) _).trans (h.trans
    (mul_le_of_le_one_right (sub_nonneg.mpr p) MeasureTheory.measureReal_le_one))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
