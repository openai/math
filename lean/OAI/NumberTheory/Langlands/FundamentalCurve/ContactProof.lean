module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.BillActual
import OAI.NumberTheory.Langlands.FundamentalCurve.Band.BillDown
import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Bank
import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Charge

/-! # Contact density assembly -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Vertical _root_.MeasureTheory TimeGroup _root_.Filter
open scoped Ac


namespace Band

variable {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} [BillCore]
    (A : T.Atlas) [A.Valid] [A.Unit] {w : NNReal} {P Q : Scalar}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


variable (L : T.Level) (hi : i ≠ y)

omit [A.Unit] in
private theorem lit (S : Scene y L .all) (hs : S.Good) (j : J) (w) (P : Scalar) :
    ∃ x, S.see x = wall A j w P := by
  rw [hs.shows]
  cases L with
  | full => exact (hs.shows _).mp (S.shows_full.mp hs.shows _)
  | lie q =>
    rw [wall_notch A j q,T.mem_stages]
    intro k
    by_cases n : k = j
    · subst k
      exact (T.axis_stage ..).mpr ((A.proj_isTape _).mem_kernel w.property _)
    · exact T.const_le_stage _ _ (T.axis_const n _)

omit [BillCore] [SecondCountableTopology T.K] [B.Valid] [T.Valid] in
private theorem dust (r : Scalar) {e : T.Active y} (d : e.Diagonal) :
    (here L hi r).pat ≤ 0 ∧
    witnessLine d (here L hi r).pat = d.negative i hi (r.pull 1) := by
  classical
  let p := (here L hi r).pat
  let R := r.pull (1 : T.K →ₜ* Unit)
  have pe j : p.val j = if j.1 = i then -R.toFun else 0 := rfl
  have n (j z) : p.val j z ≤ 0 := by
    rw [pe]; split
    · exact neg_nonpos.mpr (R.nonneg z)
    · exact le_rfl
  have g j : p.gain j = 0 := by
    ext z
    exact max_eq_right (n ..)
  have l j z : p.loss j z = -p.val j z := max_eq_left (neg_nonneg.mpr (n ..))
  refine ⟨n,?_⟩
  change witnessLine d p = _
  simp only [witnessLine,g,Lines.zero,zero_add]
  rw [finsum_eq_single _ (⟨i,hi⟩ : {i // i ≠ y})]
  · have h : p.loss ⟨i,hi⟩ = R := by
      ext z
      rw [l,pe,ite_eq_left rfl,Pi.neg_apply,neg_neg]
    rw [h]
  · intro j ne
    have h : p.loss j = 0 := by
      ext z
      rw [l,pe,ite_eq_right (fun a => ne (Subtype.ext a)),Pi.zero_apply,neg_zero]; rfl
    rw [h]
    exact Lines.negative_zero _

private theorem collect {k}
    (h : ∀ {P Q : Scalar} {w : NNReal}, P.mass + Q.mass < w →
      ∀ z, Formula A y i k w P Q z) : Contact A k hi where
  formula := h
  axis := wall_axis A
  congr_ae j _ := wall_congr A j
  realized hq hc _ _ d _ := realized A hi _ d hq hc h
  scene {P Q} hq hc {e} _ d _ {L} S hs hw := by
    obtain ⟨m,g⟩ := hw
    choose lift hl using lit A L S hs
    have t j w P := (g.cut (lift j w P)).trans
      (congrArg e.cut (hl j w P) : _ = screen A e j P w)
    refine ⟨fun w => lift i w P,fun w => lift y w Q,
      Budget.down m g.cutExact ?_ ?_,fun _ => hl ..,fun _ => hl ..⟩
    · intro r
      rw [← hs.lines.zero,hs.lines.le_iff]
      exact fun j => Eventually.of_forall ((dust L hi r d).1 j)
    · simp only [t,g.line,(dust L hi _ d).2]
      exact realized A hi _ d hq hc h

end Band

open Band

public theorem HaveContactDensity.make [BillCore] : HaveContactDensity := by
  constructor
  intro _ _ _ _ _ _ A _ _
  have t := tariff A (show false ≠ true by decide)
  exact ⟨_, t.price_cont,t.price_ramp,fun hi =>
    collect A hi (fun hw z => t.formula _ _ (fun _ => length_bank_uniform A hi z hw.le))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
