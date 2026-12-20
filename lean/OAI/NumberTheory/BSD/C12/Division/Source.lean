module

public import OAI.NumberTheory.BSD.C12.Division.Window
public import OAI.NumberTheory.BSD.C12.Division.Zoom
public import OAI.NumberTheory.BSD.C12.Diag.Sum
public import OAI.NumberTheory.BSD.C12.Diag.ZRow
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.C12.Amp.VB
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.C12.Amp.BLex
import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C12.Division

open AC Filter
open scoped Topology

section
variable {ι : Type} {v : Ultrafilter ι} {A : ι → AC} {B : AC}

/-- Rank-one families with slope brackets converging to a common value. -/
def Pins (v : Ultrafilter ι) (X : ∀ i, (A i).Bundle) (s : ℝ) : Prop :=
  ∃ lo hi : ι → ℝ, Tendsto lo v (𝓝 s) ∧ Tendsto hi v (𝓝 s) ∧
    ∀ i, (X i).rank = 1 ∧ (X i).SlopesLE (hi i) ∧ (X i).SlopesGE (lo i)

private lemma call_law (X : B.Bundle) : X.law.call = X.call := X.closed_D.call_law
private lemma put_law (X : B.Bundle) : X.law.put = X.put := X.closed_D.put_law
private lemma mass_law (X : B.Bundle) : X.law.mass = X.rank := X.closed_D.mass_law

variable {X : ∀ i, (A i).Bundle} {s : ℝ}

lemma Pins.ui (h : Pins v X s) : UI v X := by
  obtain ⟨lo, hi, tl, th, b⟩ := h
  refine ⟨⟨1, Eventually.of_forall fun i => ?_⟩, fun ε he => ?_⟩
  · rw [mass_law, (b i).1]
  · obtain ⟨T, hT⟩ := exists_gt |s|
    obtain ⟨l, r⟩ := abs_lt.mp hT
    refine ⟨T, ?_⟩
    filter_upwards [tl.eventually_const_le l, th.eventually_le_const r] with i h1 h2
    rw [call_law, put_law, ((b i).2.1.mono h2).call_eq, ((b i).2.2.mono h1).put_eq, zero_add]
    exact he.le

lemma Pins.limit [∀ i, (A i).Tensor] [B.Tensor]
    {P : Transport v A B} {x : B.Bundle}
    (h : Pins v X s) (k : P.Link X x) :
    x.rank = 1 ∧ x.Semistable s := by
  obtain ⟨lo, hi, tl, th, b⟩ := h
  refine ⟨?_, x.semistable_iff_slopes.mpr ⟨?_, ?_⟩⟩
  · apply tendsto_nhds_unique k.tendsto_rank
    exact tendsto_const_nhds.congr fun i => (b i).1.symm
  · show x.call s = 0
    rw [← call_law]
    apply tendsto_nhds_unique (k.tendsto_law.law_call' th)
    exact tendsto_const_nhds.congr fun i => by rw [call_law, (b i).2.1.call_eq]
  · show x.put s = 0
    rw [← put_law]
    apply tendsto_nhds_unique (k.tendsto_law.law_put' tl)
    exact tendsto_const_nhds.congr fun i => by rw [put_law, (b i).2.2.put_eq]

end

open Deck Screen AG C11
open RankCircuits.EC (Geo)

section
variable [stage.GradeAPI] (E : Geo)

lemma testLine_doubled (J : Scope) {r : MarkRow} (hr : AGRow true .M r) (k : ℤ) :
    stage.Rel
      (widthLine E J (k • (2 • FMat.outer r)))
      ((k * 2) • testLine E J r) := by
  rw [mul_smul]
  exact (stage.rel_line_zsmul E _ J (hr.outer.nsmul 2) k).trans
    ((stage.rel_line_two_outer E _ J hr (.inl Kalg.I_sq)).zsmul k)

variable {a : ℕ}

lemma unary_testLine (p : Slot a false) (k : ℤ) :
    stage.Rel
      (widthLine E {p.i} (k • p.i.sq))
      (k • testLine E {p.i} p.i.row) := by
  have h : AGRow true .M p.i.row := p.ci ▸ p.i.agRow
  exact (stage.rel_line_zsmul E _ _ h.outer k).trans
    ((stage.rel_line_outer E _ _ h (.inl Kalg.I_sq) p.i.pureRow).zsmul k)

lemma pair_testLine (p q : Slot a true) (n : ℕ) :
    let i := (p.row n).i
    let j := (q.row n).i
    let s := pairShape p.i q.i n
    let J : Scope := {i} ∪ {j}
    stage.Rel
      (widthLine E J (-s.p))
      (step n (-2) • testLine E J (i.row + j.row)) := by
  intro i j s J
  have h : AGRow true .M i.row := (p.row n).ci ▸ i.agRow
  have h' : AGRow true .M j.row := (q.row n).ci ▸ j.agRow
  rw [step, mul_comm, mul_neg, ← neg_mul]
  have t := testLine_doubled E J (h.add h') (-(N n : ℤ)^2)
  rw [neg_smul] at t
  exact t

end

variable {G : PhaseGroup} {D : Deck G} {I : Type} {a : ℕ}

abbrev Board (I : Type) := Σ _ : ℕ, I

structure Source (s : D.Screen I) (E : Geo) (v : Fin (4*a) → Multi a)
    (S : Screen.Sum u (fun _ => s)) where
  hasLines (J : Scope) : (widthChart E J).X.HasLines
  w (n : ℕ) : s.Window E v (eps n)

namespace Source

variable {s : D.Screen I} {E : Geo} {v : Fin (4*a) → Multi a}
variable {S : Screen.Sum u (fun _ => s)} (R : Source s E v S)
variable (p : Slot a true)

/-- Row family. -/
@[implicit_reducible]
def full (n : ℕ) : s.Full (widthChart E {plain p.i}) p.f :=
  (R.w n).gen (p.row n)

variable {p} (z : p.f.Zs (Board I) G)

/-- Row family in the view of a flat rotation. -/
@[implicit_reducible]
def F (p : Slot a true) (z : p.f.Zs (Board I) G) (n : ℕ) :
    BLex (widthChart E {plain p.i}) s.B :=
  (R.full p n).eval (z.row n)

variable (p)

lemma line (n : ℕ) : (R.F p z n).IsLine s.k :=
  (R.w n).line (p.row n) (z.row n)

variable [stage.GradeAPI]

/-- Slope estimate for a width probe at this multiple. -/
lemma pins (k : ℤ) (W : ℕ → Width)
    (hw : ∀ n, GoodWidthIn {plain p.i} (W n))
    (e : ∀ n, W n = step n k • (plain p.i).sq) :
    Pins u (fun n => (R.F p z n).eval (W n))
      (k * ‖p.vec v (z.lim S.screen.u)‖^2) := by
  have hz := z.tendsto_row_lim u (fun _ => s.u)
  have hc := tendsto_center p v k hz
  have hr := tendsto_radius p k hz
  have lo := hc.sub hr
  have hi := hc.add hr
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine ⟨_, _, lo, hi, fun n => ?_⟩
  let L := step n k • testLine E {plain p.i} (plain p.i).row
  have rel : stage.Rel (widthLine E {plain p.i} (W n)) L := by
    rw [e n]
    exact unary_testLine E (p.row n) _
  let b : (R.F p z n).eval (W n) ≅ᵦ (R.F p z n).sec L :=
    ((R.F p z n).evalIso (hw n)).trans ((R.F p z n).homIso rel.iso.vb)
  constructor
  · exact b.rank_eq.trans
      (((R.line p z n).exact.rank_sec (R.hasLines _) L).trans (R.line p z n).rank)
  · rw [b.slopesLE_iff, b.slopesGE_iff]
    exact (R.w n).slopes (p.row n) (z.row n) (step n k)

lemma ui (U : Width) :
    UI u (fun n => (R.F p z n).eval (wt p.i U n)) := by
  obtain ⟨k, e⟩ := wt_steps p.hi U
  exact (R.pins p z k _ (fun n => wt_good n p.hi U) e).ui

lemma tendsto_pair (q : Slot a true) (z' : q.f.Zs (Board I) G)
    (hne : p.i ≠ q.i) :
    let i := plain p.i
    let j := plain q.i
    let J : Scope := {i} ∪ {j}
    let H n := (R.F p z n).box J (R.F q z' n)
    (∀ n, (H n).IsLine s.k) →
    Tendsto (fun n => ((H n).rawEval (-(pairShape p.i q.i n).p)).mass) u
      (𝓝 (-2 * ‖p.vec v (z.lim S.screen.u) + q.vec v (z'.lim S.screen.u)‖^2)) := by
  intro i j J H h
  let L := testLine E J (i.row + j.row)
  have e := plain_ne (p.hi.trans q.hi.symm) hne
  have t := tendsto_mixed p v q (d := fun n => ((H n).sec L).mass)
    (z.tendsto_row_lim u (fun _ => s.u)) (z'.tendsto_row_lim u (fun _ => s.u))
    (fun n => (R.w n).pair (p.row n) (q.row n) e (z.row n) (z'.row n))
  apply (t.const_mul (-2)).congr
  intro n
  have rel : stage.Rel (widthLine E J (-(pairShape p.i q.i n).p))
      (step n (-2) • L) := pair_testLine E p q n
  have d := ((h n).exact.isDegree (R.hasLines J)).zsmul (step n (-2)) L
  simp only [BLex.delta, (h n).mass, sub_zero, zsmul_eq_mul] at d
  refine Eq.trans ?_ (((H n).homIso rel.iso.vb).mass_eq.trans d).symm
  rw [step, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_pow,
    Int.cast_natCast, mul_assoc]

abbrev four (i : Axis) (n : ℕ) := (N n : ℤ)^2 • (4 • (plain i).sq)

/-- A family at the flat screen with the two probes tracked. -/
structure Tracks (F₀ : BLex (widthChart E {p.i}) S.B) : Prop where
  exact : F₀.Exact
  linear : F₀.IsLinear S.k
  probes :
    ∃ (l : S.outer.Link (fun n => (R.F p z n).eval 0) (F₀.eval 0))
      (m : S.outer.Link (fun n => (R.F p z n).eval (four p.i n)) (F₀.eval (4 • p.i.sq))),
      ∀ t ∈ marks E (4 • p.i.sq), l.relHom m
        (fun n => (R.F p z n).act 0 (four p.i n) (pullM (zoom {p.i} n) t))
        (F₀.act 0 (4 • p.i.sq) t)

namespace Tracks

variable {R p z} {F₀ : BLex (widthChart E {p.i}) S.B}

lemma line (h : R.Tracks p z F₀) : F₀.IsLine S.k := by
  obtain ⟨l, _⟩ := h.probes
  have b := (R.pins p z 0 (fun _ => 0) (fun _ => .zero) (by simp [step])).limit l
  rw [Int.cast_zero, zero_mul] at b
  let e := F₀.evalIso (W := 0) .zero
  have w : widthLine E {p.i} 0 = 0 := stage.line_zero ..
  rw [Bundle.semistable_iff_slopes, e.rank_eq, e.slopesLE_iff, e.slopesGE_iff,
    ← Bundle.semistable_iff_slopes, BLex.rawEval, w] at b
  exact ⟨h.linear, h.exact, b.1, b.2⟩

lemma mass_four (h : R.Tracks p z F₀) :
    (F₀.eval (4 • p.i.sq)).mass = 4 * ‖p.vec v (z.lim S.screen.u)‖^2 := by
  obtain ⟨_, m, _⟩ := h.probes
  have b := (R.pins p z 4 (four p.i) (fun _ => (Recipe.Shape.four_good _).zsmul _)
    (fun n => by
      rw [four, step, mul_comm (4 : ℤ), mul_smul,
        ← natCast_zsmul _ (4 : ℕ)]
      norm_num)).limit m
  rw [b.2.1, b.1, mul_one, Int.cast_ofNat]

end Tracks

end Source
end OAI.NumberTheory.BSD.C12.Division
