module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Path
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.FreezeLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Dini
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Reading
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ReadingAPI
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
import OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped

/-!
# Fixed ambient data for variation

A 'world' chooses the PSD direction, center, recovery and run.
Read off vertical degree bounds for rank variations in returns.
Identify clamped pressure.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Walk
open Filter Topology DualVar Drift OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
  [Finite D] {G : Sheet} [G.Length]

/-- Data fixed throughout most of the variation argument. -/
structure World (s : Kit) (Ω : Samples) {D C : Type} (a : D → C)
    (G : Sheet) [G.Length] where
  r : Run s Ω a G.Cut
  R : Reading D G.Cut
  host : G.Cut
  law : r.Law R host
  recover : r.Recovery R host
  g : HMat D
  Y : HMat D
  hy : 0 ≤ Y


namespace World
variable (w : World s Ω a G)

/-- Uncentered vertical degree. -/
def v : Deg G.Cut ℝ := w.R.v w.Y

def c : ℝ := ⟪w.g, w.Y⟫

/-- Centered vertical degree. -/
def vertical : Deg G.Cut ℝ := w.v.shift (-w.c)

def horiz (K T : G.Cut) : QCol D → Deg G.Cut ℝ :=
  w.R.hCentered K T w.g

abbrev frame (i : w.r.Idx) := Frame (w.r.stage i) w.g

def H {i} (F : w.frame i) := w.horiz (w.r.eval i F.K) (w.r.eval i F.T)


lemma weak : w.v.Weak := by
  let := Fintype.ofFinite D
  obtain ⟨x, hx⟩ := HMat.exists_sum_cov_fintype w.hy
  unfold v
  rw [← hx]
  exact w.recover.toLaw.weak_v_sum _ _

lemma vertical_feasible : w.vertical.Feasible :=
  w.weak.feasible.shift _

variable {i : w.r.Idx} {T : Stage s Ω a}

lemma order (F : w.frame i) : w.r.eval i F.K ≤ w.r.eval i F.T :=
  w.law.mono i F.input.le

lemma H_feasible (F : w.frame i) (x : QCol D) : (w.H F x).Feasible :=
  (((w.law.full x).weak.feasible).shift _).restrict
    ⟨_, (w.recover.ok i F.K).reg x, le_rfl, w.order F⟩


variable [s.Law]

lemma upper [s.FirstVar] {f : T.Tpl → G.Cut} (hh : w.r.Contains T f) (A) :
    Upper (fun t : ℝ => T.ρ (t • w.Y) A) 0 (w.v.deg (f A)) := by
  let := Fintype.ofFinite D
  obtain ⟨x, hx⟩ := HMat.exists_sum_cov_fintype w.hy
  intro b hb
  have h : ∑ i, T.h 0 (x i) A < b := by
    simp_rw [← hh.deg w.law]
    rw [← w.recover.toLaw.vdeg_sum _ _ (hh.ok w.law A), hx]
    exact hb
  simpa only [hx, zero_add, zero_smul] using T.slope_upper T.zero_mem_dom A x h

lemma return_at [Finite C] [s.FirstVar] [s.PosReturn]
    (e : (w.r.stage i).Ext T) {Z : HMat D} (hz : Z.PosDef) :
    ∃ f : T.Tpl → G.Cut,
      Monotone f ∧ (∀ B, f (e.lift B) ≤ w.r.eval i B) ∧
      (∀ A, w.v.Reg (f A)) ∧
      (∀ A, len (f A) = T.ρ Z A) ∧
      ∀ A, Upper (fun t : ℝ => T.ρ (Z + t • w.Y) A) 0 (w.v.deg (f A)) := by
  obtain ⟨S, d, r, hm, hle, he⟩ := Kit.PosReturn.reset T hz
  obtain ⟨g, hh, hg⟩ := w.law.extend i (e.trans d)
  have hn := hh.mono w.law
  refine ⟨fun A => g (r A), hn.comp hm, ?_, fun A => hh.ok w.law _, ?_, ?_⟩
  · intro B
    rw [← hg, Stage.Ext.trans_lift]
    exact hn (hle _)
  · intro A
    rw [hh.rank w.law, he _ le_rfl, add_zero]
  · intro A
    refine (w.upper hh (r A)).shift fun t ht => ?_
    rw [zero_add, he _ (smul_nonneg ht w.hy)]


variable [s.CostLimit] {N : Type} [Fintype N]

lemma pressure (F : w.frame i) {p : Pens N (w.r.stage i).Tpl}
    (hp : p.Nonneg) (q : Pair D) :
    F.pressure p (0,q) = (w.H F q.1).P (p.map (w.r.eval i)) q.2 := by
  let D₁ := w.R.h q.1
  let K := w.r.eval i F.K
  let J := w.r.eval i F.T
  change (w.r.stage i).clamp _ _ _ _ _ _ =
    ((D₁.restrict fun x => x ∈ Set.Icc K J).shift _).P _ _
  rw [Deg.P_shift, ← sub_eq_add_neg]
  refine tendsto_nhds_unique_of_eventuallyEq
    ((w.r.stage i).tendsto_clamped (w.r.stage i).zero_mem_dom q.1 hp _ F.input.le)
    ((w.law.full q.1).weak.tendsto_clamped ((w.recover.ok i F.K).reg _)
      ((w.recover.ok i F.T).reg _) (w.order F) (p := p.map _) hp _) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  unfold Stage.clamped Deg.clamped
  rw [← w.law.pressure i _ ((hp.push ht F.K).push ht F.T), Pens.map_push, Pens.map_push,
    ← w.law.rank]

variable [LE N] {m : Move N}

lemma diffAt (F : w.frame i) (hm : m.Ok) (B : N → (w.r.stage i).Tpl)
    (A) (q : Pair D) :
    F.diffAt m B A (0,q) =
      deltaAt (w.H F) (w.r.eval i ∘ B) m (w.r.eval i A) q := by
  rw [Frame.diffAt, w.pressure F (pen_nonneg hm B _), w.pressure F (pen_nonneg hm B _)]
  simp only [deltaAt, Move.pen, Pens.map_push]
  rfl

lemma diff (F : w.frame i) (hm : m.Ok) (B : N → (w.r.stage i).Tpl)
    (q : Pair D) :
    F.diff m B (0,q) = delta (w.H F) (w.r.eval i ∘ B) m q :=
  w.diffAt F hm B _ _

end World
end OAI.NumberTheory.BSD.RADCOM.C10.Walk
