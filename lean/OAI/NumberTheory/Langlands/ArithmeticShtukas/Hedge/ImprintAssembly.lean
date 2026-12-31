module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Imprint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.GapEvalAPI
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.WspLaws.WspEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.Metric
import OAI.NumberTheory.Langlands.Intrinsic

/-!
# Imprint assembly

The wire tangent criterion reads the stabilizer of an evaluation point
from tangent distances. With a bond, horizontal annihilator correspondence and
invariance of tangent distance at the matched evaluation, we can transfer the criterion.
We also use P2 intrinsic recovery of finite-place labeling data from stabilizers (+ the
Galois projection, held fixed).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
open ArithmeticIntersections Arith FundamentalCurve Tower

variable {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R}
  {T : Tower B} [T.Valid] {ξ : Back T E} [(turn T ξ).Valid]

section Tangent

private theorem align_tan [TangentAPI] {R S : Arith} [R.IsDense] [R.NeutralTensor] [S.NeutralTensor]
    {a : Reversal R S} {v : R.Place} {w : S.Place}
    {G : Type} [Group G] {D : R.wires.SubRightAct G} {D' : S.wires.SubRightAct G}
    (h : Aligns a D D') {k : a.Reflects v w}
    (s : Specialization v) (t : Specialization w) [s.Good] [t.Good]
    {e : v.Eval} {e' : w.Eval} (m : k.Matches e e') {z : G} (u : D'.TanStab t e' z) :
    D.TanStab s e z := by
  intro X p hp
  have d := u _ _ ((h.mem p).mpr hp)
  rw [h.eval z p hp] at d
  exact (m.tanDist_cut s t _ _ _).symm.trans d

variable [EvalGapKit] [HaveSpectrum] [HaveCanSpec] [HaveCompact]

private theorem stab_iff {p} (e : MotionEval T.K p) (z : T.Z) :
    z ∈ e.stab ↔ T.D.TanStab (B.prime p).canSpec e z := by
  let L := (Level.full : T.Level)
  let x := L.compactPt (some p) e
  rw [e.stab_eq]
  change z • x = x ↔ _
  have k : T.D.restrictSpec (show (B.prime p).Eval from e).point = x.pt.toPoint :=
    (Level.point_compactPt (L := L) (some p) e).symm
  have m : T.D.WspLaws := L.structured.toWspLaws
  rw [m.tanStab_iff _ k]
  change z • x = x ↔ (z • x).pt = x.pt
  exact Level.CompactPt.pt_injective.eq_iff.symm

private theorem equal_stab [TangentAPI] (h : Bond r T ξ) {p}
    (e : MotionEval T.K p) (e' : MotionEval (turn T ξ).K p)
    (m : (h.dual.prime p).Matches e e') :
    e.stab = e'.stab := by
  ext z
  exact (stab_iff e z).trans (Iff.trans
    ⟨align_tan h.full.2 _ _ m.symm, align_tan h.full.1 _ _ m⟩
    (stab_iff e' z).symm)

end Tangent

variable [HaveCompact]
section Read
variable [HaveStabilizers]

private theorem stab_of {p} (e : MotionEval T.K p) :
    (T.primePt p e).D.toSubgroup = e.stab :=
  e.stab_eq.symm

private theorem equal_read {p}
    (e : MotionEval T.K p) (e' : MotionEval (turn T ξ).K p)
    (u : e.stab = e'.stab) :
    FinPrint.read (T.primePt p e) = FinPrint.read ((turn T ξ).primePt p e') := by
  let x := T.primePt p e
  let y := (turn T ξ).primePt p e'
  have s := (stab_of e).trans (u.trans (stab_of e').symm)
  have h (z : T.Z) : z ∈ x.D ↔ z ∈ y.D :=
    (congrArg (z ∈ ·) s).to_iff
  have d : x.D = y.D := SetLike.ext h
  have a : x.abv = y.abv :=
    PlacePt.abv_unique (fun r => (y.rational_abv r).symm)
      (fun z hz => PlacePt.abv_gal ((h z).mp hz))
  exact congrArg₂ FinPrint.mk a d

/-- Matched evaluation points give the same finite-place record. -/
public theorem Imprint.read_eq {h : Bond r T ξ} (u : Imprint h) {p}
    (e : MotionEval T.K p) (e' : MotionEval (turn T ξ).K p)
    (m : (h.dual.prime p).Matches e e') :
    FinPrint.read (T.primePt p e) = FinPrint.read ((turn T ξ).primePt p e') :=
  equal_read e e' (u.stab e e' m)

private theorem mem_iff (T : Tower B) [T.Valid] (F : FinPrint T.K) :
    F ∈ fins T.K ↔ ∃ p, ∃ e : MotionEval T.K p, FinPrint.read (T.primePt p e) = F := by
  constructor
  · rintro ⟨x, q, hx, rfl⟩
    obtain ⟨p, rfl⟩ := FinPlace.ratEquiv.symm.surjective q
    have : x ∈ Set.range (T.primePt p) := by rw [T.range_primePt]; exact hx
    obtain ⟨e,rfl⟩ := this
    exact ⟨p,e,rfl⟩
  · rintro ⟨p,e,rfl⟩
    exact ⟨_, _, T.rational_primePt p e, rfl⟩

end Read

public theorem Bond.imprint_of [EvalGapKit] [HaveSpectrum] [HaveCanSpec] [EvalSimplex] [TangentAPI]
    (h : Bond r T ξ) : Imprint h where
  stab := equal_stab h
  fins_eq := by
    intro _
    ext F
    refine (mem_iff T F).trans (Iff.trans ?_ (mem_iff (turn T ξ) F).symm)
    constructor
    · rintro ⟨p,e,rfl⟩
      have m := (h.dual.prime p).matches_eval e
      exact ⟨p, _, (equal_read e _ (equal_stab h e _ m)).symm⟩
    · rintro ⟨p,e,rfl⟩
      have m := (h.dual.prime p).symm.matches_eval e
      exact ⟨p, _, equal_read _ e (equal_stab h _ e m.symm)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
