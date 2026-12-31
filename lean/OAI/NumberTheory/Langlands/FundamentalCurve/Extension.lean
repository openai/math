module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.PointPersistence
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitPersistence
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
public import OAI.NumberTheory.Langlands.BraidPersistence
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpot

import OAI.NumberTheory.Langlands.PersistenceAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition

/-! P3 det:axis(4), persistence of windows. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

/-- Strictness on rational inputs preserved and reflected, pointwise. -/
public structure StrictPass {R S : Arith} (i : Map R S) : Prop where
  onto : Function.Surjective (fun x : Point S => x.restrict i)
  rat {A B : R.Bundle} {f} : A.Rat B f → (i.bundle A).Rat (i.bundle B) (i.g.map f)
  point {A B : R.Bundle} {f} : A.Rat B f → ∀ y : Point S,
    (i.bundle A).StrictAt (i.bundle B) y (i.g.map f) ↔ A.StrictAt B (y.restrict i) f
  strict {A B : R.Bundle} {f} : A.Rat B f →
    ((i.bundle A).Strict (i.bundle B) (i.g.map f) ↔ A.Strict B f)

namespace Tower.Level

variable {B B' : Base} [B.R.NeutralTensor] [B'.R.NeutralTensor] {T : Tower B}
variable {m : Map B.R B'.R} {h : m.Strong} {L : T.Level}

local notation "L'" => L.map B' m
local notation "H₀" => L.horiz false
local notation "H₁" => horiz L' false

/-- Active unary persistence under extension; tap the extended horizontal. -/
@[expose] public def Tap (i : BasedMap (H₀).F (h.neutral.seq (H₁).F)) : Prop :=
  ∀ ⦃X : B.R.N⦄ (p : L.D.sub.sys.pred X),
    (H₁).realize.cut (i.cut ((H₀).cut p)) = h.wireEmb p.val

/-- Consequences: point restriction along the category map coincides with that of
P2 spectrum persistence, and compact-orbit window readings preserved. -/
public structure TapLaw (i : BasedMap (H₀).F (h.neutral.seq (H₁).F)) :
    Prop where
  square : Nonempty ((i.toBasedTMap.seq ((H₁).realize.toBasedTMap.restrict h.neutral)).Iso
    ((H₀).realize.toBasedTMap.seq h.neutralBased.toBasedTMap))
  pull (y : (L').Spec) : y.restrict i.toMap = L.D.pullSpec (L').D m y
  trace (y : (L').CompactPt) (x : L.CompactPt) (he : y.point.restrict i.toMap = x.point)
      (X : L.H.C) : y.trace (i.c X) = x.trace X
  q (y : (L').CompactPt) (x : L.CompactPt) (he : y.point.restrict i.toMap = x.point)
      {A D : L.H.Bundle} {f} (hf : A.Rat D f) (t : ℝ) (ht : 0 < t) :
    y.q (i.bundle A) (i.bundle D) (i.g.map f) t = x.q A D f t
  pole (y : (L').CompactPt) (x : L.CompactPt) (he : y.point.restrict i.toMap = x.point)
      {A D : L.H.Bundle} {f} (hf : A.Rat D f) :
    y.trace ((i.bundle A).domain (i.bundle D) (i.g.map f)).quot =
      x.trace (A.domain D f).quot
  depth (y : (L').CompactPt) (x : L.CompactPt) (he : y.point.restrict i.toMap = x.point)
      {A D : L.H.Bundle} {f} (hf : A.Rat D f) :
    y.depth (i.bundle A) (i.bundle D) (i.g.map f) = x.depth A D f

-- Sandwich strictness using point surjections.
private theorem pass {R S : Arith} (i : Map R S)
    (h : Function.Surjective (Point.restrict i)) : StrictPass i := by
  have point {A D : R.Bundle} {f} (hf : A.Rat D f) (y : Point S) :
      (i.bundle A).StrictAt (i.bundle D) y (i.g.map f) ↔ A.StrictAt D (y.restrict i) f := by
    have de : (i.bundle A).obsDefect (i.bundle D) y (i.g.map f) = A.obsDefect D (y.restrict i) f := by
      unfold Bundle.obsDefect
      rw [i.domain hf]
      exact y.iso (i.exactC.rightExact.quotComp_isIso _).iso
    exact ⟨fun k => ⟨hf, de.symm.trans k.eq⟩, fun k => ⟨i.rat hf, de.trans k.eq⟩⟩
  refine ⟨h, fun hf => i.rat hf, point, ?_⟩
  intro A D f hf
  constructor
  · refine fun k => ⟨hf, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := h x
    exact (point hf y).mp (k.strictAt y)
  · exact fun k => ⟨i.rat hf, fun y => (point hf y).mpr (k.strictAt _)⟩

private theorem done_iff (x : L.CompactPt) (X : L.H.C) (s : ℝ) :
    x.Done X s ↔ (⨆ d, ENNReal.ofReal (x.trace X d)) ≤ ENNReal.ofReal (x.trace X s) := Iff.rfl

private theorem depth_pos [B.R.Spot] (x : L.CompactPt)
    (A D : L.H.Bundle) (f : Mor A.gen D.gen) {s : ℝ} (hs : 0 < s) :
    s ≤ x.depth A D f ↔ 0 ≤ x.depth A D f ∧ x.q A D f s = 0 := by
  have e (h : 0 ≤ x.depth A D f) : x.q A D f s = 0 ↔ s ≤ x.depth A D f :=
    x.eval.spot.q_eq_zero (x.eval.spot.strict_iff.mpr h) hs
  refine ⟨fun h => ?_, fun k => (e k.1).mp k.2⟩
  have h' := (EReal.coe_nonneg.mpr hs.le).trans h
  exact ⟨h', (e h').mpr h⟩

private theorem bounds {x y : EReal} (h : ∀ s : ℝ, s ≤ x ↔ s ≤ y) : x = y := by
  rcases lt_trichotomy x y with l|e|g
  · obtain ⟨s,l,r⟩ := EReal.exists_between_coe_real l
    exact False.elim (l.not_ge ((h s).mpr r.le))
  · exact e
  · obtain ⟨s,l,r⟩ := EReal.exists_between_coe_real g
    exact False.elim (l.not_ge ((h s).mp r.le))

variable [ResolutionAPI false] [BasedUniqueAPI]
    {i : BasedMap (L.horiz false).F (h.neutral.seq ((L.map B' m).horiz false).F)}

private theorem Tap.square (t : Tap i) :
    Nonempty ((i.toBasedTMap.seq ((H₁).realize.toBasedTMap.restrict h.neutral)).Iso
      ((H₀).realize.toBasedTMap.seq h.neutralBased.toBasedTMap)) := by
  have v := L.D.sub.horiz_valid false (by simp)
  refine (BasedTMap.nonempty_iso_iff _ _ v.generates (by simp) (by simp)).mpr ?_
  intro X x
  obtain ⟨p,rfl⟩ := v.full x
  simp only [BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut]
  rw [v.realize_cut]
  exact t p

variable [HaveOrbitPersistence] [B'.Valid] [(T.map B' m).Valid]

private theorem Tap.pull (t : Tap i) (y : (L').Spec) :
    y.restrict i.toMap = L.D.pullSpec (L').D m y := by
  let z := (L').D.liftAmbient y
  have e := (L').structured.toSeparated.restrict_lift y
  conv => lhs; rw [← e]
  exact Point.ext (fun X => z.iso (t.square.some.c.app X))

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [CompactPersistenceAPI] [EvalMPAPI] [TraceKit B'.R] (hp : B.Preserves B' m)
include hp

private theorem Tap.trace (t : Tap i) (y : (L').CompactPt) (x : L.CompactPt)
    (he : y.point.restrict i.toMap = x.point) (X : L.H.C) :
    y.trace (i.c X) = x.trace X := by
  let v := y.label
  let e := y.eval
  have hy : (L').compactPt v e = y := y.compactPt_eval
  let w := L.compactPt v (m.eval (B.compact v) _ e)
  have hwy : (L.persistent h hp).liftPt w.pt = y.pt :=
    ((HaveOrbitPersistence.persists T h hp).lifts L v e).trans (congrArg _ hy)
  have hw : w = x := by
    apply CompactPt.point_injective
    exact ((L.persistent h hp).liftPt_eq w.pt y.pt |>.mp hwy).trans ((t.pull y.point).symm.trans he)
  funext s
  rw [← hw, ← hy]
  rw [trace_compactPt, trace_compactPt, m.trace_eval (CompactPersistenceAPI.keepCompact hp h v)]
  exact e.trace_iso (t.square.some.c.app X) s

private theorem Tap.trace_quot (t : Tap i) (y : (L').CompactPt) (x : L.CompactPt)
    (he : y.point.restrict i.toMap = x.point) {X : L.H.C} (U : Sb X) :
    y.trace (i.c.sub U).quot = x.trace U.quot := by
  rw [← t.trace hp y x he]
  exact funext (y.eval.trace_iso ((H₁).realize.c.iso (i.exactC.rightExact.quotComp_isIso U).iso))

private theorem Tap.pole (t : Tap i) (y : (L').CompactPt) (x : L.CompactPt)
    (he : y.point.restrict i.toMap = x.point) {A D : L.H.Bundle} {f} (hf : A.Rat D f) :
    y.trace ((i.bundle A).domain (i.bundle D) (i.g.map f)).quot =
      x.trace (A.domain D f).quot := by rw [i.domain hf, t.trace_quot hp y x he]

variable [HaveWindowDepth]

private theorem Tap.q (t : Tap i) (y : (L').CompactPt) (x : L.CompactPt)
    (he : y.point.restrict i.toMap = x.point)
    {A D : L.H.Bundle} {f} (hf : A.Rat D f) (s : ℝ) (hs : 0 < s) :
    y.q (i.bundle A) (i.bundle D) (i.g.map f) s = x.q A D f s := by
  rw [y.q_pos (i.rat hf) hs, x.q_pos hf hs, i.im hf, t.trace_quot hp y x he, ← t.trace hp y x he D.obj]
  rfl

variable [HaveSpot]

private theorem Tap.law (t : Tap i) : TapLaw i := by
  refine ⟨t.square, t.pull, t.trace hp, t.q hp, t.pole hp, ?_⟩
  intro y x he A D f hf
  have neg (s : ℝ) (hs : s ≤ 0) :
      s ≤ y.depth (i.bundle A) (i.bundle D) (i.g.map f) ↔ s ≤ x.depth A D f := by
    have hn := neg_nonneg.mpr hs
    rw [show (s : EReal) = -(↑(-s)) by simp, x.pole hf hn, y.pole (i.rat hf) hn,
      done_iff, done_iff, t.pole hp y x he hf]
  apply bounds
  intro s
  rcases le_or_gt s 0 with hs|hs
  · exact neg s hs
  · have zero := neg 0 le_rfl
    rw [EReal.coe_zero] at zero
    rw [depth_pos y _ _ _ hs, depth_pos x _ _ _ hs, zero, t.q hp y x he hf s hs]

end Tower.Level

public class HaveTap : Prop where
  strict {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid] (L : T.Level)
      {S : Arith} (a : Map L.H S) : StrictPass a
  persistence {B B' : Base} [B.R.NeutralTensor] [B'.R.NeutralTensor] [B.Valid] [B'.Valid]
      {T : Tower B} [T.Valid] [SecondCountableTopology T.K] {m : Map B.R B'.R}
      [(T.map B' m).Valid] (h : m.Strong) (hp : B.Preserves B' m) (L : T.Level)
      (i : BasedMap (L.horiz false).F (h.neutral.seq ((L.map B' m).horiz false).F)) :
    Tower.Level.Tap i → Tower.Level.TapLaw i

public theorem haveTap [ResolutionAPI false] [BasedUniqueAPI] [HaveOrbitPersistence]
    [CompactPersistenceAPI] [EvalMPAPI] [HaveSpot] [HaveWindowDepth] :
    HaveTap := by
  constructor
  · intro B _ _ T _ L S a
    exact Tower.Level.pass a (L.structured.lift a)
  · intro B B' _ _ _ _ T _ _ m _ h hp L i t
    let := TraceKit.proved B'.R
    exact t.law hp

end OAI.NumberTheory.Langlands.FundamentalCurve
