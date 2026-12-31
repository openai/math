module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcShift
public import OAI.NumberTheory.Langlands.ProfileFiber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI

/-!
# Window packet at a compact place

Primal formulation of contact:vertical, O14:vertical, and
the compact case of axes:window. Also generation and contact:eq17.

`Profile.fiber` is fiber mass. Use all compact points as date domain,
with the `compactLaw` for the given rational place.
End dates are nonnegative measurable integrable.
Each level (Lie and full); tape as in `IsTape`.
Lifted formulation as in `Arc`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter _root_.MeasureTheory
open scoped _root_.Topology Ac

namespace Tower.Level.IsTape

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
variable (v : Option Nat.Primes)

structure ArcLaws [RankQuotients.{0}] (j : Arc L.unary hl.wire L.CompactPt) : Prop where
  mult : j.mult = t.mult
  shows {w d} (hd : Arc.EndDate (L.compactLaw v) w d) :
    j.Shows (L.compactLaw v) w d (fun x => x.read)
  kernel {w : NNReal} {f : Profile L.K} (hf : f.mass ≤ w) {x : L.CompactPt} (hx : x.label = v) :
    x.residue (hl.kernel w f) = j.kernel w (f.fiber x)
  jet {w : NNReal} {f : Profile L.K} (hf : f.mass ≤ w) {x : L.CompactPt} (hx : x.label = v)
      {X} (b : L.unary.pred X) :
    x.residue (hl.jet w f b) = j.wCut w (f.fiber x) b
  grade {w : NNReal} {g f : Profile L.K} (hg : g ≤ f) (hf : f.mass ≤ w)
      {x : L.CompactPt} (hx : x.label = v) {X} (b : L.unary.pred X) :
    x.residue (hl.jet w f b ⊓ L.unary.ten.lcyl X (hl.kernel w g)) =
      j.gCut w (g.fiber x) (f.fiber x) b
  constant_kernel {w d} (hd : Arc.EndDate (L.compactLaw v) w d) :
    L.constants.mem (j.kernel w d)
  constant_wCut {w d} (hd : Arc.EndDate (L.compactLaw v) w d)
      {X} (b : L.unary.pred X) :
    L.constants.mem (j.wCut w d b)
  clear {w d} (hd : Arc.EndDate (L.compactLaw v) w d)
      {X} {b : L.unary.pred X} (hb : L.constants.mem b) :
    j.wCut w d b = L.unary.ten.cyl (hl.wire w) b ⊔ j.den w d X
  transport {w u d} (hd : Arc.EndDate (L.compactLaw v) w d)
      (h : w ≤ u) {q} (hq : q ∈ t.uses) (hv : some q ≠ v) :
    j.Transport (hl.rad q w u) d
  prime_kernel {p} (hp : p ∈ t.uses) (hv : some p = v) {w u} (h : w ≤ u) :
    j.kernel u (fun _ => (u:ℝ) - w) = L.unary.map (hl.rad p w u) ⊤
  prime_carry {p} (hp : p ∈ t.uses) (hv : some p = v)
      {w u d} (hd : Arc.EndDate (L.compactLaw v) w d) (h : w ≤ u)
      {X} (b : L.unary.pred X) :
    L.unary.map (X ◁ₐ hl.rad p w u) (j.wCut w d b) ≤ j.wCut u d b
  shift {p} (hp : p ∈ t.uses) (hv : some p = v)
      {E} (hE : MeasurableSet E) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
      {w u : NNReal} (hw : (L.compactLaw v).real E * a ≤ w)
      (hu : (u:ℝ) - w = s) :
    j.Shift (hl.rad p w u) (Arc.spot E a) (Arc.spot E s) (Arc.spot E (s+a))
  sections_le {w d} (hd : Arc.EndDate (L.compactLaw v) w d)
      {X} (b : L.unary.pred X) :
    hl.sections w b ≤ j.wCut w d b
  generated {w d} (hd : Arc.EndDate (L.compactLaw v) w d)
      {X} {b : L.unary.pred X} (hb : (B.R.ofN X).Rational (L.D.sub.incl b))
      {k} (hk : Jet.SlopeLower (B.R.ofN X) (L.D.sub.incl b) k)
      (hw : ∫ x, d x ∂(L.compactLaw v) ≤ w + k) :
    j.wCut w d b = hl.sections w b ⊔ j.den w d X
  exhaust {w d} (hd : Arc.EndDate (L.compactLaw v) w d)
      {X} {b : L.unary.pred X} (hb : (B.R.ofN X).Rational (L.D.sub.incl b)) :
    Tendsto (fun u => dist (j.wCut u d b) (hl.sections u b ⊔ j.den u d X))
      atTop (𝓝 0)
  packet_inside (v') (e : (B.compact v').Eval) (s : ℝ)
      {w d} (hd : Arc.EndDate (L.compactLaw v) w d)
      {f : Profile L.K} (hf : f.mass ≤ w)
      (he : ∃ᶠ u in atTop,
        (L.evalRead v' e s).sp (j.kernel u d) ≤
          (L.evalRead v' e s).sp (hl.kernel u f))
      {X} (b : L.unary.pred X) :
    (L.evalRead v' e s).sp (hl.jet w f b) =
      (L.evalRead v' e s).sp (j.wCut w d b) ⊔
      (L.evalRead v' e s).sp (L.unary.ten.lcyl X (hl.kernel w f))

private theorem arc_nonempty : Nonempty (Arc L.unary hl.wire L.CompactPt) :=
  ⟨⟨0, fun _ _ => ⊥, fun _ _ _ => ⊥⟩⟩

/-- A choice of compact window packet. -/
def arc : Arc L.unary hl.wire L.CompactPt :=
  have := arc_nonempty hl
  Classical.epsilon fun j => ∀ [RankQuotients.{0}], ArcLaws hl v j

theorem arc_spec [RankQuotients.{0}] (h : ∃ j, ArcLaws hl v j) :
    ArcLaws hl v (hl.arc v) := by
  obtain ⟨j, hj⟩ := h
  have e : ∃ j, ∀ [RankQuotients.{0}], ArcLaws hl v j := ⟨j, hj⟩
  exact Classical.epsilon_spec e

end Tower.Level.IsTape

class HaveCompactArc : Prop extends HaveCompactRead, HaveUnaryTape where
  arcLaws {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {L : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    (v : Option Nat.Primes) : hl.ArcLaws v (hl.arc v)

namespace Tower.Level.IsTape
export HaveCompactArc (arcLaws)
end Tower.Level.IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve
