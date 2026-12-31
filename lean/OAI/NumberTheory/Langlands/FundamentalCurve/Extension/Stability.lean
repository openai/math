module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.EvalMap
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.Base.Prime

/-!
# Stability of horizontal heights under strong extension

Last clause of Paper 2 `fc:alignment:real-thm`. We use `Model` and total
markings to formulate the conclusion even for form completion at an extension
that is not itself form complete. At the Lie level the explicit
`heightRep` is the `actual` marking.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension

open ArithmeticIntersections Arith WireSys ED

variable {G : Type} [Group G] [TopologicalSpace G]

section

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
variable {D : R.wires.SubRightAct (TimeGroup G)} {E : S.wires.SubRightAct (TimeGroup G)}

variable [Division]

structure HeightLaw (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R) (M : Model D)
    {H : HilbRep (TimeGroup G)} (k : Marks M.R H) : Prop where
  unitary : H.Unitary
  marked : Marked D s M k
  total : k.Total (scalar D s M)

/-- Exhaustion by source heights. -/
structure Stable (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R)
    (E : S.wires.SubRightAct (TimeGroup G)) (t : Scalar S)
    {f : Map R S} (hf : f.Strong) : Prop where
  car : hf.wireEmb.Carries D E
  scales_left : D.ScalesDegree
  scales_right : E.ScalesDegree
  scalar_left : s.Valid
  scalar_right : t.Valid
  translate_left {c} {M : Model D} : Valid D c M → ∀ z,
    M.ScaledLift M (D.action.act z) (translate D M z)
  translate_right {c} {N : Model E} : Valid E c N → ∀ z,
    N.ScaledLift N (E.action.act z) (translate E N z)
  horizontal {M : Model D} {N : Model E} {m} : Lift car M N m →
    ∀ {d : Type} [Fintype d] {A : Diagram d M.R.B}, (scalar D s M).Horizontal A →
      (scalar E t N).Horizontal (A.post m.bundleAF)
  left (c) : Valid D c (D.sub.horiz c).toArithModel ∧
    HeightLaw D s (D.sub.horiz c).toArithModel (actual D s c)
  right (c) : (c = true → S.FormComplete) → Valid E c (E.sub.horiz c).toArithModel ∧
    HeightLaw E t (E.sub.horiz c).toArithModel (actual E t c)
  model (c) : ∃ N : Model E, Valid E c N ∧ N.R.Coherent ∧ N.R.Trimmed ∧ N.R.IsDense
  height {c} {N : Model E} : Valid E c N →
    ∃ (H : HilbRep (TimeGroup G)) (k : Marks N.R H), HeightLaw E t N k
  inclusion {c c'} {N : Model E} : Valid E c' N → c ≤ c' →
    ∃ m, Lift car (D.sub.horiz c).toArithModel N m
  stable {c c'} {N : Model E} {H : HilbRep (TimeGroup G)} {k : Marks N.R H} {m} :
    Valid E c' N → HeightLaw E t N k →
    Lift car (D.sub.horiz c).toArithModel N m →
    ∃ i, (actual D s c).Relates (D.sub.scalar s c) (k.pull m.bundleAF) i ∧
      Function.Surjective i

/-- In particular, the representations are unitarily equivalent. -/
theorem Stable.iso {s : Scalar R} {t : Scalar S} {f : Map R S} {hf : f.Strong}
    (h : Stable D s E t hf)
    {c} {N : Model E} {H : HilbRep (TimeGroup G)} {k : Marks N.R H}
    (hn : Valid E c N) (hk : HeightLaw E t N k) :
    ∃ g : D.heightRep s c ≃ₗᵢ[ℂ] H, ∀ z x, g ((D.heightRep s c).ρ z x) = H.ρ z (g x) := by
  obtain ⟨_,hm⟩ := h.inclusion hn le_rfl
  obtain ⟨i,r,w⟩ := h.stable hn hk hm
  exact ⟨LinearIsometryEquiv.ofSurjective i w,r.equiv⟩

end

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S}

/-- Strong extension preserving the level data: specified prime places
and motions on retained primes. Scalar is pushed separately. -/
structure Along (f : Map R S) (m : PrimeMotion P G) (n : PrimeMotion Q G) : Prop where
  strong : f.Strong
  place (a) : f.place (P.place a) = Q.place a
  retained : m.retained = n.retained
  motion {a} : a ∈ m.retained → ∀ e, m.h a (f.eval _ _ e) = n.h a e

class StabilityAPI [Division] : Prop where
  along {B : Base} [B.Valid]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G] {m : PrimeMotion B.P G} (hm : m.IsLevel)
      {S : Arith} [S.Full] [S.Trimmed] (f : Map B.R S) (hf : f.Strong) :
    ∃ (Q : PrimePlaces S) (n : PrimeMotion Q G), n.IsLevel ∧ Along f m n
  stable {B : Base} [B.Valid]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G] {m : PrimeMotion B.P G} (hm : m.IsLevel)
      {S : Arith} [S.Full] [S.Trimmed] {f : Map B.R S}
      {Q : PrimePlaces S} {n : PrimeMotion Q G} (hn : n.IsLevel)
      (h : Along f m n) :
    Stable m.D B.scalar n.D (fun a => f.cT.mapUnit (B.scalar a)) h.strong

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension
