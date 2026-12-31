module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Disp.Booth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Margin
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.TransverseBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Proof of benchmark
-/

/-!
## Scalar dials for marker pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Disp

open ArithmeticIntersections Arith Tower Level
open scoped Ac

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {q : LieQuotient T.K}
    {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}


open Margin Profile

def valOn (V : Finset (Option Nat.Primes)) (v : Option Nat.Primes) (s : ℝ) : ℝ :=
  if v ∈ V then s else 0

structure Dial (b d : Profile q.G)
    (V : Finset (Option Nat.Primes)) (lo hi : ℝ) : Prop where
  testB : b.ContactTest
  testD : d.ContactTest
  low v (e : (B.compact v).Eval) :
    ENNReal.ofReal (valOn V v lo) ≤ (T.motion q).contactDepth e b
  high v (e : (B.compact v).Eval) :
    (T.motion q).contactDepth e d ≤ ENNReal.ofReal (valOn V v hi)

/-- Ingredient from the scalar law. -/
def HasDial (q : LieQuotient T.K) : Prop :=
  ∀ v (lo hi : ℝ), 0 < lo → lo < hi → ∃ b d : Profile q.G,
    (∀ z x, b (z * x * z⁻¹) = b x) ∧ (∀ z x, d (z * x * z⁻¹) = d x) ∧
    d.Covers b.shadow ∧ Dial b d {v, none} lo hi

namespace Dial

variable {b d : Profile q.G} {V : Finset (Option Nat.Primes)} {lo hi : ℝ}

omit [B.Valid] [T.Valid] in
theorem resize_test (z) (h : b.ContactTest) : (resize z b).ContactTest where
  continuous := h.continuous.const_mul _
  off := by
    apply mt (fun e => ?_) h.off
    refine closure_mono ?_ e
    intro x hx g
    exact hx (by rw [resize_apply,g,mul_zero])


variable [ContactTheory]

theorem scale (h : Dial b d V lo hi) (z : TimeGroup q.G) :
    Dial (resize z b) (resize z d) V (z.scale * lo) (z.scale * hi) := by
  have val v s : ENNReal.ofReal (valOn V v (z.scale * s)) =
      ENNReal.ofReal z.scale * ENNReal.ofReal (valOn V v s) := by
    rw [← ENNReal.ofReal_mul z.scale_pos.le]; unfold valOn; split <;> simp
  have law := contact (q := q)
  have e {v} (e : (B.compact v).Eval) {b : Profile q.G} (hb : b.ContactTest) :
      (T.motion q).contactDepth e (resize z b) =
        ENNReal.ofReal z.scale * (T.motion q).contactDepth e b :=
    law.depth_smul e (law.cone hb) z.scale_pos.le
  exact {
    testB := resize_test z h.testB
    testD := resize_test z h.testD
    low v ev := by rw [e ev h.testB,val]; gcongr; exact h.low v ev
    high v ev := by rw [e ev h.testD,val]; gcongr; exact h.high v ev
  }


variable [TraceKit B.R]
    (hl : (lie q).IsTape l) {w : ℝ} {A C : Profile q.G}
    (ok : l.BraidOK w 0 A C)
    (m : Marker l w A C)
    (h : Dial b d V lo hi)
    (up : d.Covers (upper A C))

include hl ok up h m

theorem sealed_zero v (e : (B.compact v).Eval) :
    Sealed l w A C e 0 (valOn V v hi) := by
  refine ⟨by rw [e.trace_of_nonpos _ le_rfl, e.trace_of_nonpos _ le_rfl], ?_, m.zero⟩
  simp_rw [e.done_iff_trace, ← e.trace_iso (isoMark hl ok).some]
  exact (e.done_iff_trace ..).mp ((law hl).upper e ok h.testD up (h.high v e))

theorem sealed (low : C.Covers (grow A.shadow b.shadow))
    (v) (e : (B.compact v).Eval) :
    Sealed l w A C e (valOn V v lo) (valOn V v hi) := by
  refine ⟨?_, (sealed_zero hl ok m h up v e).upper, m.zero⟩
  exact Eq.symm ((law hl).lower e ok.left ok.right m.ha h.testB low (h.low v e))

end Dial

variable [Ambient B.R] {L : T.Level}

def BandScore (u : L.H.Isogeny) (V : Finset (Option Nat.Primes)) (lo hi : ℝ) : Prop :=
  ∀ v (e : (B.compact v).Eval), Scores L u e (valOn V v lo) (valOn V v hi)

namespace BandScore

variable {u : L.H.Isogeny} {V : Finset (Option Nat.Primes)} {lo hi : ℝ}
variable [B.R.Spot] [TraceKit B.R]

omit [B.Valid] [T.Valid] in
theorem lower (h : BandScore u V lo hi) (x : L.CompactPt) (hx : x.label ∈ V) :
    x.test.Lower u lo :=
  (x.test_lower ..).mpr (by simpa only [valOn,ite_eq_left hx] using! (h _ x.eval).lower)

omit [B.Valid] [T.Valid] in
theorem atDepth (h : BandScore u V lo hi) (hi0 : 0 ≤ hi) {v} (hv : v ∈ V) :
    L.AtDepth v u lo hi := by
  refine ⟨fun x hx => h.lower x (hx.symm ▸ hv), ?_⟩
  rintro x rfl
  apply (x.test_upper _ hi0).mpr
  simpa only [valOn,ite_eq_left hv] using! (h _ x.eval).upper


variable [HaveCompact] [TotalOnKit B.R]

omit [TraceKit B.R] in
theorem packed (h : BandScore u V lo hi) {s} (hs : s ≤ lo) : L.Packed V u s := by
  refine ⟨?_, fun x hx => x.test_basic.mono (h.lower x hx) hs⟩
  let x : L.CompactPt := Classical.ofNonempty
  have cost : L.H.deg u.loss = ∑' v, L.compactLength v u.loss := by
    refine ((L.stage false).realize.deg_eq _).symm.trans ?_
    exact sub_eq_zero.mp (h _ x.eval).cost
  refine cost.trans (tsum_eq_sum fun v hv => ?_)
  rw [L.compactLength_support]
  rintro y rfl
  have e := (h _ y.eval).upper
  rw [valOn,ite_eq_right hv,Place.Eval.Done,Place.Eval.trace_of_nonpos _ _ le_rfl,
    ENNReal.ofReal_zero] at e
  exact nonpos_iff_eq_zero.mp e

end BandScore

end OAI.NumberTheory.Langlands.FundamentalCurve.Disp

end
end

/-!
## Assembly of the displacement benchmark
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Disp

open ArithmeticIntersections Arith Tower Level
open scoped Ac

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {q : LieQuotient T.K}
    {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

open Margin Profile _root_.Topology

/-- Grade comparison, always available. -/
def GradeIso (q : LieQuotient T.K) [B.R.NeutralTensor] : Prop :=
  ∀ {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w a b},
    (lie q).IsTape l → l.slots.GOK w a b →
    (((lie q).stage false).realizeGrade l w a b).IsIso

/-- Roof filling tests at the level. -/
def RoofFill (q : LieQuotient T.K) : Prop :=
  FillsRoofs fun A : Profile q.G => IsGroupTest A.toFun ∧ Continuous A


omit [B.Valid] [T.Valid] in
private theorem mass_pos (A : Profile q.G) (c : Continuous A) (h : 0 < A 1) :
    0 < A.mass := by
  refine A.mass_nonneg.lt_of_ne' (fun hn => h.ne' ?_)
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq (A.mass_eq_zero_iff.mp hn) c continuous_zero) 1

variable [BraidPrepTheory]

theorem ok_of_cover (hl : (lie q).IsTape l) {A C d : Profile q.G}
    (hA : IsGroupTest A.toFun) (hC : IsGroupTest C.toFun)
    (hd : d.ContactTest) (hc : d.Covers (upper A C))
    {w} (hw : A.mass + C.mass < w) :
    l.BraidOK w 0 A C := by
  have d₀ : d 1 = 0 := by
    by_contra h
    exact hd.off (subset_tsupport _ h)
  have ds := disjoint_of_upper A C d hc d₀
  have law := prep hl
  refine ⟨law.zero, law.smooth hA, law.smooth hC, ?_, by simpa [add_comm] using hw⟩
  ext z
  by_cases h : A z = 0
  · simp [h]
  · have : C z = 0 := by
      by_contra k
      exact Set.disjoint_left.mp ds (subset_tsupport _ h) (subset_tsupport _ k)
    simp [this]


variable [HaveContact] [ContactTheory] [HaveWave]
    [TotalOnKit B.R] [SlopeKit B.R] [Ambient B.R]
    [JetLevelAPI] [SlotJetAPI] [Jet.PacketAPI] [RectangleTheory]
    (iso : GradeIso q) (roof : RoofFill q) (dial : HasDial q)

include iso roof dial

theorem band (v : Option Nat.Primes) (z : (lie q).Z)
    {lo hi : ℝ} (hp : 0 < lo) (hl : lo < hi) :
    ∃ U ∈ 𝓝 z, ∃ δ > 0, ∀ s ∈ (lie q).slotSweeps, s.Thin U δ →
      ∃ g : (lie q).H.Isogeny, 0 < g.rank ∧ BandScore g {v,none} lo hi ∧
        BandScore (s.jet.isogeny g) {v,none} (z.scale * lo) (z.scale * hi) := by
  obtain ⟨b,d,hb,hd,e,h⟩ := dial v lo hi hp hl
  obtain ⟨A,C,D,V,U,a,c,d',m,n,choice⟩ :=
    exists_choice (G := q.G) z b d (hb z) (by simpa only [inv_inv] using hd z⁻¹) h.testD.continuous e roof
  have apos := mass_pos A a.2 choice.pos
  obtain ⟨w,w₁,w₂,w₃⟩ : ∃ w, A.mass + C.mass < w ∧ D.mass + V.mass < w ∧ D.mass + U.mass < w := by
    simpa only [max_lt_iff] using exists_gt (max (A.mass + C.mass)
      (max (D.mass + V.mass) (D.mass + U.mass)))
  have k := h.scale z
  obtain ⟨M,hM,δ,hδ,qrect⟩ :=
    choice.rect c.2 d'.2 n.2
  refine ⟨M,hM,δ,hδ,?_⟩
  rintro _ ⟨r,t,l,x,i,j,tape,ok,rfl⟩ thin
  obtain ⟨r₁,r₂,r₃⟩ := qrect (j-i) thin.1 thin.2
  have ok₁ := ok_of_cover tape a.1 c.1 h.testD choice.high w₁
  have ok₂ := ok_of_cover tape d'.1 m.1 k.testD choice.top' w₂
  have ok₃ := ok_of_cover tape d'.1 n.1 k.testD choice.top w₃
  have m₁ := marker tape ok₁
  have m₂ := marker tape ok₂
  have m₃ := marker tape ok₃
  obtain ⟨g,p,v⟩ := booth tape apos m₁ m₂ m₃ ok (iso tape ok) r₁ r₂ r₃
  exact ⟨g,p,fun v' ev =>
    (v ev _ _).1 (h.sealed tape ok₁ m₁ choice.high choice.low v' ev),
    fun v' ev => (v ev _ _).2
      (k.sealed tape ok₂ m₂ choice.top' choice.low' v' ev)
      (k.sealed_zero tape ok₃ m₃ choice.top v' ev)⟩


theorem bench [B.R.Spot] [BandAPI] [IntervalAPI] :
    (lie q).Bench (lie q).slotSweeps where
  sound := sound
  refines := refines
  near v z _ _ ha hb := by
    obtain ⟨M,hM,δ,hδ,f⟩ := band iso roof dial v z ha hb
    refine ⟨M,hM,δ,hδ,fun s hs k => ?_⟩
    obtain ⟨g,p,u,t⟩ := f s hs k
    exact ⟨g,p,u.atDepth (ha.trans hb).le (by simp),
      t.atDepth (mul_nonneg z.scale_pos.le (ha.trans hb).le) (by simp)⟩
  deep v z t := by
    obtain ⟨a,ha,h₁,h₂⟩ : ∃ a, 0 < a ∧ t < a ∧ t / z.scale < a := by
      simpa only [max_lt_iff] using exists_gt (max 0 (max t (t / z.scale)))
    obtain ⟨b,hb⟩ := exists_gt a
    obtain ⟨M,hM,δ,hδ,f⟩ := band iso roof dial v z ha hb
    refine ⟨M,hM,δ,hδ,fun s hs k => ?_⟩
    obtain ⟨g,p,u,y⟩ := f s hs k
    exact ⟨g,p,u.packed h₁.le,y.packed (((div_lt_iff₀' z.scale_pos).mp h₂).le)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Disp

end
end
