module

public import OAI.NumberTheory.Langlands.ED.Dome.First
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ED.Dome.Watcher
import OAI.NumberTheory.Langlands.ED.Mix.ExactKernelAPI.ExactKernelProof
import OAI.NumberTheory.Langlands.WireSys.Sub.Intrinsic
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.Send
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure

/-!
# Level one determines height

P2 fc:ht:restriction.
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Dome

open ArithmeticIntersections Mix Section.Geo FundamentalCurve.HeightFacts
attribute [local instance] ClearNight.panes InnerProductSpace.complexToReal

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable [CurveLaw] [Division.Laws] [FiberLaw] [GeometryLaw] [ClearNight]
variable [PencilExtension.{0}]
variable {R : Arith} {s : Scalar R} (hs : s.Valid)
include hs

/-- Level one determines height, in any height space. -/
theorem restriction {F G : Assignment Unit R.B}
    (hf : BundleFamily s F) (hg : BundleFamily s G) (h : First F G)
    {S : Scalar.Space R} (k : s.IsHeight S) (x : Unit → ℂ) :
    S.vec (lines F) x = S.vec (lines G) x := by
  have := ExactKernelAPI.proved
  have := AG.affineLimitLaw
  have a := ellipticEquivalence (d := Unit) hs.effective
  have ha : s.Horizontal (lines F) := hf.lines_family a
  have hb : s.Horizontal (lines G) := hg.lines_family a
  let t := fun b => (exists_test b).some
  -- After scaling, all arrows required by the tests descend.
  let arrows := fun i : Σ b, (t b).N × Bool => (t i.1).f i.2.1 i.2.2
  obtain ⟨n, hn, u, v, e⟩ := agrees arrows h
  have hp := ha.subst hs (times n)
  have hq := hb.subst hs (times n)
  -- Suffices to pair both scaled families with unary vectors.
  have xd : x = (x () / n) • rowAct (times n) 1 := by
    funext ⟨⟩
    simp [rowAct_apply, times, Matrix.vecMul, dotProduct, hn]
  rw [xd, map_smul, map_smul]
  congr 1
  apply ext_inner_left ℝ
  intro y
  refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)) (k.dense y)
  rintro _ ⟨C, hc, rfl⟩
  suffices (s.pair (lines F) C (rowAct (times n) 1) 1).re =
      (s.pair (lines G) C (rowAct (times n) 1) 1).re by
    rw [← k.inner_vec ha hc, ← k.inner_vec hb hc] at this
    exact this
  rw [← hp.pair_compare hs hc ha (.subst fun _ _ => trivial),
    ← hq.pair_compare hs hc hb (.subst fun _ _ => trivial)]
  exact watched u v hs hp hq hc t (fun b i j => e ⟨b, i, j⟩)

variable [R.Coherent]

/-- Level one determines height (ambient). -/
theorem ambient {F G : Assignment Unit R.B}
    (hf : BundleFamily s F) (hg : BundleFamily s G) (h : First F G) (x : Unit → ℂ) :
    s.vec (lines F) x = s.vec (lines G) x :=
  restriction hs hf hg h hs.isHeight x

variable [R.NeutralTensor] {U : R.wires.Sub} {c : Bool}

/-- Level one determines height at arithmetic stages. -/
theorem stage {F G : Assign U c Unit}
    (hf : BundleFamily (U.scalar s c) F) (hg : BundleFamily (U.scalar s c) G)
    (h : First F G) (x : Unit → ℂ) :
    vecVB U s c F x = vecVB U s c G x :=
  restriction (U.scalar_valid hs c) hf hg h (U.isHeight hs c) x

end OAI.NumberTheory.Langlands.ED.Dome
