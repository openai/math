module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stream
public import OAI.NumberTheory.Langlands.FundamentalCurve.LandLaw
public import OAI.NumberTheory.Langlands.HilbRep.FormsCopies
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# Streaming the vertical batch
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open ED FundamentalCurve Forms Filter _root_.Topology
open scoped Ac InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace ArithmeticIntersections.Arith.Glint

variable {k : Type} [Field k] [Division] [Algebra K0 k]
  {R : Arith} {s : k →+* R.k} (v : R.Place)

/-- Add zero twist. -/
@[implicit_reducible] def cloak (x : Glint s) : Glint s :=
  { x with D := x.D.post (v.addShift 0) }

omit [Division] in
lemma cloak_integral (A : R.Bundle) :
    ((v.addShift 0).bundle A).Integral A (aid _) := by
  refine ⟨(v.shiftUnit A.obj).hom, ?_⟩
  have h {X Y : R.Bundle} (h : X = Y) : HEq X.iso Y.iso := by subst h; rfl
  have e : ((v.addShift 0).bundle A).iso = (A.shift v 0).iso :=
    eq_of_heq (h (v.addShift_bundle _ _))
  rw [Bundle.map, e]
  exact v.map_shiftUnit_hom A

lemma Good.cloak {x : Glint s} (hx : x.Good) : (cloak v x).Good where
  brief := hx.brief
  rat W := by simpa using! (cloak_integral v (x.D W)).rat.seq (hx.rat W)
  rel a := by
    change (v.addShift 0).g.relMap (x.D.rel a) = (x.eval a).asRel
    rw [hx.rel,AF.relMap,RelA.sb_asRel, AF.sub_graph]
    exact RelA.ofSb_sb (x.eval a).asRel

lemma Pulse.cloak [Points k] [Points.FramesAPI k] [R.Coherent]
    {I : Type} {l : Filter I} {x : I → Glint s} {q} (h : Pulse l x q) :
    Pulse l (fun i => cloak v (x i)) q where
  good i := (h.good i).cloak v
  rank := h.rank
  integral a := (h.integral a).mono fun _ h => (v.addShift 0).integral_bundle_map _ _ h
  cost := h.cost
  self := h.self
  base := h.base.congr fun _ => (Bundle.dAbs_iso _ _ (v.shiftUnit _) 0).symm
  deg W := (h.deg W).congr fun _ => (R.deg_iso (v.shiftUnit _)).symm

end ArithmeticIntersections.Arith.Glint

namespace FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Glint TimeGroup

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  [Division] [Algebra K0 B.k] [Points B.k] [Points.HeightAPI B.k] [Points.FramesAPI B.k]
  [Signal.Prices (ambientScalar B)] [B.R.Coherent]
  {I : Type} {U : UFrame I}

section

variable {q : LieQuotient T.K}
  [(lie q).CoreScores] [(lie q).Stable] [(lie q).Routes] [(lie q).Dev] [(lie q).Zoom]

lemma batch (place : B.R.Place)
    (hc : ∀ v, Continuous fun z => (lie q).stPull z v)
    (hs : (lie q).HasStreams U.f)
    {J : Type} (v : J → (lie q).St) :
    HasBatch (ambientScalar B) (T.motion q) U (fun j z => (lie q).stPull z (v j)) := by
  obtain ⟨z,hz,h⟩ := hs
  let L : T.Level := lie q
  choose x hx using fun j => h (v j)
  let D (j) : Raise I (T.motion q) false Unit := {
    X := fun i => (x j i).D
    v := place
    c := fun _ => 0
    r := fun W => (W.unary:ℝ) * ‖v j‖^2 }
  refine ⟨D, fun j g i => cloak place (realizeGlint (trGlint (x j i) (g i))),
    fun j W => by dsimp only; erw [stPull_one], fun j => ?_, fun j g => ?_,
    fun j _ _ hg => ((hx j).translate hc hz hg).pulse.cloak place,
    fun j j' _ _ _ _ hg hg' => ((hx j).translate hc hz hg).cross ((hx j').translate hc hz hg')⟩
  · dsimp only
    erw [stPull_one]
    refine ⟨_,?_, (hx j).pulse.cloak place⟩
    funext i
    change (x j i).D.post (L.realizeM.seq (place.addShift (0 / place.weight))) = _
    rw [zero_div, ((hx j).good i).post_seq]
    rfl
  · funext i
    have ht := ((hx j).good i).map (trBeam (L := lie q) (g i))
    change (x j i).D.post ((trM (L := lie q) (g i)).seq
      (L.realizeM.seq (place.addShift (scale (g i)*0 / place.weight)))) = _
    rw [mul_zero,zero_div, ((hx j).good i).post_seq]
    exact ht.post_seq _ _

public theorem copies [VerticalAPI] [U.CI]
    (place : B.R.Place) (hc : ∀ v, Continuous fun z => (lie q).stPull z v)
    (hs : (lie q).HasStreams U.f)
    {p : Passage U (fun _ => B.R) B.R} {f : Arith.Map B.R B.R} {r : Scalar B.R}
    {L : ℝ} {t : Tape B.P L} {l : t.Label q.G}
    (runner : ScalarRunner p f l (T.motion q) r l (T.motion q) r)
    (land : LandLaw (ambientScalar B) p r) (refl : Reflections (ambientScalar B) p r) :
    ((T.motion q).heightRep r false).CopiesBundles (fun z => (lie q).stLeft z) := by
  intro n v
  have hn (i) (z : TimeGroup q.G) :
      ‖(lie q).stPull z (v i)‖^2 = z.scale * ‖(lie q).stPull 1 (v i)‖^2 := by
    erw [stPull_one, norm_stPull,mul_pow,Real.sq_sqrt (scale_pos z).le]
  obtain ⟨b,hb⟩ := (batch place hc hs v).replay (fun _ => hc _) hn runner land refl
  refine ⟨b,fun i j z => ?_⟩
  have e := hb i j z⁻¹
  dsimp only at e ⊢
  erw [stPull_one,stPull_stLeft, inv_inv, Complex.coe_smul, real_inner_smul_left] at e
  exact mul_left_cancel₀ (Real.sqrt_pos_of_pos (scale_pos z⁻¹)).ne' e
