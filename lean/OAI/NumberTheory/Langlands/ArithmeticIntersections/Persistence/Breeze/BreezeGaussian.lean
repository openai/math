module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Breeze.BreezeSub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.EN.PixelMap.PixelsClosed
import OAI.MeasureTheory.Langlands.Dense
import OAI.NumberTheory.Langlands.AggregatePolish
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
public import OAI.MeasureTheory.Langlands.AESubseqContinuous.AEContinuous
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState

/-! # Gaussian pair law on closing the seed -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Carry Arith EN Lab _root_.Filter

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [HaveSys] {r : Base.Relay U A B} {p : Nat.Primes}

namespace Breeze

open Geometry.Langlands MeasureTheory.Langlands Probability.Langlands

variable (b : Breeze r p) {L M : Lab finiteKit}
   
open ProbabilityTheory _root_.MeasureTheory

def Normal (ω : (B.prime p).Eval) (x y : ω.system (b.G.row L)) : Prop :=
  displacement x y = gaussianReal 0 (dist x y ^ 2).toNNReal

lemma closed_normal (L) (ω : (B.prime p).Eval) :
    IsClosed {z : _ × _ | b.Normal (L := L) ω z.1 z.2} := by
  have iff (x y) : b.Normal (L := L) ω x y ↔ ∀ t, gap y (shift x t) =
      callPayoff (gaussianReal 0 (dist x y ^ 2).toNNReal) t := by
    simp_rw [Normal, ← callPayoff_displacement]
    exact ⟨fun h => by simp [h], measure_ext_of_callPayoff (integrable_displacement _ _)
      ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)⟩
  simp_rw [iff, Set.ofPred_forall]
  refine isClosed_iInter fun t => isClosed_eq ?_ ?_
  · exact BTMetric.continuous_gap.comp (continuous_snd.prodMk
      (BTMetric.continuous_shift.comp (continuous_fst.prodMk continuous_const)))
  · exact (continuous_callPayoff_gaussianReal t).comp (continuous_const.prodMk (by fun_prop))

variable [Weather]

def embed (x : State b.sub.geo L) := b.rail.stamp (b.sub.incl x)
def read (x : State b.sub.geo L) := (B.prime p).sections.rep (b.embed x)

variable [EvalExtreme] [LMS.DichotomyAPI.{0}]
attribute [local instance] Place.Eval.pure

lemma continuous_read (L) : AESubseqContinuous (B.prime p).law (b.read (L := L)) := by
  have eq (x : State b.sub.geo L) : ∀ᵐ ω ∂(B.prime p).law,
      b.read x ω = (b.eval ω).stamp (b.guard.pixels.image (b.sub.incl x) ω) := b.guard.rel _
  intro x u h
  obtain ⟨φ,hφ,h⟩ := ((b.guard.pixels.aeSubseqContinuous L).precomp
    (b.sub.isometry_incl.continuous)) h
  refine ⟨φ,hφ,?_⟩
  filter_upwards [h,eq x,ae_all_iff.mpr (fun n => eq (u n))] with ω h hx hu
  simp_rw [hu,hx]
  exact (((b.eval ω).stamp.continuous L).tendsto _).comp h

lemma reg_iff (x : State b.sub.geo L) :
    b.guard.pixels.Reg (b.sub.incl x) ↔ ∃ C, ∀ᵐ ω ∂(B.prime p).law, dist (b.read x ω) 0 ≤ C := by
  apply exists_congr; intro C
  apply eventually_congr
  filter_upwards [b.guard.rel (b.sub.incl x)] with ω eq
  rw [read, embed, eq, ← (b.eval ω).stamp.map_zero L]
  rfl

variable [∀ i, Full (A i).R]

lemma ae_normal (x y : State b.sub.geo L) :
    ∀ᵐ ω ∂(B.prime p).law, b.Normal ω (b.read x ω) (b.read y ω) := by
  refine by_dense₂ (b.dense L) (b.dense L) ?_ ?_ x y
  · exact (((b.continuous_read L).precomp continuous_fst).prodMk
      ((b.continuous_read L).precomp continuous_snd)).isClosed
        (p := fun ω z => b.Normal ω z.1 z.2) (b.closed_normal L)
  rintro x ⟨u,hx⟩ y ⟨v,hy⟩
  refine .of_forall fun ω => ?_
  obtain ⟨s⟩ := SampleAPI.sample (r.prime p) ω
  refine (hx.good_placed.2.reaches s).gaussian (hy.good_placed.2.reaches s)
    (.of_forall fun j => ?_)
  rw [src, src, (b.ok _).eval _ _ (hx.reg _),(b.ok _).eval _ _ (hy.reg _),
    (b.ok _).law, Print.dist_eq]
  simp

variable [Full B.R]

lemma smooth {x : State b.sub.geo L} (hx : b.guard.pixels.Reg (b.sub.incl x)) :
    (B.prime p).sections.Good (b.embed x) := by
  refine (B.prime p).sections.good_gaussian (B.prime p).allBounded ?_ ((b.reg_iff x).mp hx)
  filter_upwards [b.ae_normal 0 x] with ω h
  have hz : b.read (L := L) 0 ω = 0 := (B.prime p).sections.rep_zero_exact _ _
  rw [hz,Normal,dist_comm] at h
  exact h

def pixels : Pixels b.sub.geo (B.prime p).law (fun ω => (b.eval ω).geo) :=
  b.guard.pixels.sub b.sub (fun _ _ => b.smooth)

lemma normal {x y : State b.sub.geo L} (hx : b.pixels.Reg x) (hy : b.pixels.Reg y) (ω) :
    b.Normal ω (b.read x ω) (b.read y ω) :=
  (B.prime p).sections.gaussian_of_ae (b.smooth hx) (b.smooth hy)
    (continuous_real_toNNReal.comp
      (((B.prime p).sections.continuous_dist (b.smooth hx) (b.smooth hy)).pow 2))
    (b.ae_normal x y) ω

lemma read_eq {x : State b.sub.geo L} (hx : b.pixels.Reg x) (ω) :
    b.read x ω = (b.eval ω).stamp (b.pixels.image x ω) :=
  (b.guard.stamp_image (b.smooth hx) ω).symm

end Breeze
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
