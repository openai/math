module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Breeze.BreezeHorizon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Transport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.HorizonRange
import OAI.NumberTheory.Langlands.LMS.Basic

/-! # Generation of target regular states -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Carry Arith EN Lab _root_.Filter

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [HaveSys] {r : Base.Relay U A B} {p : Nat.Primes}

namespace Breeze
variable (b : Breeze r p) {L M : Lab finiteKit}
    [Weather] [∀ i, Full (A i).R] [Full B.R]
    [EvalExtreme] [LMS.DichotomyAPI.{0}]

lemma generated (L) : Generated r p (b.j.row L) (fun i => (b.D i).Regular)
    b.horizon.Regular := by
  constructor
  · rintro x ⟨hx,C,hC⟩
    choose u hu eq using hx
    obtain rfl : x = b.src u := (funext eq).symm
    have sm : b.Small u := ⟨hu,C,fun i ω => (b.norm_eq u i (hu i) ω).symm.trans_le (hC i ω)⟩
    obtain ⟨y,h⟩ := sm.sends'
    exact ⟨b.horizon.rep y,⟨y,h.regular,rfl⟩, h.good_placed.2⟩
  · rintro _ ⟨y,_,rfl⟩
    refine closure_mono ?_ (mem_closure_image
      (b.horizon.rep.continuous L).continuousAt (b.dense L y))
    rintro _ ⟨y,⟨u,h⟩,rfl⟩
    obtain ⟨C,hC⟩ := h.bound
    exact ⟨b.src u,⟨fun i => ⟨_,h.reg i,rfl⟩,C,
      fun i ω => (b.norm_eq u i (h.reg i) ω).trans_le (hC i ω)⟩,h.good_placed.2⟩

lemma regular {x y} (h : (r.prime p).Loc (b.j.row L) x y)
    (hx : ∀ i, (b.D i).Regular (x i))
    (hc : ∃ C, ∀ i e, dist (((A i).prime p).sections.rep (x i) e) 0 ≤ C) :
    b.horizon.Regular y := by
  obtain ⟨y',hy,hy'⟩ := (b.generated L).1 x ⟨hx,hc⟩
  rwa [h.agree hy'.loc (.of_forall fun _ => rfl)]

lemma regular_act (a : Breeze r p) {f g} (e : (a.j.row L).Akin (b.j.row M) f g)
    (he : ∀ i x, (a.D i).Regular x →
      (b.D i).Regular (((A i).prime p).system.act (f i) x))
    {y} (hy : a.horizon.Regular y) :
    b.horizon.Regular ((B.prime p).system.act g y) := by
  rw [b.valid.regular_iff]
  constructor
  · change _ ∈ {z | b.horizon.Integrated z}
    rw [b.valid.integrated]
    refine Set.MapsTo.closure ?_ (((B.prime p).system.isometry_act g).continuous)
      ((a.generated L).2 hy)
    rintro y ⟨x,⟨hx,C,hC⟩,k⟩
    refine b.regular (k.loc.act e) (fun i => he i _ (hx i)) ⟨C,fun i ω => ?_⟩
    rw [((a.ok i).good_regular (hx i)).rep_act,← ω.system.act_zero (f i), LMS.dist_act]
    exact hC i ω
  · obtain ⟨_,C,hC⟩ := (a.valid.regular_iff y).mp hy
    refine ⟨C,hC.mono fun ω h => ?_⟩
    rwa [(a.valid.good_regular hy).rep_act,← ω.system.act_zero g,LMS.dist_act]

end Breeze
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
