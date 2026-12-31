module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Breeze.BreezeGaussian
import OAI.NumberTheory.Langlands.EN.PixelMap.PixelsSeed
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps

/-! # Nearest-point property and split compatibility by tests on the seed -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Carry Arith EN Lab _root_.Filter

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [HaveSys] {r : Base.Relay U A B} {p : Nat.Primes}

namespace Breeze
variable (b : Breeze r p) {L M : Lab finiteKit}
    [Weather] [∀ i, Full (A i).R] [Full B.R]
    [EvalExtreme] [LMS.DichotomyAPI.{0}]

attribute [local instance] Place.Eval.pure
variable {b}

lemma Sends.regular {u : b.Sources L} {x} (h : b.Sends u (b.sub.incl x)) :
    b.pixels.Reg x := by
  have g : (B.prime p).sections.Good (b.embed x) := h.good_placed.1
  apply (b.reg_iff x).mpr
  obtain ⟨C,hC⟩ := (isCompact_range
    ((B.prime p).sections.continuous_dist g ((B.prime p).sections.good_zero _))).bddAbove
  exact ⟨C,.of_forall fun ω => by
    simpa only [read,LMS.Sections.rep_zero_exact] using hC (Set.mem_range_self ω)⟩

lemma Sends.dist_image {u v : b.Sources L} {x y}
    (h : b.Sends u (b.sub.incl x)) (k : b.Sends v (b.sub.incl y))
    {ω} (s : (r.prime p).Sample ω) :
    Tendsto (fun j => dist ((b.D j.1).eval j.2 (u j.1)) ((b.D j.1).eval j.2 (v j.1))) s.V.f
      (nhds (dist (b.pixels.image x ω) (b.pixels.image y ω))) := by
  rw [← (b.eval ω).dist_stamp, ← b.read_eq h.regular, ← b.read_eq k.regular]
  refine ((h.good_placed.2.reaches s).tendsto_dist (k.good_placed.2.reaches s)).congr fun j => ?_
  rw [src,src,(b.ok _).eval _ _ (h.reg _),(b.ok _).eval _ _ (k.reg _),Print.dist_eq]
  simp

omit [Weather] [∀ i, Full (A i).R] [Full B.R] [EvalExtreme] [LMS.DichotomyAPI.{0}] in
private lemma Small.split₀ {u : b.Sources (L.prod M)} (h : b.Small u) :
    b.Small (fun i => (split (u i)).1) ∧ b.Small (fun i => (split (u i)).2) := by
  obtain ⟨C,hC⟩ := h.bound
  have e (i ω) := ((lipschitz_split _ _ _).dist_le_mul ((b.D i).eval ω (u i)) 0)
  simp only [(b.ok _).good.eval_split _ (h.reg _),split_zero,Prod.dist_eq,
    NNReal.coe_one,one_mul,max_le_iff] at e
  exact ⟨⟨fun i => ((b.ok i).good.reg_split (h.reg i)).1, C,
      fun i ω => (e i ω).1.trans (hC ..)⟩,
    ⟨fun i => ((b.ok i).good.reg_split (h.reg i)).2, C,
      fun i ω => (e i ω).2.trans (hC ..)⟩⟩

private lemma best {u : b.Sources (L.prod M)} {x}
    (h : b.Sends u (b.sub.incl x)) {v w} {y z}
    (hy : b.Sends v (b.sub.incl y)) (hz : b.Sends w (b.sub.incl z))
    (he : ∀ i, split (u i) = (v i,w i)) :
    b.pixels.Best b.Seed' x y z := by
  rintro y' ⟨v',hy'⟩ z' ⟨w',hz'⟩
  refine .of_forall fun ω => ?_
  obtain ⟨s⟩ := SampleAPI.sample (r.prime p) ω
  apply le_of_tendsto_of_tendsto' (h.dist_image (hy.tens hz) s)
    (h.dist_image (hy'.tens hz') s)
  rintro ⟨i,e⟩
  rw [(b.ok i).good.eval_tens _ (hy.reg _) (hz.reg _),
    (b.ok i).good.eval_tens _ (hy'.reg _) (hz'.reg _)]
  have t := splitProj_min ((b.D i).eval e (u i))
    ((b.D i).eval e (v' i)) ((b.D i).eval e (w' i))
  rw [splitProj,(b.ok i).good.eval_split _ (h.reg i),he] at t
  exact t

lemma nearest (b : Breeze r p) : Split b.sub.geo ∧ b.pixels.Nearest := by
  apply PixelMap.split_nearest_of_best b.dense
  rintro L M L' M' x y ⟨u,h⟩ ⟨v,k⟩
  obtain ⟨a,ha⟩ := h.toSmall.split₀.1.sends'
  obtain ⟨d,hd⟩ := h.toSmall.split₀.2.sends'
  obtain ⟨e,he⟩ := k.toSmall.split₀.1.sends'
  obtain ⟨f,hf⟩ := k.toSmall.split₀.2.sends'
  refine ⟨a,d,e,f,best h ha hd (fun _ => rfl),best k he hf (fun _ => rfl),?_⟩
  apply best ((h.tens k).push _) (ha.tens he) (hd.tens hf)
  intro i
  let := (b.ok i).good.split_base
  exact Split.grouped ..

end Breeze
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
