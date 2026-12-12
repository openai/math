module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.MonodromyPair
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ArithmeticExtension
import OAI.NumberTheory.Transcendence.Curves.Punctured

/-!
# Extensions of paired monodromy representations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix
open Pair GrowthBounds
open Groups (FI)

variable {T H : Hall}

def MonodromyCost (x : T.Mark) (n : ℕ → FI) (P : ∀ m, Pair x (n m)) : Prop :=
  ∀ g, BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ ((P m).b g) t

private lemma dock_motion {u v : T.Pt} (e : u = v) : ∃ g, T.sail g = T.dock e := by
  subst v
  exact ⟨.refl _,by simp⟩

lemma prices_pair (x : T.Mark) (n : ℕ → FI) (V : ∀ m, ArithmeticSystem 2 T (n m)) :
    MonodromyCost x n (fun m => pair x (V m)) ↔ Tariff n V := by
  constructor
  · intro h s v e
    obtain ⟨g,hg⟩ := dock_motion e
    obtain ⟨t,ht⟩ := h (closeLoop x g)
    refine ⟨t,fun m => ?_⟩
    have eq : ((V m).shift s v e).val = (pair x (V m)).b (closeLoop x g) := by
      apply Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective
      dsimp only
      rw [Pair.together,sea_close,hg,a_close,ArithmeticSystem.tr_dock]; rfl
    rw [eq]
    exact ht m
  · intro h g
    exact h _ x (T.covering.monodromy g ⟨x,rfl⟩).property

variable (f : Pass T H)

def pb (x : T.Mark) : BettiLoops x →* BettiLoops (f.lift x) :=
  FundamentalGroup.mapOfEq f.pt (f.loc_lift x).symm

def pa (x : T.Mark) : ArithmeticLoops x →ₜ* ArithmeticLoops (f.lift x) where
  toMonoidHom := MonoidHom.mk' (f.sendLift x x) (fun _ _ => f.send_trans (f.loc_lift x).symm (f.loc_lift x).symm (f.loc_lift x).symm ..)
  continuous_toFun := f.continuous_send (f.loc_lift x).symm (f.loc_lift x).symm

lemma pa_sea (x : T.Mark) (g : BettiLoops x) :
    pa f x (compareLoops x g) = compareLoops (f.lift x) (pb f x g) := by
  suffices ∀ {y} (e : f.pt (T.loc x) = y),
      f.send e e (T.sail g) = H.sail (FundamentalGroup.mapOfEq f.pt e g) from this (f.loc_lift x).symm
  rintro _ rfl
  rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
  exact f.send_sail _

lemma mem_pb_ker (x : T.Mark) (g : BettiLoops x) :
    g ∈ (pb f x).ker ↔ g.toPath.map f.pt = .refl _ := by
  suffices ∀ {y} (e : f.pt (T.loc x) = y),
      FundamentalGroup.mapOfEq f.pt e g = 1 ↔ _ from this (f.loc_lift x).symm
  rintro _ rfl
  rw [FundamentalGroup.mapOfEq_apply,Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

variable {x : T.Mark} {n k : Type}
  [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

local notation "qt" => algebraMap ℚ ℚ_[2]
local notation "qc" => algebraMap ℚ ℂ

def NoFixedVector (V : Pair x n) : Prop :=
  ∀ v, (∀ g : (pb f x).ker, (V.b g).map qc *ᵥ v = v) → v = 0
open Curves in
lemma rough_pair (h : LoopExact f.pt) (V : ArithmeticSystem 2 T n) :
    NoFixedVector f (pair x V) ↔ NoVerticalInvariants f.toHom V := by
  constructor
  · intro r s v fix
    apply r
    intro g
    rw [show (pair x V).b g = (pair s V).b (closeLoop s g.val) from
      (b_close V x x g.val).symm]
    have e : (closeLoop s g.val).toPath.map f.pt = .refl _ := by
      change (((link s x).trans g.val.toPath).trans _).map _ = _
      rw [πpath.map_trans,πpath.map_trans, (mem_pb_ker ..).mp g.property, πpath.map_symm]
      simp
    generalize closeLoop s g.val = l at *
    obtain ⟨q⟩ := l
    obtain ⟨u,i,k⟩ := h _ q ((Path.Homotopic.Quotient.eq ..).mp e)
    change ((V.betti s s (.mk q)).val.map qc) *ᵥ v = v
    rw [(Path.Homotopic.Quotient.eq ..).mpr i]
    exact fix u k
  · intro u v fix
    refine u x v fun q k => fix ⟨FundamentalGroup.fromPath (.mk q), (mem_pb_ker ..).mpr ?_⟩
    exact congrArg Path.Homotopic.Quotient.mk
      (show q.map f.pt.continuous = .refl _ from Path.ext (funext k))

structure BlockExtension (V : Pair x n) (X : Pair (f.lift x) k) (L : Pair x (n ⊕ k)) : Prop where
  whole : X.IntegralPair
  block (r) : ∃ b, L.a r = fromBlocks (V.a r) b 0 (X.a (pa f x r))
  rough : NoFixedVector f L

lemma payload (h : LoopExact f.pt) (V : ArithmeticSystem 2 T n) (X : ArithmeticSystem 2 H k) (L : ArithmeticSystem 2 T (n ⊕ k))
    (hc : BlockExtension f (pair x V) (pair (f.lift x) X) (pair x L)) : Payload f V X L := by
  obtain ⟨i,b⟩ := (integralPair_of_integral X).mp hc.whole
  refine ⟨i,b,fun s t r => ?_,(rough_pair f h L).mp hc.rough⟩
  rw [← a_close (x := x) L, ← a_close (x := x) V, ← a_close (x := x) (X.pull f)]
  exact hc.block _
