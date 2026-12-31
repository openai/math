module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Inputs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid.Staging

/-!
# Instantaneous reading at a zero measured scale
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Literal Filter

section
variable {s : OC.Scale} {A B : Bundle s} {I S : Type} {F : Tensor.Format S I}

structure Null (P : Placement A B F) : Prop where
  tin : P.tin = 0
  tout : P.tout = 0
  coord : ∀ j, P.coord j = 0
  total : ∀ᶠ k in s.U, ∀ i b a, P.total i k b a = 0

end

class NullLemma : Prop where
  cheap {q : ℕ} [Fact q.Prime] {N : Type} [Nontrivial N] (c : LocalScene q N) (a : Apt N)
    {A B : Bundle c.s} {I S L : Type} [Finite I] [Finite L] {F : Tensor.Format S I}
    {P : Placement A B F} (hp : Null P)
    {x : L → I → Block (QpBar q) A B}
    (hx : Literal.Valid c.budget P.input P.output (P.tag a) x)
    (h : ∀ l i k b a, ‖x l i k b a‖ ≤ 1) :
    c.reader.read P.input P.output (P.tag a) x ≤ (c.D.record 0 id).val

open Mask
namespace Plan

variable {I J W L : Type} {K : GField}
variable (p : Plan I J W L K)
variable {q : Nat.Primes} (hg : p.γ q = 0) (B : Band) (k n : ℕ)
include hg

lemma span_zero : (p.config B (.meas q)).span n = 0 := by
  simp [Config.span,config,stage,scale,hg]

lemma sites_zero (j) : (p.config B (.meas q)).sites j = 0 := by
  rcases j with (_ | (_|(_|⟨_,_,_,_|(_|_)⟩))) <;>
    simp [Config.sites,Config.requestPoint,config,stage,scale,hg]

variable [Fintype I]

lemma price_zero : p.price B k n (.meas q) = ⟨0,0,0,0,0⟩ := by
  unfold price
  apply Price.ext
  · funext w; rcases w with ⟨_,_,_|_⟩ <;>
      simp [Config.price,Config.span,config,stage,offset,tilt,scale,hg]
  · funext w; rcases w with ⟨_,_,_|_⟩ <;>
      simp [Config.price,Config.span,config,stage,offset,tilt,scale,hg]
  · funext x; rcases x with (_|⟨_,_,_,_|(_|_)⟩) <;>
      simp [Config.price,config,stage,offset,tilt,scale,hg]
  · rfl
  · funext i j; simp [Config.price,surcharge]

variable [Fintype J] [Fintype W] [Finite L]

lemma place_null {s : OC.Scale} (f : Oscillator.Frame s) (d) :
    Null (p.place f B k n d (.meas q)) where
  tin := by simp [place,p.span_zero hg]
  tout := p.span_zero hg B n
  coord := p.sites_zero hg B
  total := by
    filter_upwards [d.total_eventually (L := L) f (step k)] with m hm
    intro i b a
    change d.total f (step k) (p.price B k n (.meas q)) i m b a = 0
    rw [hm,p.price_zero hg]
    simp [Price.charge]

end Plan

theorem zeroLemma [CreditsLemma] [NullLemma] : ZeroLemma where
  raw_zero hp s f N nt X a q i hg B k n := by
    rename_i p
    rw [Plan.raw_eq]
    refine iSup_le fun d => ?_
    have hn := p.place_null hg B k n f d
    have hc := CreditsLemma.credits hp (hp.good (.inr hg)) f B k n d
    exact NullLemma.cheap (X.samples.loc q i) a hn
      (hc.valid q (X.embed _ q i) a (by rw [Placement.forward,hn.tin,hn.tout]))
      (hc.integral q (.inr rfl) _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
