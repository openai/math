module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Matching
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard.LoomYard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Hardy
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Standard
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.YardSea
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit.NeedleAPI.Needle

/-!
# Unlocking the match estimates

Main assembly point for the alternative to the rank calculation of
Paper 2 §16. Vertical axes from a toric tape with the packet laws.
Horizontal axes may be taken from external ordinary binary axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS Audit
open Arith (Coherent)

variable {ι : Type}
variable {B : Base} [Coherent B.R]

variable {A C : B.R.Bundle}

def Armed (A : B.R.Bundle) (v : Loom A.gen ι) :=
  ∀ i, Hardy A (v.ax i) v.base

def Tuned (C : B.R.Bundle) (h : Rack C.gen ι) :=
  ∀ i, Ready C (h.ax i)

variable [∀ v : B.R.Place, v.canSpec.Good]

lemma Yard.armed {L} [ETape.StructureAPI] (Y : Yard B L) (e : ι ↪ ℕ)
    (a : Shape) {I} (w) (r : Tax I) :
    Armed (Y.slot a I w) (Y.loom e a w r) :=
  fun i => Y.hardy a w (e i) r

lemma HB.ready {w} {H : HB B.R w} (p : 0 < w) (k : H.Law) (l : HB.Local B H) :
    Ready H.E (HB.axis p k) :=
  ⟨HB.fair .., .of_forall fun _ => .of_forall fun v => HB.hf p k l v⟩

omit [∀ v : B.R.Place, v.canSpec.Good] in
lemma Tuned.twist {x} (h : Tuned (ι:=ι) A x) (g) : Tuned A (x.twist g) :=
  fun i => (h i).rot _

lemma Armed.map {x} (h : Armed (ι:=ι) A x) {f} (k : Carries A C f) :
    Armed C (x.map f) := fun i => (h i).map k

lemma Tuned.map {x} (h : Tuned (ι:=ι) A x) {f} (k : Carries A C f) :
    Tuned C (x.map f) := fun i => (h i).map k

variable [B.Regular] [B.R.Excess] [B.R.Complete] [B.R.IsDense]

lemma match_of {v h} (k : Armed (ι:=ι) A v) (m : Tuned (ι:=ι) C h) : Matching v h := by
  have := NeedleAPI.proved
  have t (i) : ((lace v h).pair i).Thorough := thorough (k i) (m i)
  exact ⟨fun i => Reel.Thorough.homogeneous _ (t i),
    fun i _ _ inj _ => Reel.Thorough.grid _ (t i) inj⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
