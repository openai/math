module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV

/-!
# Regular profiles

Closure properties for regular profiles.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

open Filter Topology

/-- Compact nonnegative lower-semicontinuous BV profile at finite level `F`. -/
structure Regular (F : Level) (p : Profile) : Prop where
  lsc : p.Lsc
  bv : p.BV
  atLevel : p.AtLevel F

variable {F K : Level} {p q : Profile} {r : ℝ}

namespace Regular

lemma basic (hp : p.Regular F) : p.Basic := hp.lsc.toBasic
lemma compact (hp : p.Regular F) : p.Compact := hp.basic.compact
lemma nonneg (hp : p.Regular F) : 0 ≤ p := hp.basic.nonneg
lemma phase (hp : p.Regular F) : p.Phase F :=
  ⟨hp.nonneg, hp.compact, hp.atLevel, hp.bv⟩

lemma mono (hp : p.Regular F) (h : F ≤ K) : p.Regular K :=
  ⟨hp.lsc, hp.bv, hp.atLevel.mono h⟩

lemma zero : Regular F 0 := ⟨.zero, .zero, .zero⟩

lemma add (hp : p.Regular F) (hq : q.Regular F) : (p + q).Regular F :=
  ⟨hp.lsc.add hq.lsc, hp.bv.add hq.bv, hp.atLevel.add hq.atLevel⟩

lemma sup (hp : p.Regular F) (hq : q.Regular F) : (p ⊔ q).Regular F :=
  ⟨hp.lsc.sup hq.lsc, hp.bv.sup hq.bv, hp.atLevel.sup hq.atLevel⟩

lemma inf (hp : p.Regular F) (hq : q.Regular F) : (p ⊓ q).Regular F :=
  ⟨hp.lsc.inf hq.lsc, hp.bv.inf hq.bv, hp.atLevel.inf hq.atLevel⟩

lemma left (hp : p.Regular F) (z) : (p.left z).Regular F :=
  ⟨hp.lsc.left z, hp.bv.left z, hp.atLevel.left z⟩

lemma right (hp : p.Regular F) (z) : (p.right z).Regular F :=
  ⟨hp.lsc.right z, hp.bv.right z, hp.atLevel.right z⟩

lemma U (hp : p.Regular F) (z) : (p.U z).Regular F :=
  ⟨(hp.lsc.right z).smul (Real.exp_pos _).le, hp.bv.U z, hp.atLevel.U z⟩

lemma transpose (hp : p.Regular F) : p.transpose.Regular F :=
  ⟨hp.lsc.transpose, hp.bv.transpose, hp.atLevel.transpose⟩

lemma smul (hp : p.Regular F) (hr : 0 ≤ r) : (r • p).Regular F :=
  ⟨hp.lsc.smul hr, hp.bv.smul _, hp.atLevel.smul _⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Profile} (hf : ∀ i ∈ s, (f i).Regular F) :
    (∑ i ∈ s, f i).Regular F :=
  Finset.sum_induction f (Regular F) (fun _ _ => add) zero hf

end Regular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
