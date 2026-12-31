module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeDeck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI

/-!
# Master seam Euler reduction and level descent (without priors)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Tower Arith
open scoped Ac

/-- Seams inputs (master). -/
class MasterAPI : Prop extends LevelSourceAPI, LevelPostAPI, KernelAPI where
  ambient (B : Base) [B.Valid] : Ambient B.R

namespace Deck

attribute [local instance] MasterAPI.ambient

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
    (X Y : Deck q) (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w)
    {f g : Profile T.K}

/-- Kernel-source associated to a deck. -/
abbrev k : KernelSource B.R q.G := X.label.source

@[simp] lemma k_mult : X.k.mult = 1 := X.mult

lemma neutral (hx : 0 ≤ X.w) : X.source.Neutral :=
  X.valid.tape.neutral hx

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [MasterAPI]

lemma good : X.k.Good (Level.lie q).sample 1 := X.valid.source_good

include hx

lemma ker_zero : X.ker 0 = ⊤ := by
  rw [ker,drop_zero]
  exact X.good.toRankLaws.ker_zero hx

lemma ker_rk (hf : OnLevel q f) :
    rk (X.ker f) = max (X.w - f.mass) 0 := by
  simpa only [ker,X.mult,one_mul,hf.mass_drop] using X.good.rk_ker hx (drop q f)

lemma top_rk : rk (⊤ : X.source.Cut) = X.w := by
  simpa only [X.mult,one_mul] using X.good.toRankLaws.rk_top hx

lemma ker_sup (hf : OnLevel q f) (hg : OnLevel q g) :
    X.ker (f ⊔ g) = X.ker f ⊓ X.ker g := by
  rw [ker,hf.drop_sup hg]
  exact X.good.ker_sup hx _ _

lemma ker_anti (hf : OnLevel q f) (hg : OnLevel q g) (h : f ≤ g) :
    X.ker g ≤ X.ker f :=
  X.good.toRankLaws.ker_antitone hx ((hf.drop_le_drop hg).mpr h)

lemma core_ker (f : Profile T.K) :
    (Level.lie q).sample.Core X.source (X.ker f) :=
  X.good.sectionLaws.core_ker hx _

include hy

lemma J_eq_sections (hf : OnLevel q f) (h : Continuous f) :
    X.J Y f = Y.k.sections (Level.lie q).sample Y.w X.source (X.ker f) :=
  ((X.good.pair Y.good).rectangles hx hy
    (hf.continuous_drop.mpr h).lowerSemicontinuous).symm

lemma J_clear (hf : OnLevel q f) (h : Continuous f) :
    (X.source.tensor Y.source).Clear (X.J Y f) := by
  rw [X.J_eq_sections Y hx hy hf h]
  exact Y.good.sectionLaws.clear_sections hy (X.core_ker hx _)

lemma J_rk (hf : OnLevel q f) (h : Continuous f) :
    rk (X.J Y f) = X.source.degree.capacity (X.ker f) Y.w := by
  rw [X.J_eq_sections Y hx hy hf h, Y.good.sectionLaws.rk_sections hy (X.core_ker hx _),
    k_mult,one_mul]

lemma J_zero : X.J Y 0 = ⊤ := by
  rw [X.J_eq_sections Y hx hy (by intro _ _ _; rfl) continuous_const, X.ker_zero hx]
  exact Y.good.sectionLaws.sections_top hy (X.neutral hx)

lemma J_sup (hf : OnLevel q f) (h : Continuous f)
    (hg : OnLevel q g) (h' : Continuous g) :
    X.J Y (f ⊔ g) = X.J Y f ⊓ X.J Y g := by
  have hl : OnLevel q (f ⊔ g) := fun _ _ e ↦ congrArg₂ max (hf e) (hg e)
  rw [X.J_eq_sections Y hx hy hl (h.sup h'), X.J_eq_sections Y hx hy hf h,
    X.J_eq_sections Y hx hy hg h', X.ker_sup hx hf hg]
  exact Y.good.sectionLaws.sections_inf hy (X.core_ker hx _) (X.core_ker hx _)

omit [MasterAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K] hx hy in
lemma dual_cts (h : Continuous f) : Continuous f.dual := by
  rw [funext (Profile.dual_apply f)]
  exact (h.comp continuous_inv).div TimeGroup.continuous_scale (fun _ ↦ (TimeGroup.scale_pos _).ne')

lemma J_dual (hf : OnLevel q f) (h : Continuous f) :
    (tBraid _ _).sub (X.J Y f) = Y.J X f.dual := by
  have h₁ : LowerSemicontinuous (drop q f) :=
    (hf.continuous_drop.mpr h).lowerSemicontinuous
  rw [X.J_eq_sections Y hx hy hf h, Y.J_eq_sections X hy hx hf.dual (dual_cts h)]
  change (tBraid _ _).hom.push (X.k.diagonal Y.k _ _ _ (drop q f)) =
    Y.k.diagonal X.k _ _ _ (drop q f.dual)
  rw [(X.good.pair Y.good).diagonal_dual hx hy h₁, hf.drop_dual,
    (tBraid _ _).hom_epic.push_pull]

omit hx hy
variable {r : LieQuotient T.K}

/-- Same tape at a lower level. -/
@[instance_reducible]
def lower (h : r ≤ q) : Deck r where
  L := X.L
  tape := X.tape
  label := X.label.post (LieQuotient.projOfLE h)
  w := X.w
  valid := X.valid.post (show Level.lie r ≤ Level.lie q from h)
  mult := X.mult
  uses := X.uses

@[simp] lemma lower_w (h : r ≤ q) : (X.lower h).w = X.w := rfl

lemma lower_ker (h : r ≤ q) (hf : OnLevel r f) : (X.lower h).ker f = X.ker f := by
  rw [ker,ker,hf.drop_larger h]
  exact X.valid.label.kernel_post X.valid.tape _
    (Level.projOfLE_surjective (show Level.lie r ≤ Level.lie q from h)) _ _

include hx hy in
lemma lower_J (h : r ≤ q) (hf : OnLevel r f) (hc : Continuous f) :
    (X.lower h).J (Y.lower h) f = X.J Y f := by
  rw [(X.lower h).J_eq_sections _ hx hy hf hc, X.J_eq_sections _ hx hy (hf.mono h) hc,
    ← X.lower_ker h hf]
  exact Y.valid.sections_post (show Level.lie r ≤ Level.lie q from h)
    hy ((X.lower h).core_ker hx _)

end Deck

end OAI.NumberTheory.Langlands.BlochKato.TP
