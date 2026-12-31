module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chorus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plays
import OAI.NumberTheory.Langlands.Finale
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.Mimes

/-! Spin covariance of accessible cuts. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open FundamentalCurve Cyc

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {d : Donor T.K} {F : TFun B.R.N (FB C)} {w : Gig d F}

variable {X : B.R.N} {x : (T.atLevel d.joined).sys.pred X}
  {a : K d.p → Sb (gen C (F X))} {g : T.K}

lemma spin (h : w.check.Plays x a) (hg : g ∈ d.good) :
    w.check.Plays ((T.atLevelAct d.joined).act (1,g⁻¹) x)
      (fun z => a (pow (d.chi g) z)) := by
  constructor
  · intro (i : I d)
    let j : I d := (i.1,i.2 * ⟨g,hg⟩)
    have e : pow (d.chi g) (w.check.z i) = w.check.z j := by
      change pow _ (pow _ _) = pow (d.chi (i.2.val*g)) (base d.p i.1)
      rw [map_mul, mul_comm, Cyc.pow_mul_apply]
    have r : move j = (1,g⁻¹) * move i := by
      unfold move
      rw [← mul_assoc]
      dsimp [j]
      rw [mul_inv_rev]
      exact congrArg (· * _) (Prod.ext (one_mul _).symm rfl)
    erw [e, h.sample]
    change w.still.genCut (T.D.action.act (move j) ((T.atLevel d.joined).incl x)) = _
    rw [r, T.D.action.act_mul_app]
    rfl
  · intro d' hd'
    simpa only [Function.comp_def,v_pow] using (h.mood d' hd').rot (d.chi g)

lemma stable (hx : w.check.Has x) (hg : g ∈ d.good) :
    w.check.Has ((T.atLevelAct d.joined).act (1,g) x) := by
  obtain ⟨_,h⟩ := hx
  have k := spin h (d.good.inv_mem hg)
  rw [inv_inv] at k
  exact ⟨_,k⟩

variable {f : Cantata d F}

lemma sample (hf : w.check.Shows f) (k : ℤ) (x : (T.atLevel d.joined).sys.pred X) :
    f.genCut (base d.p k) x =
      w.still.genCut (T.D.action.act (d.F ^ k) ((T.atLevel d.joined).incl x)) := by
  have e := (hf x).sample (k,1)
  change f.genCut (pow (d.chi 1) (base d.p k)) x =
    w.still.genCut (T.D.action.act ((1,(1 : T.K)⁻¹) * (d.F ^ k)) _) at e
  rwa [map_one,Cyc.pow_one_apply,inv_one,Prod.mk_one_one, one_mul] at e

lemma chorus [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}]
    (vS : w.check.Valid) (hf : w.check.Shows f)
    (j : ∀ {X} (x : (T.atLevel d.joined).sys.pred X),
      (T.atLevel d.good).mem ((T.atLevel d.joined).incl x) → f.Jump x) :
    Chorus d w.still f where
  law := hf.law vS
  warm := hf.warm vS
  sample := sample hf
  spin hz _ hg x := (spin (hf x) hg).eq (hf _) vS hz
  jump := j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
