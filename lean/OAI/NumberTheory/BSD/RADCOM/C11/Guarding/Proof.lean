module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.GuardService
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.GradeSig
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleAppend
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.SlopeVariance
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Variance
import OAI.NumberTheory.BSD.RADCOM.C11.World.Pull
import OAI.NumberTheory.BSD.RADCOM.C11.World.RawGroup
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C11.Guarding.Grouping
import OAI.NumberTheory.BSD.RADCOM.C11.Guarding.HBounds
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Validity of the arithmetic guard

* HV measures within-variance on the pure H realizations. Vertical comparison
  by `VarCmp`. Adaptive append law via segment convolution in the horizontal
  bundles (`OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleAppend`), including possible infinite
  variances.
* To group, tensor the realizations (`Realize.Sim.group`) and pull to the
  probe system on the new coordinate set.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Guarding
open Sheet Diag

section Unrestricted
variable {D : Coh} [D.Metric] {A : D.C.Ob} {X : D.G.Ob}

omit [D.Metric] in
abbrev latD (A : D.C.Ob) (X : D.G.Ob) : Deg X.Lat ℝ :=
  (D.D A).comap Subtype.val

variable {a : FChain X.Lat} (ha : (latD A X).ChainReg a)
include ha

lemma segment (i) : (D.D A).Segment (a.lo i).val (a.hi i).val :=
  Coh.Reg.segment (ha.lo i) (ha.hi i) (a.le i)

lemma layer_variance (i) :
    ((latD A X).layerD a i).variance =
      ((D.D A).seg (a.lo i).val (a.hi i).val).VarE :=
  (segment ha i).variance_Iic

end Unrestricted

lemma within_append {D : Coh} [D.Metric] [D.Strict] [D.TensorCompat]
    {A B C : D.C.Ob} {X Y Z : D.G.Ob}
    {a : FChain X.Lat} {b : a.ι → FChain Y.Lat}
    (hA : D.Form A X) (hB : D.Form B Y) (hC : D.Form C Z)
    (hr : Y.rk = 1)
    (ha : (latD A X).ChainReg a)
    (hb : ∀ i, (latD B Y).ChainReg (b i))
    {f} (hf : D.Isom (A * B) C f)
    (g : f :ₒ X * Y ⟶ Z) :
    (latD C Z).withinV (a.append b Z f g hf.iso.epi) =
      (latD A X).withinV a + ∑ i, (a.mass i : EReal) * (latD B Y).withinV (b i) := by
  let c := a.append b Z f g hf.iso.epi
  let pair (i : a.ι) (T : D.G.Cut) :=
    (a.lo i).val * Y.full ⊔ (a.hi i).val * T
  have lo (i) : D.Reg A (a.lo i).val := ha.lo i
  have hi (i) : D.Reg A (a.hi i).val := ha.hi i
  have full : D.Reg B Y.full := hB.eta ▸ hB.bundle.fullOn.top
  have reg (i) {T} (hT : D.Reg B T) : D.Reg (A * B) (pair i T) :=
    ((lo i).mul full).sup ((hi i).mul hT)
  have hc : (latD C Z).ChainReg c := by
    constructor
    · rintro ⟨i,j⟩
      exact hf.reg_map (reg i ((hb i).lo j))
    · rintro ⟨i,j⟩
      exact hf.reg_map (reg i ((hb i).hi j))
  refine Deg.withinV_append hA.eBaseLat hB.eBaseLat hC.eBaseLat ha hb hc hr toLex ?_
  intro i j
  let k : c.ι := ⟨i,j⟩
  have s : (D.D C).seg (c.lo k).val (c.hi k).val =
      (D.D A).seg (a.lo i).val (a.hi i).val *
      (D.D B).seg ((b i).lo j).val ((b i).hi j).val :=
    (hf.seg_map (reg i ((hb i).lo j)) (reg i ((hb i).hi j)) (sup_le_sup le_rfl
      (mul_le_mul_right (show ((b i).lo j).val ≤ _ from (b i).le j) _))).trans
    ((lo i).seg_mul_append_aux (hi i) ((hb i).lo j) ((hb i).hi j)
      (a.le i) ((b i).le j) full ((b i).hi j).property)
  change ((latD C Z).layerD c k).variance = _
  rw [layer_variance hc k, layer_variance ha i, layer_variance (hb i) j,
    s, SLaw.VarE_mul, (segment ha i).mass, (segment (hb i) j).mass, mul_comm]
  rfl

universe u
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D} {β : Beta}

section HV
variable [Deg.CompareGrade.{1}] [D.G.Linear KB]
    {X : D.G.Ob} {σ : Type} [Fintype σ] [DecidableEq σ] {w : Raw X σ}
    {r : Realize G F L (QCol σ)} {v : Vis X}
    (hw : w.Valid β)
    (h : r.Sim w.words Quat.translate β w.e.correction v)
include hw h

lemma cmpWord {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → QCol σ) :
    (w.words.chart p).single.VarCmp (latD (r.wordObj (fun i => .H (p i))) _)
      β (w.e.correction.val p) :=
  h.varCmp_single β.pos hw.law (fun i => .H (p i))

lemma cmpLetter (x : QCol σ) :
    (w.words.letter x).single.VarCmp (latD (r.obj (.H x)) _) β (w.e x.cov x.cov) := by
  have hc := h.varCmp_letter β.pos hw.law (.H x)
  rw [QEuler.correction_val, Fintype.sum_unique] at hc
  exact hc

lemma hv : ∃ V : HV X σ, V.Valid w β := by
  let d : HV X σ := {
    word := fun p => (latD (r.wordObj (fun i => .H (p i))) _).withinV
    letter := fun x => (latD (r.obj (.H x)) _).withinV
  }
  refine ⟨d, {
    word_nonneg := fun p _ => (cmpWord hw h p).nonneg
    letter_nonneg := fun x _ => (cmpLetter hw h x).nonneg
    word_le := fun p _ => (cmpWord hw h p).withinV_le
    word_zero := ?_
    letter_zero := ?_
    upper := fun x _ => (cmpLetter hw h x).upper
    append := ?_
  }⟩
  · intro I _ _ _ c hc
    exact (cmpWord hw h 0).vanish hc (fun _ hx => hw.spectator.zero hx)
      (by simp [QEuler.correction_val])
  · intro c hc
    exact (cmpLetter hw h 0).vanish hc (fun _ hx => hw.spectator.zero_letter hx)
      (by simp)
  · intro I _ _ _ J _ _ _ p x e a b ha hb
    let ma : J → WaveMode G ι (QCol σ) := fun j => .H (p j)
    let m : I → WaveMode G ι (QCol σ) := fun i => .H (appendFn p x e i)
    have split : D.Isom (r.wordObj m) (r.wordObj ma * r.obj (.H x)) (X.wordSplit e) := by
      have t := h.valid.wordObj_append m e
      rwa [show m ∘ e ∘ Sum.inl = ma from funext fun _ => by simp [m, ma],
        show m (e (.inr ())) = .H x by simp [m]] at t
    exact within_append (h.valid.form_word ma) (h.valid.form (.H x)) (h.valid.form_word m)
      hw.rk ((cmpWord hw h p).chainReg ha) (fun i => (cmpLetter hw h x).chainReg (hb i))
      split.inv (X.wordAppend_inv_on e)

end HV

lemma valid [Pack.Theory.{u}] [Deg.CompareGrade.{1}] [FreeUl U] [D.G.Linear KB]
    {Φ : CoreAction W G} (M : Rig F L Φ) :
    (M.worldGuard β).Valid β where
  hv := by
    rintro X σ _ _ w hw ⟨r,v,h,-⟩
    exact hv hw h
  group := by
    rintro X σ _ _ w - ⟨r,v,h,hr⟩ J _ _ _
    refine ⟨(r.group J).pull separate, v.group J, ?_, (hr.group J).pull separate⟩
    change Realize.Sim _ (w.toQuat.group J).words _ _ (w.e.word J).correction _
    rw [Quat.group_words, QEuler.correction_group]
    exact (h.group J).pull separate rfl (fun x z => funext (Quat.separate_translate x z))

end OAI.NumberTheory.BSD.RADCOM.C11.Guarding

namespace OAI.NumberTheory.BSD.RADCOM.C11
universe u

public theorem guardService [Diag.Pack.Theory.{u}] [Deg.CompareGrade.{1}] :
    GuardService.{u} where
  worldGuard_valid M _ := Guarding.valid M

end OAI.NumberTheory.BSD.RADCOM.C11
