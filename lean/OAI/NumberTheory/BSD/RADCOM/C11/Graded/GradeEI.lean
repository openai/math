module
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Degree
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.EmbedTransfer
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TransferEI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.PDBound

/-!
# EI transfer across grading

* `Deg.ineq_gradeFil`: unshifted EI inequality.
* `Deg.ei_gradeFil`: unshifted EI (assume energy small at some PD test).
* `Deg.ei_gradeFil_shift`: shifted EI if unshifted EI holds.
* `Deg.ei_gradeFil_center`: centering special case.

Uses the `GradedEI` service by transporting through `Fil.Chain.embed`.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet Set OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy
local notation:90 d:90 " ↾ₗ " x:90 => Deg.comap d (Subtype.val : (Iic (Ob.full x)) → _)

section shift
variable {L : Type*} [RankLat L] {A : Type*} [AddCommGroup A] [Module ℝ A]

public theorem grade_plus_eq_wprod (d : Deg L A) (c : FChain L) (s : c.ι → A) :
    (d.grade c).plus (fun W => ∑ i : c.ι, len (W i) • s i) =
      Deg.wprod _ (fun i => (d.layerD c i).charge (indic ⊤) (s i)) := by
  ext W
  · rfl
  · rw [deg_plus, deg_grade, ← Finset.sum_add_distrib, deg_wprod]
    apply Finset.sum_congr rfl
    intro i _
    rw [deg_charge]
    rw [pair_indic, top_inf_eq]
    simp only [one_smul]
    rfl

end shift

variable {B : Blocks} {v : Dims B}

section grade_shift
variable {L : Type 1} [RankLat L] {c : FChain L} {d : Deg L (Form v)} {e : Euler v}

private theorem grade_ei_shift [GradedEI.{1}] (hd : d.Law) (hr : d.ChainReg c)
    (h : (d.grade c).EI e) (s : c.ι → Form v) :
    ((d.grade c).plus (fun W => ∑ i, len (W i) • s i)).EI
      (e + ∑ i, c.mass i •
        ((d.means c i + s i).Q (d.means c i + s i) - (d.means c i).Q (d.means c i))) := by
  rw [grade_plus_eq_wprod]
  have h' i : (d.layerD c i).EBase := ⟨hd.interval (hr.lo i), hr.hi i⟩
  have z := GradedEI.shift h' h s
  unfold shiftEuler shiftIncrement at z
  simp only [one_smul] at z
  exact z

end grade_shift

variable {C : Sheet} [C.Length] [C.Complete]
  {γ : Type} [Finite γ] [LinearOrder γ]
  {d g : Deg C.Cut (Form v)} {e : Euler v} {f : C.Fil γ}

public theorem eBase_gradeFil_zero (hf : f.Chain) (hd : (d ↾ₗ f.base).Law)
    (hr : d.Filters f) (hg : g.Same (d.gradeFil f 0)) :
    (g ↾ₗ f.gr).EBase := by
  apply ((gradeFil_transfer_zero hf d).congr (Same.refl _) (hg.symm.comap _)).eBase.mpr
  exact ⟨hd.grade ((filters_iff ..).mp hr), hr.hi⟩

variable [GradedEI.{1}]

public theorem ineq_gradeFil (hf : f.Chain) (hd : (d ↾ₗ f.base).EBase)
    (he : (d ↾ₗ f.base).Ineq e) (hr : d.Filters f) (hg : g.Same (d.gradeFil f 0)) :
    (g ↾ₗ f.gr).Ineq e := by
  have z := ((gradeFil_transfer_zero hf d).congr (Same.refl _) (hg.symm.comap _)).ineq e
  rw [one_smul] at z
  intro ι inst q hq
  exact Iff.mpr z (GradedEI.grade hd he ((filters_iff ..).mp hr)) hq

public theorem ei_gradeFil {X : Form v}
    (hf : f.Chain) (hd : (d ↾ₗ f.base).EI e)
    (hr : d.Filters f) (hg : g.Same (d.gradeFil f 0))
    (hX : X.PD) (hs : ((g ↾ₗ f.gr).test X).Small) :
    (g ↾ₗ f.gr).EI e :=
  Ineq.ei (ineq_gradeFil hf hd.toEBase hd.ineq hr hg)
    (eBase_gradeFil_zero hf hd.toLaw hr hg) hd.symm hX hs

variable [Fintype γ]

public theorem ei_gradeFil_shift
    {s r : γ → Form v} {up : Deg C.Cut (Form v)}
    (hf : f.Chain) (hd : (d ↾ₗ f.base).Law)
    (hr : d.Filters f) (hu : up.Same (d.gradeFil f 0))
    (he : (up ↾ₗ f.gr).EI e)
    (hg : g.Same (d.gradeFil f s))
    (hm : ∀ i, (len (f.hi i) - len (f.lo i)) • r i = d.deg (f.hi i) - d.deg (f.lo i)) :
    (g ↾ₗ f.gr).EI
      (e + ∑ i, (len (f.hi i) - len (f.lo i)) •
        ((r i + s i).Q (r i + s i) - (r i).Q (r i))) := by
  have z := ((gradeFil_transfer_zero hf d).congr (Same.refl _) (hu.symm.comap _)).ei e
  rw [one_smul] at z
  have t := (gradeFil_transfer hf d s).congr (Same.refl _) (hg.symm.comap _)
  rw [← one_smul ℝ (e + _), t.ei]
  convert grade_ei_shift hd ((filters_iff ..).mp hr) (z.mp he) s using 2
  apply Finset.sum_congr
  · ext; simp
  · intro i _
    change hf.fchain.mass i • _ = hf.fchain.mass i • _
    by_cases hi : hf.fchain.mass i = 0
    · rw [hi, zero_smul, zero_smul]
    · rw [smul_right_injective _ hi
        ((hm i).trans ((d ↾ₗ f.base).mass_smul_means hf.fchain i).symm)]

public theorem ei_gradeFil_center
    {r : γ → Form v} {up : Deg C.Cut (Form v)}
    (hf : f.Chain) (hd : (d ↾ₗ f.base).Law)
    (hr : d.Filters f) (hu : up.Same (d.gradeFil f 0))
    (he : (up ↾ₗ f.gr).EI e)
    (hg : g.Same (d.gradeFil f (-r)))
    (hm : ∀ i, (len (f.hi i) - len (f.lo i)) • r i = d.deg (f.hi i) - d.deg (f.lo i)) :
    (g ↾ₗ f.gr).EI
      (e - ∑ i, (len (f.hi i) - len (f.lo i)) • (r i).Q (r i)) := by
  simpa only [Pi.neg_apply, add_neg_cancel, map_zero, zero_sub, smul_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg] using ei_gradeFil_shift hf hd hr hu he hg hm

end OAI.NumberTheory.BSD.RADCOM.Deg
