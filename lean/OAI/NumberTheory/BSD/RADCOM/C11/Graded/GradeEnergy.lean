module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.EmbedDegree
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.EmbedTransfer
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TransferScalar
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Product

/-!
# Energy under grading and shifting

No finiteness assumption.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set Sheet

local notation:90 d:90 " ↾ₗ " x:90 => Deg.comap d (Subtype.val : (Iic (Ob.full x)) → _)

section
variable {L : Type*} [RankLat L] {c : FChain L} {d : Deg L ℝ}
  (hd : d.EBase) (hr : d.ChainReg c) (s : c.ι → ℝ)
include hd hr

private lemma sum_energy :
    ((d.grade c).charge (c.center s) 1).energy =
      ∑ i, ((d.layerD c i).shift (s i)).energy := by
  rw [show (d.grade c).charge (c.center s) 1 = _ from charge_central _ _ _]
  rw [energy_wprod _ (fun i => (hd.eBase_layerD hr i).shift _)]
  simp

private lemma shift_energy :
    ((d.grade c).charge (c.center s) 1).energy =
      (d.grade c).energy + ((∑ i, (s i * (d.deg (c.hi i) - d.deg (c.lo i)) +
        c.mass i * s i ^ 2 / 2) : ℝ) : EReal) := by
  have t :
      ((d.grade c).charge (c.center s) 1).energy =
        (d.grade c).energy + (((d.grade c).fd (c.center s) + size (c.center s)^2/2 : ℝ) : EReal) :=
    energy_charge_central _ (hd.eBase_layerD hr) s
  rw [t, hd.fd_center hr s, c.size_center_sq, Finset.sum_div, ← Finset.sum_add_distrib]
  rfl

end


variable {C : Sheet} [C.Length] [C.Complete] {d g up : Deg C.Cut ℝ}

section grade
variable {γ : Type} [Finite γ] [LinearOrder γ] {f : C.Fil γ}
  (hf : f.Chain) {s : γ → ℝ}

private theorem base0 (hu : up.Same (d.gradeFil f 0)) :
    (up ↾ₗ f.gr).energy = ((d ↾ₗ f.base).grade hf.fchain).energy := by
  rw [((gradeFil_transfer_zero hf d).congr (Same.refl _) (hu.symm.comap _)).energy,
      EReal.coe_one, one_mul]

private theorem bases (hg : g.Same (d.gradeFil f s)) :
    (g ↾ₗ f.gr).energy =
      (((d ↾ₗ f.base).grade hf.fchain).charge (hf.fchain.center s) 1).energy := by
  rw [((gradeFil_transfer_charge hf d s).congr (Same.refl _) (hg.symm.comap _)).energy,
      EReal.coe_one, one_mul]

variable (hd : (d ↾ₗ f.base).EBase) (hr : d.Filters f)
include hf hd hr

public theorem energy_gradeFil_zero (hu : up.Same (d.gradeFil f 0)) :
    (up ↾ₗ f.gr).energy =
      ∑ i, ((d ↾ₗ f.base).layerD hf.fchain i).energy := by
  rw [base0 hf hu]
  exact hd.energy_grade ((filters_iff ..).mp hr)

public theorem energy_gradeFil (hg : g.Same (d.gradeFil f s)) :
    (g ↾ₗ f.gr).energy =
      ∑ i, (((d ↾ₗ f.base).layerD hf.fchain i).shift (s i)).energy := by
  rw [bases hf hg]
  exact sum_energy hd ((filters_iff ..).mp hr) s

public theorem energy_gradeFil_shift [inst : Fintype γ]
    (hu : up.Same (d.gradeFil f 0)) (hg : g.Same (d.gradeFil f s)) :
    (g ↾ₗ f.gr).energy = (up ↾ₗ f.gr).energy +
      ((∑ i, (s i * (d.deg (f.hi i) - d.deg (f.lo i)) +
        (len (f.hi i) - len (f.lo i)) * s i ^ 2 / 2) : ℝ) : EReal) := by
  rw [bases hf hg, base0 hf hu]
  exact (Subsingleton.elim hf.fchain.finite inst) ▸ shift_energy hd ((filters_iff ..).mp hr) s

end grade


section chain
variable [C.Ab] {X : C.Ob} {c : FChain (Iic X.full)}
  (hd : (d ↾ₗ X).EBase) (hr : d.Filters c.toFil)
include hd hr

public theorem energy_toFil_zero (hu : up.Same (d.gradeFil c.toFil 0)) :
    (up ↾ₗ c.toFil.gr).energy = ∑ i, ((d ↾ₗ X).layerD c i).energy :=
  (energy_gradeFil_zero c.chain_toFil hd hr hu).trans
    (congrArg (fun p => ∑ i, ((d ↾ₗ X).layerD p i).energy) c.fchain_toFil)

public theorem energy_toFil {s : c.ι → ℝ} (hg : g.Same (d.gradeFil c.toFil s)) :
    (g ↾ₗ c.toFil.gr).energy = ∑ i, (((d ↾ₗ X).layerD c i).shift (s i)).energy := by
  have aux (p : FChain (Iic X.full)) (e : p = c) (t : p.ι → ℝ) (he : HEq t s) :
      (∑ i, (((d ↾ₗ X).layerD p i).shift (t i)).energy) =
        ∑ i, (((d ↾ₗ X).layerD c i).shift (s i)).energy := by
    subst p; rw [eq_of_heq he]
  exact (energy_gradeFil c.chain_toFil hd hr hg).trans (aux _ c.fchain_toFil _ .rfl)

end chain
end OAI.NumberTheory.BSD.RADCOM.Deg
