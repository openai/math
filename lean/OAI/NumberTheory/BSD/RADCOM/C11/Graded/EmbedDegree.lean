module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Embed
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Degree
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainAPI
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Charges
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push

/-!
# Concrete and abstract graded degrees agree

Unshifted and vector shifted versions.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet Set OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete]
  {γ : Type} [Finite γ] [LinearOrder γ] {f : C.Fil γ} (hf : f.Chain)
  {A : Type*} [AddCommGroup A] [Module ℝ A] (d : Deg C.Cut A) (s : γ → A)

omit [AddCommGroup A] [Module ℝ A] in
theorem filters_iff :
    d.Filters f ↔ (d.comap Subtype.val).ChainReg hf.fchain :=
  ⟨fun h => ⟨h.lo,h.hi⟩, fun h => ⟨hf.toValid,h.lo,h.hi⟩⟩

theorem gradeFil_range {V : Iic f.gr.full}
    (hv : (d.gradeFil f s).Reg V) : V ∈ Set.range hf.embed :=
  (hf.mem_range_embed_iff V).mpr hv.1

theorem gradeFil_reg_embed (W : hf.fchain.Gr) :
    (d.gradeFil f s).Reg (hf.embed W) ↔ ((d.comap Subtype.val).grade hf.fchain).Reg W := by
  refine (and_iff_right (hf.split_embed W)).trans ?_
  exact forall_congr' fun i => by rw [hf.pull_embed]; rfl

theorem gradeFil_deg_embed (W : hf.fchain.Gr) :
    (d.gradeFil f s).deg (hf.embed W) =
      ((d.comap Subtype.val).grade hf.fchain).deg W +
        ∑ i : hf.fchain.ι, len (W i) • s i := by
  let : Fintype γ := hf.fchain.finite
  rw [gradeFil_deg, deg_grade, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf.pull_embed]
  rfl

theorem gradeFil_embed :
    ((d.gradeFil f s).comap Subtype.val).comap hf.embed =
      ((d.comap Subtype.val).grade hf.fchain).plus
        (fun W => ∑ i : hf.fchain.ι, len (W i) • s i) := by
  ext W
  · exact gradeFil_reg_embed hf d s W
  · exact gradeFil_deg_embed hf d s W

theorem gradeFil_embed_zero :
    ((d.gradeFil f 0).comap Subtype.val).comap hf.embed =
      (d.comap Subtype.val).grade hf.fchain := by
  rw [gradeFil_embed]
  ext W
  · rfl
  · simp [plus]

end OAI.NumberTheory.BSD.RADCOM.Deg

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Set OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

theorem FChain.center_pair_indic {L : Type*} [RankLat L] (c : FChain L)
    (s : c.ι → ℝ) (W : c.Gr) :
    pair (c.center s) (indic W) = ∑ i, len (W i) * s i := by
  rw [WProd.pair_get]
  apply Finset.sum_congr rfl
  intro i _
  have he : WProd.get (indic W) i = indic (W i) :=
    (WProd.push_eval i).pushF_indic W
  rw [he, FChain.center, WProd.central, WProd.get_join, pair_anchor_left]
  change 1 * _ = _
  rw [one_mul, indic, len_ind]
  exact mul_comm _ _

theorem Deg.gradeFil_embed_charge {C : Sheet} [C.Length] [C.Complete]
    {γ : Type} [Finite γ] [LinearOrder γ] {f : C.Fil γ} (hf : f.Chain)
    (d : Deg C.Cut ℝ) (s : γ → ℝ) :
    ((d.gradeFil f s).comap Subtype.val).comap hf.embed =
      ((d.comap Subtype.val).grade hf.fchain).charge (hf.fchain.center s) 1 := by
  rw [gradeFil_embed]
  ext W
  · rfl
  · rw [deg_charge, smul_eq_mul, mul_one, FChain.center_pair_indic]
    rfl

end OAI.NumberTheory.BSD.RADCOM
