module
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.VarianceDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.VarE
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bundles
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Slope

/-!
# Variance and slopes

For full (or relatively usc) degrees, or for scalar EFin, identify
degree variance with variance of the slope law. For intervals in
an object we can equally take the segment in the ambient lattice.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Set
open scoped ENNReal

section
variable {L : Type*} [RankLat L] {d : Deg L ℝ}

theorem variance_eq_VarE (hb : d.EBase) (a : SLaw)
    (he : d.energy = ↑(a.moment2 / 2 : ℝ≥0∞))
    (hm : a.mass = total L) (hd : a.moment = d.deg ⊤) :
    d.variance = a.VarE := by
  have ha : a.moment = a.mass * d.avg := by
    rw [hd, hm]; exact (total_smul_avg d hb.deg_bot).symm
  rw [variance, he, SLaw.VarE_eq ha, hm]
  congr 1
  rw [show (2:EReal) = ((2:ℝ≥0∞):EReal) by norm_cast, ← EReal.coe_ennreal_mul,
    ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

theorem RelativeLaw.variance_eq (h : d.RelativeLaw) (hb : d.EBase) :
    d.variance = d.slope.VarE :=
  have hs := h.slope_data hb.bot hb.deg_bot hb.top (fun _ _ => le_top)
  variance_eq_VarE hb _ (h.energy_eq hb) hs.2.2.1 hs.2.2.2

theorem Full.variance_eq (h : d.Full) : d.variance = d.slope.VarE :=
  variance_eq_VarE h.eBase _ h.energy_eq h.mass h.moment

theorem EFin.variance_eq (h : d.EFin) : d.variance = d.slope.VarE :=
  variance_eq_VarE h.toEBase _ h.energy_eq h.slope_mass h.slope_moment

end

section Sheet
variable {C : Sheet} [C.Length] {u : C.Cut}

open scoped Segment in
theorem seg_comap_Iic (d : Deg C.Cut ℝ) (a b : Iic u) :
    (d.comap Subtype.val).seg a b = d.seg a b :=
  slope_congr fun _ => by
    unfold H
    congr 1
    ext
    constructor
    · rintro ⟨x, h, rfl⟩
      exact ⟨⟨x.val.val,x.property⟩, h, rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact ⟨⟨⟨x.val,x.property.2.trans b.property⟩, x.property⟩, h, rfl⟩

variable [C.Complete] {d : Deg C.Cut ℝ} {a b : Iic u}

theorem Segment.variance_Iic [Fact (a ≤ b)] (h : d.Segment a b) :
    ((d.comap Subtype.val).interval a b).variance = (d.seg a b).VarE := by
  have hh : (d.comap Subtype.val).Segment a b := ⟨
    h.good.comap _ rfl (fun _ _ => rfl) (fun _ _ => rfl) continuous_subtype_val,
    h.left, h.right, h.le⟩
  rw [← seg_comap_Iic]
  exact hh.full.variance_eq

end Sheet

end OAI.NumberTheory.BSD.RADCOM.Deg
