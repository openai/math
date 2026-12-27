module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Zoom.Percentile

noncomputable section

/-!
## Calibrating fields from growth at infinity
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Probe.Stone.Privacy
open RAb P3.Vol P3.Zoom
variable {P : Probe.{0}} {B : P.Stone} {S q : B.Privacy}

private lemma convey [P.Saturated] {D X E : P.RAb} {f : D ⟶ X}
    (Y : Ban ℝ P) {g : E ⟶ Y.obj} [Mono g] (i : D ≅ E) (j : X ≅ Y.obj)
    (w : f ≫ j.hom = i.hom ≫ g)
    {A : X.Part} (b : A.image j.hom = Y.ball 1)
    (hf : IsForm f) (v : integralOrigin f + volR A = 0) :
    (IsLatticeMap g ∧ dim Y.obj = dim X) ∧ integralOrigin g = Y.ballOrigin := by
  have hg := hf.isLCForm.iso i j w
  have hy : Y.Finite := Ban.finite_iff_lc.mpr hg.tgt
  refine ⟨⟨⟨hg.isForm hy, inferInstance⟩,(hf.tgt.dim_iso hy j).symm⟩,?_⟩
  have va := (hf.tgt.lc.finiteVol_image j.hom A).mp (b ▸ hy.finiteVol one_pos)
  rw [Ban.ballOrigin, ← b, hf.tgt.lc.volR_image j.hom va, hf.isLCForm.logDet i.hom j.hom w]
  linarith

private lemma calibrate {s : ℝ} (h : q ≤ S) (hs : S.Width q s) :
    S.up.Quantized q.up s ∧
      integralOrigin (S.up.incl q.up) = (S.up.arch (up_mono h)).ballOrigin := by
  have hf : IsForm ((S.cub q).iota τ) := hs.profile.isForm large
  have hd : dim (S.lens q τ).X = s := hs.profile.dim large
  rw [← hd]
  refine convey (S.up.arch (up_mono h)) (S.discIso q).symm (compare h large)
    ?_ ((compare_ball h large zero_le_one).trans (arch_ball _ 1).symm) hf ?_
  · exact (Iso.eq_inv_comp _).mpr (by rw [← Category.assoc]; exact root_compare h large)
  · exact hs.profile.integral_origin large

public theorem quantized_up {s : ℝ} (h : q ≤ S) (hs : S.Width q s) :
    S.up.Quantized q.up s := (calibrate h hs).1

public theorem normalized_up {s : ℝ} (h : q ≤ S) (hs : S.Width q s) :
    integralOrigin (S.up.incl q.up) = (S.up.arch (up_mono h)).ballOrigin :=
  (calibrate h hs).2

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
