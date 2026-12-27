module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Extras
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Dock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.DiskScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.PriceDisk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Reading
import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic

/-!
# Supplementary disk results
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open Ports

open P3 HomologicalComplex

theorem extras (C : Context) : Disk.Extras (dock C) where
  width := widthRule C.R.q.up
  atom_mean := exp_mean
  completion Y e Q m A _ _ _ H _ := by
    let J : A ⥤ Pro A := SharedCat.Pro.const
    obtain ⟨h, _, pro⟩ := m.compare _ (H ⋙ J)
    refine ⟨inferInstance, h, fun c p q n => ?_⟩
    let k := (recover Q).map H
    let e : J.obj (k.complex.homology n) ≅ (k.map J).complex.homology n :=
      ((k.complex.sc n).mapHomologyIso J).symm ≪≫
        (homologyFunctor _ _ n).mapIso ((Paired.Pair.complexCompare ℤ J).app k)
    let f : k.complex.homology n ≅ q.chain.homology n :=
      (homologyFunctor _ _ n).mapIso (reading_iso (reading Q H) q).some
    exact ⟨(pro c p (reading ..) n).some ≪≫ e.symm ≪≫ J.mapIso f⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
