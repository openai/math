module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Zip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Winding

/-!
# Galois transports on realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory Filter Sing
open BSD.Common
open scoped _root_.Topology BSD.Common.Analytic

variable {R k : Type} [CommRing R] [Field k] [IsAlgClosed k]

namespace QP

variable (r : R →+* k) (σ τ : k →+* ℂ) (b : R →+* Qbar)
variable (A : Type) [CommRing A] [GalTag A]

def galZip : Zip (σ.comp r) (τ.comp r) A (pure ()) where
  move D _ := D.gal A r σ τ
  auto _ := .refl A
  semi D := D.gal_linear r σ τ A
  bij D := D.gal_bijective r σ τ A
  natural f := Dia.gal_naturality r σ τ f A
  cupping D E := D.gal_ptCup E r σ τ A

theorem galGood : (galZip r σ τ A).Good (fun _ => ((cycl A (swapGal σ τ))⁻¹).val) := by
  refine (galZip (.id k) σ τ A).good_desc r (galZip r σ τ A)
    (fun D => D.gal_bc σ τ A r (.id k)) rfl ?_
  exact Zip.good_of_marked _ (gal_gm_winding (.id k) σ τ A)

def gactZip : Zip (arch b) (arch b) A (seat b) where
  move D g := D.gact b A g
  auto _ := .refl A
  semi D := Eventually.of_forall (D.gact_linear b A)
  bij D := (D.eventually_mem_venue b).mono (fun _ => D.gact_bijective b A)
  natural f := (Dia.eventually_gact_naturality b f).mono (fun _ h => h A)
  cupping D E := (D.eventually_gact_ptCup E b).mono (fun _ h => h A)

/-- Near identity descend from Qbar; on the fixer use exact transport. -/
theorem gactGood : (gactZip b A).Good (fun g => ((cycl A g)⁻¹).val) := by
  refine (gactZip b A).good_join (show seat b = 𝓝 1 ⊔ 𝓟 (fixer b) from rfl) ?_ ?_
  · let e := RingHom.id Qbar
    refine ((gactZip e A).tighten (nhds_le_seat e)).good_desc b
      ((gactZip b A).tighten (nhds_le_seat b))
      (fun D => ((D.eventually_gact_bc b e).filter_mono (nhds_le_seat e)).mono (fun _ h => h A))
      rfl ?_
    apply Zip.good_of_marked
    exact ((eventually_gact_gm_winding e).filter_mono (nhds_le_seat e)).mono (fun _ h => h A)
  · intro g hg
    have h := galGood b qbarComplex.toRingHom (qbarComplex.toRingHom.comp g.toAlgHom.toRingHom) A
    rw [swapGal_qbar] at h
    exact Zip.good_transport _ _ (congrArg arch ((mem_fixer b g).mp hg).symm) rfl
      (fun D _ => D.gact_of_mem_fixer b A hg) h

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
