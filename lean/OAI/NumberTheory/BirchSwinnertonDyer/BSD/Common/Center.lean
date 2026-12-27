module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Roots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TateVanishing

/-!
# Canonical lift

Points over Cp or jets fixed by an open subgroup are algebraic.
Among lifts to jets of an algebraic point, (open) fixedness thus selects the canonical lift.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Filter Topology

namespace Sch

variable {R F A : Type} [CommRing R] [Field F] [CommRing A] [IsLocalRing A]
  [Algebra R F] [Algebra R A] [Algebra F A] [IsScalarTower R F A]

lemma descent_open (X : Sch R) {G : Type*} (f : Filter G) (φ : G → A →ₐ[R] A)
    (h : ∀ x, (∀ᶠ g in f, φ g x = x) → ∃ a : F, algebraMap F A a = x)
    (x : X.pts A) (hx : ∀ᶠ g in f, X.mapPts (φ g) x = x) :
    ∃ y, X.extend F A y = x := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains x
  obtain ⟨i,hi,rfl⟩ := c.exists_lift hc
  choose a ha using fun z => h (i z) (hx.mono (fun g hg => by
    rw [mapPts,map_map] at hg
    exact RingHom.congr_fun (c.map_inj hg) z))
  have hi' := (algebraMap F A).injective
  let j : c.S →+* F :=
    { toFun := a
      map_zero' := hi' (by rw [ha,map_zero,map_zero])
      map_one' := hi' (by rw [ha,map_one,map_one])
      map_mul' _ _ := hi' (by rw [ha,map_mul,map_mul,ha,ha])
      map_add' _ _ := hi' (by rw [ha,map_add,map_add,ha,ha]) }
  refine ⟨X.map j (RingHom.ext fun z => hi' ((ha _).trans
    ((RingHom.congr_fun hi z).trans (IsScalarTower.algebraMap_apply _ _ _ _)))) c.pt, ?_⟩
  rw [extend,mapPts,map_map]
  exact X.map_congr (RingHom.ext ha) _

end Sch

open Hodge

variable {p : Nat.Primes}
local notation "Ω" => PadicAlgCl p
local notation "J" => Jet p 2

public lemma Hodge.Jet.smul_omega (g : Gp p) (x : Ω) :
    g • algebraMap _ J x = algebraMap _ J (g x) := by
  simp only [IsScalarTower.algebraMap_apply Ω (BDRPlus p) J, ← Jet.algebraMap_smul]
  congr 1
  apply BDRPlus.inj p
  rw [BDRPlus.algebraMap_smul, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, BDR.smul_algebraMap]

namespace GS
variable (K : Base p) (Y : GS K)

public lemma exists_center (x : Y.pts (Cp p))
    (h : ∀ᶠ g in 𝓝 1, Y.mapPts (K.actCp g) x = x) :
    ∃ y, Y.extend Ω (Cp p) y = x := by
  refine Y.space.descent_open _ (fun g => K.actCp g) ?_ x h
  intro z hz
  let H := (MulAction.stabilizer (Gp p) z).comap K.iota.toMonoidHom
  obtain ⟨P,le,hl⟩ := K.exists_range_res H (H.isOpen_of_mem_nhds (g := 1) hz)
  obtain ⟨c,hc⟩ := Cp.fixed P (x := z) (by
    intro g
    rw [← K.iota_res P le]
    change K.res P le g ∈ H
    rw [← hl]
    exact ⟨_,rfl⟩)
  rw [IsScalarTower.algebraMap_apply P Ω] at hc
  exact ⟨_,hc⟩

public lemma fixed_center (y : Y.pts Ω) (g : GalAbs K)
    (h : Y.mapPts (K.actCp g) (Y.extend Ω (Cp p) y) = Y.extend Ω (Cp p) y) :
    Y.mapPts (K.actJet g) (Y.extend Ω J y) = Y.extend Ω J y := by
  let i : Ω →ₐ[K] Ω := { (K.iota g).toAlgHom.toRingHom with commutes' := K.iota_algebraMap g }
  have hy : Y.mapPts i y = y := by
    apply Y.extend_injective _ (Cp p)
    refine Eq.trans ?_ h
    simp only [extend,mapPts,map_map]
    exact Y.map_congr (RingHom.ext fun _ => (Cp.smul_algebraMap ..).symm) _
  conv_rhs => rw [← hy]
  simp only [extend,mapPts,map_map]
  exact Y.map_congr (RingHom.ext fun _ => Jet.smul_omega ..) _

public lemma thetaPt_center (y : Y.pts Ω) :
    Y.thetaPt K (Y.extend Ω J y) = Y.extend Ω (Cp p) y := by
  simp only [thetaPt,extend,mapPts,map_map]
  exact Y.map_congr (RingHom.ext fun _ => Jet.θ.commutes _) _

public lemma eq_center {y : Y.pts Ω} {z : Y.pts J}
    (he : Y.thetaPt K z = Y.extend Ω (Cp p) y)
    (h : ∀ᶠ g in 𝓝 1, Y.mapPts (K.actJet g) z = z) :
    z = Y.extend Ω J y := by
  suffices ∃ x, Y.extend Ω J x = z by
    obtain ⟨x,rfl⟩ := this
    rw [thetaPt_center] at he
    rw [Y.extend_injective _ _ he]
  have : IsLocalRing J := .of_surjective' _ (Jet.surjective p 2)
  refine Y.space.descent_open _ (fun g => K.actJet g) ?_ z h
  intro x hx
  exact Jet.eventually_fixed K hx

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
