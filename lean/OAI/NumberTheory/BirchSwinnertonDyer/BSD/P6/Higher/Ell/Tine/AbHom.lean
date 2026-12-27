module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.Tine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.GlobalHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AnalyticHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel

/-!
# Algebraizing maps between elliptic cohomologies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped _root_.Topology

open Common CategoryTheory

namespace Ell.Tine

variable {K : Type} [Field K] {E F : EC K} {b : K →+* Qbar}
  {s : Tine E b} {t : Tine F b}

local notation "σ" => qbarComplex.toRingHom

/-- Compatibility with geometric morphisms. -/
def Natural (s : Tine E b) (t : Tine F b) : Prop :=
  ∀ u : (E.bc b).Hom (F.bc b), ∀ y,
    s.row y ∘ₗ pull E.toAV F.toAV b u = t.row ((u.bc σ).onLattice y)

theorem Natural.pull_zero (h : Natural s t) :
    pull E.toAV F.toAV b 0 = 0 := by
  refine LinearMap.ext (fun x => s.sep _ (fun y => ?_))
  have he : ((0 : (E.bc b).Hom (F.bc b)).bc σ).onLattice y = 0 := by
    apply Subtype.ext
    change (0 : (E.bc (arch b)).Hom (F.bc (arch b))).lie y = 0
    simp
  have e := h 0 y
  rw [he,map_zero] at e
  exact DFunLike.congr_fun e x

private theorem realize (l : (E.bc (arch b)).Lie →ₗ[ℂ] (F.bc (arch b)).Lie)
    (hl : ∀ x ∈ (E.bc (arch b)).lattice, l x ∈ (F.bc (arch b)).lattice) :
    ∃ u : (E.bc b).Hom (F.bc b), (u.bc σ).lie = l := by
  obtain ⟨v,hv⟩ := AV.hom_of_lattice ((E.bc b).bc σ) ((F.bc b).bc σ) l hl
  obtain ⟨u,rfl⟩ := AV.hom_desc_ac (E.bc b) (F.bc b) σ v
  exact ⟨u,hv⟩

theorem Natural.exists_map (h : Natural s t) (a : Space F.toAV b →ₗ[ℚ] Space E.toAV b)
    (ha : ∀ x ∈ (page F.toAV b).F 1, a.baseChange ℂ x ∈ (page E.toAV b).F 1) :
    ∃ (c : ℚ), c ≠ 0 ∧ ∃ u : (E.bc b).Hom (F.bc b),
      pull E.toAV F.toAV b u = c • a := by
  obtain ⟨n,l,hn,hl⟩ := s.lattice_map t a ha
  obtain ⟨u,hu⟩ := realize (E := E) (F := F) l (by
    intro x hx
    obtain ⟨y,e,_⟩ := hl ⟨x,hx⟩
    change l x = _ at e
    exact e.symm ▸ y.property)
  refine ⟨n,by exact_mod_cast hn.ne',u,?_⟩
  rw [Nat.cast_smul_eq_nsmul]
  refine LinearMap.ext (fun x => sub_eq_zero.mp (s.sep _ (fun y => ?_)))
  obtain ⟨z,e,eq⟩ := hl y
  have e' : (u.bc σ).lie y = l y := congr($(hu) y)
  have : (u.bc σ).onLattice y = z := Subtype.ext (e'.trans e)
  subst z
  rw [←h u y] at eq
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun eq x)

private theorem lattice_ext {A B : AV ℂ} {u v : A.Hom B}
    (h : ∀ y, u.onLattice y = v.onLattice y) : u = v := by
  have lie : u.lie = v.lie := by
    refine LinearMap.ext_on A.span_lattice_complex (fun y hy => ?_)
    exact congrArg Subtype.val (h ⟨y,hy⟩)
  apply GS.hom_ext_ac (a := RingHom.id ℂ)
  intro x
  obtain ⟨y,rfl⟩ := A.surjective_exp_complex x
  rw [u.app_exp,v.app_exp,lie]

theorem Natural.pull_injective (h : Natural s t) :
    Function.Injective (pull E.toAV F.toAV b) := by
  intro u v e
  apply GS.bc_injective_ff (ff_field σ)
  refine @lattice_ext ((E.bc b).bc σ) ((F.bc b).bc σ) _ _ ?_
  intro y
  apply t.row_injective
  refine (h u y).symm.trans ?_
  rw [e]
  exact h v y

section
local notation "q" => algebraMap ℚ Qbar
variable {E F : EC ℚ} {s : Tine E (algebraMap ℚ Qbar)} {t : Tine F (algebraMap ℚ Qbar)}

/-- A nonzero global intertwiner implies isogeny over ℚ. -/
theorem Natural.isogenous (h : Natural s t)
    (f : ℂ ⊗[ℚ] Space F.toAV q →ₗ[ℂ] ℂ ⊗[ℚ] Space E.toAV q) (ne : f ≠ 0)
    (hf : ∀ g x, f ((page F.toAV q).rhoC g x) = (page E.toAV q).rhoC g (f x)) :
    E.toGS.Isogenous F.toGS := by
  have mem : (page F.toAV q).Acts ⊤ := F.qp.realizeN_acts ..
  obtain ⟨a,an,ah,ag⟩ := t.hol.exists_rat s.hol mem (by
    intro a ha g
    obtain ⟨c,hc,u,hu⟩ := h.exists_map a ha
    refine ⟨c⁻¹ • pull _ _ q (u.gal g),fun x => ?_⟩
    rw [LinearMap.baseChange_smul,LinearMap.smul_apply,gal_pull,hu,
      LinearMap.baseChange_smul,LinearMap.smul_apply,LinearMap.map_smul_of_tower,
      inv_smul_smul₀ hc]) f hf ne
  obtain ⟨c,hc,u,hu⟩ := h.exists_map a ah
  have desc (g) : u.gal g = u := by
    apply h.pull_injective
    have eq (x) : (pull _ _ q (u.gal g)).baseChange ℂ x =
        (pull _ _ q u).baseChange ℂ x := by
      have e : x = (page F.toAV q).rhoC g ((page F.toAV q).rhoC g⁻¹ x) := by
        rw [←End.mul_apply,←mem.rhoC_mul trivial trivial,mul_inv_cancel,rhoC_one]
        rfl
      rw [e,gal_pull,hu,LinearMap.baseChange_smul,LinearMap.smul_apply,
        LinearMap.smul_apply,LinearMap.map_smul_of_tower,←ag]
    refine LinearMap.ext (fun v => emb_injective ℂ ?_)
    simpa using eq (emb ℂ v)

  obtain ⟨i,ei⟩ := GS.hom_descent u desc
  have ine : i ≠ 0 := by
    rintro rfl
    rw [← ei,GS.NatHom.zero_baseChange,h.pull_zero] at hu
    exact smul_ne_zero hc an hu.symm
  have dim : E.toGS.dim ≤ F.toGS.dim :=
    E.dim_eq_one.le.trans F.dim_eq_one.ge
  exact ⟨i,(i.finiteIsogeny_iff_surj.mpr ⟨i.surjective_one F.dim_eq_one.le ine,dim⟩).isIsogeny⟩

end
end Ell.Tine

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
