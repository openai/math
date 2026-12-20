module
public import OAI.NumberTheory.BSD.AG.Rel.ShapeDetect
import OAI.NumberTheory.BSD.AG.VB.Detect

/-!
# Basic geometry from section finiteness
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}


namespace Good

variable [Curve.GeometryAPI] [Tors.PtAPI]

/-- Finite-dimensionality, detection and irreducibility imply
constancy of global functions. -/
theorem constants (hx : Good X) [Module.Finite k (Γ (0 : Line X.sp))]
    {s : Val X.sp} (hs : Reg s) : ∃ a : k, s = algebraMap k _ a := by
  have hs' := Line.zero_section_iff.mpr hs
  let a := atK (X.pt 0) s
  have ha : (0 : Line X.sp).Section (algebraMap k _ a) := by
    simpa only [Algebra.smul_def,mul_one] using (Line.Section.one (X := X.sp)).smul a
  let f := values X.pt (s - algebraMap k _ a)
  have hf := ΓOn.mem (hs'.sub ha) X.pt
  have f0 : f 0 = 0 := sub_self a
  suffices f = 0 by
    refine ⟨a,hx.tors.line_ext hs' ha ?_⟩
    rintro _ ⟨t,rfl⟩
    exact sub_eq_zero.mp (congrFun this t)
  by_contra hf'
  let A := Γ (0 : Line X.sp)
  let m : A →ₗ[k] A :=
    { toFun g := ⟨f*g.val,by simpa only [add_zero] using ΓOn.mul hf g.property⟩
      map_add' _ _ := Subtype.ext (mul_add ..)
      map_smul' _ _ := Subtype.ext (mul_smul_comm ..) }
  have hm : Function.Injective m :=
    (injective_iff_map_eq_zero _).mpr fun g hg =>
      Subtype.ext ((hx.domain hf g.property (congrArg Subtype.val hg)).resolve_left hf')
  obtain ⟨g,hg⟩ := LinearMap.surjective_of_injective hm ⟨1,ΓOn.one _⟩
  have : f 0 * g.val 0 = 1 := congrArg (fun v => v.val 0) hg
  simp [f0] at this

variable [Curve.ThetaAPI] [Curve.CoordAPI]

theorem basic (hfin : ∀ (X : Shape) [Good X] (L : Line X.sp), Module.Finite k L.Γ) :
    Basic := by
  have hf {X : Shape} [Good X] (L : Line X.sp) : Module.Finite k (Γ L) :=
    haveI := hfin X L
    Module.Finite.of_surjective _ (ΓOn.eval_surjective X.pt L)
  exact
    { tors := fun _ h => h.tors
      dense := fun _ h => h.dense
      pt_injective := fun _ h => h.pt_injective
      map_ext := map_ext inferInstance inferInstance
      constants := fun X h => haveI := hf (0 : Line X.sp); h.constants
      domain := domain inferInstance
      finite := hf }

end Good

end OAI.NumberTheory.BSD.C11.AuxGeom
