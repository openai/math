module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafMap

/-!
# TB coordinates on open sections
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Matrix Function

namespace TB

variable {X Y : Scheme.{0}} {M : X.Mod} {N : Y.Mod} {i j : Type}

/-- Coordinates on sections over U. -/
def Coord.openVec (c : Coord i M) (U : X.Opens) (s : M.Sec U) : i → U.toScheme.R0 :=
  U.ι.r0 ∘ c.raw s.extend

lemma Coord.openVec_eq (c : Coord i M) (U : X.Opens) (s : M.Sec U) {t : M.Raw}
    (h : ∀ x (hx : x ∈ U), s x ⟨hx⟩ = t x) :
    c.openVec U s = U.ι.r0 ∘ c.raw t := by
  rw [openVec,R0.pull_vec_eq_iff,U.range_ι]
  intro p hp
  rw [eval_raw, eval_raw, s.extend_of_mem hp, h]

variable {c : Coord i M} {d : Coord j N}

lemma Coord.IsBC.openVec_injective (h : c.IsBC) (U : X.Opens) : Injective (c.openVec U) := by
  intro s t e
  rw [openVec,openVec,R0.pull_vec_eq_iff,U.range_ι] at e
  ext x hx
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  have k := e p hx.down
  rw [h.eq_iff,s.extend_of_mem hx.down,t.extend_of_mem hx.down] at k
  exact k

lemma Coord.HasMapMatrix.openVec [Fintype j] {f : X ⟶ Y}
    {u : ModSh.Map f.map𝒪 N M} {F} (h : d.HasMapMatrix c u F)
    (U : Y.Opens) (s : N.Sec U) :
    c.openVec (f ⁻¹ᵁ U) (u.app U s) =
      F.map (f ⁻¹ᵁ U).ι.r0 *ᵥ ((f ∣_ U).r0 ∘ d.openVec U s) := by
  refine (c.openVec_eq (f ⁻¹ᵁ U) (u.app U s) (t := u.rawMap s.extend) ?_).trans ?_
  · intro x hx
    change _ = u x (s.extend (f x))
    rw [s.extend_of_mem hx]
    rfl
  · rw [h, rmap_mulVec, Coord.openVec, ← vmap_comp, ← vmap_comp, ← Hom.r0_comp,
      ← Hom.r0_comp, morphismRestrict_ι]

variable [Fintype i] [DecidableEq i] {A : X.TB i}

lemma Rep.reg_openVec (h : A.Rep c) (U : X.Opens) (s) :
    (A.pull U.ι).Reg (c.openVec U s) :=
  h.reg s.regOn_extend

lemma Rep.lift_openVec (h : A.Rep c) (U : X.Opens) {v} (hv : (A.pull U.ι).Reg v) :
    ∃ s, c.openVec U s = v := by
  obtain ⟨w,rfl⟩ := R0.lift_vec_open U.ι v
  obtain ⟨t,ht,e⟩ := h.lift_regOn (regOn_iff_reg.mpr hv)
  refine ⟨ht.sec, ?_⟩
  rw [c.openVec_eq _ _ (t := t) (fun _ _ ↦ rfl), R0.pull_vec_eq_iff, U.range_ι]
  exact e

end TB
end AlgebraicGeometry.Scheme
