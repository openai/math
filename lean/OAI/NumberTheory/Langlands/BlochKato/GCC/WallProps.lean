module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Original
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Fields and marking commute pointwise -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]


open scoped RoomTopology
open Window

section
variable (k : Type) [Field k]
variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
  [TotallyDisconnectedSpace U]


/-- An Artin test with arbitrarily small kernel. -/
lemma artin_test {s : Set U} (ho : IsOpen s) (h : 1 ∈ s) :
    ∃ X : FRep k U, X.OpenKer ∧ ∀ g, X.ρ g = 1 → g ∈ s := by
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h
  let H := U ⧸ N.toSubgroup
  let q : U →* H := QuotientGroup.mk' _
  let f : H →* Module.End k (MonoidAlgebra k H) :=
    (Algebra.lmul k _).toMonoidHom.comp (MonoidAlgebra.of _ _)
  have mem (g : U) : f (q g) = 1 ↔ g ∈ N.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff]
    change _ ↔ q g = 1
    refine ⟨fun e => MonoidAlgebra.of_injective (R := k) ?_, fun e => by rw [e,map_one]⟩
    have : MonoidAlgebra.of k H (q g) * 1 = 1 := DFunLike.congr_fun e 1
    rwa [map_one, ← mul_one (MonoidAlgebra.of _ _ _)]
  exact ⟨.of (f.comp q), Subgroup.isOpen_mono (fun g hg => (mem g).mpr hg) N.isOpen,
    fun g hg => hN ((mem g).mp hg)⟩

lemma artin_separate {a b : U} (e : ∀ X : FRep k U, X.OpenKer → X.ρ a = X.ρ b) : a = b := by
  by_contra h
  obtain ⟨X,hX,h'⟩ := artin_test k isOpen_compl_singleton
    (show (1 : U) ∈ ({a * b⁻¹} : Set U)ᶜ from Ne.symm (mul_inv_eq_one.not.mpr h))

  exact h' _ (by rw [map_mul, e X hX, ← map_mul, mul_inv_cancel, map_one]) rfl

end

variable [PeriodRings] {ι : QpBar p ≃+* ℂ} [GeoAPI]

namespace Wall

variable {D : Wall ι G} {E : Wall ι K}

lemma gal_eq {g : G} {k : K} (h : ∀ s, D.act s g = E.act s k) :
    GalCompact.gal G g = GalCompact.gal K k := by
  apply artin_separate ℂ
  intro X hX
  let s : Slot ι ℚ := ⟨X,original_of_openKer hX⟩
  exact (D.mark s hX g).symm.trans ((congrArg Units.val (h s)).trans (E.mark s hX k))

variable [IndGeomAPI]

lemma see_eq {e : ClosureHom ℚ F} {g : KF G e} {k : KF K e}
    (h : ∀ s, D.act s g = E.act s k) (t : Slot ι F) :
    D.see e t g = E.see e t k := by
  obtain ⟨s,f,hf⟩ := t.embeds e
  ext v
  apply hf
  rw [D.respect,E.respect,h]

end Wall
