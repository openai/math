module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerDefs
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Flat towers present complete p-torsionfree objects

Connecting `FlatTower` and `TF` + `Complete`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Opposite

namespace BSD.SharedCat.Adic

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {p : ℕ} {A : C}

theorem TF.flatTower (h : TF p A) : FlatTower p (tower p A) := by
  intro i j
  let f := Red.desc (p ^ i) (p ^ j • mk (p ^ (i+j)) A) (by rw [← mul_smul, ← pow_add, nsmul_mk])
  let g := Red.restrict (pow_dvd_pow p (Nat.le_add_left j i)) A
  have fac : mk (p ^ i) A ≫ f = p ^ j • mk (p ^ (i+j)) A := Red.mk_desc ..
  have w : f ≫ g = 0 := by
    rw [← cancel_epi (mk (p ^ i) A), ← assoc, fac, nsmul_comp, Red.mk_restrict, nsmul_mk, comp_zero]
  refine ⟨f, ?_, w, ?_⟩
  · change Red.restrict (pow_dvd_pow p (Nat.le_add_right i j)) A ≫ f = p ^ j • 𝟙 (Red (p ^ (i+j)) A)
    rw [← cancel_epi (mk (p ^ (i+j)) A), Red.mk_restrict_assoc, fac, comp_nsmul, comp_id]
  change (ShortComplex.mk f g w).ShortExact
  refine {
    exact := ShortComplex.exact_of_g_is_cokernel _ ?_
    mono_f := show Mono f from ?_
    epi_g := inferInstanceAs (Epi g) }
  · refine CokernelCofork.IsColimit.ofπ' g w fun k hk => ?_
    have hk' : p ^ j • (mk (p ^ (i+j)) A ≫ k) = 0 := by
      rw [← nsmul_comp, ← fac, assoc, hk, comp_zero]
    refine ⟨Red.desc _ _ hk', ?_⟩
    rw [← cancel_epi (mk (p ^ (i+j)) A), Red.mk_restrict_assoc, Red.mk_desc]
  · apply mono_of_cancel_zero
    intro B k hk
    obtain ⟨T, e, he, x, hx⟩ := surjective_up_to_refinements_of_epi (mk (p ^ i) A) k
    have : (x ≫ (p ^ j • 𝟙 A)) ≫ mk (p ^ (i+j)) A = 0 := by
      rw [assoc, nsmul_comp, id_comp, ← fac, ← assoc, ← hx, assoc, hk, comp_zero]
    have mono := (h.pow (i+j)).mono
    obtain ⟨y, hy⟩ : ∃ y, y ≫ (p ^ (i+j) • 𝟙 A) = x ≫ (p ^ j • 𝟙 A) :=
      ⟨_, Abelian.monoLift_comp _ _ this⟩
    have hxy : y ≫ (p ^ i • 𝟙 A) = x := by
      have := (h.pow j).mono
      rw [← cancel_mono (p ^ j • 𝟙 A), ← hy, assoc, nsmul_comp, id_comp, ← mul_smul, ← pow_add]
    rw [← cancel_epi e, hx, ← hxy, assoc, condition, comp_zero, comp_zero]

variable {X Y : ℕᵒᵖ ⥤ C}

theorem FlatTower.tf (h : FlatTower p X) [HasLimit X] : TF p (limit X) := by
  unfold TF
  simpa only [pow_one] using h.mono 1

variable [HasLimitsOfShape ℕᵒᵖ C]

theorem TF.hat (h : TF p A) : TF p (Hat p A) := h.flatTower.tf

namespace FlatTower

variable [Replete C] (h : FlatTower p X)

include h

theorem epi_π (i : ℕᵒᵖ) : Epi (limit.π X i) :=
  Replete.epi_π (fun _ => h.epi _) _

/-- Reduction of the limit. -/
def redIso (i : ℕ) : Red (p ^ i) (limit X) ≅ X.obj (op i) := by
  have w : p ^ i • limit.π X (op i) = 0 := by
    simpa only [nsmul_comp, id_comp] using h.pow_π i
  have hπ := h.epi_π (op i)
  have : Epi (ShortComplex.mk _ _ (h.pow_π i)).g := hπ
  let r := (h.exact_limit i).desc _ (condition _ (limit X))
  have hr : limit.π X (op i) ≫ r = mk (p ^ i) (limit X) := (h.exact_limit i).g_desc _ _
  exact {
    hom := Red.desc _ _ w
    inv := r
    hom_inv_id := by
      rw [← cancel_epi (mk (p ^ i) (limit X)), Red.mk_desc_assoc, hr, comp_id]
    inv_hom_id := by
      rw [← cancel_epi (limit.π X (op i)), ← assoc, hr, Red.mk_desc, comp_id] }

@[reassoc (attr := simp)]
theorem mk_redIso (i : ℕ) :
    mk _ (limit X) ≫ (h.redIso i).hom = limit.π X (op i) := by simp [redIso]

@[reassoc]
theorem redIso_naturality (k : FlatTower p Y) (f : X ⟶ Y) (i : ℕ) :
    (h.redIso i).hom ≫ f.app (op i) = Red.map _ (limMap f) ≫ (k.redIso i).hom := by
  rw [← cancel_epi (mk _ (limit X))]
  simp

@[reassoc]
theorem redIso_restrict {i j : ℕ} (le : i ≤ j) :
    Red.restrict (pow_dvd_pow p le) _ ≫ (h.redIso i).hom =
      (h.redIso j).hom ≫ X.map (homOfLE le).op := by
  rw [← cancel_epi (mk _ (limit X)), Red.mk_restrict_assoc, mk_redIso, mk_redIso_assoc, limit.w]

/-- Reconstruct the tower by reducing the limit. -/
def towerIso : tower p (limit X) ≅ X :=
  NatIso.ofComponents (fun i => h.redIso i.unop)
    (fun f => h.redIso_restrict (leOfHom f.unop))

theorem complete : Complete p (limit X) := by
  let f : limit X ⟶ limit (tower p (limit X)) := ι p (limit X)
  change IsIso f
  have e : f ≫ limMap h.towerIso.hom = 𝟙 _ := by
    refine limit.hom_ext ?_
    rintro ⟨i⟩
    rw [assoc, limMap_π, id_comp]
    change ι _ _ ≫ Hat.π p _ i ≫ (h.redIso i).hom = limit.π X (op i)
    rw [Hat.ι_π_assoc, mk_redIso]
  have : IsIso (f ≫ limMap h.towerIso.hom) := by rw [e]; infer_instance
  have : IsIso (limMap h.towerIso.hom) := inferInstanceAs (IsIso (lim.map h.towerIso.hom))
  exact IsIso.of_isIso_comp_right _ (limMap h.towerIso.hom)

end FlatTower
end BSD.SharedCat.Adic

end OAI.NumberTheory.BirchSwinnertonDyer
