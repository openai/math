module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Tape
open H SharedCat FM

section
variable {C : Type*} [Category* C] [Abelian C]

/-- Short exact row
`0 → ker(q₂) → ker(q₃) → homology → 0`,
with the left arrow induced by `g`.
-/
private lemma connect {S T : ShortComplex C} (q : S ⟶ T)
    (exact : S.ShortExact) [Mono T.f] [IsIso q.τ₁] [Epi q.τ₂] :
    ∃ (f : Limits.kernel q.τ₂ ⟶ Limits.kernel q.τ₃)
      (g : Limits.kernel q.τ₃ ⟶ T.homology) (z : f ≫ g = 0),
      f ≫ kernel.ι q.τ₃ = kernel.ι q.τ₂ ≫ S.g ∧
      (ShortComplex.mk f g z).ShortExact := by
  have := exact.epi_g
  let f := kernel.lift q.τ₃ (kernel.ι q.τ₂ ≫ S.g)
    (by rw [Category.assoc, ← q.comm₂₃, kernel.condition_assoc, zero_comp])
  have ef : f ≫ kernel.ι q.τ₃ = kernel.ι q.τ₂ ≫ S.g := kernel.lift_ι ..
  let u := exact.exact.desc (q.τ₂ ≫ T.pOpcycles)
    (by rw [← q.comm₁₂_assoc, T.f_pOpcycles, comp_zero])
  have eu : S.g ≫ u = q.τ₂ ≫ T.pOpcycles := exact.exact.g_desc ..
  have : Epi u := @epi_of_epi _ _ _ _ _ S.g u (by rw [eu]; infer_instance)
  have eu' : u ≫ T.fromOpcycles = q.τ₃ := by
    rw [← cancel_epi S.g, ← Category.assoc, eu, Category.assoc, T.p_fromOpcycles, q.comm₂₃]
  let g := T.liftHomology (kernel.ι q.τ₃ ≫ u)
    (by rw [Category.assoc, eu', kernel.condition])
  have eg : g ≫ T.homologyι = kernel.ι q.τ₃ ≫ u := T.liftHomology_ι ..
  have z : f ≫ g = 0 := by
    rw [← cancel_mono T.homologyι, Category.assoc, eg, ← Category.assoc, ef,
      Category.assoc, eu, kernel.condition_assoc, zero_comp, zero_comp]
  refine ⟨f,g,z,ef,(shortExact_mk_iff ..).mpr ⟨?_,?_,?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,hy⟩ := exact.exact.ex_ap (ap (kernel.ι q.τ₂) x)
      (by rw [← ap_comp, ← ef, ap_comp, hx, map_zero])
    have : y = 0 := by
      apply injective_ap (q.τ₁ ≫ T.f)
      rw [q.comm₁₂, ap_comp, hy, ap_kernel_ι, map_zero]
    exact injective_ap _ (by rw [← hy, this, map_zero, map_zero])
  · intro x hx
    obtain ⟨y,hy⟩ := surjective_ap S.g (ap (kernel.ι q.τ₃) x)
    have ex := (exact_mk_iff _ _ T.f_pOpcycles).mp
      (ShortComplex.exact_of_g_is_cokernel _ T.opcyclesIsCokernel)
    obtain ⟨t,ht⟩ := ex (ap q.τ₂ y)
      (by rw [← ap_comp, ← eu, ap_comp, hy, ← ap_comp, ← eg, ap_comp, hx, map_zero])
    obtain ⟨t,rfl⟩ := surjective_ap q.τ₁ t
    rw [← ap_comp,q.comm₁₂] at ht
    obtain ⟨s,hs⟩ := (kernel_iff q.τ₂ (y - ap S.f t)).mp
      (by rw [map_sub, ← ap_comp, ht, sub_self])
    exact ⟨s,injective_ap _ (by rw [← ap_comp, ef, ap_comp, hs, map_sub, ap_g_f, sub_zero, hy])⟩
  · intro x
    obtain ⟨y,hy⟩ := surjective_ap u (ap T.homologyι x)
    obtain ⟨y,rfl⟩ := (kernel_iff q.τ₃ y).mp (by rw [← eu', ap_comp, hy, ← ap_comp]; simp)
    exact ⟨y,injective_ap _ (by rw [← ap_comp, eg, ap_comp, hy])⟩

end

@[expose] public noncomputable section

namespace Pitched
variable {A : Arith} {T : Tape A} [T.Base] {p : Profile} (h : T.Pitched p) (D : Beat)

/-- Projection to the quotient complex. -/
def project (w : ℝ) : T.rhythm.koszul w D ⟶ h.rhythm.koszul w D where
  τ₁ := h.π w
  τ₂ := biprod.map (h.π _) (h.π _)
  τ₃ := h.π _
  comm₁₂ := by
    dsimp [Rhythm.koszul,Tape.rhythm]
    ext <;> simp [h.faceπ_radix _ (D.le _)]
  comm₂₃ := by
    dsimp [Rhythm.koszul,Tape.rhythm]
    ext <;> simp [h.faceπ_radix _ (D.le _)]

lemma presentation :
    ∃ (f : Limits.kernel (h.project D p.mu).τ₂ ⟶ Limits.kernel (h.project D p.mu).τ₃)
      (g : Limits.kernel (h.project D p.mu).τ₃ ⟶ h.rhythm.J p.mu D) (z : f ≫ g = 0),
      f ≫ kernel.ι _ = kernel.ι _ ≫ (T.rhythm.koszul p.mu D).g ∧
      (ShortComplex.mk f g z).ShortExact := by
  have : IsIso (h.project D p.mu).τ₁ := h.isIso_π
  have : Epi (h.project D p.mu).τ₂ := by dsimp [project, Rhythm.koszul,Tape.rhythm]; infer_instance
  exact connect (h.project D p.mu) (T.shortExact_tape h.mu_nonneg D)

lemma small_surjection (ha : 0 < D.a) {b : ℝ} (hb : 0 < b) :
    ∃ (X : A.C) (f : X ⟶ h.rhythm.J p.mu D), Epi f ∧ Bundle X ∧ mass X = b := by
  let E : Beat := ⟨D.r,D.t,D.ne,b/2,(half_pos hb).le⟩
  obtain ⟨_,u,_⟩ := h.independence E D (half_pos hb) ha
  obtain ⟨_,g,_,_,e⟩ := h.presentation E
  have : Epi g := e.epi_g
  refine ⟨_, g ≫ u.hom, inferInstance, ?_, ?_⟩
  · dsimp [project, Rhythm.koszul, Tape.rhythm]; infer_instance
  · have w : p.mu ≤ p.mu + E.a + E.a := (E.le _).trans (E.le _)
    dsimp [project, Rhythm.koszul, Tape.rhythm]
    rw [mass_kernel, Subobject.image_eq_top_iff.mpr inferInstance,
      T.mass_obj, posPart_of_nonneg (h.mu_nonneg.trans w), mass_top, h.mass w]
    dsimp [E]; ring

end Pitched
end
end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
