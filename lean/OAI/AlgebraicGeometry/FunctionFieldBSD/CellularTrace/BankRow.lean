module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Cospan

/-!
# Low-degree bank sequence

We index the middle term by any presentation of the compact
cohomology via a comparison isomorphism. Naturality thus expressed
as squares for morphisms compatible through this comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Bank

open Function OAI.NumberTheory.Transcendence Cx

variable (A : Bank)

abbrev rim (i : ℤ) := ∀ v, (A.L v).H i

def toRim : A.U.H 0 →+ A.rim 0 :=
  (pi.HEquiv A.L 0).toAddMonoidHom.comp (A.diff.H 0)

variable {X : Type*} [AddCommGroup X]

def fromRim (e : X ≃+ A.C.H 1) : A.rim 0 →+ X :=
  e.symm.toAddMonoidHom.comp ((fiber.δ A.diff rfl).comp (pi.HEquiv A.L 0).symm.toAddMonoidHom)

def project {i : ℤ} (e : X ≃+ A.C.H i) : X →+ A.U.H i :=
  ((fiber.π A.diff).H i).comp e.toAddMonoidHom

private lemma paired (e : X ≃+ A.C.H 1) (y) :
    e (A.fromRim e (pi.HEquiv _ _ y)) = fiber.δ A.diff rfl y :=
  (e.apply_symm_apply _).trans (congrArg (fiber.δ A.diff rfl) ((pi.HEquiv _ _).symm_apply_apply y))

lemma compact_low (e : X ≃+ A.C.H 1)
    (h0 : Subsingleton (A.C.H 0))
    (h1 : Subsingleton (A.allL.H 1)) :
    Injective A.toRim ∧ Exact A.toRim (A.fromRim e) ∧
    Exact (A.fromRim e) (A.project e) ∧ Surjective (A.project e) := by
  let l := (pi.HEquiv A.L 0).symm
  have ct : (A.diff.H 0).comp (.id _) = l.toAddMonoidHom.comp A.toRim :=
    AddMonoidHom.ext fun _ => ((pi.HEquiv A.L 0).symm_apply_apply _).symm
  have cf : (fiber.δ A.diff rfl).comp l.toAddMonoidHom =
      e.toAddMonoidHom.comp (A.fromRim e) :=
    AddMonoidHom.ext fun _ => (e.apply_symm_apply _).symm
  have s := fiber.les A.diff
  refine ⟨(pi.HEquiv _ _).injective.comp (inj_of_exact_zero (s.mid _) h0),
    ?_, ?_, (surj_of_exact_zero (s.mid _) h1).comp e.surjective⟩
  · exact (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      _ _ _ _ _ _ _ ct cf surjective_id l.bijective e.injective).mpr (s.right rfl)
  · exact (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      _ (A.project e) _ ((fiber.π A.diff).H 1) _ _ (.id _) cf rfl
      l.surjective e.bijective injective_id).mpr (s.left rfl)

variable {i : ℤ}

lemma project_bijective (e : X ≃+ A.C.H i)
    (l : Subsingleton (A.allL.H (i-1))) (r : Subsingleton (A.allL.H i)) :
    Bijective (A.project e) := by
  have s := fiber.les A.diff
  change Bijective (((fiber.π A.diff).H i) ∘ e)
  exact Bijective.comp
    ⟨inj_of_exact_zero (s.left (sub_add_cancel i 1)) l, surj_of_exact_zero (s.mid i) r⟩ e.bijective

variable {A} {B : Bank} {Y : Type*} [AddCommGroup Y]

namespace Hom

variable (f : A.Hom B)

abbrev rim (x : A.rim i) : B.rim i := fun v => (f.L v).H i (x v)

private lemma hequiv (x) :
    pi.HEquiv _ i (f.allL.H i x) = f.rim (pi.HEquiv _ i x) :=
  funext (pi.π_map_H _ x)

lemma toRim (x) : B.toRim (f.U.H 0 x) = f.rim (A.toRim x) :=
  (congrArg (pi.HEquiv _ _)
    (DFunLike.congr_fun ((fiber.maps _ _ f.square).comm_g 0) x)).trans (f.hequiv _)

lemma project (e : X ≃+ A.C.H i) (d : Y ≃+ B.C.H i) {a b}
    (h : d b = f.C.H i (e a)) : B.project d b = f.U.H i (A.project e a) :=
  (congrArg _ h).trans (DFunLike.congr_fun ((fiber.maps _ _ f.square).comm_f i) _)

lemma fromRim (e : X ≃+ A.C.H 1) (d : Y ≃+ B.C.H 1)
    (t : X →+ Y) (h : ∀ x, d (t x) = f.C.H 1 (e x)) (x) :
    B.fromRim d (f.rim x) = t (A.fromRim e x) := by
  obtain ⟨z, rfl⟩ := (pi.HEquiv A.L 0).surjective x
  apply d.injective
  rw [h, ← f.hequiv]
  rw [paired, paired]
  exact DFunLike.congr_fun ((fiber.maps _ _ f.square).comm_δ rfl) z

end Hom
end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Bank
