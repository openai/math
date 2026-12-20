module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Generated
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample

/-! Surjectivity on sections. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M N P Q : X.Mod} {L : X.Line}

lemma Generated.surjective_of_sections (h : N.Generated) (u : M.Hom N)
    (hu : Surjective u.sections) (x : X) : Surjective (u x) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← generated_iff_sections.mp h x, Submodule.span_le]
  rintro _ ⟨s,rfl⟩
  obtain ⟨t,rfl⟩ := hu s
  exact ⟨t x (), rfl⟩

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.GloballyGenerated.generated
    (h : L.GloballyGenerated) : L.toMod.Generated := by
  intro x _
  obtain ⟨s,hs,hu⟩ := h x
  exact Ideal.eq_top_of_isUnit_mem _ (Submodule.subset_span ⟨s,hs.regOn _,rfl⟩) hu

lemma Generated.globallyGenerated (h : L.toMod.Generated) : L.GloballyGenerated := by
  intro x
  by_contra! hn
  have : IsLocalRing (X.𝒪 x) := inferInstanceAs (IsLocalRing (X.Os x))
  apply (IsLocalRing.maximalIdeal.isMaximal (X.𝒪 x)).ne_top
  apply top_unique
  refine (h x trivial).ge.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨s,hs,rfl⟩
  exact hn s (fun _ => hs trivial)

abbrev Equiv.sections {T : Site} {R : RingSh T} {M : ModSh R} {N : ModSh R}
    (e : M.Equiv N) : M.Sections ≃ₗ[R.Sections] N.Sections :=
  e.over _

lemma Hom.surjective_sections_square {u : M.Hom N} (hu : Surjective u.sections)
    (v : P.Hom Q) (a : M.Hom P) (b : N.Hom Q) (hb : Surjective b.sections)
    (sq : ∀ x m, v x (a x m) = b x (u x m)) : Surjective v.sections := by
  intro z
  obtain ⟨y,rfl⟩ := hb z
  obtain ⟨s,rfl⟩ := hu y
  refine ⟨a.sections s, ?_⟩
  ext x t
  exact sq x (s x t)

lemma Hom.surjective_sections_equiv (u : M.Hom N) (v : P.Hom Q)
    (a : M.Equiv P) (b : N.Equiv Q)
    (sq : ∀ x m, v x (a x m) = b x (u x m)) :
    Surjective u.sections ↔ Surjective v.sections := by
  constructor
  · exact fun h => surjective_sections_square h v a.toHom b.toHom b.sections.surjective sq
  · intro h
    refine surjective_sections_square h u a.symm.toHom b.symm.toHom
      b.symm.sections.surjective ?_
    intro x p
    change u x ((a x).symm p) = (b x).symm _
    rw [LinearEquiv.eq_symm_apply, ← sq, LinearEquiv.apply_symm_apply]

lemma Hom.surjective_sections_tensor_free {u : M.Hom N}
    (hu : Surjective u.sections) (ι : Type) [Finite ι] :
    Surjective (u.tensor (Hom.id (X.𝒪.free ι))).sections := by
  let v := Hom.piMap fun _ : ι => u
  refine (surjective_sections_equiv _ v (M.tensorFree ι) (N.tensorFree ι) ?_).mpr ?_
  · intro x w
    induction w using TensorProduct.inductionOn with
    | add => simp [*]
    | tmul m p =>
      funext i
      exact (u x).map_smul (p i) m
  · exact (piSections _).symm.surjective.comp <|
      (Surjective.piMap fun _ : ι => hu).comp (piSections _).surjective

end OAI.NumberTheory.Transcendence.ModSh
