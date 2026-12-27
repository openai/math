module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesLevel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj

/-!
# Finite levels of archimedean sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector

open Common P2 NumberField
variable {F L : Level} {γ δ : ArchSector}

/-- A sector viewed as a complex embedding at finite level. -/
def restr (F : Level) (γ : ArchSector) : F →ₐ[ℚ] ℂ :=
  γ.emb.comp F.toIntermediateField.val

@[simp] lemma restr_apply (γ : ArchSector) (x : F) :
    restr F γ x = γ.emb x := rfl

lemma lc_restr (F : Level) : IsLocallyConstant (restr F) := by
  let project (g : F.G) : F →ₐ[ℚ] ℂ :=
    (qbarComplex.comp F.toIntermediateField.val).comp g.toAlgHom
  have e : restr F = project ∘ F.res ∘ gal := by
    funext γ
    ext x
    change qbarComplex (γ.gal x) = qbarComplex (F.res γ.gal x)
    rw [Level.coe_res]
  rw [e]
  exact ((IsLocallyConstant.iff_continuous _).mpr
    (F.continuous_res.comp continuous_subtype_val)).comp project

/-- Infinite place at finite level. -/
def place (F : Level) : LocallyConstant ArchSector (InfinitePlace F) :=
  (LocallyConstant.mk _ (lc_restr F)).map (fun e => InfinitePlace.mk e.toRingHom)

lemma place_apply (γ : ArchSector) (x : F) : place F γ x = ‖γ.emb x‖ := rfl

lemma place_mono (h : F ≤ L) (hL : place L γ = place L δ) :
    place F γ = place F δ := by
  refine InfinitePlace.ext _ _ fun x => ?_
  exact congrArg (fun w : InfinitePlace L => w (Level.incl h x)) hL

lemma restr_eq_of_place (hi : iQbar ∈ F.toIntermediateField)
    (h : place F γ = place F δ) :
    restr F γ = restr F δ := by
  change InfinitePlace.mk (restr F γ).toRingHom = InfinitePlace.mk (restr F δ).toRingHom at h
  rcases InfinitePlace.mk_eq_iff.mp h with h | h
  · exact AlgHom.ext fun x => congrArg (fun e : F →+* ℂ => e x) h
  · have hi' := DFunLike.congr_fun h ⟨_, hi⟩
    change starRingEnd ℂ (γ.emb iQbar) = δ.emb iQbar at hi'
    rw [emb_I, emb_I, Complex.conj_I, neg_eq_self] at hi'
    exact (Complex.I_ne_zero hi').elim

lemma emb_eq_of_place (hi : iQbar ∈ F.toIntermediateField)
    (h : place F γ = place F δ) {x : Qbar} (hx : x ∈ F.toIntermediateField) :
    γ.emb x = δ.emb x :=
  DFunLike.congr_fun (restr_eq_of_place hi h) ⟨_, hx⟩

lemma ext_of_places (h : ∀ F, place F γ = place F δ) : γ = δ := by
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  obtain ⟨F, hi⟩ := Level.exists_mem iQbar
  obtain ⟨L, hx⟩ := Level.exists_mem x
  apply qbarComplex.injective
  exact emb_eq_of_place ((Level.le_iff.mp le_sup_left) hi) (h (F ⊔ L))
    ((Level.le_iff.mp le_sup_right) hx)

lemma exists_gal (e : F →ₐ[ℚ] ℂ) :
    ∃ g : GQ, ∀ x : F, qbarComplex (g x) = e x := by
  let := (qbarComplex.comp F.toIntermediateField.val).toRingHom.toAlgebra
  obtain ⟨g, hg⟩ := F.surjective_res (e.restrictNormal' F)
  refine ⟨g, fun x => ?_⟩
  rw [← Level.coe_res, hg]
  exact e.restrictNormal_commutes F x

lemma norm_gal (g : GQ) :
    ∃ γ : ArchSector, ∀ x, ‖γ.emb x‖ = ‖qbarComplex (g x)‖ := by
  have h : qbarComplex (g iQbar) ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, ← map_pow, iQbar_sq, map_neg, map_one, map_neg, map_one, Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · have hi : g iQbar = iQbar := qbarComplex.injective (h.trans qbarComplex_iQbar.symm)
    exact ⟨⟨g, hi⟩, fun _ => rfl⟩
  · have hi : qbarConj (g iQbar) = iQbar := by
      apply qbarComplex.injective
      change qbarComplex _ = qbarComplex _
      rw [qbarComplex_qbarConj, h, map_neg, Complex.conj_I, neg_neg, qbarComplex_iQbar]
    refine ⟨⟨qbarConj * g, hi⟩, fun x => ?_⟩
    change ‖qbarComplex (qbarConj (g x))‖ = _
    rw [qbarComplex_qbarConj, Complex.norm_conj]

lemma surjective_place (F : Level) : Function.Surjective (place F) := by
  intro w
  obtain ⟨g, hg⟩ := exists_gal w.embedding.toRatAlgHom
  obtain ⟨γ, hγ⟩ := norm_gal g
  refine ⟨γ, InfinitePlace.ext _ _ fun x => ?_⟩
  rw [place_apply, hγ, hg]
  exact InfinitePlace.norm_embedding_eq w x

/-- Choose a sector extending a given place. -/
def extend (w : InfinitePlace F) : ArchSector := (surjective_place F w).choose

@[simp] lemma place_extend (w : InfinitePlace F) : place F (extend w) = w :=
  (surjective_place F w).choose_spec

open Filter

/-- Every locally constant function on sectors is determined at finite level. -/
lemma eventually_factors {M : Type*} (f : LocallyConstant ArchSector M) :
    ∀ᶠ F in atTop, ∀ γ δ, place F γ = place F δ → f γ = f δ := by
  let s := { x : ArchSector × ArchSector | f x.1 ≠ f x.2 }
  let U (F : Level) := { x : ArchSector × ArchSector | place F x.1 ≠ place F x.2 }
  have hs : IsClosed s := isOpen_compl_iff.mp (by
    simp only [s, _root_.Set.compl_ofPred, not_not]
    exact (f.isLocallyConstant.comp_continuous continuous_fst).prodMk
      (f.isLocallyConstant.comp_continuous continuous_snd) { y | y.1 = y.2 })
  have op F : IsOpen (U F) :=
    ((place F).isLocallyConstant.comp_continuous continuous_fst).prodMk
      ((place F).isLocallyConstant.comp_continuous continuous_snd) { y | y.1 ≠ y.2 }
  have mono : Monotone U := fun _ _ h x hx h' => hx (place_mono h h')
  have cover : s ⊆ ⋃ F, U F := by
    intro x hx
    apply Set.mem_iUnion.mpr
    by_contra! hn
    exact hx (congrArg f (ext_of_places (fun F => not_not.mp (hn F))))
  obtain ⟨F, hF⟩ := hs.isCompact.elim_directed_cover U op cover mono.directed_le
  filter_upwards [eventually_ge_atTop F] with L h γ δ hL
  by_contra hne
  have hmem : (γ, δ) ∈ s := hne
  exact mono h (hF hmem) hL

lemma eventually_mem (x : Qbar) : ∀ᶠ F : Level in atTop, x ∈ F.toIntermediateField := by
  obtain ⟨F, h⟩ := Level.exists_mem x
  filter_upwards [eventually_ge_atTop F] with L hL using Level.le_iff.mp hL h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector
