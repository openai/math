module

public import OAI.NumberTheory.Langlands.Fock.Generate
public import OAI.NumberTheory.Langlands.AbelRat
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.BiAF.BiExact
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.BiproRat
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Unit coefficients

Finite dimensional rational vector spaces with dimension, in a small skeleton.
-/

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

noncomputable section

public structure Scalars (V : Ac.{0}) [Abel V] [QLinear V] where
  one : V
  gen : Generates (fun _ : Unit => one)
  endo (f : Mor one one) : ∃ q : ℚ, f = q • aid one
  dim : Length V ℝ
  dim_one : dim one = 1
  act (C : Ac.{0}) [Abel C] [QLinear C] : BiAF V C C
  exact (C : Ac.{0}) [Abel C] [QLinear C] : (act C).Exact
  erase (C : Ac.{0}) [Abel C] [QLinear C] : AI ((act C).left one) (.id C)

namespace Scalars

private abbrev U (n : ℕ) := Fin n → ℚ

private def iso (m n : ℕ) : U (m+n) ≃ₗ[ℚ] U m × U n :=
  LinearEquiv.ofFinrankEq _ _ (by simp [U, Module.finrank_prod])

private def V : Ac where
  Carrier := ℕ
  Hom m n := U m →ₗ[ℚ] U n
  id _ := LinearMap.id
  seq f g := g.comp f
  id_seq _ := LinearMap.comp_id _
  seq_id _ := LinearMap.id_comp _
  seq_assoc _ _ _ := (LinearMap.comp_assoc ..).symm
  add_seq _ _ _ := LinearMap.comp_add ..
  seq_add _ _ _ := LinearMap.add_comp ..
  zero := 0
  id_zero := LinearMap.ext (fun _ => Subsingleton.elim ..)
  plus := Nat.add
  fst := (LinearMap.fst ..).comp (iso _ _).toLinearMap
  snd := (LinearMap.snd ..).comp (iso _ _).toLinearMap
  inl := (iso _ _).symm.toLinearMap.comp (LinearMap.inl ..)
  inr := (iso _ _).symm.toLinearMap.comp (LinearMap.inr ..)
  inl_fst _ _ := LinearMap.ext (fun x => by simp)
  inl_snd _ _ := LinearMap.ext (fun x => by simp)
  inr_fst _ _ := LinearMap.ext (fun x => by simp)
  inr_snd _ _ := LinearMap.ext (fun x => by simp)
  total m n := LinearMap.ext (fun x => by
    apply (iso m n).injective
    simp)

private abbrev n (X : V) : ℕ := X

private abbrev vec (X : V) := U (n X)

private def lm {X Y : V} (f : Mor X Y) : vec X →ₗ[ℚ] vec Y := f

private def model : ModelA V where
  El := vec
  act f := (lm f).toAddMonoidHom
  act_aid _ := rfl
  act_seq _ _ _ := rfl
  act_add _ _ _ := rfl

private lemma to_vec (W : Type) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] :
    ∃ X, Nonempty (vec X ≃ₗ[ℚ] W) :=
  ⟨(Module.finrank ℚ W : ℕ), ⟨LinearEquiv.ofFinrankEq _ _ (by simp [vec, U, n])⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma good : model.Good where
  faithful := fun _ _ h => LinearMap.ext h
  hasKer {X Y} f := by
    let S := LinearMap.ker (lm f)
    obtain ⟨K,⟨e⟩⟩ := to_vec S
    refine ⟨K, S.subtype.comp e.toLinearMap, Subtype.val_injective.comp e.injective, ?_⟩
    intro x
    change x ∈ S ↔ ∃ k, (e k).val = x
    exact ⟨fun hx => ⟨e.symm ⟨x,hx⟩, by simp⟩, by rintro ⟨k,rfl⟩; exact (e k).property⟩
  hasCoker {X Y} f := by
    let S := LinearMap.range (lm f)
    obtain ⟨K,⟨e⟩⟩ := to_vec (vec Y ⧸ S)
    refine ⟨K, e.symm.toLinearMap.comp S.mkQ, e.symm.surjective.comp S.mkQ_surjective, ?_⟩
    intro y
    change e.symm (S.mkQ y) = 0 ↔ y ∈ S
    simp; rfl
  reflects f hf := by
    let e := LinearEquiv.ofBijective (lm f) hf
    exact ⟨e.symm.toLinearMap, LinearMap.ext (fun _ => e.symm_apply_apply _),
      LinearMap.ext (fun _ => e.apply_symm_apply _)⟩

private instance : Abel V := ⟨model, good⟩

private instance : QLinear V where
  isIso_nsmul_aid X n hn := by
    let id : vec X →ₗ[ℚ] vec X := LinearMap.id
    have h : (n:ℚ) ≠ 0 := by positivity
    refine ⟨((n:ℚ)⁻¹ • id), ?_, ?_⟩
    · change ((n:ℚ)⁻¹ • id).comp (n • id) = id
      rw [← Nat.cast_smul_eq_nsmul ℚ]
      rw [LinearMap.smul_comp, LinearMap.comp_smul, inv_smul_smul₀ h]; rfl
    · change (n • id).comp ((n:ℚ)⁻¹ • id) = id
      rw [← Nat.cast_smul_eq_nsmul ℚ]
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_inv_smul₀ h]; rfl

private lemma split {X Y Z : V} {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    ∃ i : IsoA (bip X Z) Y, bip.inl ≫ₐ i.hom = f ∧ i.hom ≫ₐ g = bip.snd := by
  have k : ∃ r, r ≫ₐ g = aid _ :=
    (lm g).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h.epic)
  obtain ⟨r,hr⟩ := k
  have k : ∃ p, p ≫ₐ f = aid _ - g ≫ₐ r :=
    ⟨_, h.exact.lift_seq h.monic _ (by simp [Mor.sub_seq, hr])⟩
  obtain ⟨p,hp⟩ := k
  have hf : f ≫ₐ p = aid _ := by
    apply h.monic.cancel.mp
    rw [Mor.seq_assoc, hp, Mor.seq_sub, ← Mor.seq_assoc, h.exact.seq_eq_zero]
    simp
  have hz : r ≫ₐ p = 0 := by
    apply h.monic.cancel.mp
    rw [Mor.seq_assoc, hp, Mor.seq_sub, ← Mor.seq_assoc, hr]
    simp
  let i : IsoA (bip X Z) Y := {
    hom := bip.desc f r
    inv := bip.lift p g
    inv_hom := by rw [bip.lift_desc, hp, sub_add_cancel]
    hom_inv := by
      apply bip.ext_out <;> apply bip.ext_in <;>
        simp [h.exact.seq_eq_zero, hr, hf, hz]
  }
  exact ⟨i, by simp [i], by apply bip.ext_out <;> simp [i, hr, h.exact.seq_eq_zero]⟩

private lemma exact_of_vector {C : Ac} [Abel C] (F : AF V C) : F.Exact := by
  intro X Y Z f g h
  obtain ⟨i,hf,hg⟩ := split h
  refine (bip.short_inl (F X) (F Z)).of_iso (.refl _)
    ((F.bipIso X Z).symm.trans (F.iso i)) (.refl _) ?_ ?_
  · simp [AF.iso]; rw [← F.map_seq, hf]
  · simp [AF.iso]; rw [← F.map_seq, hg]; simp

private lemma same {X Y : V} (i : IsoA X Y) : n X = n Y := by
  let e := LinearEquiv.ofBijective (lm i.hom) ⟨i.hom_monic, i.hom_epic⟩
  simpa [vec, U] using e.finrank_eq

private def dimension : Length V ℝ where
  toFun X := n X
  zero := Nat.cast_zero
  add h := by
    obtain ⟨i, _⟩ := split h
    rw [← same i]
    exact Nat.cast_add ..
  nonneg _ := Nat.cast_nonneg _

private def I : V := (1 : ℕ)

private lemma genI : Generates (fun _ : Unit => I) := by
  intro P p h
  change ∀ n : ℕ, P n
  intro n
  induction n with
  | zero => exact p.zero
  | succ n ih => exact p.add ih (h ())

private abbrev idx (X : V) := Fin (n X)
private def mat {X Y : V} (f : Mor X Y) : Matrix (idx Y) (idx X) ℚ :=
  LinearMap.toMatrix' (lm f)
private lemma mat_id (X : V) : mat (aid X) = 1 := LinearMap.toMatrix'_id
set_option backward.isDefEq.respectTransparency.types false in
private lemma mat_seq {X Y Z : V} (f : Mor X Y) (g : Mor Y Z) :
    mat (f ≫ₐ g) = mat g * mat f :=
  LinearMap.toMatrix'_comp ..
private lemma mat_add {X Y : V} (f g : Mor X Y) :
    mat (f + g) = mat f + mat g :=
  map_add LinearMap.toMatrix' (lm f) (lm g)

set_option backward.isDefEq.respectTransparency.types false in
private lemma endI (f : Mor I I) : ∃ q : ℚ, f = q • aid I := by
  let i : idx I := (0 : Fin 1)
  use mat f i i
  suffices mat f = mat ((mat f i i) • aid I) from LinearMap.toMatrix'.injective this
  let L := AddMonoidHom.mk' (fun f : Mor I I => mat f) mat_add
  refine Eq.trans ?_ (map_rat_smul L (mat f i i) (aid I)).symm
  change mat f = (mat f i i) • mat (aid I)
  rw [mat_id]
  ext x y
  have xi : x = i := Subsingleton.elim (α := Fin 1) ..
  have yi : y = i := Subsingleton.elim (α := Fin 1) ..
  simp [xi, yi]

private def byMat (C : Ac.{0}) [QLinear C] : BiAF V C C where
  obj X Y := bipro (fun _ : idx X => Y)
  map f g := bipro.scalar _ (mat f) ≫ₐ bipro.map (fun _ => g)
  map_aid X Y := by simp [mat_id]
  map_seq f f' g g' := by
    rw [mat_seq, bipro.scalar_mul, Mor.seq_assoc, Mor.seq_assoc,
      ← Mor.seq_assoc (bipro.map _), bipro.scalar_natural, Mor.seq_assoc,
      bipro.map_seq_map]
  add_map f f' g := by rw [mat_add, bipro.scalar_add, Mor.add_seq]
  map_add f g g' := by rw [bipro.map_add, Mor.seq_add]

variable (C : Ac.{0}) [QLinear C]

private lemma byMat_id (X) {Y Z : C} (f : Mor Y Z) :
    (byMat C).map (aid X) f = bipro.map (fun _ : idx X => f) := by
  simp [byMat, mat_id]

private lemma exactBy [Abel C] : (byMat C).Exact where
  right Y := exact_of_vector _
  left X := by
    intro _ _ _ f g h
    change ShortExactA ((byMat C).map (aid X) f) ((byMat C).map (aid X) g)
    rw [byMat_id, byMat_id]
    exact ⟨(bipro.monic_map_iff _).mpr (fun _ => h.monic),
      (bipro.exact_map_iff _ _).mpr (fun _ => h.exact),
      (bipro.epic_map_iff _).mpr (fun _ => h.epic)⟩

private instance : Subsingleton (idx I) := inferInstanceAs (Subsingleton (Fin 1))

private def eraseBy : AI ((byMat C).left I) (.id C) where
  app X := bipro.singleton (fun _ : idx I => X) (0 : Fin 1)
  natural f := by
    change (byMat C).map (aid I) f ≫ₐ bipro.proj _ _ = _
    rw [byMat_id]
    exact bipro.map_proj _ _

public lemma available : ∃ (A : Ac.{0}) (_ : Abel A) (_ : QLinear A), Nonempty (Scalars A) :=
  ⟨V, inferInstance, inferInstance, ⟨{
    one := I
    gen := genI
    endo := endI
    dim := dimension
    dim_one := Nat.cast_one
    act C _ _ := byMat C
    exact C _ _ := exactBy C
    erase C _ _ := eraseBy C
  }⟩⟩

end Scalars
end
end OAI.NumberTheory.Langlands.Fock
