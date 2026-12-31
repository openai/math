module

public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.IsBC.Res

/-!
# Gluing elements of quasi-coherent modules in the fpqc topology

The usual proof of fpqc descent at module level: measure the obstruction
to gluing by the class modulo the image of a restriction map. Its
vanishing can be tested after base change to the cover. The obstruction
there vanishes because the cover splits.
-/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

open Algebra.Langlands Langlands

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {M N : QC X}

variable {x : X A}
open Limits

lemma eq_of_fLocal {m n : M.obj x}
    (h : FLocal A fun φ => M.map φ rfl m = M.map φ rfl n) : m = n := by
  apply sub_eq_zero.mp
  refine eq_zero_of_near fun (p : PrimeSpectrum A) => ?_
  obtain ⟨B, φ, q, rfl, flat, e⟩ := h.exists_flat p
  exact (M.isBC φ rfl).nearZero flat (.of_eq_zero _ (by simp [e]))

lemma map_congr {B : CommAlgCat.{0} k} {y : X B} {φ ψ : A ⟶ B}
    {h : X.map φ x = y} {h' : X.map ψ x = y} {m : M.obj x}
    (e : φ = ψ) : M.map φ h m = M.map ψ h' m := by cases e; rfl

/-- Glue elements specified after base change to a flat cover and compatible on overlaps. -/
lemma exists_elem (c : FlatCover A)
    (m : ∀ i, M.obj (X.map (c.f i) x))
    (compat : ∀ i j ⦃D⦄ (a : c.B i ⟶ D) (b : c.B j ⟶ D),
      c.f i ≫ a = c.f j ≫ b → ∀ {z : X D}
        (h : X.map a (X.map (c.f i) x) = z)
        (h' : X.map b (X.map (c.f j) x) = z),
        M.map a h (m i) = M.map b h' (m j)) :
    ∃ t : M.obj x, ∀ i, M.map (c.f i) rfl t = m i := by
  let r := LinearMap.pi fun i => Res.lift (M.mapL (c.f i) (x := x) rfl)
  suffices hm : (fun i => Res.of _ (m i)) ∈ r.range by
    obtain ⟨t, ht⟩ := hm
    exact ⟨t, fun i => congrArg (fun g => Res.val (g i)) ht⟩
  refine mem_of_near fun p => ?_
  obtain ⟨j, q, rfl⟩ := c.cover p
  let a i := pushout.inl (c.f i) (c.f j)
  let b i := pushout.inr (c.f i) (c.f j)
  have w i : c.f i ≫ a i = c.f j ≫ b i := pushout.condition
  have h i : X.map (a i) (X.map (c.f i) x) = X.map (b i) (X.map (c.f j) x) := by
    rw [← X.map_comp, w, X.map_comp]
  let r' := LinearMap.pi fun i =>
    Res.lift (M.mapL (b i) (x := X.map (c.f j) x) rfl)
  have we i :
      (a i).hom.toRingHom.comp (c.f i).hom.toRingHom =
      (b i).hom.toRingHom.comp (c.f j).hom.toRingHom :=
    congrArg (·.hom.toRingHom) (w i)
  let g := piMapSL fun i => Res.map (we i) (M.mapL _ (h i))
  have hg : IsBC g := .piMap fun i =>
    IsBC.res (IsPushout.of_hasPushout (c.f i) (c.f j)).cr (M.isBC _ (h i))
  apply hg.nearMem (c.flat j) q
  have nat t : r' (M.mapL (c.f j) rfl t) = g (r t) := by
    funext i
    apply Res.ext
    change M.map _ rfl (M.map _ rfl t) = M.map _ (h i) (M.map _ rfl t)
    rw [M.map_map, M.map_map]
    exact map_congr (w i).symm
  apply (M.isBC _ _).range_le_spanMap nat
  refine ⟨m j, funext fun i => Res.ext ?_⟩
  exact (compat i j _ _ (w i) (h i) rfl).symm

/-- Glue using a relation (prospective values after base change to an affine point). -/
lemma exists_value
    (P : ∀ {B} (φ : A ⟶ B) {y}, X.map φ x = y → M.obj y → Prop)
    (stable : ∀ {B C} (φ : A ⟶ B) (ψ : B ⟶ C) {y z h}
      (h' : X.map ψ y = z) {m}, P φ h m →
      P (φ ≫ ψ) (by rw [X.map_comp, h, h']) (M.map ψ h' m))
    (uniq : ∀ {B} (φ : A ⟶ B) {y h} {m n : M.obj y}, P φ h m → P φ h n → m = n)
    (cover : FLocal A fun φ => ∃ m, P φ rfl m) :
    ∃ t : M.obj x, ∀ ⦃B⦄ (φ : A ⟶ B) ⦃y⦄ (h : X.map φ x = y) ⦃m : M.obj y⦄,
      P φ h m → M.map φ h t = m := by
  obtain ⟨c, h⟩ := cover.exists_cover
  choose m hm using h
  have cast {D} {a b : A ⟶ D} (e : a = b) {z} {ha : X.map a x = z}
      {hb : X.map b x = z} {n} (p : P a ha n) : P b hb n := by subst b; exact p
  obtain ⟨t, ht⟩ := exists_elem c m fun i j _ a b e z ha hb =>
    uniq _ (stable _ a ha (hm i)) (cast e.symm (stable _ b hb (hm j)))
  have ok : FLocal A (fun φ => ∀ {y} (e : X.map φ x = y), P φ e (M.map φ e t)) := by
    refine ⟨c, fun i _ ψ y e => ?_⟩
    have H := stable _ ψ ((X.map_comp _ _ x).symm.trans e) (hm i)
    rw [← ht, M.map_map] at H
    exact H
  refine ⟨t, fun _ φ y e n pn => eq_of_fLocal ((ok.base φ).mono ?_)⟩
  intro _ ψ h
  rw [M.map_map]
  exact uniq _ (h _) (stable _ _ rfl pn)

end OAI.NumberTheory.Langlands.AG.QC
