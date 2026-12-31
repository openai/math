module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.CAPI
import OAI.AlgebraicGeometry.Langlands.Betti.An.Presentation
import OAI.AlgebraicGeometry.Langlands.Betti.Simple

/-!
# Étale gives local biholomorphism
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

open Simple

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

abbrev raw (x : An (ofAlg A)) := x.value.toRingHom

lemma raw_inj : Function.Injective (raw (A := A)) :=
  fun _ _ e ↦
    let h := DFunLike.congr_fun e
    (values _).injective (AlgHom.ext h)

lemma iso_single (φ : A →ₐ[ℂ] B) (w : Single φ) :
    LocalIso (map (spAlg φ)) := by
  rw [localIso_iff]
  intro x
  let := φ.toRingHom.toAlgebra
  let f := map (spAlg φ)
  have lift (z) : Lifts (raw (f z)) (raw z) := rfl
  have back (y : An (ofAlg A)) (q : B →+* ℂ) (h : Lifts (raw y) q) : ∃ z, raw z = q := by
    have scal (c) : q (algebraMap ℂ B c) = algebraMap ℂ ℂ c := by
      rw [← φ.commutes]
      exact (DFunLike.congr_fun h _).trans (y.value.commutes c)
    exact ⟨(values B).symm ⟨q, scal⟩, rfl⟩
  obtain ⟨⟨P⟩⟩ := show Algebra.IsStandardEtale A B from w
  obtain ⟨R⟩ := root P (x := f x) raw (lift x) (fun _ ↦ (continuous_value _).continuousAt)
  have ex (y) : ∃ z, y ∈ R.U → R.branch y (raw z) := by
    by_cases m : y ∈ R.U
    · obtain ⟨q, h, k⟩ := R.lifts y m
      obtain ⟨z, rfl⟩ := back y q h
      exact ⟨z, fun _ ↦ ⟨m, h, k⟩⟩
    · exact ⟨x, fun h ↦ (m h).elim⟩
  choose g e using ex
  have E : ∀ᶠ y in 𝓝 (f x), R.branch y (raw (g y)) :=
    (R.ou.eventually_mem R.xu).mono e
  change IsoAt f x
  refine IsoAt.of_inverse (g := g) (holo _).holoAt ?_ ?_ ?_
  · filter_upwards [eventually_eventually_nhds.mpr E] with y h
    refine ⟨tendsto_value.mpr (fun b ↦ ?_), ?_⟩
    · exact R.continuous (g := id) (s := raw ∘ g) h (fun _ ↦ (continuous_value _).continuousAt) b
    rintro n p z rfl pl
    rw [plot_value]
    filter_upwards [plot_value.mp pl,
      eventually_eventually_nhds.mpr (pl.continuousAt.eventually h)] with t a h b
    exact R.analytic (g := p) (s := raw ∘ g ∘ p) h a b
  · have n : x.value P.x ∈ R.V := R.zv
    filter_upwards [(continuous (spAlg φ)).continuousAt.eventually E,
        (continuous_value P.x).continuousAt.eventually (R.ov.eventually_mem n)] with z h hz
    exact raw_inj (R.unique h ⟨h.1, lift z, hz⟩)
  · filter_upwards [E] with y h
    exact raw_inj h.2.1

public lemma etale (s : IsScheme Y.left) {f : X ⟶ Y} (h : Etale f.left) :
    LocalIso (map f) := by
  rw [localIso_iff]
  intro x
  obtain ⟨A, B, i, j, φ, o, p, w, ⟨z, rfl⟩, r⟩ := presentation s h x
  rw [← (localIso_open p).isoAt.comp_iff, ← map_comp, ← w, map_comp]
  exact ((localIso_open o).comp (iso_single φ r)).isoAt

end OAI.AlgebraicGeometry.Langlands.Betti.An
