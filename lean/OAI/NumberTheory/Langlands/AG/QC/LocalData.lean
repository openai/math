module

public import OAI.NumberTheory.Langlands.AG.DSpace.LocallyNonempty
public import OAI.NumberTheory.Langlands.AG.QC.Sec
public import OAI.NumberTheory.Langlands.AG.QC.LocalTest
import OAI.NumberTheory.Langlands.AG.FpqcDesc

/-!
# Defining sections and morphisms using local data

A frequent case of QC descent: there is an auxiliary datum that exists
locally on each point (`DSpace.LocallyNonempty`); we give values using
the datum that don't depend on it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X : Space k}
  {M N : QC X} {D : DSpace X}

lemma Sec.ext_local {s t : M.Sec}
    (h : ∀ (A : CommAlgCat.{0} k) [IsLocalRing A] (x : X A),
      s.eval x = t.eval x) :
    s = t := by
  refine Sec.ext fun _ _ => eq_of_map_local _ _ fun _ _ _ => ?_
  rw [s.naturality, t.naturality, h]

lemma Sec.ext_of_local (hD : D.LocallyNonempty) {s t : M.Sec}
    (h : ∀ {A} {x : X A}, D.obj x → s.eval x = t.eval x) : s = t := by
  refine ext_local fun _ _ x => ?_
  obtain ⟨d⟩ := hD.nonempty x
  exact h d

lemma hom_ext_of_local (hD : D.LocallyNonempty) {f g : M ⟶ N}
    (h : ∀ {A} {x : X A}, D.obj x → ∀ m, f.app x m = g.app x m) : f = g := by
  refine hom_ext_local fun _ _ x => ?_
  obtain ⟨d⟩ := hD.nonempty x
  exact h d

section

variable (hD : D.LocallyNonempty)
  (u : ∀ {A} {x : X A}, D.obj x → M.obj x)
  (nat : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y)
    (d : D.obj x), M.map φ h (u d) = u (D.map φ h d))
  (indep : ∀ {A} {x : X A} (d d' : D.obj x), u d = u d')

include hD nat indep

lemma exists_sec_of_local :
    ∃ s : M.Sec, ∀ ⦃A⦄ ⦃x : X A⦄ (d : D.obj x), s.eval x = u d := by
  refine Exists.imp ?_ (exists_sec (fun _ m => ∃ d, m = u d) ?_ ?_ ?_)
  · exact fun _ hs _ _ d => hs _ ⟨d, rfl⟩
  · rintro _ _ _ _ φ h _ ⟨d, rfl⟩
    exact ⟨_, nat φ h d⟩
  · rintro _ _ _ _ ⟨d, rfl⟩ ⟨d', rfl⟩
    exact indep d d'
  · exact fun x => (hD x).fpqc.mono fun _ ⟨d⟩ => ⟨_, d, rfl⟩

/-- Section specified using local auxiliary data. -/
def secOfLocal : M.Sec :=
  (exists_sec_of_local hD u nat indep).choose

lemma secOfLocal_eval {A} {x : X A} (d : D.obj x) :
    (secOfLocal (@hD) (@u) (@nat) (@indep)).eval x = u d :=
  (exists_sec_of_local hD u nat indep).choose_spec d

end

section

variable (hD : D.LocallyNonempty)
  (u : ∀ {A} {x : X A}, D.obj x → (M.obj x →ₗ[A] N.obj x))
  (nat : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y)
    (d : D.obj x) (m), u (D.map φ h d) (M.map φ h m) = N.map φ h (u d m))
  (indep : ∀ {A} {x : X A} (d d' : D.obj x) m, u d m = u d' m)

include hD nat indep

lemma exists_hom_of_local :
    ∃ f : M ⟶ N, ∀ ⦃A⦄ ⦃x : X A⦄ (d : D.obj x) m, f.app x m = u d m := by
  refine Exists.imp ?_ (exists_hom (fun _ m n => ∃ d, n = u d m) ?_ ?_ ?_)
  · exact fun _ hf _ _ d _ => hf _ ⟨d, rfl⟩
  · rintro _ _ _ _ φ h m _ ⟨d, rfl⟩
    exact ⟨_, (nat φ h d m).symm⟩
  · rintro _ _ m _ _ ⟨d, rfl⟩ ⟨d', rfl⟩
    exact indep d d' m
  · exact fun x => (hD x).fpqc.mono fun _ ⟨d⟩ => ⟨u d, fun _ => ⟨d, rfl⟩⟩

/-- Morphism specified using local auxiliary data. -/
def homOfLocal : M ⟶ N :=
  (exists_hom_of_local hD u nat indep).choose

lemma homOfLocal_app {A} {x : X A} (d : D.obj x) m :
    (homOfLocal (@hD) (@u) (@nat) (@indep)).app x m = u d m :=
  (exists_hom_of_local hD u nat indep).choose_spec d m

end

section

variable (hD : D.LocallyNonempty)
  (u : ∀ {A} {x : X A}, D.obj x → (M.obj x ≃ₗ[A] N.obj x))
  (nat : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y)
    (d : D.obj x) (m), u (D.map φ h d) (M.map φ h m) = N.map φ h (u d m))
  (indep : ∀ {A} {x : X A} (d d' : D.obj x) m, u d m = u d' m)

include hD nat indep

lemma exists_iso_of_local :
    ∃ e : M ≅ N, ∀ ⦃A⦄ ⦃x : X A⦄ (d : D.obj x) m, e.hom.app x m = u d m := by
  obtain ⟨f, hf⟩ := exists_hom_of_local hD (fun d => (u d).toLinearMap) nat indep
  have : IsIso f := by
    apply isIso_of_local
    intro A _ x
    obtain ⟨d⟩ := hD.nonempty x
    rw [funext (hf d)]
    exact (u d).bijective
  exact ⟨asIso f, hf⟩

/-- Isomorphism specified using local auxiliary data. -/
def isoOfLocal : M ≅ N :=
  (exists_iso_of_local hD u nat indep).choose

lemma isoOfLocal_hom_app {A} {x : X A} (d : D.obj x) m :
    (isoOfLocal (@hD) (@u) (@nat) (@indep)).hom.app x m = u d m :=
  (exists_iso_of_local hD u nat indep).choose_spec d m

lemma isoOfLocal_inv_app {A} {x : X A} (d : D.obj x) n :
    (isoOfLocal (@hD) (@u) (@nat) (@indep)).inv.app x n = (u d).symm n := by
  apply (u d).injective
  rw [LinearEquiv.apply_symm_apply, ← isoOfLocal_hom_app hD u nat indep d, hom_inv_app]

end

end QC
end OAI.NumberTheory.Langlands.AG
