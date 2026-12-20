module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
public import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Smooth lifting over complete local rings
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {R D : Type} [CommRing R] [CommRing D]

private lemma adic_lift {A B : Type} [CommRing A] [CommRing B]
    (p : R →+* D) (hp : Function.Surjective p) [IsAdicComplete (RingHom.ker p) R]
    (f : A →+* B) (hf : f.FormallySmooth)
    (r : A →+* R) (d : B →+* D) (e : d.comp f = p.comp r) :
    ∃ g : B →+* R, p.comp g = d ∧ g.comp f = r := by
  let := r.toAlgebra
  let := f.toAlgebra
  have : Algebra.FormallySmooth A B := hf
  let t := RingHom.quotientKerEquivOfSurjective hp
  let u : B →ₐ[A] R ⧸ RingHom.ker p :=
    { __ := t.symm.toRingHom.comp d
      commutes' x := by
        apply t.injective
        change t (t.symm (d (f x))) = p (r x)
        rw [RingEquiv.apply_symm_apply]
        exact RingHom.congr_fun e _ }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete u
  exact ⟨g.toRingHom, RingHom.ext fun x =>
    (congrArg t (DFunLike.congr_fun hg x)).trans (t.apply_symm_apply _),
    RingHom.ext g.commutes⟩

variable {S : Scheme.{0}} [IsLocalRing R]

lemma smooth_lift [Nontrivial D]
    (p : R →+* D) (hp : Function.Surjective p) [IsAdicComplete (RingHom.ker p) R]
    {X : Scheme.{0}} (f : X ⟶ S) [Smooth f] (s : S.pt R)
    (x : X.pt D) (he : f.pt x = s.map p) :
    ∃ y : X.pt R, f.pt y = s ∧ y.map p = x := by
  have : IsLocalHom p := hp.isLocalHom
  have : IsLocalRing D := IsLocalRing.of_surjective p hp
  have e : s.support = f x.support := by
    rw [← s.support_map p, ← he]
    rfl
  have sq : x.evalOs.comp (f.mapOs x.support) = p.comp (s.evalOs' _ e) := by
    apply Scheme.ptOs_map_injective
    rw [← Scheme.pt.map_map, ← Scheme.pt.map_map, ← Scheme.pt_ptOs,
      ← Scheme.pt.pt_map, Scheme.pt.ptOs_map_evalOs, Scheme.pt.ptOs_map_evalOs', he]
  obtain ⟨g, pg, sg⟩ := adic_lift p hp _ (f.smoothAt _).formal _ _ sq
  refine ⟨(X.ptOs _).map g, ?_, ?_⟩
  · rw [Scheme.pt.pt_map, Scheme.pt_ptOs, Scheme.pt.map_map, sg,
      Scheme.pt.ptOs_map_evalOs']
  · rw [Scheme.pt.map_map, pg, Scheme.pt.ptOs_map_evalOs]

lemma agp_lift [Nontrivial D]
    (p : R →+* D) (hp : Function.Surjective p) [IsAdicComplete (RingHom.ker p) R]
    (G : AGp S) [Smooth G.alg.π] {s : S.pt R} {t : S.pt D} (h : s.map p = t) :
    Function.Surjective (G.map p h) := by
  intro x
  obtain ⟨y, hy, e⟩ := smooth_lift p hp G.alg.π s x.val (x.property.trans h.symm)
  exact ⟨⟨y,hy⟩, AGp.pt.ext e⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
