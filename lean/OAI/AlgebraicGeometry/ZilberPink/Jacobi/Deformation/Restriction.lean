module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Substitution
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.EtaleExcision

/-!
# Trimming along a face

Using diagonal shrinks like Rock.Generation.Hush (Fold).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence

variable (E : Type) [CommRing E] {A S : Type}
  [CommRing A] [CommRing S] [Algebra E A] [Algebra E S] {ι : Type}
  (z : ι → S) (u : ι → A)

open MvPolynomial

variable {E z u}

structure Fork.Close (r : Fork E z u) (σ : S →ₐ[E] A) (t : A) : Prop where
  atZero {T : Type} [CommRing T] [Algebra E T] (f : r.C →ₐ[E] T)
    (h : f (r.a t) = 0) (x : S) : f (r.s x) = f (r.a (σ x))
  lift {T : Type} [CommRing T] [Algebra E T] (b : A →ₐ[E] T)
    (_h : b t = 0) : ∃ f : r.C →ₐ[E] T, ∀ x, f (r.a x) = b x

open OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Generation.Hush

private lemma test (h : Charted E z) (i j : S →ₐ[E] A) (t : A)
    (eqn : ∀ {T : Type} [CommRing T] [Algebra E T] (f : A →ₐ[E] T),
      f t = 0 → ∀ k, f (i (z k)) = f (j (z k))) :
    ∃ d : A, ∀ {T : Type} [CommRing T] [Algebra E T] (f : A →ₐ[E] T),
      f t = 0 → (IsUnit (f d) ↔ ∀ x, f (i x) = f (j x)) := by
  let I := Ideal.span {t}
  let q := Ideal.Quotient.mkₐ E I
  have qt : q t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have : (q.comp i).comp (aeval z) = (q.comp j).comp (aeval z) := by
    ext; simpa using eqn q qt _
  obtain ⟨d,g⟩ := diag h _ _ (congrArg AlgHom.toRingHom this)
  obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective d
  refine ⟨d,fun f hf => ?_⟩
  have k : I ≤ RingHom.ker f.toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
  let a := Ideal.Quotient.lift I _ k
  exact (g a).trans (RingHom.ext_iff)

lemma Charted.close (h : Charted E z) (u : ι → A) (σ : S →ₐ[E] A) (t : A)
    (eqn : ∀ {T : Type} [CommRing T] [Algebra E T] (f : A →ₐ[E] T),
      f t = 0 → ∀ k, f (σ (z k)) = f (u k)) :
    ∃ r : Fork E z u, r.Close σ t := by
  obtain ⟨r,k⟩ := h.fork u
  obtain ⟨d,g⟩ := test h r.s (r.a.comp σ) (r.a t) (fun f hf n => by
    rw [r.eqn]; exact (eqn (f.comp r.a) hf _).symm)
  obtain ⟨c⟩ := trim E d
  refine ⟨⟨c.D,c.a.comp r.a,c.a.comp r.s,
    RingHom.Etale.stableUnderComposition _ _ r.et c.et,
    fun i => congrArg c.a (r.eqn i),
    fun p q ea es => c.uniq p q
      (DFunLike.congr_fun (r.uniq (p.comp c.a) (q.comp c.a) ea es))⟩,
    fun f hf => (g (f.comp c.a) hf).mp (c.unit.map f),?_⟩
  intro T _ _ b hb
  obtain ⟨f,ea,es⟩ := k b (b.comp σ) (eqn b hb)
  obtain ⟨f',e⟩ := c.lift f ((g f ((ea _).trans hb)).mpr fun x =>
    (es x).trans (ea _).symm)
  exact ⟨f',fun x => (e _).trans (ea x)⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
