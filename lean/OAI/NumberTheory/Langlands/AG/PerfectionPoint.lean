module

public import OAI.NumberTheory.Langlands.AG.Equiv
import OAI.NumberTheory.Langlands.AG.PointEq
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-! # Topological invariance for perfect equivalences -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p]
variable {X Y : Space k} {f : X ⟶ Y}

/-- Every test ring has a perfect cover that is a homeomorphism. -/
lemma exists_perfect_homeomorph (A : CommAlgCat.{0} k) :
    ∃ (B : CommAlgCat.{0} k) (_ : PerfectRing B p) (φ : A ⟶ B),
      IsHomeomorph (primeMap φ) := by
  cases subsingleton_or_nontrivial A
  · exact ⟨A, ⟨Function.bijective_of_subsingleton _⟩, 𝟙 _, IsHomeomorph.id⟩
  have := ZeroCast.charP A p
  let r := PerfectClosure.of A p
  let := (r.comp (algebraMap k A)).toAlgebra
  let φ : A ⟶ CommAlgCat.of k (PerfectClosure A p) :=
    CommAlgCat.ofHom ({ r with commutes' := fun _ ↦ rfl } :
      A →ₐ[k] PerfectClosure A p)
  refine ⟨_, inferInstanceAs (PerfectRing (PerfectClosure A p) p), φ,
    PrimeSpectrum.isHomeomorph_comap r ?_ ?_⟩
  · intro x
    obtain ⟨⟨n,a⟩, rfl⟩ := PerfectClosure.mk_surjective A p x
    exact ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _, a, by
      rw [← iterate_frobenius, PerfectClosure.iterate_frobenius_mk]⟩
  · intro x hx
    obtain ⟨n, e⟩ := (PerfectClosure.mk_eq_iff A p (0,x) (0,0)).mp hx
    have : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rw [mem_nilradical]
    exact ⟨p ^ n, by simpa only [iterate_frobenius, zero_add, zero_pow this] using e⟩

lemma Space.pt_isOpen_perfect (S : Set X.Pt)
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A),
      IsOpen (point x ⁻¹' S)) :
    IsOpen S := by
  refine (pt_isOpen _).mpr fun {A} x ↦ ?_
  obtain ⟨B, _, φ, hφ⟩ := exists_perfect_homeomorph p A
  have : primeMap φ ⁻¹' (point x ⁻¹' S) = point (X.map φ x) ⁻¹' S := by
    ext; simp [point_map]
  exact hφ.isQuotientMap.isOpen_preimage.mp (this.symm ▸ h _ _)

variable {p}
lemma PerfectEquiv.isHomeomorph (h : PerfectEquiv p f) :
    IsHomeomorph (ptMap f) := by
  have inj : Function.Injective (ptMap f) := by
    intro q r e
    induction q with | _ A x q =>
    induction r with | _ A' y r =>
    rw [ptMap_point, ptMap_point, point_eq_iff] at e
    obtain ⟨D, φ, ψ, s, rfl, rfl, eq⟩ := e
    obtain ⟨B, _, ρ, hρ⟩ := exists_perfect_homeomorph p D
    obtain ⟨t, rfl⟩ := hρ.bijective.surjective s
    refine (point_eq_iff ..).mpr ⟨B, φ ≫ ρ, ψ ≫ ρ, t, rfl, rfl, (h B).injective ?_⟩
    rw [f.naturality, f.naturality, Y.map_comp, eq, Y.map_comp]
  refine ⟨continuous_ptMap f, ?_, inj, ?_⟩
  · intro S hS
    apply pt_isOpen_perfect p
    intro A _ y
    obtain ⟨x, rfl⟩ := (h A).surjective y
    change IsOpen (point x ⁻¹' (ptMap f ⁻¹' ptMap f '' S))
    rw [Set.preimage_image_eq _ inj]
    exact hS.preimage (continuous_point x)
  · intro q
    induction q with | _ A y q =>
    obtain ⟨B, _, φ, hφ⟩ := exists_perfect_homeomorph p A
    obtain ⟨x, hx⟩ := (h B).surjective (Y.map φ y)
    obtain ⟨s, rfl⟩ := hφ.bijective.surjective q
    exact ⟨point x s, by rw [ptMap_point, hx, point_map]⟩

end OAI.NumberTheory.Langlands.AG
