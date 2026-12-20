module
public import OAI.NumberTheory.BSD.AG.Stage.Defs
public import OAI.NumberTheory.BSD.AG.Rel.Detect
public import OAI.NumberTheory.BSD.AG.VB.Line
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Irreducible

/-!
# Stage geometry interface

Here we collect consequences of geometry on stages not involving
any widths. Throughout we use a smooth base. See also `RegAPI` for
regular functions on a stage being constant.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)

/-- Ground-field point on a stage (over that field). -/
@[implicit_reducible]
def kPoint (E : Geo) (K : Type) [Field K] (t : Bool) (J : Scope)
    (x : power E t J (LR.of K)) : Point (stage E K t J) :=
  ⟨LR.of K, (RingHom.id K, x)⟩

@[simp] theorem kPoint_x (E : Geo) (K : Type) [Field K] (t : Bool) (J : Scope)
    (x : power E t J (LR.of K)) :
    (kPoint E K t J x).x = (RingHom.id K, x) := rfl

class GeoAPI : Prop where
  qcs (E : Geo) (A : Type) [CommRing A] [Smooth E A] (t : Bool) (J : Scope) :
    QCS (stage E A t J)

  proj_isAff (E : Geo) (A : Type) [CommRing A] [Smooth E A] (J : Scope) (d : ℕ+) :
    (proj E A J d).IsAff

  /-- Sections in lines pulled to the tower descend to a variable level. -/
  descend_section {E : Geo} {A : Type} [CommRing A] [Smooth E A] {J : Scope} {d : ℕ+}
      {L : Line (stage E A false J)} {s : Val (stage E A true J)}
      (hs : (L.pull (proj E A J d)).Section s) :
    ∃ (e : ℕ+) (t : Val (stage E A false J)),
      (L.pull (step E A J e)).Section t ∧ (proj E A J (d*e)).val t = s

  /-- The division tower covers each level on geometric points. -/
  proj_surjective (E : Geo) (A : Type) [CommRing A] [Smooth E A] (J : Scope) (d : ℕ+)
      (K : Type) [Field K] [IsAlgClosed K] :
    Function.Surjective (proj E A J d (R := LR.of K))

  /-- On ordinary stages over a field, sections form a finite-dimensional space. -/
  finite_line {E : Geo} {K : Type} [Field K] [Smooth E K] {J : Scope}
      (L : Line (stage E K false J)) :
    Module.Finite K L.Γ

  /-- Over a countable field there are only countably many sections even on the tower. -/
  countable_line {E : Geo} {K : Type} [Field K] [Smooth E K] [Countable K] {t : Bool} {J : Scope}
      (L : Line (stage E K t J)) :
    Countable L.Γ

  detectZero (E : Geo) (K : Type) [Field K] [Smooth E K] [IsAlgClosed K] (t : Bool) (J : Scope) :
    DetectZero (Set.range (kPoint E K t J))

  detectClosed (E : Geo) (K : Type) [Field K] [Smooth E K] [IsAlgClosed K] (t : Bool) (J : Scope) :
    DetectClosed (Set.range (kPoint E K t J))

  irreducibleSpace (E : Geo) (K : Type) [Field K] [Smooth E K] [IsAlgClosed K] (t : Bool) (J : Scope) :
    IrreducibleSpace (Point (stage E K t J))

export GeoAPI (qcs proj_isAff descend_section proj_surjective finite_line countable_line
  detectZero detectClosed irreducibleSpace)

section

variable [GeoAPI]
variable {E : Geo} {K : Type} [Field K] [Smooth E K] [IsAlgClosed K]
variable {t : Bool} {J : Scope}
variable {L M : Line (stage E K t J)} {s z : Val (stage E K t J)}

theorem power_proj_surjective (E : Geo) (K : Type) [Field K] [Smooth E K] [IsAlgClosed K]
    (J : Scope) (d : ℕ+) : Function.Surjective (power.proj E J d (R := LR.of K)) := by
  intro x
  obtain ⟨y,hy⟩ := proj_surjective E K J d K (RingHom.id K,x)
  exact ⟨y.2,congrArg (·.2) hy⟩

theorem section_ext (hs : L.Section s) (hz : L.Section z)
    (h : ∀ x, s (kPoint E K t J x).x = z (kPoint E K t J x).x) : s = z := by
  refine Val.ext _ _ fun {R} v => ?_
  let p : Point (stage E K t J) := ⟨R,v⟩
  have e := (detectZero E K t J).eq (hs p) (hz p) (Filter.Eventually.of_forall (by
    rintro _ ⟨x,rfl⟩
    rw [Val.mul_apply, Val.mul_apply, h]))
  exact (((L.frame p)⁻¹).isUnit.map (Val.eval v)).mul_right_inj.mp e

theorem exists_kPoint_ne_zero (hs : L.Section s) (h : s ≠ 0) :
    ∃ x, s (kPoint E K t J x).x ≠ 0 := by
  by_contra! he
  exact h (section_ext hs L.section_zero he)

omit [GeoAPI] [Smooth E K] [IsAlgClosed K] in
private theorem nz_open (hs : L.Section s) :
    IsOpen ({p | IsUnit (s p.x)} : Set (Point (stage E K t J))) :=
  isOpen_iff_mem_nhds.mpr fun p hp => (hs p).eventually_unit hp

private theorem nz_nonempty (hs : L.Section s) (h : s ≠ 0) :
    ({p | IsUnit (s p.x)} : Set (Point (stage E K t J))).Nonempty := by
  obtain ⟨x,hx⟩ := exists_kPoint_ne_zero hs h
  exact ⟨kPoint E K t J x, (isUnit_iff_ne_zero (G₀ := K)).mpr hx⟩

/-- No zero divisors among sections of lines. -/
theorem section_mul_ne_zero (hs : L.Section s) (hz : M.Section z) (h : s ≠ 0) (g : z ≠ 0) :
    s * z ≠ 0 := by
  have := irreducibleSpace E K t J
  obtain ⟨p,h₁,h₂⟩ := nonempty_preirreducible_inter
    (nz_open hs) (nz_open hz) (nz_nonempty hs h) (nz_nonempty hz g)
  have hu : IsUnit ((s*z) p.x) := IsUnit.mul h₁ h₂
  intro h
  exact hu.ne_zero (by rw [h]; rfl)

theorem cover_of_kPoints {ι : Type*} (s : ι → Val (stage E K t J))
    {L : ι → Line (stage E K t J)} (hs : ∀ i, (L i).Section (s i))
    (h : ∀ x, ∃ i, s i (kPoint E K t J x).x ≠ 0) (p : Point (stage E K t J)) :
    ∃ i, IsUnit (s i p.x) := by
  refine Set.mem_iUnion.mp ((detectClosed E K t J).subset isOpen_univ
    (isOpen_iUnion fun i => nz_open (hs i)) ?_ (Set.mem_univ p))
  rintro _ ⟨-,x,rfl⟩
  obtain ⟨i,hi⟩ := h x
  exact Set.mem_iUnion.mpr ⟨i,(isUnit_iff_ne_zero (G₀ := K)).mpr hi⟩

theorem pair_cover_of_kPoints (hs : L.Section s) (hz : M.Section z)
    (h : ∀ x, s (kPoint E K t J x).x ≠ 0 ∨ z (kPoint E K t J x).x ≠ 0)
    (p : Point (stage E K t J)) : IsUnit (s p.x) ∨ IsUnit (z p.x) := by
  refine (detectClosed E K t J).subset isOpen_univ
    ((nz_open hs).union (nz_open hz)) ?_ (Set.mem_univ p)
  rintro _ ⟨-,x,rfl⟩
  exact (h x).imp (isUnit_iff_ne_zero (G₀ := K)).mpr (isUnit_iff_ne_zero (G₀ := K)).mpr

theorem proj_val_ne_zero {L : Line (stage E K false J)} {s : Val (stage E K false J)}
    (hs : L.Section s) (h : s ≠ 0) (d : ℕ+) : (proj E K J d).val s ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_kPoint_ne_zero hs h
  obtain ⟨y,hy⟩ := proj_surjective E K J d K (kPoint E K false J x).x
  intro hz
  rw [← hy] at hx
  exact hx (congrArg (fun v => v y) hz)

end
end OAI.NumberTheory.BSD.AG.stage
