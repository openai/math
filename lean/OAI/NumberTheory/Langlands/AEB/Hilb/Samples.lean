module

public import OAI.NumberTheory.Langlands.AEB.Hilb.Corner
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.ArchAdmissibility
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.SphericalLine
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.HilbRep.Subrep
import OAI.NumberTheory.Langlands.HilbRep.SmBasic
import OAI.NumberTheory.Langlands.HilbRep.PeterWeyl
import OAI.NumberTheory.Langlands.MGL.Level
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# An admissibility test by local sampling

We sample vectors by applying adjoints of the maps embedding a local factor (fixing
all other factors). Suppose a set of vectors can only return values in fixed
finite-dimensional subspaces of each local component, moreover in the base line
almost everywhere. Then it's in a finite-dimensional space itself.

Here we give the test and also run it on vectors constrained by:

* fixed level;
* at each infinite place, a fixed finite list of compact types.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB.Hilb

open Langlands
open Langlands.MGL _root_.NumberField Filter
open scoped InnerProductSpace

section

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
    [DecidableEq (Place F)] {π : HilbDual (MGL n (Adele F))}

/-- Samples returned by a vector set at one place land in a specified subspace. -/
private def Samples (p : FlathData π) (Z : Set π.rep) (v : Place F)
    (W : Submodule ℂ (π.loc v).rep) : Prop :=
  ∀ z ∈ Z, ∀ x, (p.slice x v).adjoint z ∈ W

variable (p : FlathData π) (Z : Set π.rep)

private lemma kill {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A : Set E}
    {x : E} (hx : x ∈ closure (Submodule.span ℂ A : Set E))
    (h : ∀ y ∈ A, ⟪y, x⟫_ℂ = 0) : x = 0 := by
  have h' : Submodule.span ℂ A ≤ (ℂ ∙ x)ᗮ :=
    Submodule.span_le.mpr fun y hy =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h y hy)
  have o : x ∈ (ℂ ∙ x)ᗮ :=
    closure_minimal h' (Submodule.isClosed_orthogonal _) hx
  exact inner_self_eq_zero.mp (o _ (Submodule.mem_span_singleton_self _))

private lemma separate (A : ∀ v, Set (π.loc v).rep)
    (h : ∀ v, Samples p Z v (Submodule.span ℂ (A v)))
    (ha : ∀ᶠ v in cofinite, A v = {p.base v})
    (z : π.rep) (hz : z ∈ Submodule.span ℂ Z)
    (test : ∀ x : π.loc.Vectors, (∀ v, x v ∈ A v) → ⟪p.pure x, z⟫_ℂ = 0) :
    z = 0 := by
  have aux (s : Finset (Place F)) (x : π.loc.Vectors)
      (hx : ∀ v ∉ s, x v ∈ A v) : ⟪p.pure x, z⟫_ℂ = 0 := by
    induction s using Finset.induction_on generalizing x with
    | empty => exact test x (by simpa using hx)
    | @insert v s _ ih =>
      let L := p.slice x v
      have hv : L.adjoint z ∈ Submodule.span ℂ (A v) :=
        ((Submodule.span_le (p := (Submodule.span ℂ (A v)).comap L.adjoint.toLinearMap)).mpr
          (fun y hy => h v y hy x)) hz
      have sing (a) (ha' : a ∈ A v) : ⟪a, L.adjoint z⟫_ℂ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_right]
        refine ih _ (fun w hw => ?_)
        by_cases he : w = v
        · subst w; simpa
        · simpa [he] using hx w (by simp [he, hw])
      have e := kill (subset_closure hv) sing
      have he : L (x v) = p.pure x := by simp [L, p.slice_apply]
      rw [← he, ← ContinuousLinearMap.adjoint_inner_right, e, inner_zero_right]
  apply kill (p.dense_pure z)
  rintro _ ⟨x, rfl⟩
  by_cases hx : p.pure x = 0
  · simp [hx]
  have ht : ∀ᶠ v in cofinite, x v ∈ A v := by
    filter_upwards [p.good_of_ne_zero x hx, ha] with v e e'
    simp [e, e']
  refine aux (eventually_cofinite.mp ht).toFinset x fun v hv => ?_
  simpa using hv

private theorem fg_samples (locality : ∀ v, ∃ W, Samples p Z v W ∧ W.FG)
    (tail : ∀ᶠ v in cofinite, Samples p Z v (ℂ ∙ (p.base v))) :
    (Submodule.span ℂ Z).FG := by
  classical
  have ex v : ∃ A : Set (π.loc v).rep, A.Finite ∧ Samples p Z v (Submodule.span ℂ A) ∧
      (Samples p Z v (ℂ ∙ (p.base v)) → A = {p.base v}) := by
    by_cases hv : Samples p Z v (ℂ ∙ (p.base v))
    · exact ⟨_, Set.finite_singleton _, hv, fun _ => rfl⟩
    · obtain ⟨W, h, s, rfl⟩ := locality v
      exact ⟨_, s.finite_toSet, h, fun h' => (hv h').elim⟩
  choose A f h e using ex
  have ha : ∀ᶠ v in cofinite, A v = {p.base v} := tail.mono e
  let D := {x : π.loc.Vectors // ∀ v, x v ∈ A v}
  have : Finite D := by
    let S := {v | A v ≠ {p.base v}}
    have : Finite S := (eventually_cofinite.mp ha).to_subtype
    have : ∀ v, Finite (A v) := fun v => (f v).to_subtype
    refine Finite.of_injective
      (fun x : D => fun v : S => (⟨x.val v.val, x.property v.val⟩ : A v.val)) ?_
    intro x y he
    apply Subtype.ext
    funext v
    by_cases hv : A v = {p.base v}
    · exact Eq.trans (Set.mem_singleton_iff.mp (hv.subset (x.property v)))
        (Set.mem_singleton_iff.mp (hv.subset (y.property v))).symm
    · exact congrArg Subtype.val (congrFun he ⟨v, hv⟩)

  let read : π.rep →ₗ[ℂ] (D → ℂ) :=
    LinearMap.pi fun x => (innerSL ℂ (p.pure x.val)).toLinearMap
  apply Module.Finite.iff_fg.mp
  apply FiniteDimensional.of_injective (read.domRestrict (Submodule.span ℂ Z))
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  exact Subtype.ext (separate p Z A h ha z.val z.property fun x hx =>
    congrFun hz ⟨x, hx⟩)

private lemma fg_transfer {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] {π σ : HilbRep G} (h : σ.Admissible)
    {x : π} (hx : x ∈ π.finitePart) :
    ∃ S : Submodule ℂ σ, S.FG ∧ ∀ T : π →ₗ[ℂ] σ,
      (∀ g, T (π.ρ g x) = σ.ρ g (T x)) → T x ∈ S := by
  have := π.finiteDimensional_cyclic hx
  let U : π.Subrep := ⟨π.cyclic x, Submodule.closed_of_finiteDimensional _, π.stable_cyclic x⟩
  let y : U.rep := ⟨x, π.mem_cyclic x⟩
  have : FiniteDimensional ℂ U.rep := π.finiteDimensional_cyclic hx
  obtain ⟨S, hs, lim⟩ := h.exists_fg_of_intertwines U.rep y
  refine ⟨S, hs, fun T e => lim (T.comp U.emb.toLinearMap) ?_⟩

  intro g z
  have le : π.cyclic x ≤ LinearMap.eqLocus
      (T.comp (π.ρ g).toLinearMap) ((σ.ρ g).toLinearMap.comp T) := by
    refine (π.cyclic_le).mpr fun k => ?_
    change T (π.ρ g (π.ρ k x)) = σ.ρ g (T (π.ρ k x))
    rw [← π.ρ_mul, e, e, σ.ρ_mul]
  exact le z.property

private lemma equivariant (v : Place F) (x : π.loc.Vectors) (g) (z : π.rep) :
    (p.slice x v).adjoint (π.rep.ρ (single v g) z) =
      (π.loc v).rep.ρ g ((p.slice x v).adjoint z) := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, π.unitary.inner_right,
    ← map_inv, ← p.slice_ρ, (π.loc v).unitary.inner_right,
    ContinuousLinearMap.adjoint_inner_right]

private lemma fixed_samples (m : ℕ)
    (h : ∀ z ∈ Z, z ∈ π.rep.fixed (levelK n F m))
    (v : Place F) :
    Samples p Z v ((π.loc v).rep.fixed (levelAt n m v)) := by
  intro z hz x g hg
  rw [← equivariant, h z hz _ ((single_mem_levelK v g).mpr hg)]

private theorem fg_samples' [HasNonarchAdmissibility] [HasSphericalLine]
    {m : ℕ} (hm : 0 < m)
    (h : ∀ z ∈ Z, z ∈ π.rep.fixed (levelK n F m))
    (arch : ∀ v : InfinitePlace F, ∃ W, Samples p Z v.toPlace W ∧ W.FG) :
    (Submodule.span ℂ Z).FG := by
  refine fg_samples p Z (fun v => ?_) ?_
  · cases v with
    | finite v =>
      exact ⟨_, fixed_samples p Z m h _, Module.Finite.iff_fg.mp
        ((π.loc v.toPlace).rep.sm_admissible_iff.mp
        (π.loc v.toPlace).sm_admissible _ (isOpen_levelAt n hm.ne' v))⟩
    | infinite v => exact arch v
  · rw [Place.eventually_iff_finite]
    filter_upwards [Place.eventually_iff_finite.mp p.eventually_base,
      Place.eventually_iff_finite.mp (eventually_levelAt (n := n) hm.ne')] with v hv e
    intro z hz x
    have hay := fixed_samples p Z m h v.toPlace z hz x
    rw [e] at hay
    obtain ⟨c, hc⟩ := (π.loc v.toPlace).spherical_line hv hay (p.base_ne_zero _)
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩

end

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

theorem adelic_corner [HasFlath] [HasArchAdmissibility] [HasNonarchAdmissibility]
    [HasSphericalLine]
    (π : HilbDual (MGL n (Adele F))) (C : Subgroup (MGL n (Adele F))) {x : π.rep}
    (hx : x ∈ (π.rep.res C).finitePart)
    {m : ℕ} (hm : 0 < m) (le : levelK n F m ≤ C)
    (fixed : x ∈ π.rep.fixed (levelK n F m))
    (a : MGL n (Adele F)) (comm : ∀ g ∈ levelK n F m, g * a = a * g)
    (mem : ∀ (v : InfinitePlace F), ∀ g ∈ maxK n v.Comp, a⁻¹ * single v.toPlace g * a ∈ C) :
    Corner (π.rep.res C) x := by
  classical
  obtain ⟨p⟩ := HasFlath.data π
  let Z : Set π.rep := {z | ∃ T : Module.End ℂ π.rep,
    (∀ g ∈ C, T (π.rep.ρ g x) = π.rep.ρ g (T x)) ∧ z = π.rep.ρ a (T x)}
  have hf : ∀ z ∈ Z, z ∈ π.rep.fixed (levelK n F m) := by
    rintro _ ⟨T, hT, rfl⟩ g hg
    rw [← π.rep.ρ_mul, comm g hg, π.rep.ρ_mul, ← hT g (le hg), fixed g hg]
  suffices hs : (Submodule.span ℂ Z).FG by
    refine ⟨_, hs.map (π.rep.ρ a⁻¹).toLinearMap, fun T hT => ?_⟩
    exact ⟨_, Submodule.subset_span ⟨T, fun g hg => hT ⟨g, hg⟩, rfl⟩, π.rep.ρ_inv_ρ ..⟩
  refine fg_samples' p Z hm hf (fun v => ?_)
  let j : maxK n v.Comp →* C :=
    { toFun := fun g => ⟨_, mem v _ g.property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g k => Subtype.ext (by simp [mul_assoc]) }
  have hj : Continuous j :=
    (continuous_const.mul ((continuous_single v.toPlace).comp continuous_subtype_val)
      |>.mul continuous_const).subtype_mk _
  obtain ⟨W, hw, lim⟩ := fg_transfer (π.loc v.toPlace).admissible
    ((π.rep.res C).finitePart_mono j hj hx)
  refine ⟨W, ?_, hw⟩
  rintro _ ⟨T, hT, rfl⟩ y
  refine lim ((p.slice y v.toPlace).adjoint.toLinearMap.comp
    ((π.rep.ρ a).toLinearMap.comp T)) (fun g => ?_)
  change (p.slice y v.toPlace).adjoint (π.rep.ρ a (T (π.rep.ρ (j g).val x))) =
    (π.loc v.toPlace).rep.ρ g.val ((p.slice y v.toPlace).adjoint (π.rep.ρ a (T x)))
  have e : a * (j g).val = single v.toPlace g.val * a := by simp [j, mul_assoc]
  rw [hT _ (j g).property, ← π.rep.ρ_mul, e, π.rep.ρ_mul, equivariant]

end OAI.NumberTheory.Langlands.AEB.Hilb
