module

public import OAI.NumberTheory.Langlands.ArtinSmooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.ArtinEvaluationModes
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.ScalarExact

/-!
# The evaluation & recovery assertions in equivariance

Supplemental targets for IX bk:eval and its aftermath. A generic form:
* `resolution` gives evaluation iso for a smooth representation
  of the profinite group.
* `finite_negative`, `recover`: finite negative support, recovery
  from virtual multiplicities and character in degree zero.

Apply at any K to the towers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArithCheck

open Langlands

open Langlands.FRep _root_.Representation Langlands.Representation
open scoped _root_.TensorProduct DirectSum

set_option autoImplicit false

variable {k l G : Type} [Field k] [Field l] [Group G] [TopologicalSpace G]
  {I : Type*} {A : I → FRep k G}

/-- Representatives, once each up to isomorphism. -/
structure FullList (A : I → FRep k G) : Prop where
  simple (i : I) : (A i).Simple
  artin (i : I) : (A i).OpenKer
  once (i j : I) : (A i).Iso (A j) → i = j
  cover (X : FRep k G) : X.Simple → X.OpenKer → ∃ i, (A i).Iso X

variable [IsTopologicalGroup G]

variable (k G) in
theorem full_exists : ∃ (I : Type) (A : I → FRep k G), FullList A :=
  ⟨SmoothIrr k G, SmoothIrr.out, {
    simple i := i.2.1
    artin i := i.2.2
    once _ _ e := Subtype.ext (Class.iso_out.mp e)
    cover X h p := ⟨⟨X.cl, X.out_cl.simple.mpr h, X.out_cl.openKer.mpr p⟩, X.out_cl⟩
  }⟩

section
omit [TopologicalSpace G] [IsTopologicalGroup G]

private lemma undo (σ : k ≃+* l) (X : FRep k G) :
    ((X.map σ.toRingHom).map σ.symm.toRingHom).Iso X := by
  refine (X.map_map ..).trans ?_
  rw [show σ.symm.toRingHom.comp σ.toRingHom = RingHom.id k by
    ext; apply σ.symm_apply_apply]
  exact X.map_id

lemma map_simple (σ : k ≃+* l) {X : FRep k G} (h : X.Simple) :
    (X.map σ.toRingHom).Simple := by
  refine (simple_iff_ses _).mpr ⟨by rw [dim_map]; exact h.dim_pos, fun _ _ e => ?_⟩
  simpa only [dim_map] using ((undo σ X).simple.mpr h).ses (e.map σ.symm.toRingHom)

end

theorem FullList.map (h : FullList A) (σ : k ≃+* l) :
    FullList (fun i ↦ (A i).map σ.toRingHom) where
  simple i := map_simple σ (h.simple i)
  artin i := (h.artin i).map _
  once i j e := h.once i j <|
    (undo σ _).symm.trans ((e.map _).trans (undo σ _))
  cover X hs ho := by
    obtain ⟨i, hi⟩ := h.cover _ (map_simple σ.symm hs) (ho.map _)
    exact ⟨i, (hi.map _).trans (undo σ.symm X)⟩

variable [CompactSpace G] [CharZero k]

open Filter Topology in
private lemma semi (X : FRep k G) (h : X.ρ.Smooth) : X.Semisimple := by
  have ker : X.OpenKer := by
    let b := Module.finBasis k X
    have ev : ∀ᶠ g in 𝓝 (1 : G), ∀ i, X.ρ g (b i) = b i :=
      eventually_all.mpr (fun i ↦ h _)
    exact openKer_iff_eventually.mpr (ev.mono fun _ e ↦ b.ext e)
  have := X.ρ.ker.quotient_finite_of_isOpen ker
  let Y : FRep k (G ⧸ X.ρ.ker) := FRep.of (QuotientGroup.lift _ X.ρ le_rfl)
  exact Y.semisimple_of_finite.comp_of_surjective (QuotientGroup.mk'_surjective _)

variable [TotallyDisconnectedSpace G] [IsAlgClosed k]
  {V : Type*} [AddCommGroup V] [Module k V] {M : Representation k G V}

private lemma modes (hA : FullList A) (h : M.Smooth) :
    M.Modes A := by
  refine ⟨M.modesEval_injective A hA.simple (fun i j hij e => hij (hA.once i j e)), ?_⟩
  classical
  change ∀ x, x ∈ LinearMap.range (M.modesEval A)
  refine h.modes.induction (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) ?_
  intro a f x
  obtain ⟨i, ⟨e⟩⟩ := hA.cover _ a.2.1 a.2.2
  obtain ⟨y, rfl⟩ := e.surjective x
  exact ⟨DirectSum.of _ i (y ⊗ₜ[k] (f.comp e.toIntertwiningMap)), modesEval_of ..⟩

/-- IX bk:eval: on a smooth M the direct sum evaluation is an isomorphism of
representations for the ordinary action (specified on generating tensors). -/
theorem resolution [DecidableEq I] (hA : FullList A) (h : M.Smooth) :
    ∃ D : Representation k G (⨁ i, (A i) ⊗[k] (A i).ρ.IntertwiningMap M),
      ∃ e : D.Equiv M, ∀ (i : I) (x : A i) (f : (A i).ρ.IntertwiningMap M),
        e (DirectSum.of _ i (x ⊗ₜ[k] f)) = f x ∧
        ∀ g, D g (DirectSum.of _ i (x ⊗ₜ[k] f)) =
          DirectSum.of _ i ((A i).ρ g x ⊗ₜ[k] f) := by
  let e := LinearEquiv.ofBijective _ (modes hA h)
  have he (i : I) (x : A i) (f : (A i).ρ.IntertwiningMap M) :
      e (DirectSum.of _ i (x ⊗ₜ[k] f)) = f x := modesEval_of ..
  let D : Representation k G _ := e.symm.conjRingEquiv.toMonoidHom.comp M
  have act (g : G) (z) : e (D g z) = M g (e z) :=
    e.apply_symm_apply _
  refine ⟨D, .mk e (fun g => LinearMap.ext (act g)), fun i x f => ⟨he .., fun g => ?_⟩⟩
  exact e.injective (by rw [act, he, he, f.isIntertwining])

variable {V₀ W₀ : Type} [AddCommGroup V₀] [Module k V₀] [FiniteDimensional k V₀]
  [AddCommGroup W₀] [Module k W₀] [FiniteDimensional k W₀]
  {M₀ : Representation k G V₀} {N₀ : Representation k G W₀}
  {W : Type*} [AddCommGroup W] [Module k W] {N : Representation k G W}

/-- Use in particular on admissible M so all multiplicities are meaningful. -/
theorem finite_negative (hA : FullList A) (h : M₀.Smooth) :
    {i | ((A i).multIn M : ℤ) - (A i).multIn M₀ < 0}.Finite :=
  (modes hA h).finite_support.subset (fun _ h' =>
    ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (Int.ofNat_lt.mp (sub_neg.mp h'))))

theorem recover (hA : FullList A)
    (h₀ : M₀.Smooth) (h : M.Smooth) (ha : M.Admissible)
    (p₀ : N₀.Smooth) (p : N.Smooth) (pa : N.Admissible)
    (hc : ∀ g, LinearMap.trace k V₀ (M₀ g) = LinearMap.trace k W₀ (N₀ g))
    (hv : ∀ i, ((A i).multIn M : ℤ) - (A i).multIn M₀ = ((A i).multIn N : ℤ) - (A i).multIn N₀) :
    Nonempty (M.Equiv N) := by
  obtain ⟨e⟩ :=
    ((semi (FRep.of M₀) h₀).iso_iff_char_eq (semi (FRep.of N₀) p₀)).mpr (funext hc)
  refine ((modes hA h).exists_equiv (modes hA p) ?_).nonempty
  intro i
  haveI := (hA.artin i).intertwining_finite ha
  haveI := (hA.artin i).intertwining_finite pa
  specialize hv i
  have hh : (A i).multIn M₀ = (A i).multIn N₀ := (A i).multIn_congr e
  rw [hh] at hv
  exact LinearEquiv.ofFinrankEq _ _ (Int.ofNat_inj.mp (sub_left_inj.mp hv))

end OAI.NumberTheory.Langlands.BlochKato.ArithCheck
