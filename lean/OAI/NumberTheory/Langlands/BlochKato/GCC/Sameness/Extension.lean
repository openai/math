module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Action
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Operators
import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Lift
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Extending an irreducible type to its stabilizer

Use Tate and the normal, equivariant retraction tab. The action itself
lifts to the group of isometries of the given space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

open Operators

/-- The character criterion for unitary isometric equivalence. -/
def IsometryRule (H : Type) [Group H] [TopologicalSpace H] : Prop :=
  ∀ X Y : URep H, (∀ h, X.char h = Y.char h) →
    ∃ e : X.Space ≃ₗᵢ[ℂ] Y.Space, ∀ h v, e (X.act h v) = Y.act h (e v)

lemma type_nontrivial {H : Type} [Group H] [TopologicalSpace H] (x : UDual H) :
    Nontrivial x.Space := x.simple.nontrivial

lemma centralizer {H : Type} [Group H] [TopologicalSpace H] (x : UDual H)
    (a : x.Space ≃ₗᵢ[ℂ] x.Space)
    (comm : ∀ h, a * x.isom h = x.isom h * a) : a ∈ Set.range (scalar x.Space) := by
  have := type_nontrivial x
  obtain ⟨z, hz⟩ := x.simple.exists_smul_of_commutes a.toLinearEquiv.toLinearMap
    (fun h => LinearMap.ext (by have := DFunLike.congr_fun (comm h); exact this))
  exact in_scalar a z (DFunLike.congr_fun hz)

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    {G : Roof Γ}

private lemma across (t : Tate Γ) (R : G.TabRetraction)
    (U : Subgroup Γ) (hu : IsOpen (U : Set Γ))
    {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (ρ : G.ker →* A) (cont : Continuous ρ)
    (inter : ∀ g : G.tab U, ∃ a, ∀ x, a * ρ x = ρ (ad (g:G) x) * a)
    (s : Circle →* A) (cs : Continuous s) (inj : Function.Injective s)
    (hs : ∀ z a, s z * a = a * s z)
    (hz : ∀ a, (∀ x, a * ρ x = ρ x * a) → a ∈ Set.range s) :
    ∃ M : G.tab U →ₜ* A, ∀ x, M (kernelIn G U x) = ρ x := by
  let p := G.π.comp (G.tab U).subtype
  let π : G.tab U →* U := (G.sub U hu).π
  have cp : Continuous π := (G.sub U hu).continuous
  let : CompactSpace (G.tab U) := (G.sub U hu).compact
  let N := R.U.comap p
  have := R.normal
  have : N.Normal := by unfold N; infer_instance
  have no : IsOpen (N : Set (G.tab U)) :=
    R.isOpen.preimage (G.continuous.comp continuous_subtype_val)
  have ken : π.ker ≤ N := by
    intro g hg
    change p g ∈ R.U
    rw [show p g = 1 from congrArg (fun x : U => x.val) (show π g = 1 from hg)]
    exact R.U.one_mem
  let j : N →* G.tab R.U :=
    ((G.tab U).subtype.comp N.subtype).codRestrict (G.tab R.U) (fun g => g.property)
  let m := ρ.comp (R.f.comp j)
  have cm : Continuous m := by
    have cj : Continuous j :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact cont.comp (R.cont.comp cj)
  have compat (g : G.tab U) : ∃ a, Lift.Compat m g a := by
    obtain ⟨a, h⟩ := inter g
    refine ⟨a, fun x y e => ?_⟩
    change a * ρ (R.f (j x)) = ρ (R.f (j y)) * a
    have k := R.eqvt g (j x) (j y) (congrArg (fun v : G.tab U => v.val) e)
    have eq : ad (g:G) (R.f (j x)) = R.f (j y) :=
      Subtype.ext (by rw [coe_ad, k, mul_inv_cancel_right])
    rw [h, eq]
  have vert (x : G.ker) : π (kernelIn G U x) = 1 := Subtype.ext x.property
  let l (x : G.ker) : N := ⟨_, ken (show kernelIn G U x ∈ π.ker from vert x)⟩
  have ext x : m (l x) = ρ x := congrArg ρ (R.ret _ _ rfl)
  have schur a (h : ∀ x, a * m x = m x * a) : a ∈ Set.range s :=
    hz a (fun x => by rw [← ext, h])
  obtain ⟨M, cM, hM⟩ := Lift.extend t U hu π cp (G.sub U hu).surjective
    N no ken m cm compat s cs inj hs schur
  exact ⟨⟨M, cM⟩, fun x => (hM (l x) (vert x)).trans (ext x)⟩

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
    [IsLie G.ker]

lemma extension (t : Tate Γ) (rule : IsometryRule G.ker) (x : UDual G.ker) :
    ∃ M : G.tab (stabilizer x) →ₜ* (x.Space ≃ₗᵢ[ℂ] x.Space),
      ∀ h, M (kernelIn G _ h) = x.isom h := by
  have := type_nontrivial x
  obtain ⟨R⟩ := G.retraction
  have cont : Continuous x.isom := Operators.continuous_iff.mpr x.urep.continuous_act
  refine across t R _ (open_stabilizer x) x.isom cont ?_ (scalar x.Space) scalar_cont
    scalar_inj scalar_central (centralizer x)
  intro g
  have stable := (mem_stabilizer x g).mp g.property
  let a := ad (g:G)
  obtain ⟨e, he⟩ := rule x.urep (pull x.urep ⟨a.toMonoidHom, a.continuous⟩)
    (fun h => ((act_eq _ _ _).mp stable h).symm)
  exact ⟨e, fun h => LinearIsometryEquiv.ext (he h)⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
