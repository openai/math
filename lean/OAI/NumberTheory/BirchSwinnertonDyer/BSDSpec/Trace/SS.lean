module

public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Characters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Semisimplicity API for Rho
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho

open _root_.Representation Representation
open scoped RepNotation

variable {G H : Type} [Group G] [Group H] {V W : Rho G}

lemma Irred.semisimple (h : V.Irred) : V.Semisimple := by
  unfold Semisimple IsSemisimpleRepresentation
  infer_instance

lemma semisimple_triv (G : Type) [Group G] : (triv G).Semisimple :=
  IsSemisimpleRepresentation.trivial

lemma semisimple_zero (G : Type) [Group G] : (zero G).Semisimple :=
  IsSemisimpleRepresentation.trivial

lemma semisimple_line (χ : G →* ℂ) : (line χ).Semisimple :=
  IsSemisimpleRepresentation.line _

lemma semisimple_of_finite [Finite G] (V : Rho G) : V.Semisimple :=
  IsSemisimpleRepresentation.of_ker inferInstance

lemma semisimple_of_kernel (V : Rho G) [Finite (G ⧸ V.ρ.ker)] : V.Semisimple :=
  IsSemisimpleRepresentation.of_ker (by rw [Subgroup.finiteIndex_iff_finite_quotient]; infer_instance)

lemma Artin.semisimple [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G]
    (h : V.Artin) : V.Semisimple := by
  have := h.finite_quotient
  exact V.semisimple_of_kernel

namespace Semisimple

lemma congr (h : V.Semisimple) (e : V.Iso W) : W.Semisimple :=
  IsSemisimpleRepresentation.congr h (Classical.choice e)

lemma sub (h : V.Semisimple) (P : Subrepresentation V.ρ) : (V.sub P).Semisimple :=
  IsSemisimpleRepresentation.sub h _

lemma of_injective (h : W.Semisimple) (f : V.ρ →ᵣ W.ρ) (hf : Function.Injective f) :
    V.Semisimple :=
  IsSemisimpleRepresentation.of_injective h f hf

lemma of_surjective (h : V.Semisimple) (f : V.ρ →ᵣ W.ρ) (hf : Function.Surjective f) :
    W.Semisimple :=
  IsSemisimpleRepresentation.of_surjective h f hf

lemma quotient (h : V.Semisimple) (P : Subrepresentation V.ρ) : (V.quotient P).Semisimple :=
  h.of_surjective _ (SES.sub P).surj

lemma prod (h : V.Semisimple) (h' : W.Semisimple) : (V.prod W).Semisimple :=
  IsSemisimpleRepresentation.prod h h'

lemma dual (h : V.Semisimple) : V.dual.Semisimple :=
  IsSemisimpleRepresentation.dual h

lemma twist (h : V.Semisimple) (χ : G →* ℂ) : (V.twist χ).Semisimple :=
  IsSemisimpleRepresentation.twist h χ

lemma pull (h : V.Semisimple) (π : H →* G) (hπ : π.range.FiniteIndex) :
    (V.pull π).Semisimple :=
  IsSemisimpleRepresentation.pull h π hπ

lemma restrict (h : V.Semisimple) (S : Subgroup G) [S.FiniteIndex] :
    (V.pull S.subtype).Semisimple :=
  IsSemisimpleRepresentation.restrict h S

lemma normal (h : V.Semisimple) (S : Subgroup G) [S.Normal] :
    (V.pull S.subtype).Semisimple :=
  IsSemisimpleRepresentation.normal S h

lemma tprod_left (h : V.Semisimple) (W : Rho G) [Finite (G ⧸ W.ρ.ker)] :
    (W.tprod V).Semisimple :=
  IsSemisimpleRepresentation.tprod h (by rw [Subgroup.finiteIndex_iff_finite_quotient]; infer_instance)

lemma tprod_right (h : V.Semisimple) (W : Rho G) [Finite (G ⧸ W.ρ.ker)] :
    (V.tprod W).Semisimple :=
  (h.tprod_left W).congr (W.tprod_comm V)

lemma iso_of_char_eq (h : V.Semisimple) (h' : W.Semisimple) (he : V.char = W.char) :
    V.Iso W :=
  IsSemisimpleRepresentation.equiv_of_character_eq h h' he

end Semisimple

lemma semisimple_pull_iff (V : Rho G) (π : H →* G) (hπ : π.range.FiniteIndex) :
    (V.pull π).Semisimple ↔ V.Semisimple :=
  ⟨IsSemisimpleRepresentation.of_pull π hπ, (.pull · π hπ)⟩

lemma semisimple_restrict_iff (V : Rho G) (S : Subgroup G) [S.FiniteIndex] :
    (V.pull S.subtype).Semisimple ↔ V.Semisimple :=
  ⟨IsSemisimpleRepresentation.of_restrict S, (.restrict · S)⟩

lemma Iso.semisimple_iff (e : V.Iso W) : V.Semisimple ↔ W.Semisimple :=
  ⟨(.congr · e), (.congr · e.symm)⟩

variable (V)

lemma ss_spec : V.ss.Semisimple ∧ V.ss.char = V.char ∧ V.ρ.ker ≤ V.ss.ρ.ker := by
  obtain ⟨W, hw, h, -⟩ := V.exists_maximal
  exact Classical.epsilon_spec
    (show ∃ X : Rho G, X.Semisimple ∧ X.char = V.char ∧ V.ρ.ker ≤ X.ρ.ker
     from ⟨W, h, hw.char, hw.ker⟩)

@[simp] lemma semisimple_ss : V.ss.Semisimple := V.ss_spec.1

lemma char_ss_fun : V.ss.char = V.char := V.ss_spec.2.1

@[simp] lemma char_ss (g : G) : V.ss.char g = V.char g := congrFun V.char_ss_fun g

lemma ker_le_ss : V.ρ.ker ≤ V.ss.ρ.ker := V.ss_spec.2.2

@[simp] lemma roots_ss (g : G) : V.ss.roots g = V.roots g :=
  congrFun (roots_eq_of_char V.char_ss_fun) g

@[simp] lemma dim_ss : V.ss.dim = V.dim := dim_eq_of_char V.char_ss_fun

variable {V}

lemma iso_ss_of_char_eq (h : W.Semisimple) (he : W.char = V.char) : W.Iso V.ss :=
  h.iso_of_char_eq V.semisimple_ss (he.trans V.char_ss_fun.symm)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.rhoGoal : RhoGoal :=
  fun V => ⟨V.semisimple_ss, V.char_ss_fun, V.ker_le_ss, fun _ => iso_ss_of_char_eq⟩

lemma Semisimple.iso_ss (h : V.Semisimple) : V.Iso V.ss := iso_ss_of_char_eq h rfl

lemma iso_ss (he : V.char = W.char) : V.ss.Iso W.ss :=
  iso_ss_of_char_eq V.semisimple_ss (V.char_ss_fun.trans he)

lemma Iso.ss (e : V.Iso W) : V.ss.Iso W.ss := iso_ss e.char_eq

variable (V W)

lemma ss_prod : (V.prod W).ss.Iso (V.ss.prod W.ss) :=
  (iso_ss_of_char_eq (V.semisimple_ss.prod W.semisimple_ss) (by ext; simp)).symm

lemma ss_twist (χ : G →* ℂ) : (V.twist χ).ss.Iso (V.ss.twist χ) :=
  (iso_ss_of_char_eq (V.semisimple_ss.twist χ) (by ext; simp)).symm

lemma ss_dual : V.dual.ss.Iso V.ss.dual :=
  (iso_ss_of_char_eq V.semisimple_ss.dual (by ext; simp)).symm

lemma ss_pull (π : H →* G) (hπ : π.range.FiniteIndex) : (V.pull π).ss.Iso (V.ss.pull π) :=
  (iso_ss_of_char_eq (V.semisimple_ss.pull π hπ) (by ext; simp)).symm

lemma better_ss : Better V V.ss := by
  obtain ⟨U, hu, h, -⟩ := V.exists_maximal
  have e := iso_ss_of_char_eq h hu.char
  exact ⟨V.char_ss_fun, V.ker_le_ss,
    fun X => (hu.left X).trans_eq (e.homDim_eq (.refl _)),
    fun X => (hu.right X).trans_eq ((Iso.refl _).homDim_eq e)⟩

lemma homDim_le_ss : V.homDim W ≤ V.ss.homDim W.ss :=
  (V.better_ss.left _).trans (W.better_ss.right _)

lemma invDim_le_ss : V.invDim ≤ V.ss.invDim := by
  rw [← homDim_triv, ← homDim_triv]; exact V.better_ss.right _

lemma semisimple_iff : V.Semisimple ↔ V.homDim V = V.ss.homDim V.ss := by
  refine ⟨fun h => h.iso_ss.homDim_eq h.iso_ss, fun e => ?_⟩
  obtain ⟨U, hu, h, hmax⟩ := V.exists_maximal
  have g := iso_ss_of_char_eq h hu.char
  exact hmax (((g.homDim_eq g).trans e.symm).le)

lemma homDim_self_pos : 0 < V.homDim V ↔ Nontrivial V := by
  unfold homDim
  rw [Module.finrank_pos_iff]
  cases subsingleton_or_nontrivial V
  · have : Subsingleton (V.ρ →ᵣ V.ρ) :=
      ⟨fun _ _ => DFunLike.ext _ _ fun _ => Subsingleton.elim ..⟩
    simp [not_nontrivial_iff_subsingleton.mpr]
  · refine iff_of_true ?_ inferInstance
    refine ⟨1, 0, fun e => ?_⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact hx (DFunLike.congr_fun e x)

variable {V W}

lemma Irred.homDim_self (h : V.Irred) : V.homDim V = 1 :=
  IsIrreducible.finrank_intertwiningMap_self _

open Classical in
lemma Irred.homDim (h : V.Irred) (h' : W.Irred) :
    V.homDim W = if V.Iso W then 1 else 0 := by
  split_ifs with e
  · exact (e.homDim_eq (.refl _)).trans h'.homDim_self
  · have : IsEmpty (V.ρ ≃ᵣ W.ρ) := not_nonempty_iff.mp e
    exact Module.finrank_zero_of_subsingleton

lemma Irred.pos_dim (h : V.Irred) : 0 < V.dim :=
  Module.finrank_pos_iff.mpr ((V.homDim_self_pos).mp (by rw [h.homDim_self]; decide))

/-- The right side uses End of the *semisimplification*: End of V
could miss nonsplit extensions. For a proper nonzero subrepresentation,
splitting off that subrepresentation would already produce at least two
endomorphism dimensions, hence likewise after semisimplification. -/
lemma irred_iff (V : Rho G) : V.Irred ↔ V.ss.homDim V.ss = 1 := by
  refine ⟨fun h => ((semisimple_iff _).mp h.semisimple).symm.trans h.homDim_self, fun h => ?_⟩
  have : Nontrivial V := Module.finrank_pos_iff.mp <| show 0 < V.dim by
    rw [← dim_ss]; exact Module.finrank_pos_iff.mpr (V.ss.homDim_self_pos.mp (by omega))
  refine (isSimpleOrder_iff _).mpr ⟨⟨⊥, ⊤, fun e =>
    (bot_ne_top (α := Submodule ℂ V)) (congrArg Subrepresentation.toSubmodule e)⟩,
    fun P => ?_⟩
  by_contra! hp
  let A := V.sub P
  let B := V.quotient P
  have hA : 0 < A.homDim A :=
    A.homDim_self_pos.mpr (Submodule.nontrivial_iff_ne_bot.mpr
      (fun e => hp.1 (Subrepresentation.toSubmodule_injective e)))
  have hB : 0 < B.homDim B :=
    B.homDim_self_pos.mpr (Submodule.Quotient.nontrivial_iff.mpr
      (fun e => hp.2 (Subrepresentation.toSubmodule_injective e)))
  have e : (A.prod B).ss.Iso V.ss := iso_ss (SES.sub P).better.char
  have he := homDim_le_ss (A.prod B) (A.prod B)
  rw [e.homDim_eq e, h, homDim_prod_left, homDim_prod_right, homDim_prod_right] at he
  omega

lemma irred_ss (V : Rho G) : V.ss.Irred ↔ V.Irred := by
  rw [irred_iff V.ss, irred_iff V,
    ← (V.ss.semisimple_iff.mp V.semisimple_ss)]

lemma Iso.irred_iff (e : V.Iso W) : V.Irred ↔ W.Irred := by
  rw [Rho.irred_iff V, Rho.irred_iff W, e.ss.homDim_eq e.ss]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
