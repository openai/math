module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Construction
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Chart
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Dimension
import OAI.NumberTheory.Transcendence.Shared.Smooth

/-!
# Connectedness test
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ}

open scoped TensorProduct
open Analytic _root_.AlgebraicGeometry Set

variable {ι : Type} [Finite ι]
variable {A : Type} [CommRing A] [Algebra E A]

lemma Charted.dim {z : ι → A} (h : Charted E z) (p : Sol (algebraMap E ℂ) A) :
    HasDim p (Nat.card ι) := by
  let := Fintype.ofFinite ι
  apply (h.iso p).hasDim_iff.mpr
  simpa [Nat.card_eq_fintype_card] using pureDim_model (ι → ℂ) (p ∘ z)

lemma Charted.dense {z : ι → A} (h : Charted E z) (i : ι) :
    Dense {p : Sol (algebraMap E ℂ) A | p (z i) ≠ 0} :=
  dense_compl_singleton (0 : ℂ) |>.preimage <| (isOpenMap_eval i).comp
    (HolIsoAt.isLocalHomeomorph h.iso).isOpenMap

lemma into_hall (H : Hall) {X : Type} [Var X] {f : X → H.Pt}
    (m : ∀ a, Morph (fun x => f x a)) : Morph f := by
  obtain ⟨s,e⟩ := Algebra.FiniteType.out (R := H.E) (A := H.A)
  have i := hall_coord_imm H (Subtype.val : ↥(s : Set H.A) → _) (by rwa [Subtype.range_coe])
  exact i.imm.morph_comp_iff.mp (morph_pi_iff.mpr fun _ => m _)

-- As in Jacobi.Hall.
private abbrev cart [Algebra.Smooth E A] := SFT.affCart E ℂ A

private abbrev rawVar [Algebra.Smooth E A] : Var (Sol (algebraMap E ℂ) A) where
  model := SFT.aff ℂ (ℂ ⊗[E] A)
  model_reduced := by
    have := isReduced_of_smooth ℂ (ℂ ⊗[E] A)
    exact inferInstanceAs (IsReduced (Sp (ℂ ⊗[E] A)))
  points := (Sol.ptEquiv _ _).trans cart.ratEquiv.symm
  hol_points _ := (holAt_ratEquiv_symm _ _).comp (Sol.regAt_ptEquiv _)
  hol_points_symm _ := (Sol.regAt_ptEquiv_symm _).comp (holAt_ratEquiv _ _)

attribute [local instance] rawVar in
private lemma rawEval [Algebra.Smooth E A] (a : A) :
    Morph (fun p : Sol (algebraMap E ℂ) A => p a) := by
  let c := cart (E := E) (A := A)
  refine (morph_valΓ (Sp.adj c.hom a)).congr fun p => ?_
  have pc : c.hom.pt (points (Sol (algebraMap E ℂ) A) p).val = p.pt :=
    congrArg Subtype.val (c.ratEquiv.apply_symm_apply _)
  rw [valΓ,Scheme.pt.evalΓ_adj,pc,Sol.toRingHom_pt]
  rfl

lemma Charted.connect {Y : Type} [Var Y] [Smooth (model Y).π] [ConnectedSpace Y]
    {z : ι → A} (h : Charted E z) (i : ι) (a : Sol (algebraMap E ℂ) A)
    (hy : ∀ y : Y, HasDim y (Nat.card ι)) (f : Sol (algebraMap E ℂ) A → Y)
    (m : ∀ (X : Type) [Var X] (p : X → Sol (algebraMap E ℂ) A),
      (∀ r, Morph (fun x => p x r)) → Morph (f ∘ p))
    (inj : InjOn f {p | p (z i) ≠ 0}) : ConnectedSpace (Sol (algebraMap E ℂ) A) := by
  have := h.smooth
  have : Nonempty (Sol (algebraMap E ℂ) A) := ⟨a⟩
  let : Var (Sol (algebraMap E ℂ) A) := rawVar
  exact (full_zi h.dim hy (m _ id rawEval)
    (zc_singleton.compl.preimage (rawEval _)) (h.dense i) inj).connectedSpace

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
