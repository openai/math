module
public import Mathlib.LinearAlgebra.FreeModule.PID
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.Basis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FiberBC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Basic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-! # Line sections in acyclic flat families -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.S

variable {R A : Type} [CommRing R] [CommRing A] {σ : R →+* A}
  {X Y : Scheme.{0}} {p : X ⟶ Sp R} {q : Y ⟶ Sp A} {L : X.Line} {M : Y.Line}
  {f : Y ⟶ X}

/-- Pull on sections. -/
def res (w : f ≫ p = q ≫ Sp.map σ) (e : f.lineMap L = M) :
    S p L →ₛₗ[σ] S q M :=
  (f.map𝒪.mapLineOfEq e).sectionsOverSpec w

lemma raw_res (w : f ≫ p = q ≫ Sp.map σ) (e : f.lineMap L = M) (s : S p L) :
    raw (res w e s) = f.rawMap (raw s) := rfl

variable [IsNoetherianRing R] [IsProper p]

lemma finite_sections (p : X ⟶ Sp R) (L : X.Line) [IsProper p] :
    Module.Finite R (S p L) := L.fp.finite_sections p

variable [Flat p]

private lemma bc (ac : L.toMod.Acyclic) :
    Module.Projective R (S p L) ∧ L.toMod.CommutesBC p 0 := by
  have := p.noetherian_dom
  let := L.toMod.scalar p.spSections
  have flat := L.vb.flatOver p
  obtain ⟨pr,comm⟩ := (ac.fiberDim L.qc flat zero_lt_one).of_one L.fp flat
  exact ⟨Module.Projective.of_equiv (L.toMod.hZeroLinear p.spSections).symm, comm⟩

lemma projective (p : X ⟶ Sp R) [IsProper p] [Flat p] (ac : L.toMod.Acyclic) :
    Module.Projective R (S p L) := (bc ac).1

lemma bc_res (ac : L.toMod.Acyclic) (pb : IsPullback f q p (Sp.map σ))
    (e : f.lineMap L = M) :
    IsBC σ (res pb.w e) :=
  (bc ac).2.sections pb (f.map𝒪.isBC_mapLineOfEq e)

lemma acyclic_res (ac : L.toMod.Acyclic) (pb : IsPullback f q p (Sp.map σ))
    (e : f.lineMap L = M) : M.toMod.Acyclic := by
  have := p.noetherian_dom
  exact (f.map𝒪.isBC_mapLineOfEq e).acyclic pb L.qc (L.vb.flatOver p) ac

lemma acyclic_of_res [IsNoetherianRing A]
    (surj : Function.Surjective σ) (jac : RingHom.ker σ ≤ Ideal.jacobson ⊥)
    (pb : IsPullback f q p (Sp.map σ)) (e : f.lineMap L = M)
    (ac : M.toMod.Acyclic) : L.toMod.Acyclic := by
  subst M
  have : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) pb inferInstance
  have : Flat q := MorphismProperty.of_isPullback (P := @Flat) pb inferInstance
  intro n hn
  have flat := L.vb.flatOver p
  suffices h : L.toMod.FiberDim p n 0 from h.vanish L.fp flat
  refine ModSh.FiberDim.of_closed L.fp flat ?_
  intro k _ r max
  let r' := σ.liftOfSurjective surj
    ⟨r,jac.trans (sInf_le ⟨bot_le,max⟩)⟩
  have er : Sp.map r' ≫ Sp.map σ = Sp.map r := by
    rw [← Sp.map_comp, RingHom.liftOfSurjective_comp]
  let j := pullback.fst p (Sp.map r)
  let b := pullback.snd p (Sp.map r)
  have w : IsPullback j b p (Sp.map r' ≫ Sp.map σ) := by
    rw [er]; exact IsPullback.of_hasPullback ..
  let g := pb.lift j (b ≫ Sp.map r') (by rw [w.w, Category.assoc])
  have gf : g ≫ f = j := pb.lift_fst ..
  have sq := IsPullback.of_right (h₁₁ := g) (by rw [gf]; exact w) (pb.lift_snd ..) pb
  refine ((ModSh.pbLine j L).h_eq b n).trans (ModSh.h_eq_zero _ ?_)
  exact acyclic_res ac sq (M := j.lineMap L) (by
    rw [← gf, Scheme.Hom.comp_lineMap]; rfl) _ hn

variable {ι : Type}

/-- The indicated sections form a basis, with acyclicity. -/
def Based {p : X ⟶ Sp R} {L : X.Line} (v : ι → S p L) : Prop :=
  L.toMod.Acyclic ∧ ∃ b : Module.Basis ι R (S p L), ∀ i, b i = v i

lemma Based.pull (pb : IsPullback f q p (Sp.map σ)) (e : f.lineMap L = M)
    {v : ι → S p L} (h : Based v) : Based (fun i => res pb.w e (v i)) := by
  obtain ⟨ac,b,eq⟩ := h
  have bc := bc_res ac pb e
  exact ⟨acyclic_res ac pb e, bc.basis b,
    fun i => by rw [bc.basis_apply, eq]⟩

lemma Based.of_pull [IsLocalRing R] [Nontrivial A] [IsNoetherianRing A] [Finite ι]
    (surj : Function.Surjective σ)
    (pb : IsPullback f q p (Sp.map σ)) (e : f.lineMap L = M)
    {v : ι → S p L} (h : Based (fun i => res pb.w e (v i))) :
    Based v := by
  have jac : RingHom.ker σ ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top σ)
  obtain ⟨ac,b,eq⟩ := h
  have a := acyclic_of_res surj jac pb e ac
  have := finite_sections p L
  have := projective p a
  have : Module.Free R (S p L) := Module.free_of_flat_of_isLocalRing
  exact ⟨a, (bc_res a pb e).basis_lift surj jac b v (fun i => (eq i).symm)⟩

lemma exists_based [IsDomain R] [IsPrincipalIdealRing R] (ac : L.toMod.Acyclic) :
    ∃ (n : ℕ) (v : Fin n → S p L), Based v := by
  have := finite_sections p L
  have := projective p ac
  have : Module.Free R (S p L) := by infer_instance
  let b := Module.finBasis R (S p L)
  exact ⟨_, b, ac, b, fun _ => rfl⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.S
