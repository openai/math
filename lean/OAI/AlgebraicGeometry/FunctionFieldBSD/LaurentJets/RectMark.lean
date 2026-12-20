module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Basis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MatchLocal
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Mer
public import OAI.NumberTheory.Transcendence.Deep.Et.LocRegular

/-!
# Rectangular systems of parameters at a mark

Using monomial bases on finite thickenings from the flag library.
Both ordinary and strict local rings; also density of the ordinary one
modulo any axis power.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}


open Jet IsLocalRing _root_.AlgebraicGeometry.Scheme

abbrev pointAlg (p : P.D n) : Algebra k ((P.D n).Os p) :=
  ((P.baseD n).spStalk p).toAlgebra

abbrev strictAlg (p : (P.D n).GeomPt) : Algebra k p.O :=
  (p.r0.comp (P.baseD n).spR0).toAlgebra

private abbrev xRaw (n : ℕ) := (P.ι n).rawMap P.F.x

section
omit [IsAlgClosed k]

private lemma point_boxBasis (hn : 0 < n) (s : Mark d) (m : ℕ) :
    let p := P.pointD hn s
    letI := P.pointAlg p
    BoxBasis k n m (P.xRaw n p) (P.F.axisD s.1 n p) := by
  rcases m.eq_zero_or_pos with rfl|hm
  · let := P.pointAlg (P.pointD hn s)
    exact BoxBasis.zero
  rw [← P.κι_pointK hn hm]
  let y := P.pointK hn hm s
  let f := P.κι s.1 n m
  let := P.pointAlg (f y)
  let := P.algebraK y
  let φ : (P.D n).Os (f y) →ₐ[k] (P.K s.1 n m).Os y :=
    ⟨f.mapOs y, fun a ↦ (f.comp_spStalk (P.baseD n) y a).symm⟩
  have : IsLocalHom φ := ⟨fun a ↦ IsUnit.of_map (f.mapOs y) a⟩
  refine BoxBasis.of_quot φ ((P.F.hypK s.1 n m).mapOs_zero_iff y)
    (P.monomialBasis y) (fun i ↦ ?_)
  rw [P.monomialBasis_apply, xK, inc, Hom.comp_rawMap]
  rfl

private lemma xRaw_nil (p : P.D n) : P.xRaw n p ^ n = 0 := by
  rw [← Pi.pow_apply, xRaw, ← map_pow, (P.F.hypD n).eq_zero]
  rfl

private lemma point_rectBases (hn : 0 < n) (s : Mark d) :
    let p := P.pointD hn s
    letI := P.pointAlg p
    RectBases k n (P.xRaw n p) (P.F.axisD s.1 n p) :=
  letI := P.pointAlg (P.pointD hn s)
  BoxBasis.rectBases (P.point_boxBasis hn s) (P.xRaw_nil _)

lemma σD_baseD (hn : 0 < n) (s : Mark d) :
    P.split.σD hn s ≫ P.baseD n = 𝟙 _ := by
  rw [baseD, ← Category.assoc, P.split.σD_ι, P.split.σ_comp]

end

lemma ptD_center (hn : 0 < n) (s : Mark d) : (P.ptD hn s).center = P.pointD hn s :=
  congrArg (P.split.σD hn s) (Subsingleton.elim _ _)

lemma ptD_val (hn : 0 < n) (s : Mark d) (a : k) :
    let p := P.ptD hn s
    p.val (p.r0 ((P.baseD n).spR0 a)) = a := by
  intro p
  have h : (P.baseD n).pt p.pt = Sp.pt (RingHom.id k) :=
    pt.ext ((P.σD_baseD hn s).trans Sp.map_id.symm)
  rw [Hom.spR0_apply, eval_rawR0_locPoint, ← pt.eval_map, p.val_locPoint,
    Hom.eval_spCoord, h]
  exact DFunLike.congr_fun (Sp.toRingHom_pt (RingHom.id k)) a

private lemma dense_residue (hn : 0 < n) (s : Mark d) :
    let p := P.ptD hn s
    ∀ b : p.O, ∃ a, b - p.ofOs a ∈ (maximalIdeal _).map p.ofOs := by
  intro p b
  let c : k := p.val b
  have e := P.ptD_val hn s c
  dsimp only at e
  rw [Hom.spR0_apply, eval_rawR0] at e
  rw [p.map_maximalIdeal]
  refine ⟨(P.baseD n).spStalk _ c, fun hu ↦ ?_⟩
  apply (hu.map p.val).ne_zero
  rw [map_sub, sub_eq_zero]
  exact e.symm

/-- Density mod powers of the marked parameter. -/
lemma strict_dense (hn : 0 < n) (s : Mark d) (m : ℕ) :
    let p := P.ptD hn s
    ∀ b : p.O, ∃ a, p.r0 (P.axisR0 s.1 n) ^ m ∣ b - p.ofOs a := by
  have h := P.point_boxBasis hn s m
  rw [← P.ptD_center] at h
  intro p b
  let := P.pointAlg p.center
  rw [axisR0, eval_rawR0]
  exact BoxBasis.dense h p.ofOs (P.dense_residue hn s) b

private lemma ofOs_dvd {X : Scheme.{0}} (p : X.GeomPt) (a b : X.Os p.center)
    (h : p.ofOs a ∣ p.ofOs b) : a ∣ b := by
  let := p.ofOs.toAlgebra
  have : Module.FaithfullyFlat (X.Os p.center) p.O := p.faithfullyFlat_ofOs
  rw [← Ideal.mem_span_singleton,
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := p.O) (Ideal.span {a}),
      Ideal.map_span, Set.image_singleton, Ideal.mem_comap, Ideal.mem_span_singleton]
  exact h

lemma strict_rectBases (hn : 0 < n) (s : Mark d) :
    let p := P.ptD hn s
    letI := P.strictAlg p
    RectBases k n (p.r0 (P.xR0 n)) (p.r0 (P.axisR0 s.1 n)) := by
  have h := P.point_rectBases hn s
  rw [← P.ptD_center] at h
  intro p
  let := P.pointAlg p.center
  let := P.strictAlg p
  let φ : (P.D n).Os p.center →ₐ[k] p.O :=
    ⟨p.ofOs, fun a ↦ (eval_rawR0 p ((P.baseD n).spCoord a)).symm⟩
  rw [xR0, axisR0, eval_rawR0, eval_rawR0]
  refine RectBases.transfer h φ (ofOs_dvd p) (fun b m ↦ ?_)
  have hd := P.strict_dense hn s m b
  rw [axisR0, eval_rawR0] at hd
  exact hd

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
