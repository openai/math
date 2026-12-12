module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.InductionCriterion
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.GenericPencil

/-!
# A finite free chart on a bed
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

open MvPolynomial

abbrev Poly (b : CurveInduction S) := MvPolynomial (Option b.ι) S.E

def delta (b : CurveInduction S) (h : b.Y.A) : b.Y.A := 1 + b.t * h
def Q (b : CurveInduction S) (h : b.Y.A) : b.Y.A := b.t * b.delta h
def shift (b : CurveInduction S) (h : b.Y.A) : b.Poly →ₐ[S.E] b.Y.A :=
  aeval (splice b.ξ (b.Q h))

structure EtaleChart (b : CurveInduction S) (h : b.Y.A) where
  B : BoundaryPair S.E b.ι
  sound :
    letI := (b.shift h).toRingHom.toAlgebra
    SoundAt b.Poly b.Y.A B.poly

private lemma dict {E A ι : Type} [CommRing E] [CommRing A] [Algebra E A]
    (xi : ι → A) (q : A) :
    Polynomial.eval₂RingHom (aeval (R := E) xi).toRingHom q =
      (aeval (splice xi q)).toRingHom.comp
        (optionEquivLeft E ι).symm.toAlgHom.toRingHom := by
  ext <;> simp [splice]
open scoped Polynomial in
lemma has_clip (b : CurveInduction S) : ∃ h, Nonempty (b.EtaleChart h) := by
  let R := MvPolynomial b.ι S.E
  let := (aeval (R := S.E) b.ξ).toRingHom.toAlgebra
  have : IsScalarTower S.E R b.Y.A :=
    .of_algebraMap_eq fun x => ((aeval b.ξ).commutes x).symm
  have := Algebra.FiniteType.of_restrictScalars_finiteType S.E R b.Y.A
  let e := (optionEquivLeft S.E b.ι).symm
  obtain ⟨h,d,hd,hf⟩ := bend R b.t (by
    change RingHom.Etale (R := R[X]) (Polynomial.eval₂RingHom (aeval (R := S.E) b.ξ).toRingHom b.t)
    rw [dict]
    exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e.bijective) b.chart)
  have hz : aeval (splice X (0 : R)) (e d) ≠ 0 := by
    have deq := dict (E := S.E) (X (R := S.E)) (0 : R)
    rw [aeval_X_left] at deq
    have : Polynomial.eval 0 d = aeval (splice X 0) (e d) :=
      DFunLike.congr_fun deq d
    exact this ▸ hd
  let B : BoundaryPair S.E b.ι := ⟨⟨e d, fun eq => hz (by rw [eq,map_zero])⟩, hz⟩
  let := (Polynomial.aeval (R := R) (b.Q h)).toRingHom.toAlgebra
  let := (b.shift h).toRingHom.toAlgebra
  let := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower R[X] b.Poly b.Y.A := .of_algebraMap_eq' (dict _ _)
  change SoundAt R[X] b.Y.A d at hf
  exact ⟨h, ⟨⟨B, SoundAt.advance hf e.surjective⟩⟩⟩

lemma board_map {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {T : Hall} (P : Plain E ι)
    (a : MvPolynomial ι E →+* T.A) (le : E ≤ T.E)
    (comm : ∀ x, a (C x) = Plain.fieldHom T le x) (u : IsUnit (a P.poly)) :
    ∃ f : Hom T P.H, ∀ p, f.ψ (P.alg p) = a p := by
  let l : P.A →+* T.A := IsLocalization.Away.lift _ u
  have e (p) : l (P.alg p) = a p := IsLocalization.Away.lift_eq _ u p
  refine ⟨⟨l, le, fun x => ?_⟩, e⟩
  rw [← P.alg.commutes]
  exact (e _).trans (comm _)

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

def cut : b.Y.A := b.shift h c.B.poly

lemma on_face {R : Type} [CommRing R] (a : b.Y.A →+* R) (z : a b.t = 0) :
    a c.cut = a (aeval b.ξ c.B.face.poly) := by
  have e : a.comp (b.shift h).toRingHom =
      a.comp ((aeval b.ξ).comp (aeval (splice X 0))).toRingHom := by
    ext i
    · simp [shift]
    · cases i <;> simp [shift,splice,Q,z]
  exact DFunLike.congr_fun e c.B.poly

lemma berth (f : MvPolynomial b.ι S.E) (hf : f ≠ 0) :
    ∃ j : Hom S b.Y.H, b.x.comp j = Hom.id S ∧ j.ψ b.t = 0 ∧
      j.ψ (c.cut * aeval b.ξ f) ≠ 0 := by
  obtain ⟨j, hx, hz, h⟩ := b.reach _ (mul_ne_zero c.B.zero_ne hf)
  refine ⟨j, hx, hz, ?_⟩
  rw [map_mul, on_face c _ hz, ← map_mul, ← map_mul]
  exact h

lemma cut_ne : c.cut ≠ 0 := by
  obtain ⟨j,-,-,w⟩ := c.berth 1 one_ne_zero
  exact fun z => w (by rw [z,zero_mul,map_zero])

def port : AffineChart.Away b.Y c.cut := Classical.choice (AffineChart.away c.cut_ne)
abbrev Z := c.port.U

lemma board : ∃ f : Hom c.Z.H c.B.H,
    ∀ p, f.ψ (c.B.alg p) = c.port.loc.ψ (b.shift h p) := by
  apply board_map _ (c.port.loc.ψ.comp (b.shift h).toRingHom) le_rfl _ c.port.inlet.unit
  intro x
  change c.port.loc.ψ (aeval (R := S.E) _ _) = _
  rw [aeval_C]; exact c.port.loc.comm _

def pi : Hom c.Z.H c.B.H := c.board.choose

lemma pi_alg (p) : c.pi.ψ (c.B.alg p) = c.port.loc.ψ (b.shift h p) :=
  c.board.choose_spec p

lemma pi_X (i) :
    c.pi.ψ (c.B.X i) = c.port.loc.ψ (splice b.ξ (b.Q h) i) := by
  rw [Plain.X, pi_alg, shift, aeval_X]

lemma full :
    letI := c.pi.ψ.toAlgebra
    Algebra.Etale c.B.A c.Z.A ∧ Module.Finite c.B.A c.Z.A ∧ Module.Free c.B.A c.Z.A := by
  let := c.pi.ψ.toAlgebra
  let := c.port.loc.ψ.toAlgebra
  let := (b.shift h).toRingHom.toAlgebra
  let := (c.port.loc.ψ.comp (b.shift h).toRingHom).toAlgebra
  have : IsScalarTower b.Poly c.B.A c.Z.A :=
    .of_algebraMap_eq fun p => (c.pi_alg p).symm
  have : IsScalarTower b.Poly b.Y.A c.Z.A := .of_algebraMap_eq fun _ => rfl
  have : IsLocalization (Algebra.algebraMapSubmonoid b.Y.A
      (Submonoid.powers c.B.poly)) c.Z.A := by
    rw [Algebra.algebraMapSubmonoid_powers]
    exact c.port.inlet.away
  have := (Algebra.isPushout_of_isLocalization
    (Submonoid.powers c.B.poly) c.B.A b.Y.A c.Z.A).symm
  exact c.sound.of_pushout c.B.unit

lemma visit (f : MvPolynomial b.ι S.E) (hf : f ≠ 0) :
    ∃ d : S.A, d ≠ 0 ∧
      ∀ (T : Hall) (g : Hom T S), IsUnit (g.ψ d) →
        ∃ (k : Hom T c.Z.H) (j : Hom T c.B.D),
          b.x.comp (c.port.loc.comp k) = g ∧ c.pi.comp k = c.B.base.comp j ∧
          k.ψ (c.port.loc.ψ b.t) = 0 ∧ IsUnit (j.ψ (c.B.face.alg f)) := by
  obtain ⟨s,x,z,ne⟩ := c.berth f hf
  refine ⟨_,ne, fun T g u => ?_⟩
  let a := s.comp g
  change IsUnit (a.ψ _) at u
  rw [map_mul, IsUnit.mul_iff] at u
  have az : a.ψ b.t = 0 := by change g.ψ (s.ψ _) = _; rw [z,map_zero]
  obtain ⟨k,ek⟩ := c.port.factor a u.1
  obtain ⟨j,ej⟩ := board_map c.B.face (a.ψ.comp (aeval b.ξ).toRingHom) a.le
    (fun x => by
      change a.ψ (aeval (R := S.E) _ _) = _
      rw [aeval_C]; exact a.comm _)
    ((c.on_face _ az) ▸ u.1)
  have ek' (r) : k.ψ (c.port.loc.ψ r) = a.ψ r := by
    change (c.port.loc.comp k).ψ r = _
    rw [ek]
  refine ⟨k,j,?_,?_, (ek' _).trans az, (ej f).symm ▸ u.2⟩
  · rw [ek]
    change (b.x.comp s).comp g = g
    rw [x]; rfl
  · apply c.B.ext_hom
    intro i
    change k.ψ (c.pi.ψ _) = j.ψ (c.B.base.ψ _)
    rw [pi_X, ek', c.B.base_X]
    cases i with
    | none =>
      change a.ψ (b.t * _) = j.ψ 0
      rw [map_mul,az,zero_mul,map_zero]
    | some i =>
      change a.ψ (b.ξ i) = j.ψ (c.B.face.alg _)
      rw [ej]
      exact congrArg _ (aeval_X _ _).symm

def subclip (B' : BoundaryPair S.E b.ι) (div : c.B.poly ∣ B'.poly) : b.EtaleChart h where
  B := B'
  sound := fun T _ _ u =>
    c.sound T (isUnit_of_dvd_unit (map_dvd (algebraMap _ T) div) u)

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
