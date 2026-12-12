module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Polar
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Shear
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumSymplectic

/-!
# Differences of polarized shears at the same h
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp PositiveForms Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev AbelianType (h : Hodge (gl n)) :=
  h.Real ∧ WeilSquare (-1) h.J ∧ ∀ s, (h.rep s).val = OAI.NumberTheory.Transcendence.MixedTate.Jets.hMatrix h.J s

/-- Rational symplectic form. -/
structure ShearCalibration (J ψ : Matrix n n ℂ) : Prop where
  rat : IsRationalPoint ℚ ψ
  skew : ψᵀ = -ψ
  paired : Paired ψ J

structure PositivePairing (h : Hodge (gl n)) (ψ : Matrix n n ℂ) : Prop where
  violin : AbelianType h
  bow : ShearCalibration h.J ψ
  pos : (-(ψ * h.J)).PosDef

variable {h : Hodge (gl n)} {J ψ β : Matrix n n ℂ}

@[implicit_reducible] def PositivePairing.shear (a : PositivePairing h ψ) (hne : Nonempty n)
    (v : n → ℂ) (vr : IsRationalPoint ℝ v) (c : ℂ) : Shear where
  V := n
  nonempty := hne
  ψ := ψ
  rat := a.bow.rat
  skew := a.bow.skew
  h := h
  real := a.violin.1
  types := a.violin.2.2
  sim s := by
    rw [a.violin.2.2]
    have sq : h.J * h.J = -1 := by simpa [sign] using a.violin.2.1.sq
    apply OAI.NumberTheory.Transcendence.MixedTate.Jets.HMatrix.adjoint sq
    conv_rhs => rw [← a.bow.paired,mul_assoc,sq,mul_neg_one,neg_neg]
  positive := a.pos
  v := v
  vr := vr
  c := c

omit [DecidableEq n] in
lemma ShearCalibration.add (b : ShearCalibration J ψ) (d : ShearCalibration J β) : ShearCalibration J (ψ + β) where
  rat σ r := by rw [twist_add,b.rat σ r,d.rat σ r]
  skew := by rw [transpose_add,b.skew,d.skew,neg_add]
  paired := by rw [Paired,mul_add,add_mul,b.paired,d.paired]

omit [DecidableEq n] in
lemma ShearCalibration.nsmul (b : ShearCalibration J ψ) (k : ℕ) : ShearCalibration J ((k:ℂ) • ψ) where
  rat σ r := by rw [twist_smul,twist_complex,map_natCast,b.rat σ r]
  skew := by rw [transpose_smul,b.skew,smul_neg]
  paired := by rw [Paired,mul_smul_comm,smul_mul_assoc,b.paired]

lemma ShearCalibration.herm (b : ShearCalibration J ψ) (c : WeilSquare (-1) J) : (-(ψ * J)).IsHermitian :=
  ((c.herm_iff (b.rat cc (.rat _)) b.paired).mpr (by simpa [sign] using b.skew)).neg

lemma ShearCalibration.diff (b : ShearCalibration h.J β) (a : PositivePairing h ψ) :
    ∃ ψ₁ ψ₂, PositivePairing h ψ₁ ∧ PositivePairing h ψ₂ ∧ ψ₁ - ψ₂ = β := by
  let J := h.J
  have lim : Tendsto (fun k : ℕ => -(ψ*J) + (k:ℝ)⁻¹ • (-(β*J))) atTop (𝓝 (-(ψ*J))) := by
    simpa using (tendsto_const_nhds (x := -(ψ*J))).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul_const (-(β*J)))
  obtain ⟨k,p,pk⟩ := ((lim.eventually (open_pos a.pos)).and (eventually_gt_atTop 0)).exists
  have pr : 0 < (k:ℝ) := by positivity
  refine ⟨_,_, ⟨a.violin,(a.bow.nsmul k).add b,?_⟩,
    ⟨a.violin,a.bow.nsmul k,?_⟩,add_sub_cancel_left ..⟩
  · have q := p (a.pos.isHermitian.add ((b.herm a.violin.2.1).smul (by simp [IsSelfAdjoint])))
    have r := q.smul pr
    rw [smul_add,smul_inv_smul₀ pr.ne',smul_neg] at r
    rw [add_mul,neg_add,smul_mul_assoc]
    simpa only [Nat.cast_smul_eq_nsmul] using r
  · rw [smul_mul_assoc,← smul_neg]
    simpa only [Nat.cast_smul_eq_nsmul] using a.pos.smul pr

lemma AbelianType.audible (v : AbelianType h) (p : SignedForm (-1) h.J ψ) : PositivePairing h (-ψ) where
  violin := v
  bow := {
    rat := fun σ r => by rw [twist_neg,p.rat σ r]
    skew := by rw [transpose_neg,p.parity]; simp [sign]
    paired := by rw [Paired, mul_neg,neg_mul,p.paired] }
  pos := by rw [neg_mul,neg_neg]; exact p.pos
