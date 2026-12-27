module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Latch.Parameter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.MotionOne
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CyclTwo

/-!
# Families with middle anti cohomology
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

open CategoryTheory

noncomputable section

/-- All anti cohomology in degree `m`. -/
@[expose] def AntiDeg {R : Type} [CommRing R]
    {X : QP R} (d : X ⟶ X) (r : R →+* ℂ) (m : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] ⦃x⦄, d.B r K x = -x → (X.B r K).Deg m x

/-- Family over the punctured line, together with a basis
(via integral pins) at the basepoint of the universal cover. -/
structure Current {L : Latch} (n : ℕ) (t : Tip L.U)
    {X : QP L.R} (d : X ⟶ X) where
  proj : X.Proj
  dim : X.Dim (2*n)
  woven : X.Woven
  square : d ≫ d = 𝟙 X
  antiDeg (z : L.U) : AntiDeg d (L.param z) (2*n)
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  pins : Pins (d.cont (L.probe t)) ι
  spans : Pins.Spans (X.pt (L.probe t)) ℤ_[2]

namespace Current

attribute [instance] finite dec

variable {L : Latch} {n : ℕ} {t : Tip L.U} {X : QP L.R} {d : X ⟶ X}
  (J : Current n t d)
  {z u : L.U}

include J in
theorem threaded : X.Threaded L.param := J.woven.threaded _

section

variable (K : Type) [Field K] [CharZero K]

/-- Transported anti basis. -/
def basis (p : Arc t.base z) : AntiBasis K J.ι (d.B (L.param z) K) :=
  (J.pins.basis K).map
    (.ofBijective (J.threaded.motionQ_linear K K p).map
      (J.threaded.motionQ_bijective K p))
    (J.threaded.motionQ_natural J.threaded K d p)

theorem eval_def (p : Arc t.base z) (v) :
    (J.basis K p).eval v = J.threaded.motionQ K p ((J.pins.basis K).eval v) := by
  rfl

theorem eval_refl (v) :
    (J.basis K (.refl _)).eval v = (J.pins.basis K).eval v := by
  rw [eval_def, J.threaded.motionQ_refl]; rfl

theorem eval_motion (p : Arc t.base z) (q : Arc z u) (v) :
    J.threaded.motionQ K q ((J.basis K p).eval v) =
      (J.basis K (p.trans q)).eval v := by
  rw [eval_def, eval_def, J.threaded.motionQ_trans]; rfl

theorem eval_deg (p : Arc t.base z) (v) :
    (X.B (L.param z) K).Deg (↑(2*n : ℕ)) ((J.basis K p).eval v) :=
  J.antiDeg z K ((J.basis K p).anti v)

theorem coord_motion (p : Arc t.base z) (q : Arc z u) (x) :
    (J.basis K (p.trans q)).coord (J.threaded.motionQ K q x) =
      (J.basis K p).coord x := by
  apply (J.basis K (p.trans q)).injective
  conv_rhs => rw [← J.eval_motion]
  exact (J.basis K p).eval_coord_map _
    (J.threaded.motionQ_linear K K q).map
    (J.threaded.motionQ_natural J.threaded K d q) x

variable {K} {A : Type} [Field A] [CharZero A]

theorem eval_coeff (p : Arc t.base z) (c : K →+ A) (v) :
    bCoeff _ c ((J.basis K p).eval v) = (J.basis A p).eval (c ∘ v) := by
  rw [eval_def,eval_def, ← J.threaded.motionQ_bCoeff, J.pins.coeff_eval]

theorem coord_coeff (p : Arc t.base z) (c : K →+ A) (x) :
    (J.basis A p).coord (bCoeff _ c x) = c ∘ (J.basis K p).coord x :=
  (J.basis K p).coord_coeff (J.basis A p) (bCoeff _ c).toAddMonoidHom
    (fun x ↦ (bPull_bCoeff (d.cont _) c x).symm) _ (J.eval_coeff p c) x

end

private theorem exists_M :
    ∃ R : Loop t.base →* Matrix J.ι J.ι ℤ, ∀ g v,
      (J.pins.basis ℚ).eval (extendMat ℚ (R g) *ᵥ v) =
        J.threaded.motionQ ℚ (Loop.arc g⁻¹) ((J.pins.basis ℚ).eval v) := by
  refine J.pins.representation (algebraMap ℤ ℚ)
    (Int.cast_injective) Pins.spans_int
    (fun g ↦ (J.threaded.motionQ_linear ℚ ℚ (Loop.arc g⁻¹)).map)
    ?_ ?_ (fun g ↦ J.threaded.motionQ_natural J.threaded ℚ d (Loop.arc g⁻¹))
    (fun g x ↦ ⟨_, (J.threaded.motionQ_bCoeff (Loop.arc g⁻¹) _ x).symm⟩)
  · intro x
    change J.threaded.motionQ ℚ _ x = _
    rw [inv_one,Loop.arc_one,J.threaded.motionQ_refl]
    rfl
  · intro g h x
    change J.threaded.motionQ ℚ _ x = _
    rw [_root_.mul_inv_rev,Loop.arc_mul,J.threaded.motionQ_trans]
    rfl

/-- Integral representation, inverse transport. -/
def M : Loop t.base →* Matrix J.ι J.ι ℤ := J.exists_M.choose

variable (K : Type) [Field K] [CharZero K]

theorem pins_M (g : Loop t.base) (v) :
    (J.pins.basis K).eval (extendMat K (J.M g) *ᵥ v) =
      J.threaded.motionQ K (Loop.arc g⁻¹) ((J.pins.basis K).eval v) := by
  have e : extendMat K (J.M g) = (extendMat ℚ (J.M g)).map (Rat.castHom K) := by
    ext; simp [extendMat]
  rw [e]
  exact J.pins.extend (Rat.castHom K) (extendMat ℚ (J.M g)) (J.threaded.motionQ ℚ (Loop.arc g⁻¹))
    (J.threaded.motionQ_linear K K (Loop.arc g⁻¹)).map
    (fun x ↦ (J.threaded.motionQ_bCoeff _ _ x).symm)
    (J.exists_M.choose_spec g) v

theorem eval_M (g : Loop t.base) (p : Arc t.base z) (v) :
    (J.basis K p).eval (extendMat K (J.M g) *ᵥ v) =
      (J.basis K (g⁻¹ • p)).eval v := by
  rw [eval_def,eval_def,pins_M,smul_def,J.threaded.motionQ_trans]; rfl

theorem eval_M' (g : Loop t.base) (p : Arc t.base z) (v) :
    (J.basis K (g • p)).eval (extendMat K (J.M g) *ᵥ v) =
      (J.basis K p).eval v := by
  rw [eval_M,inv_smul_smul]

end Current
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
