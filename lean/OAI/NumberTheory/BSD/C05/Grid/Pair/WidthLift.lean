module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Width
public import OAI.NumberTheory.BSD.C05.QEmb.Width
import OAI.NumberTheory.BSD.C04.Herm.Block

/-!
# Width transport along double rational embeddings

`W.lift e` along a `DEmb`; `s.joinWidth U V` along a `DSplit`, the sum of lifts
along left & right embeddings. An isomorphism `e` scales determinants by the
positive real factor `e.scale`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.Herm

theorem Rational.lift {ι κ : Type*} [Finite ι] {A : Herm ι ℝ} (h : A.Rational)
    (e : QEmb ι κ) : (A.lift e).Rational :=
  h.push e.mat

open Matrix in
theorem lift_injective {ι κ R : Type*} [Finite ι] [Finite κ]
    [Field R] [StarRing R] [CharZero R] (e : QEmb ι κ) :
    Function.Injective (fun A : Herm ι R => A.lift e) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨L, hL⟩ := e.exists_left
  let M := L.map (Rat.castHom R)
  have h : M * e.M R = 1 := by
    unfold M
    rw [QEmb.M, ← Matrix.map_mul, hL, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
  refine Function.LeftInverse.injective (g := fun B => B.push M) fun A => ?_
  apply mat_injective
  change ((A.lift e).push M).mat = A.mat
  rw [mat_push, lift, mat_push,
    ← Matrix.mul_assoc M, ← Matrix.mul_assoc M, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul, h, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

end OAI.NumberTheory.BSD.Herm

namespace OAI.NumberTheory.BSD.C05

variable {ι κ σ τ : Bool → Type}

namespace DIso

variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)] [∀ b, Finite (τ b)]

def scale (e : DIso ι κ) : ℝ := ((e false).scale : ℝ) * ((e true).scale : ℝ)

theorem scale_pos (e : DIso ι κ) : 0 < e.scale :=
  mul_pos (Rat.cast_pos.mpr (e false).scale_pos) (Rat.cast_pos.mpr (e true).scale_pos)

@[simp] theorem id_scale : (id ι).scale = 1 := by simp [scale]

theorem comp_scale (e : DIso κ σ) (d : DIso ι κ) :
    (e.comp d).scale = e.scale * d.scale := by
  simp [scale, QIso.comp_scale]
  rw [mul_mul_mul_comm]

theorem symm_scale (e : DIso ι κ) : e.symm.scale = e.scale⁻¹ := by
  simp [scale, QIso.symm_scale, mul_comm]

theorem dual_scale (e : DIso ι κ) : e.dual.scale = e.scale⁻¹ := by
  simp [scale, QIso.dual_scale, mul_comm]

theorem scale_mul_dual (e : DIso ι κ) : e.scale * e.dual.scale = 1 := by
  rw [dual_scale, mul_inv_cancel₀ e.scale_pos.ne']

theorem block_scale (e : DIso ι σ) (d : DIso κ τ) :
    (e.block d).scale = e.scale * d.scale := by
  simp [scale]
  rw [mul_mul_mul_comm]

end DIso

@[simp] theorem DEquiv.toIso_scale [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] (e : DEquiv ι κ) :
    e.toIso.scale = 1 := by simp [DIso.scale]

namespace DWidth

variable [∀ b, Finite (ι b)] {U U' : DWidth ι} {V V' : DWidth κ}

def lift (W : DWidth ι) (e : DEmb ι κ) : DWidth κ :=
  fun b => (W b).lift (e b)

@[simp] theorem lift_apply (W : DWidth ι) (e : DEmb ι κ) (b : Bool) :
    lift W e b = (W b).lift (e b) := rfl

@[simp] theorem lift_id (W : DWidth ι) : W.lift (.id _) = W :=
  funext fun _ => Herm.lift_id _

theorem lift_pad (W : DWidth ι) (i : DInc ι κ) : W.lift i.toEmb = W.pad i :=
  funext fun _ => Herm.lift_pad ..

@[simp] theorem lift_zero (e : DEmb ι κ) : (0 : DWidth ι).lift e = 0 :=
  funext fun _ => Herm.lift_zero _

theorem lift_add (U U' : DWidth ι) (e : DEmb ι κ) :
    (U + U').lift e = U.lift e + U'.lift e :=
  funext fun _ => Herm.lift_add ..

theorem lift_sub (U U' : DWidth ι) (e : DEmb ι κ) :
    (U - U').lift e = U.lift e - U'.lift e :=
  funext fun _ => Herm.lift_sub ..

theorem lift_smul (r : ℝ) (W : DWidth ι) (e : DEmb ι κ) :
    (r • W).lift e = r • W.lift e :=
  funext fun _ => Herm.lift_smul ..

def liftLin (e : DEmb ι κ) : DWidth ι →ₗ[ℝ] DWidth κ where
  toFun W := W.lift e
  map_add' _ _ := lift_add ..
  map_smul' _ _ := lift_smul ..

@[simp] theorem liftLin_apply (e : DEmb ι κ) (W : DWidth ι) :
    liftLin e W = W.lift e := rfl

theorem lift_neg (W : DWidth ι) (e : DEmb ι κ) : (-W).lift e = -W.lift e :=
  map_neg (liftLin e) W

theorem lift_sum {α : Type*} (s : Finset α) (W : α → DWidth ι) (e : DEmb ι κ) :
    (∑ i ∈ s, W i).lift e = ∑ i ∈ s, (W i).lift e :=
  map_sum (liftLin e) W s

theorem lift_single (b) (A : Herm (ι b) ℝ) (e : DEmb ι κ) :
    (single b A).lift e = single b (A.lift (e b)) := by
  funext c
  by_cases h : c = b
  · subst c; simp
  · simp [h]

theorem Rational.lift (h : U.Rational) (e : DEmb ι κ) : (U.lift e).Rational :=
  fun b => (h b).lift _

variable [∀ b, Finite (κ b)]

theorem lift_injective (e : DEmb ι κ) :
    Function.Injective (fun W : DWidth ι => W.lift e) :=
  fun _ _ h => funext fun b => Herm.lift_injective (e b) (congrFun h b)

theorem lift_lift (W : DWidth ι) (d : DEmb ι κ) (e : DEmb κ σ) :
    (W.lift d).lift e = W.lift (e.comp d) :=
  funext fun _ => Herm.lift_lift ..

theorem lift_le_lift (h : U ≤ U') (e : DEmb ι κ) : U.lift e ≤ U'.lift e :=
  fun b => Herm.lift_le_lift (h b) _

theorem lift_nonneg (h : 0 ≤ U) (e : DEmb ι κ) : 0 ≤ U.lift e :=
  lift_zero e ▸ lift_le_lift h e

@[simp] theorem lift_symm (W : DWidth ι) (e : DIso ι κ) :
    (W.lift e.toEmb).lift e.symm.toEmb = W :=
  funext fun _ => Herm.lift_symm ..

@[simp] theorem lift_symm' (W : DWidth κ) (e : DIso ι κ) :
    (W.lift e.symm.toEmb).lift e.toEmb = W := by
  rw [lift_lift, ← DIso.comp_toEmb, DIso.comp_symm, DIso.id_toEmb, lift_id]

theorem lift_le_lift_iff (e : DIso ι κ) : U.lift e.toEmb ≤ U'.lift e.toEmb ↔ U ≤ U' :=
  ⟨fun h => by simpa using lift_le_lift h e.symm.toEmb, fun h => lift_le_lift h _⟩

theorem PD.lift (h : U.PD) (e : DIso ι κ) : (U.lift e.toEmb).PD :=
  fun b => (h b).lift _

theorem pd_lift (e : DIso ι κ) : (U.lift e.toEmb).PD ↔ U.PD :=
  forall_congr' fun _ => Herm.lift_pd ..

theorem rational_lift (e : DIso ι κ) : (U.lift e.toEmb).Rational ↔ U.Rational :=
  ⟨fun h => by simpa using h.lift e.symm.toEmb, fun h => h.lift _⟩

theorem block_le_block_iff :
    U.block V ≤ U'.block V' ↔ U ≤ U' ∧ V ≤ V' :=
  (forall_congr' fun _ => Herm.block_le_block_iff).trans forall_and

theorem pd_block : (U.block V).PD ↔ U.PD ∧ V.PD :=
  (forall_congr' fun _ => Herm.pd_block_iff).trans forall_and

theorem PD.block (h : U.PD) (k : V.PD) : (U.block V).PD :=
  pd_block.mpr ⟨h, k⟩

theorem det_lift (W : DWidth ι) (e : DIso ι κ) :
    (W.lift e.toEmb).det = e.scale * W.det := by
  simp [det, Herm.det_lift, DIso.scale]
  rw [mul_mul_mul_comm]

theorem det_block (U : DWidth ι) (V : DWidth κ) :
    (U.block V).det = U.det * V.det := by
  simp [det, Herm.det_block]
  rw [mul_mul_mul_comm]

theorem delta_lift (W : DWidth ι) (e : DIso ι κ) :
    (W.lift e.toEmb).delta = e.scale * W.delta := by
  simp [delta, Herm.delta_lift, DIso.scale]
  rw [mul_mul_mul_comm]

theorem delta_block (U : DWidth ι) (V : DWidth κ) :
    (U.block V).delta = U.delta * V.delta := by
  simp [delta, Herm.delta_block]
  rw [mul_mul_mul_comm]

theorem lift_block (U : DWidth ι) (V : DWidth κ) (e : DEmb (DSum ι κ) σ) :
    (U.block V).lift e = U.lift e.left + V.lift e.right := by
  funext b
  simp [Herm.block_eq_lifts, Herm.lift_add, Herm.lift_lift]
  rfl

end DWidth

namespace DIso

variable [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]
variable (s : DIso (DSum ι κ) σ)

def joinWidth (s : DIso (DSum ι κ) σ) (U : DWidth ι) (V : DWidth κ) : DWidth σ :=
  U.lift s.left + V.lift s.right

@[simp] theorem joinWidth_apply (U : DWidth ι) (V : DWidth κ) (b) :
    s.joinWidth U V b = (s b).join (U b) (V b) := rfl

theorem joinWidth_eq (U : DWidth ι) (V : DWidth κ) :
    s.joinWidth U V = (U.block V).lift s.toEmb :=
  (U.lift_block V s.toEmb).symm

theorem id_joinWidth (U : DWidth ι) (V : DWidth κ) :
    (id _).joinWidth U V = U.block V := by
  rw [joinWidth_eq, id_toEmb, DWidth.lift_id]

theorem joinWidth_zero (U : DWidth ι) : s.joinWidth U 0 = U.lift s.left := by
  simp [joinWidth]

theorem zero_joinWidth (V : DWidth κ) : s.joinWidth 0 V = V.lift s.right := by
  simp [joinWidth]

theorem joinWidth_add (U U' : DWidth ι) (V V' : DWidth κ) :
    s.joinWidth (U + U') (V + V') = s.joinWidth U V + s.joinWidth U' V' := by
  simp only [joinWidth, DWidth.lift_add]
  rw [add_add_add_comm]

theorem joinWidth_add_left (U U' : DWidth ι) (V : DWidth κ) :
    s.joinWidth (U + U') V = s.joinWidth U V + U'.lift s.left := by
  simpa [joinWidth_zero] using s.joinWidth_add U U' V 0

theorem joinWidth_add_right (U : DWidth ι) (V V' : DWidth κ) :
    s.joinWidth U (V + V') = s.joinWidth U V + V'.lift s.right := by
  simpa [zero_joinWidth] using s.joinWidth_add U 0 V V'

theorem joinWidth_sub (U U' : DWidth ι) (V V' : DWidth κ) :
    s.joinWidth (U - U') (V - V') = s.joinWidth U V - s.joinWidth U' V' := by
  simp only [joinWidth, DWidth.lift_sub]
  rw [sub_add_sub_comm]

theorem joinWidth_sub_left (U U' : DWidth ι) (V : DWidth κ) :
    s.joinWidth (U - U') V = s.joinWidth U V - U'.lift s.left := by
  simpa [joinWidth_zero] using s.joinWidth_sub U U' V 0

theorem joinWidth_sub_right (U : DWidth ι) (V V' : DWidth κ) :
    s.joinWidth U (V - V') = s.joinWidth U V - V'.lift s.right := by
  simpa [zero_joinWidth] using s.joinWidth_sub U 0 V V'

theorem joinWidth_smul (r : ℝ) (U : DWidth ι) (V : DWidth κ) :
    s.joinWidth (r • U) (r • V) = r • s.joinWidth U V := by
  simp [joinWidth, DWidth.lift_smul, smul_add]

variable {U U' : DWidth ι} {V V' : DWidth κ}

theorem rational_joinWidth (h : U.Rational) (k : V.Rational) :
    (s.joinWidth U V).Rational :=
  (h.lift _).add (k.lift _)

variable [∀ b, Finite (σ b)]

theorem pd_joinWidth : (s.joinWidth U V).PD ↔ U.PD ∧ V.PD := by
  rw [joinWidth_eq, DWidth.pd_lift, DWidth.pd_block]

theorem joinWidth_le_joinWidth :
    s.joinWidth U V ≤ s.joinWidth U' V' ↔ U ≤ U' ∧ V ≤ V' := by
  rw [joinWidth_eq, joinWidth_eq, DWidth.lift_le_lift_iff, DWidth.block_le_block_iff]

theorem comp_joinWidth (e : DIso σ τ) (U : DWidth ι) (V : DWidth κ) :
    (e.comp s).joinWidth U V = (s.joinWidth U V).lift e.toEmb := by
  rw [joinWidth_eq, joinWidth_eq, DWidth.lift_lift, comp_toEmb]

theorem det_joinWidth (U : DWidth ι) (V : DWidth κ) :
    (s.joinWidth U V).det = s.scale * (U.det * V.det) := by
  rw [joinWidth_eq, DWidth.det_lift, DWidth.det_block]

theorem delta_joinWidth (U : DWidth ι) (V : DWidth κ) :
    (s.joinWidth U V).delta = s.scale * (U.delta * V.delta) := by
  rw [joinWidth_eq, DWidth.delta_lift, DWidth.delta_block]

end DIso
end OAI.NumberTheory.BSD.C05
