module

public import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec
public import OAI.NumberTheory.Langlands.ED.Fiber
public import OAI.NumberTheory.Langlands.ED.Realize
public import OAI.NumberTheory.Langlands.ED.Division.DivisionBasic
public import OAI.NumberTheory.Langlands.AG.QC.Sec

/-!
# Evaluation of arrow symbols in homogeneous fibers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG LineData Division

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {d : Type} [Fintype d] {A B : CommAlgCat.{0} K0}
variable {W V U Z : Width d}

def realizeSec : Arrow 0 W ≃ₗ[K0] (L W).sheaf.Sec :=
  realize ≪≫ₗ Linear.homCongr K0 (unitIso d).symm (Iso.refl _) ≪≫ₗ QC.Sec.ofHomEquiv _

def Division.Sec.global (s : Sec d) : (L s.width).sheaf.Sec :=
  realizeSec s.arr

variable [FiberLaw]

private lemma app_base (x : TE d A) (f : Arrow W V) (h : W = 0)
    (m : (L W).sheaf.obj x) :
    Fiber.mk V ((realizeSec (castArrow h rfl f)).eval x) * Fiber.mk W m =
      Fiber.mk V ((realize f).app x m) := by
  subst W
  rw [← (Fiber.unitFrame x).coeff_smul_vec m, ← Fiber.smul_mk, mul_smul_comm,
    QC.Hom.app_smul, ← Fiber.smul_mk]
  rw [show Fiber.mk 0 (Fiber.unitFrame x).vec = 1 from rfl, mul_one]
  rfl

private lemma app_tensor (x : TE d A) (f : Arrow W V) (g : Arrow U Z)
    (h : W + U = 0) (m : (L W).sheaf.obj x) (n : (L U).sheaf.obj x) :
    Fiber.mk _ ((realizeSec (castArrow h rfl (tensor f g))).eval x) *
        (Fiber.mk W m * Fiber.mk U n) =
      Fiber.mk V ((realize f).app x m) * Fiber.mk Z ((realize g).app x n) := by
  rw [Fiber.mul_mk_mk m n, app_base, realize_tensor, QC.comp_app, QC.inv_hom_app,
    QC.comp_app, QC.tensorHom_app_tmul, Fiber.mul_mk_mk]

instance (priority := low) : MulOne (Sec d) := { }

/-- Value of a symbol at a tower point. -/
def value (x : TE d A) : Sec d →* Fiber x where
  toFun s := Fiber.mk _ (s.global.eval x)
  map_one' := show Fiber.mk 0 ((realize (Division.id 0)).app x (Fiber.unitFrame x).vec) = _
    from by rw [realize_id]; rfl
  map_mul' a b := by
    have h := app_tensor x a.arr b.arr (zero_add _) (Fiber.unitFrame x).vec (Fiber.unitFrame x).vec
    rw [show Fiber.mk 0 (Fiber.unitFrame x).vec = 1 from rfl, mul_one, mul_one] at h
    exact h

lemma value_def (x : TE d A) (s : Sec d) :
    value x s = Fiber.mk _ (s.global.eval x) := rfl

@[simp] lemma value_width (x : TE d A) (s : Sec d) :
    (value x s).width = s.width := rfl

@[simp] lemma map_value {x : TE d A} {y : TE d B} (φ : A ⟶ B)
    (h : (TE d).map φ x = y) (s : Sec d) :
    Fiber.map φ h (value x s) = value y s :=
  congrArg (Fiber.mk _) (s.global.naturality φ h)

private lemma value_symbol_mul_local [IsLocalRing A] (x : TE d A)
    (f : Arrow W V) (m : (L W).sheaf.obj x) :
    value x (symbol f) * Fiber.mk W m = Fiber.mk V ((realize f).app x m) := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty (L (-W)) x
  apply (Fiber.isUnit_frame e).mul_right_cancel
  rw [mul_assoc]
  have h := app_tensor x f (Division.id _) (add_neg_cancel W) m e.vec
  rw [realize_id] at h
  exact h

/-- The action of an arrow on fibers is multiplication by its symbol. -/
lemma value_symbol_mul (x : TE d A) (f : Arrow W V) (m : (L W).sheaf.obj x) :
    value x (symbol f) * Fiber.mk W m = Fiber.mk V ((realize f).app x m) := by
  apply Fiber.ext_local
  · exact neg_add_cancel_right ..
  intro R _ φ
  rw [map_mul, map_value]
  change _ * Fiber.mk W _ = Fiber.mk V ((L V).sheaf.map φ rfl _)
  rw [value_symbol_mul_local, (realize f).naturality]

lemma value_ext {s t : Sec d} (hw : s.width = t.width)
    (h : ∀ {A} (x : TE d A), value x s = value x t) : s = t := by
  obtain ⟨W, s⟩ := s
  obtain ⟨V, t⟩ := t
  obtain rfl : W = V := hw
  congr 1
  apply realizeSec.injective
  exact QC.Sec.ext fun _ x => Fiber.mk_injective _ (h x)

lemma value_symbol_arr (x : TE d A) (s : Sec d) :
    value x (symbol s.arr) = value x s := by
  have h := value_symbol_mul x s.arr (Fiber.unitFrame x).vec
  rw [show Fiber.mk 0 (Fiber.unitFrame x).vec = 1 from rfl, mul_one] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in
omit [Division] [Realize] in
/-- The power of a width line is the line for the multiple; carries
the geometric section power to the symbolic power. -/
lemma value_pow_iso (W : Width d) (n : ℕ) :
    ∃ i : ((L W).pow n).sheaf ≅ (L (n • W)).sheaf,
      ∀ (s : (L W).sheaf.Sec) {A} (x : TE d A),
        Fiber.mk _ (i.hom.app x (((L W).powSec s n).eval x)) =
          Fiber.mk W (s.eval x) ^ n := by
  induction n with
  | zero =>
    rw [zero_smul]
    refine ⟨unitIso _, fun s A x => ?_⟩
    rw [pow_zero, QC.Line.powSec_zero]
    rfl
  | succ n ih =>

    obtain ⟨i, hi⟩ := ih
    rw [succ_nsmul]
    let e := (L W).powAddIso' (n:ℕ) (1:ℕ) (n+1:ℕ) (Nat.cast_add ..).symm
    refine ⟨e.symm ≪≫ QC.tensorIso i (Iso.refl _) ≪≫ mulIso _ _, fun s A x => ?_⟩
    rw [pow_succ, ← hi, Fiber.mul_mk_mk, QC.Line.powSec_add, QC.Line.powSec_one]
    rw [QC.Sec.eval_map, Iso.trans_hom, QC.comp_app, Iso.symm_hom]
    rw [QC.inv_hom_app, Iso.trans_hom, QC.comp_app, QC.Sec.eval_tensor]
    change Fiber.mk _ ((mulIso ..).hom.app x ((QC.tensorHom ..).app x _)) = _
    rw [QC.tensorHom_app_tmul]
    rfl

lemma Division.Sec.exists_global_pow [Laws] (s : Sec d) (n : ℕ) :
    ∃ i : ((L s.width).pow n).sheaf ≅ (L (s ^ n).width).sheaf,
      ((L s.width).powSec s.global n).map i.hom = (s ^ n).global := by
  have h : n • s.width = (s ^ n).width := by
    induction n with
    | zero => rw [zero_smul, pow_zero]; rfl
    | succ n ih => rw [succ_nsmul, ih, pow_succ]; rfl
  obtain ⟨i, hi⟩ := value_pow_iso s.width n
  refine ⟨i ≪≫ eqToIso (congrArg (fun w => (L w).sheaf) h), QC.Sec.ext fun _ x => ?_⟩
  apply Fiber.mk_injective
  rw [QC.Sec.eval_map, Iso.trans_hom, QC.comp_app, eqToIso.hom, Fiber.mk_cast h, hi,
    ← value_def, ← value_def, map_pow]

end OAI.NumberTheory.Langlands.ED
