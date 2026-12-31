module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Radius
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Projection algebra

The ambient-skew push from spacetime to ambient space (`WCart.push`) has
a simple formula off the wall (`push_regular`). We verify its
horizontality and projection properties everywhere. We also give
pointwise base-change formulas and basis maneuvers for ambient skew forms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Cartan

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped TensorRing.Gen

open Matrix Cal Ext FG WAction Filter
open Collar (V4 M4 z put tail)
open Hyp (V5 M5 eta η4)

variable {α β γ : Type}
variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-! ## Base change -/

variable (E)

def cv (v : α → F) : α → E := algebraMap F E ∘ v

def cm (A : Matrix α β F) : Matrix α β E := A.map (algebraMap F E)

local notation "φ" => algebraMap F E

lemma cv_dot [Fintype α] (v w : α → F) : φ (v ⬝ᵥ w) = cv E v ⬝ᵥ cv E w :=
  RingHom.map_dotProduct ..

lemma cv_mulVec [Fintype β] (A : Matrix α β F) (v : β → F) :
    cv E (A *ᵥ v) = cm E A *ᵥ cv E v :=
  funext fun _ => RingHom.map_mulVec ..

lemma cv_vecMul [Fintype α] (A : Matrix α β F) (v : α → F) :
    cv E (v ᵥ* A) = cv E v ᵥ* cm E A :=
  funext fun _ => RingHom.map_vecMul ..

lemma cm_t (A : Matrix α β F) : cm E Aᵀ = (cm E A)ᵀ := rfl

lemma cm_mul [Fintype β] (A : Matrix α β F) (B : Matrix β γ F) :
    cm E (A * B) = cm E A * cm E B :=
  Matrix.ext fun _ _ => RingHom.map_matrix_mul ..

lemma cm_outer (v : α → F) (w : β → F) :
    cm E (vecMulVec v w) = vecMulVec (cv E v) (cv E w) :=
  Matrix.ext fun i j => map_mul φ (v i) (w j)

lemma cm_one [DecidableEq α] : cm E (1 : Matrix α α F) = 1 := by simp [cm]

lemma cv_zero : cv E (0 : α → F) = 0 := by ext; simp [cv]

lemma cv_smul (z : F) (v : α → F) : cv E (z • v) = φ z • cv E v := by ext; simp [cv]

lemma cv_add (v w : α → F) : cv E (v + w) = cv E v + cv E w := by ext; simp [cv]

lemma cv_sub (v w : α → F) : cv E (v - w) = cv E v - cv E w := by ext; simp [cv]

lemma cm_zero : cm E (0 : Matrix α β F) = 0 := by ext; simp [cm]

lemma cm_smul (z : F) (v : Matrix α β F) : cm E (z • v) = φ z • cm E v := by ext; simp [cm]

lemma cm_add (v w : Matrix α β F) : cm E (v + w) = cm E v + cm E w := by ext; simp [cm]

lemma cm_sub (v w : Matrix α β F) : cm E (v - w) = cm E v - cm E w := by ext; simp [cm]

lemma cm_inv [DecidableEq α] [Fintype α] (A : Matrix α α F) :
    cm E A⁻¹ = (cm E A)⁻¹ := by
  by_cases h : A.det = 0
  · have h' : (cm E A).det = 0 := ((φ).map_det _).symm.trans (by rw [h, map_zero])
    rw [Matrix.inv_def, Matrix.inv_def, h, h']
    simp [cm_zero]
  · exact (Matrix.inv_eq_left_inv (by
      rw [← cm_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), cm_one])).symm

lemma cm_eta : cm E (eta (F := F)) = eta := map_eta

lemma cm_eta4 : cm E (η4 (F := F)) = η4 := by
  ext i j
  by_cases h : i = j
  · subst j
    fin_cases i <;> simp [cm, η4, Collar.put] <;> exact map_one φ
  · simp [cm, η4, h]

/-! ## Background quantities extended to E -/

def Z (x : V4 F) : E := φ (z x)

def v (x : V4 F) : V4 E := cv E (Hyp.v x)

def s (x : V4 F) : V4 E := cv E (Hyp.vsharp x)

def fr (x : V4 F) : M4 E := cm E (Hyp.frame x)

def cofr (x : V4 F) : M4 E := cm E (Hyp.coframe x)

def G (x : V4 F) : M4 E := cm E (Hyp.G x)

section
variable [Cal.Circle F]

def n (x : V4 F) : V5 E := cv E (Hyp.n x)

def dn (x : V4 F) : Matrix (Fin 5) (Fin 4) E := cm E (Hyp.dn x)

def X (x : V4 F) : V5 E := cv E (Hyp.X x)

def e (x : V4 F) : Matrix (Fin 5) (Fin 4) E := cm E (Hyp.e x)

def ee (x : V4 F) : Matrix (Fin 5) (Fin 4) E := cm E (Hyp.ee x)

/-- Compact hyperboloid normal, index lowered. -/
def N0 (x : V4 F) : V5 E := eta *ᵥ n E x

def U (x : V4 F) : Matrix (Fin 5) (Fin 4) E :=
  eta * dn E x * (base E x)⁻¹

/-- Tangent coframe normalized with the compact metric. -/
def J (x : V4 F) : Matrix (Fin 5) (Fin 4) E :=
  eta * e E x * (base E x)⁻¹

end

/-- Transfer an ambient formula to the coefficient field. -/
scoped macro "extend_cartan " f:term "," h:term : tactic =>
  `(tactic| (
    have h := congrArg $f $h
    simp only [cv_dot, cv_mulVec, cv_vecMul, cv_smul, cv_add, cv_sub, cv_zero,
      cm_mul, cm_outer, cm_smul, cm_add, cm_sub, cm_zero, cm_t, cm_inv, cm_one, cm_eta,
      cm_eta4, map_neg, map_inv₀, map_pow, map_one, Hyp.dot, Hyp.eUp] at h
    exact h))

lemma Z_ne {x : V4 F} (hz : z x ≠ 0) : Z E x ≠ 0 := (map_ne_zero φ).mpr hz

lemma G_eq (x : V4 F) : G E x = (Z E x ^ 2)⁻¹ • base E x := by
  rw [G, Hyp.G, cm_smul, map_inv₀, map_pow]; rfl

section
variable [Cal.Circle F]

lemma e_eq (x : V4 F) :
    e E x = dn E x - vecMulVec (X E x) (v E x) := by
  rw [e, Hyp.e, cm_sub, cm_outer]; rfl

lemma ee_eq (x : V4 F) :
    ee E x = (Z E x)⁻¹ • e E x := by
  rw [ee, Hyp.ee, cm_smul, map_inv₀]; rfl

lemma X_eq (x : V4 F) :
    X E x = (Z E x)⁻¹ • n E x := by
  rw [X, Hyp.X, cv_smul, map_inv₀]; rfl

end

lemma eta_symm : (eta (F := E)).IsSymm :=
  isSymm_diagonal _

section
variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Cal.Circle F] [CircleLaw F] [Hyp.API]

lemma sharp (x : V4 F) :
    (base E x)⁻¹ *ᵥ v E x = s E x := by
  extend_cartan cv E, Hyp.v_sharp x

lemma co_fr (x : V4 F) : cofr E x * fr E x = 1 := by
  extend_cartan cm E, Hyp.co_frame x

lemma fr_co (x : V4 F) : fr E x * cofr E x = 1 := by
  extend_cartan cm E, Hyp.frame_co x

lemma fr_metric (x : V4 F) : (fr E x)ᵀ * base E x * fr E x = η4 := by
  extend_cartan cm E, Hyp.frame_metric x

section
variable {x : V4 F} (hz : z x ≠ 0)
include hz

lemma X_dot : X E x ⬝ᵥ eta *ᵥ X E x = -1 := by
  extend_cartan φ, Hyp.X_dot hz

lemma X_e : X E x ᵥ* eta ᵥ* e E x = 0 := by
  extend_cartan cv E, Hyp.X_e hz

lemma e_metric : (e E x)ᵀ * eta * e E x = base E x := by
  extend_cartan cm E, Hyp.e_metric hz

lemma ee_metric : (ee E x)ᵀ * eta * ee E x = G E x := by
  extend_cartan cm E, Hyp.ee_metric hz

lemma resolve :
    (e E x * (base E x)⁻¹ * (e E x)ᵀ - vecMulVec (X E x) (X E x)) * eta = 1 := by
  extend_cartan cm E, Hyp.resolve hz

end

lemma good (x : V4 F) : EE.IsMetric (base E x) := by
  exact (Hyp.isMetric_g x).isMetric.map φ

lemma J_eq (x : V4 F) :
    J E x = U E x - (Z E x)⁻¹ • vecMulVec (N0 E x) (s E x) := by
  rw [J, e_eq, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose, (good E x).inv_isSymm.eq, sharp, X_eq,
    mulVec_smul, smul_vecMulVec]
  rfl

section
variable {x : V4 F} (hz : z x ≠ 0)
include hz

lemma JX : (J E x)ᵀ *ᵥ X E x = 0 := by
  rw [mulVec_transpose, J, ← vecMul_vecMul, ← vecMul_vecMul, X_e E hz, zero_vecMul]

lemma eJ : (e E x)ᵀ * J E x = 1 := by
  rw [J, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e_metric E hz]
  exact mul_nonsing_inv _ (good E x).isUnit_det

lemma dnJ : (dn E x)ᵀ * J E x = 1 := by
  rw [← eJ E hz, e_eq, transpose_sub, Matrix.sub_mul, transpose_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose, JX E hz, vecMulVec_zero, sub_zero]

end

/-! ## The push and projection maps -/

variable {E}

omit [Hyp.API] in
lemma skew_entry {A : Matrix α α E} (ha : Aᵀ = -A) (i j : α) :
    A i j = -A j i :=
  congrArg (fun B => B j i) ha

/-- Expand component operations, including contractions, to scalar algebra. -/
scoped macro "cartan_slots" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Matrix.mul_apply, mulVec, vecMul, dotProduct,
      transpose_apply, of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] $[$loc]?)

def L (E : Type) [Field E] [Algebra F E] (x : V4 F) : Matrix (Fin 5) (Fin 4) E :=
  (Z E x / 2) • U E x - vecMulVec (N0 E x) (s E x)

omit [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F] [City F] [CircleLaw F]
  [Laws F F] [Hyp.API] in
lemma push_eq (x : V4 F) (A : M4 E) : push x A =
    L E x * A * (U E x)ᵀ - (L E x * A * (U E x)ᵀ)ᵀ := rfl

lemma push_regular {x : V4 F} (hz : z x ≠ 0) {A : M4 E} (ha : Aᵀ = -A) :
    push x A = Z E x • (J E x * A * (J E x)ᵀ) := by
  let := Algebra.charZero_of_charZero F E
  rw [push_eq, L, J_eq]
  ext
  cartan_slots
  tensor_ring [skew_entry ha, mul_inv_cancel₀ (Z_ne E hz)]

omit [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [CircleLaw F] [Hyp.API] in
lemma n_eq {x : V4 F} (hz : z x ≠ 0) :
    n E x = Z E x • X E x := by
  rw [X_eq, smul_inv_smul₀ (Z_ne E hz)]

lemma push_projects_regular {x : V4 F} (hz : z x ≠ 0) {A : M4 E} (ha : Aᵀ = -A) :
    push x A *ᵥ n E x = 0 ∧
    (dn E x)ᵀ * push x A * dn E x = Z E x • A := by
  rw [push_regular hz ha, n_eq hz]
  constructor
  · rw [smul_mulVec, mulVec_smul, ← mulVec_mulVec, JX E hz, mulVec_zero, smul_zero, smul_zero]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, dnJ E hz,
      Matrix.one_mul, Matrix.mul_assoc]
    rw [← transpose_transpose (dn E x)]
    rw [← transpose_mul, dnJ E hz, transpose_one, Matrix.mul_one]

section
variable [Spots F E] [Laws F E]

lemma nice_n (x : V4 F) : niceV (n E) x := fun i => nice_map (Hyp.nice_n x i)

lemma nice_dn (x : V4 F) : niceM (dn E) x := fun i j => nice_map (Hyp.nice_dn x i j)

lemma push_projects [Collar.Theory] (x : V4 F) {A : M4 E} (ha : Aᵀ = -A) :
    push x A *ᵥ n E x = 0 ∧
    (dn E x)ᵀ * push x A * dn E x = Z E x • A := by
  by_cases hz : z x = 0
  · have hp := nice_push (x := x) (niceM.const A)
    exact ⟨side_eqV (hp.mulVec (nice_n x)) (niceV.const 0) hz.ge
      (side_pos.mono fun _ h => (push_projects_regular h.ne' ha).1),
      side_eqM (((nice_dn x).transpose.mul hp).mul (nice_dn x))
        ((niceM.const A).smul (nice_map (Collar.nice_z x))) hz.ge
        (side_pos.mono fun _ h => (push_projects_regular h.ne' ha).2)⟩
  · exact push_projects_regular hz ha

end

section
variable {x : V4 F} (hz : z x ≠ 0)
include hz

lemma right_zero (B : Matrix α (Fin 5) E) (hx : B *ᵥ X E x = 0) (he : B * e E x = 0) : B = 0 := by
  conv_lhs => rw [← Matrix.mul_one B, ← resolve E hz]
  rw [← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_vecMulVec,
    hx, he]
  simp

lemma skew_zero {B : M5 E} (hs : Skew B) (hx : B *ᵥ X E x = 0)
    (he : (e E x)ᵀ * B * e E x = 0) : B = 0 := by
  have p : (e E x)ᵀ * B = 0 :=
    right_zero hz _ (by rw [← mulVec_mulVec, hx, mulVec_zero]) he
  exact right_zero hz _ hx (by
    have q := congrArg transpose p
    rwa [transpose_mul, hs, transpose_transpose, transpose_zero, Matrix.neg_mul, neg_eq_zero] at q)

lemma skew_ext {B C : M5 E} (hb : Skew B) (hc : Skew C)
    (hx : B *ᵥ X E x = C *ᵥ X E x)
    (he : (e E x)ᵀ * B * e E x = (e E x)ᵀ * C * e E x) : B = C :=
  sub_eq_zero.mp (skew_zero hz (by rw [Skew, transpose_sub, hb, hc]; abel)
    (by rw [sub_mulVec, hx, sub_self])
    (by rw [Matrix.mul_sub, Matrix.sub_mul, he, sub_self]))

lemma column_zero (w : V5 E) (hx : X E x ⬝ᵥ w = 0)
    (he : (e E x)ᵀ *ᵥ w = 0) : w = 0 := by
  conv_lhs => rw [← one_mulVec w, ← transpose_one, ← resolve E hz]
  rw [transpose_mul, transpose_sub, transpose_mul, transpose_mul, transpose_vecMulVec,
    ← mulVec_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, he, vecMulVec_mulVec, hx]
  simp

end

end

/-! ## Curvature algebra -/

variable {E}

def traceR (u : M4 E) (R : R4 E) : M4 E :=
  of fun j l => ∑ i, ∑ k, u i k * R i j k l

def cut (R : R4 E) (u v : V4 E) : M4 E :=
  of fun i j => ∑ a, ∑ b, R i j a b * u a * v b

lemma trace_eta (R : R4 E) (j l) :
    traceR η4 R j l = -R 0 j 0 l + ∑ i : Fin 3, R i.succ j i.succ l := by
  simp [traceR, η4, diagonal_apply]
  rw [Fin.sum_univ_succ]
  simp [Collar.put]

lemma isW_iff (R : R4 E) :
    IsW R ↔ EE.IsCurv R ∧ traceR η4 R = 0 := by
  constructor
  · exact fun h => ⟨⟨h.skew₁,h.skew₂,h.swap,h.cyclic⟩, by ext; rw [trace_eta,h.trace]; rfl⟩
  · rintro ⟨h,k⟩
    exact ⟨h.skew_left,h.skew_right,h.swap,h.cyclic,fun _ _ => by rw [← trace_eta,k]; rfl⟩

lemma curv_smul {R : R4 E} (h : EE.IsCurv R) (c : E) :
    EE.IsCurv (c • R) := by
  constructor <;> intro i j k l <;> cartan_slots
  · rw [h.skew_left, mul_neg]
  · rw [h.skew_right, mul_neg]
  · rw [h.swap]
  · rw [← mul_add, ← mul_add, h.cyclic, mul_zero]

section
variable [CharZero E]

lemma pull_curv {R : R4 E} (h : EE.IsCurv R) (A : M4 E) :
    EE.IsCurv (pull A R) := by
  constructor <;> intro i j k l <;> unfold pull
  · tensor_ring [h.skew_left]
  · tensor_ring [h.skew_right]
  · tensor_ring [h.swap]
  · calc
      _ = pull A (fun i j k l => R i j k l + R i k l j + R i l j k) i j k l := by
        unfold pull; tensor_ring
      _ = 0 := by simp [pull, h.cyclic]

lemma trace_pull (u A : M4 E) (R : R4 E) :
    traceR u (pull A R) = Aᵀ * traceR (A * u * Aᵀ) R * A := by
  ext
  unfold traceR pull
  cartan_slots
  tensor_ring

lemma trace_add (u : M4 E) (R S : R4 E) :
    traceR u (R + S) = traceR u R + traceR u S := by
  ext; unfold traceR; cartan_slots; tensor_ring

lemma trace_smul (u : M4 E) (c : E) (R : R4 E) :
    traceR u (c • R) = c • traceR u R := by
  ext; unfold traceR; cartan_slots; tensor_ring

lemma pull_kul (A g T : M4 E) :
    pull A (EE.kul g T) = EE.kul (Aᵀ*g*A) (Aᵀ*T*A) := by
  funext i j k l
  unfold pull EE.kul
  cartan_slots
  tensor_ring

lemma slice_pull (A : M4 E) (R : R4 E) (i j) :
    of (fun k l => pull A R k l i j) = Aᵀ * cut R (Aᵀ i) (Aᵀ j) * A := by
  ext
  unfold cut pull
  cartan_slots
  tensor_ring

lemma cut_pull (A : M4 E) (R : R4 E) (u v : V4 E) :
    cut (pull A R) u v = Aᵀ * cut R (A *ᵥ u) (A *ᵥ v) * A := by
  ext
  unfold cut pull
  cartan_slots
  tensor_ring

lemma cut_skew {R : R4 E} (h : EE.IsCurv R) (u v : V4 E) :
    (cut R u v)ᵀ = -cut R u v := by
  ext; unfold cut; cartan_slots; tensor_ring [h.skew_left]

lemma pair_adj (A u H : M4 E) :
    EE.pair u (Aᵀ * H * A) = EE.pair (A * u * Aᵀ) H := by
  unfold EE.pair
  cartan_slots
  tensor_ring

omit [CharZero E] in
lemma inverse_pull {A g gx : M4 E} (h : Aᵀ * g * A = gx) (hx : EE.IsMetric gx) :
    A * gx⁻¹ * Aᵀ = g⁻¹ := by
  have k : gx⁻¹ * Aᵀ * g * A = 1 := by
    rw [Matrix.mul_assoc gx⁻¹, Matrix.mul_assoc, h]
    exact nonsing_inv_mul _ hx.isUnit_det
  apply Eq.symm
  exact inv_eq_left_inv (by rw [Matrix.mul_assoc A, Matrix.mul_assoc]; exact mul_eq_one_comm.mp k)

end

/-! ## Pointwise flux calculation -/

lemma ric_eq (x : V4 F) (H : M4 E) :
    ricBlock x H = EE.kul (base E x) (sch x H) := rfl

lemma fullZ (x : V4 F) (H : M4 E) (W : R4 E) :
    full x H W = disk x W + Z E x • ricBlock x H := by
  rw [full, Z, algebraMap_smul]

section
variable [CharZero E]

lemma disk_curv (x : V4 F) {W : R4 E} (hw : IsW W) :
    EE.IsCurv (disk x W) := pull_curv ((isW_iff _).mp hw).1 _

lemma full_left (x : V4 F) (H : M4 E) {W} (hw : IsW W) (i j) :
    (of fun k l => full x H W k l i j)ᵀ = -(of fun k l => full x H W k l i j) := by
  rw [fullZ, ric_eq]
  ext
  cartan_slots
  unfold EE.kul
  tensor_ring [(disk_curv x hw).skew_left]

lemma full_right (x : V4 F) (H : M4 E) {W} (hw : IsW W) (i j) :
    (of fun k l => full x H W k l i j) = -(of fun k l => full x H W k l j i) := by
  rw [fullZ, ric_eq]
  ext
  cartan_slots
  unfold EE.kul
  tensor_ring [(disk_curv x hw).skew_right]

end

section
variable [Cal.Circle F]

lemma push_neg (x : V4 F) (A : M4 E) : push x (-A) = -push x A := by
  simpa using push_smul x (-1 : E) A

lemma push_skew (x : V4 F) (A : M4 E) : Skew (push x A) := by
  rw [push_eq, Skew, transpose_sub, transpose_transpose, neg_sub]

lemma eval_flux [CharZero E] (x : V4 F) (H : M4 E) (W) (u v : V4 E) :
    eval2 (fluxAt x H W) u v = push x (cut (full x H W) u v) := by
  ext
  unfold eval2 fluxAt cut
  simp only [Matrix.sum_apply, of_apply, push_eq]
  cartan_slots
  tensor_ring

lemma skew_flux [CharZero E] (x : V4 F) (H : M4 E) {W} (hw : IsW W) :
    Skew2 (fluxAt x H W) :=
  ⟨fun _ _ => push_skew ..,
    fun i j => (congrArg _ (full_right x H hw i j)).trans (push_neg ..)⟩

end

section
variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Cal.Circle F] [CircleLaw F] [Hyp.API]

lemma valid [Spots F E] [Laws F E] [Collar.Theory]
    (x : V4 F) (H : M4 E) {W} (hw : IsW W) :
    Skew2 (fluxAt x H W) ∧ Horizontal x (fluxAt x H W) ∧
    ∀ i j, (dn E x)ᵀ * fluxAt x H W i j * dn E x =
      z x • (of fun k l => full x H W k l i j) := by
  let := Algebra.charZero_of_charZero F E
  have h (i j) := push_projects x (full_left x H hw i j)
  exact ⟨skew_flux x H hw, fun i j => (h i j).1,
    fun i j => ((h i j).2).trans (algebraMap_smul E _ _)⟩

/-! ## Covariance -/

lemma covariance_aux {x y : V4 F} {A B : M4 E} {V : M5 E}
    (hz : Z E y = Z E x)
    (hv : Aᵀ *ᵥ v E y = v E x)
    (hg : Aᵀ * base E y * A = base E x)
    (ho : Vᵀ * eta * V = eta)
    (hn : n E y = V *ᵥ n E x)
    (hd : dn E y * A = V * dn E x)
    (hf : cofr E y * A = B * cofr E x) :
    (∀ H W, fluxAt x (Aᵀ * H * A) (pull B W) = pull2 A V (fluxAt y H W)) ∧
    (∀ a, seedAt x (pull1 A V a) = Aᵀ * seedAt y a * A) := by
  let := Algebra.charZero_of_charZero F E
  have hi := inverse_pull hg (good E x)
  have hs : s E y = A *ᵥ s E x := by
    rw [← sharp, ← sharp, ← hi, ← mulVec_mulVec, ← mulVec_mulVec, hv]
  have hN : Vᵀ *ᵥ N0 E y = N0 E x := by
    rw [N0, hn, mulVec_mulVec, mulVec_mulVec, ho]
    rfl
  have hU : Vᵀ * U E y = U E x * Aᵀ := by
    rw [U, ← hi]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (dn E y) A, hd]
    simp only [← Matrix.mul_assoc, ho]
    rfl
  have hL : Vᵀ * L E y = L E x * Aᵀ := by
    rw [L, hz, Matrix.mul_sub, Matrix.mul_smul, hU, mul_vecMulVec, hN, hs,
      L, Matrix.sub_mul, Matrix.smul_mul, vecMulVec_mul, vecMul_transpose]
  have hP (C) : push x (Aᵀ * C * A) = Vᵀ * push y C * V := by
    have u : A * (U E x)ᵀ = (U E y)ᵀ * V :=
      by simpa using congrArg transpose hU.symm
    rw [push_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hL, Matrix.mul_assoc, u, push_eq]
    simp [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
  constructor
  · intro H W
    have hsch : sch x (Aᵀ * H * A) = Aᵀ * sch y H * A := by
      unfold sch; dsimp only
      rw [pair_adj, hi]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, hg]
    have hR : full x (Aᵀ * H * A) (pull B W) = pull A (full y H W) := by
      rw [fullZ, fullZ, pull_add, pull_smul, ric_eq, ric_eq, pull_kul, hg, hsch, hz]
      have e : disk x (pull B W) = pull A (disk y W) := by
        change pull (cofr E x) _ = pull A (pull (cofr E y) W)
        rw [pull_pull, pull_pull, hf]
      rw [e]
    ext i j : 1
    rw [fluxAt, of_apply, hR, slice_pull, hP, pull2, of_apply, eval_flux]
  · have hp (C) : pitch x (Vᵀ*C*V) = Aᵀ *ᵥ pitch y C := by
      change (dn E x)ᵀ *ᵥ ((Vᵀ*C*V)*ᵥ n E x) =
        Aᵀ *ᵥ ((dn E y)ᵀ *ᵥ (C *ᵥ n E y))
      rw [hn, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, ← transpose_mul, ← hd,
        transpose_mul, ← mulVec_mulVec]
    intro a
    ext
    simp only [seedAt, pull1, of_apply, hp, eval1, mul_apply]
    simp only [pitch, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, transpose_apply]
    tensor_ring

lemma covariance (x : V4 F) (τ : F) {R : M3 F} (ho : Rᵀ * R = 1) :
    let A := cm E (Collar.border R)
    let B := cm E (Hyp.frameRot R x)
    let V := cm E (Hyp.rot τ R)
    let y := Hyp.transform τ R x
    (∀ H W, fluxAt x (Aᵀ * H * A) (pull B W) = pull2 A V (fluxAt y H W)) ∧
    (∀ a, seedAt x (pull1 A V a) = Aᵀ * seedAt y a * A) := by
  have hv : (Collar.border R)ᵀ *ᵥ Hyp.v (Hyp.transform τ R x) = Hyp.v x := by
    rw [Hyp.v_transform ho, mulVec_mulVec, Collar.border_transpose, Collar.border_mul,
      ho, Collar.border_one, one_mulVec]
  apply covariance_aux
  · exact congrArg φ (Hyp.z_transform ho τ x)
  · extend_cartan cv E, hv
  · extend_cartan cm E, Hyp.g_transform ho τ x
  · extend_cartan cm E, Hyp.rot_orth ho τ
  · extend_cartan cv E, Hyp.n_transform ho τ x
  · extend_cartan cm E, Hyp.dn_transform ho τ x
  · extend_cartan cm E, Hyp.co_transform R τ x

end

/-! ## Reflection and frame identities -/

lemma cv_put (t : F) (w : V3 F) : cv E (put t w) = put (φ t) (cv E w) := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [cv, Collar.put_succ]

lemma flip_matrix (w : V3 E) : Collar.border (refM w) =
    1 - (2 : E) • vecMulVec (put 0 w) (put 0 w) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Collar.border, Collar.put_succ, refM, one_apply, vecMulVec_apply,
      Collar.block_succ, Ne.symm (Fin.succ_ne_zero _)]

lemma cut_parity [CharZero E] {w : V3 E} (hw : w ⬝ᵥ w = 1) {W : R4 E}
    (hc : EE.IsCurv W) (hr : Reflects w W)
    {a b : V4 E} (ha : put 0 w ⬝ᵥ a = 0) (hb : put 0 w ⬝ᵥ b = 0) :
    cut W a b *ᵥ put 0 w = 0 := by
  let R := Collar.border (refM w)
  let u := put 0 w
  let T := cut W a b
  have rf : R = 1 - (2 : E) • vecMulVec u u := flip_matrix _
  have hu : u ⬝ᵥ u = 1 := by simp [u, Collar.dot_put, hw]
  have rfix {x : V4 E} (hx : u ⬝ᵥ x = 0) : R *ᵥ x = x := by
    rw [rf, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hx]
    simp
  have nr : R *ᵥ u = -u := by
    rw [rf, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hu]
    rw [MulOpposite.op_one, one_smul, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
  have st : Tᵀ = -T := cut_skew hc a b
  have tf : u ⬝ᵥ T *ᵥ u = 0 := by
    cartan_slots
    tensor_ring [skew_entry st]
  have rt : Rᵀ = R := by simp [rf, transpose_vecMulVec]
  have h : T = Rᵀ*T*R := by
    have q := cut_pull R W a b
    rwa [rfix ha, rfix hb, show pull R W = W from hr] at q
  apply neg_eq_self.mp
  symm
  change T *ᵥ u = -(T *ᵥ u)
  conv_lhs => rw [h, ← mulVec_mulVec, ← mulVec_mulVec, nr, mulVec_neg, mulVec_neg, rt, rfix tf]

lemma eta4_sq : (η4 (F := E)) * η4 = 1 := by
  rw [η4, diagonal_mul_diagonal]
  refine Eq.trans (congrArg diagonal ?_) (diagonal_one)
  ext i
  cases i using Fin.cases <;> simp [Collar.put_succ]

lemma eta4_symm : (η4 (F := E)).IsSymm := isSymm_diagonal _

lemma eta4_good : EE.IsMetric (η4 (F := E)) := by
  have h := congrArg det (eta4_sq (E := E))
  rw [det_mul, det_one] at h
  exact ⟨eta4_symm, ⟨⟨_,_,h,h⟩, rfl⟩⟩

lemma inv_eta4 : (η4 (F := E))⁻¹ = η4 := inv_eq_left_inv eta4_sq

lemma push_zero_wall [Cal.Circle F] {x : V4 F} (hz : z x = 0)
    {A : M4 E} (ha : Aᵀ = -A) (hh : A *ᵥ s E x = 0) :
    push x A = 0 := by
  rw [push_eq, L, Z, hz, map_zero, zero_div, zero_smul, zero_sub, Matrix.neg_mul,
    vecMulVec_mul, ← mulVec_transpose, ha, neg_mulVec, hh, neg_zero,
    show vecMulVec (N0 E x) (0 : V4 E) = 0 by ext; simp [vecMulVec_apply]]
  simp

lemma eval2_cv (B : Form2 E) (a b : V4 F) :
    eval2 B (cv E a) (cv E b) = eval2 B a b := by
  unfold eval2
  simp only [cv, Function.comp_apply, ← map_mul, algebraMap_smul]

variable (E)

/-- Frame covector dz. -/
def d (x : V4 F) : V4 E := (fr E x)ᵀ *ᵥ v E x

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Cal.Circle F] [CircleLaw F] [Hyp.API]

lemma cofr_metric (x : V4 F) : (cofr E x)ᵀ * η4 * cofr E x = base E x := by
  extend_cartan cm E, Hyp.co_metric x

lemma cofr_inv (x : V4 F) : cofr E x * (base E x)⁻¹ * (cofr E x)ᵀ = η4 := by
  rw [inverse_pull (cofr_metric E x) (good E x), inv_eta4]

lemma inv_base (x : V4 F) : (base E x)⁻¹ = fr E x * η4 * (fr E x)ᵀ := by
  rw [← inverse_pull (fr_metric E x) eta4_good, inv_eta4]

lemma d_put (x : V4 F) : d E x = put 0 (cv E (-Hyp.spatial x)) := by
  have h := congrArg (cv E) (Hyp.v_frame x)
  rw [cv_put, map_zero, cv_vecMul, ← mulVec_transpose] at h
  exact h

lemma d_dual (x : V4 F) : η4 *ᵥ d E x = d E x := by
  ext i
  cases i using Fin.cases <;> simp [d_put, η4, mulVec_diagonal, Collar.put_succ]

lemma s_frame (x : V4 F) : cofr E x *ᵥ s E x = d E x := by
  rw [← sharp, inv_base, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    co_fr, Matrix.one_mul, ← mulVec_mulVec]
  exact d_dual E x

lemma d_wall {x : V4 F} (hz : z x = 0) :
    d E x = -(put 0 (cv E (tail x))) := by
  have f : Collar.factor (tail x) = 1 := sub_eq_zero.mp hz
  rw [d_put, Hyp.spatial, f, one_smul]
  ext i
  cases i using Fin.cases <;> simp [Collar.put_succ, cv]

lemma flux_trace [Collar.Theory] {x : V4 F} (H : M4 E) {W} (hz : z x = 0)
    (hw : IsW W) (hr : Reflects (cv E (tail x)) W) :
    TraceZero (tail x) (fluxAt x H W) := by
  let := Algebra.charZero_of_charZero F E
  let w := cv E (tail x)
  have hu : w ⬝ᵥ w = 1 := by
    unfold w
    rw [← cv_dot, FG.z_eq_zero.mp hz, map_one]
  have tg {a : V4 F} (ha : tail x ⬝ᵥ tail a = 0) :
      put 0 w ⬝ᵥ (cofr E x *ᵥ cv E a) = 0 := by
    have l : Hyp.v x ⬝ᵥ a = 0 := by
      conv_lhs => rhs; rw [← Collar.put_tail a]
      rw [Hyp.v, Collar.dot_put, smul_dotProduct, ha, smul_zero, zero_mul, add_zero]
    have k : d E x ⬝ᵥ (cofr E x *ᵥ cv E a) = 0 := by
      rw [d, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, fr_co,
        one_mulVec, v, ← cv_dot, l, map_zero]
    rwa [d_wall E hz, neg_dotProduct, neg_eq_zero] at k
  intro a b ha hb
  rw [← eval2_cv, eval_flux, full, hz, zero_smul, add_zero]
  apply push_zero_wall hz (cut_skew (disk_curv x hw) _ _)
  change cut (pull (cofr E x) W) _ _ *ᵥ _ = _
  rw [cut_pull, ← mulVec_mulVec, ← mulVec_mulVec, s_frame, d_wall E hz, mulVec_neg,
    cut_parity hu ((isW_iff _).mp hw).1 hr (tg ha) (tg hb), neg_zero, mulVec_zero]

/-! ## Mixed block and canonical form -/

section
variable {x : V4 F} (hz : z x ≠ 0)
include hz

lemma eN : (e E x)ᵀ *ᵥ N0 E x = 0 := by
  rw [N0, n_eq hz, mulVec_smul, mulVec_smul, mulVec_transpose,
    ← (eta_symm E).eq, mulVec_transpose, X_e E hz, smul_zero]

lemma NX : N0 E x ⬝ᵥ X E x = -Z E x := by
  rw [dotProduct_comm, N0, n_eq hz, mulVec_smul, dotProduct_smul,
    X_dot E hz, smul_eq_mul, mul_neg_one]

lemma eU : (e E x)ᵀ * U E x = 1 := by
  have he : vecMulVec (0 : V4 E) (s E x) = 0 := by ext; simp [vecMulVec_apply]
  rw [← eJ E hz, J_eq, Matrix.mul_sub, Matrix.mul_smul,
    mul_vecMulVec, eN E hz, he, smul_zero, sub_zero]

variable {E}

lemma push_X {A : M4 E} (ha : Aᵀ = -A) :
    push x A *ᵥ X E x = 0 := by
  rw [X_eq, mulVec_smul, (push_projects_regular hz ha).1, smul_zero]

lemma push_e {A : M4 E} (ha : Aᵀ = -A) :
    (e E x)ᵀ * push x A * e E x = Z E x • A := by
  rw [push_regular hz ha, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, eJ E hz, Matrix.one_mul, Matrix.mul_assoc]
  rw [← transpose_transpose (e E x), ← transpose_mul, eJ E hz, transpose_one, Matrix.mul_one]

lemma push_ee {A : M4 E} (ha : Aᵀ = -A) :
    (ee E x)ᵀ * push x A * ee E x = (Z E x)⁻¹ • A := by
  rw [ee_eq, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    push_e hz ha, inv_smul_smul₀ (Z_ne E hz)]

omit hz in
def mixed (x : V4 F) (a : V4 E) :=
  vecMulVec (N0 E x) (U E x *ᵥ a) - vecMulVec (U E x *ᵥ a) (N0 E x)

lemma mixed_X (a : V4 E) :
    (ee E x)ᵀ *ᵥ (mixed x a *ᵥ X E x) = a := by
  rw [ee_eq, transpose_smul, smul_mulVec, mulVec_mulVec, mixed, Matrix.mul_sub,
    mul_vecMulVec, mul_vecMulVec, eN E hz, mulVec_mulVec, eU E hz, one_mulVec, sub_mulVec,
    vecMulVec_mulVec, vecMulVec_mulVec, NX E hz]
  ext
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_mul, mul_neg, zero_sub, neg_neg]
  rw [mul_comm _ (Z E x), inv_mul_cancel_left₀ (Z_ne E hz)]

lemma mixed_ee (a : V4 E) :
    (ee E x)ᵀ * mixed x a * ee E x = 0 := by
  rw [ee_eq, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, mixed,
    Matrix.mul_sub, mul_vecMulVec, mul_vecMulVec, Matrix.sub_mul, vecMulVec_mul, vecMulVec_mul,
    ← mulVec_transpose (e E x) (N0 E x), eN E hz]
  simp

omit [Streets F] [Spots F F] [City F] [Laws F F] [CircleLaw F] [Hyp.API] in
lemma pitch_X {B : M5 E} (hb : Skew B) :
    pitch x B = Z E x ^ 2 • ((ee E x)ᵀ *ᵥ (B *ᵥ X E x)) := by
  let := Algebra.charZero_of_charZero F E
  change (dn E x)ᵀ *ᵥ (B *ᵥ n E x) = _
  rw [ee_eq, transpose_smul, smul_mulVec, smul_smul, sq, mul_assoc,
    mul_inv_cancel₀ (Z_ne E hz), mul_one, e_eq, transpose_sub, transpose_vecMulVec,
    sub_mulVec, vecMulVec_mulVec, hb.self]
  rw [n_eq hz, mulVec_smul, mulVec_smul]
  simp

variable [Algebra ℚ E] [Spots F E] (h : Disk F E)

omit hz [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Cal.Circle F] [CircleLaw F] [Hyp.API] in
lemma skew_beta (i) : (beta h x i)ᵀ = -beta h x i := by
  unfold beta; dsimp only
  rw [transpose_sub, transpose_transpose, neg_sub]

omit hz [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [CircleLaw F] [Hyp.API] in
lemma split_form (i) :
    form h x i = mixed x (alpha h x i) + push x (beta h x i) := by
  unfold form; dsimp only
  rw [transpose_vecMulVec]; rfl

lemma form_X (i) :
    (ee E x)ᵀ *ᵥ (form h x i *ᵥ X E x) = alpha h x i := by
  rw [split_form, add_mulVec, push_X hz (skew_beta h i), add_zero, mixed_X hz]

lemma form_ee (i) :
    (ee E x)ᵀ * form h x i * ee E x = (Z E x)⁻¹ • beta h x i := by
  rw [split_form, Matrix.mul_add, Matrix.add_mul, mixed_ee hz,
    zero_add, push_ee hz (skew_beta h i)]

lemma seed_form_regular (hs : (h x).IsSymm) : seed (form h) x = h x := by
  let := Algebra.charZero_of_charZero F E
  ext i j
  rw [seed, seedAt, of_apply, pitch_X hz (skew1_form _ _ _),
    pitch_X hz (skew1_form _ _ _), form_X hz, form_X hz, alpha, stripM_of_ne hz,
    ← algebraMap_smul E ((z x ^ 2)⁻¹), map_inv₀, map_pow]
  simp only [Z, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hs.apply i j]
  have hz' : φ (z x) ≠ 0 := Z_ne E hz
  field_simp
  ring

end

lemma dn_s (x : V4 F) :
    dn E x *ᵥ s E x = (-Z E x) • cv E (Hyp.pair 0 0 (Hyp.spatial x)) := by
  have h : Hyp.dn x *ᵥ Hyp.vsharp x = (-z x) • Hyp.pair 0 0 (Hyp.spatial x) := by
    rw [Hyp.dn_radial, Hyp.m, Hyp.n]
    ext i
    cases i using Fin.cases with
    | zero => simp [Hyp.pair]
    | succ i => cases i using Fin.cases <;> simp [Hyp.pair, Collar.put_succ]
  extend_cartan cv E, h

variable [Spots F E] [Laws F E] [Collar.Theory]

lemma dz_eq (x : V4 F) : dz E z x = v E x := by
  ext i
  rw [dz, D_map (Collar.nice_z _), Hyp.D_z]; rfl

variable {E}

lemma rate_eq (x : V4 F) (b : V4 F → M5 E) :
    dz E z x ⬝ᵥ generator b x = z x • rate b x := by
  rw [dz_eq, generator, dotProduct_mulVec, ← mulVec_transpose,
    (good E x).inv_isSymm.eq, sharp]
  change s E x ⬝ᵥ (dn E x)ᵀ *ᵥ (b x *ᵥ n E x) =
    z x • -(cv E (Hyp.pair 0 0 (Hyp.spatial x)) ⬝ᵥ b x *ᵥ n E x)
  rw [dotProduct_mulVec, vecMul_transpose, dn_s, smul_dotProduct, neg_smul, smul_neg,
    Z, algebraMap_smul]

lemma nice_U (x : V4 F) : niceM (U E) x :=
  ((niceM.const _).mul (nice_dn x)).mul (nice_base.inv metric_base.det_ne)

variable {x : V4 F} {h : Disk F E} [Algebra ℚ E]

omit [Cal.Circle F] [CircleLaw F] [Hyp.API] [Algebra ℚ E] in
lemma order_alpha (ho : OrderM 3 h x) : OrderM 1 (alpha h) x :=
  have h' : OrderM 1 (stripM 2 h) x := fun i j => (ho i j).strip_lower (m := 2)
  h'.smul (Order.of_nice (nice_const _))

lemma nice_beta (ha : niceM (alpha h) x) (i) :
    niceM (fun y => beta h y i) x := by
  have hv : niceV (v E) x := fun i => nice_map (Hyp.nice_v x i)
  have hs : niceV (s E) x := fun i => nice_map (Hyp.nice_vsharp x i)
  intro j k
  have l (j k) :=
    (((nice_map (Collar.nice_z x)).mul (metric_base.nice_nabla ha k i j)).add
      ((hv k).mul (ha i j))).sub ((nice_base k i).mul (ha.mulVec hs j))
  exact (l j k).sub (l k j)

lemma form_regular (ho : OrderM 3 h x) :
    nice1 (form h) x ∧ (z x = 0 → form h x = 0) := by
  have oa := order_alpha ho
  have ha := oa.nice
  constructor
  · have hn : niceV (N0 E) x := (niceM.const _).mulVec (nice_n x)
    intro i
    have hb : niceV (fun y => U E y *ᵥ alpha h y i) x := (nice_U x).mulVec (ha i)
    intro j k
    exact (((hn j).mul (hb k)).sub ((hn k).mul (hb j))).add
      (nice_push (nice_beta ha i) j k)
  · intro hz
    funext i
    have h0 := oa.eq_zero hz (by decide)
    have b0 : beta h x i = 0 := by
      ext; simp [beta, hz, h0]
    rw [split_form, b0, h0]
    change mixed x 0 + push x 0 = 0
    ext; simp [mixed, push]

lemma seed_left (hx : 0 ≤ z x) (ho : OrderM 3 h x) (hs : SymSide h x) :
    seed (form h) x = h x :=
  side_eqM (nice_seed (form_regular ho).1) hs.nice hx
    ((side_pos.and hs.symm).mono fun _ p => seed_form_regular p.1.ne' h p.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Cartan
