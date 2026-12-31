module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane.FifthScatterPlaneDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Collision
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthPullFormula
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Collision
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

/-!
# Plane waves: algebraic preliminaries

* Minkowski helicity geometry and the common totally null plane (Pole).
* The plane prescription is polynomial given the intermediate denominators;
  bounds, continuity, multilinearity.
* Linear covariance in harmonic gauge.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane.Proof

set_option autoImplicit false

open scoped ER.Tensor

open ER
open Complex (I)

variable {n : ℕ}

@[expose] public section

abbrev V := Four ℂ
abbrev T := Ten ℂ

/-! ## Minkowski pairing -/

section
variable {R : Type} [CommRing R] [Algebra ℚ R]

lemma unpack_eta :
    unpack (eta : Ten R) = fun i j => if i = j then (if i = 0 then -1 else 1) else 0 := by
  apply unpack_pack_eq
  intro i j
  by_cases h : i = j
  · subst j; rfl
  rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma eta_inv : Raw.IsInv (eta : Ten R) eta := by
  intro i j
  simp only [unpack_eta, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split_ifs <;> simp

lemma det_eta : Raw.det (eta : Ten R) = -1 := by
  have : Raw.matrix eta = Matrix.diagonal (fun i => if i = 0 then (-1 : R) else 1) := by
    ext i j
    simp only [Raw.matrix, Matrix.of_apply, unpack_eta, Matrix.diagonal_apply]
  simp [Raw.det, this]

lemma mv_eta (x : Four R) (i : Fin 4) :
    Raw.mv eta x i = if i = 0 then -x i else x i := by
  simp only [Raw.mv, unpack_eta, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    one_mul, neg_mul]

/-- Tensor square. -/
def sqr (x : Four R) := Raw.symMul x x

lemma sqr_val (x : Four R) (i j) : sqr x s(i, j) = x i * x j :=
  congrFun (congrFun (unpack_pack_eq (fun _ _ => mul_comm ..)) i) j

end

lemma half_complex : (half : ℂ) = 1/2 := by
  linear_combination (half_add_half (R := ℂ)) / 2

def B (x y : V) : ℂ := Raw.bil eta x y

lemma B_comm (x y : V) : B x y = B y x := Raw.bil_comm _ _ _
lemma B_dot (x y : V) : B x y = x ⬝ᵥ Raw.mv eta y := (Raw.dot_mv ..).symm

lemma B_add₁ (x y z : V) : B (x+y) z = B x z + B y z := by simp only [B_dot, add_dotProduct]
lemma B_add₂ (x y z : V) : B x (y+z) = B x y + B x z := by
  simpa only [B_comm _ x] using B_add₁ y z x

lemma B_sub₁ (x y z : V) : B (x-y) z = B x z - B y z := by simp only [B_dot, sub_dotProduct]
lemma B_sub₂ (x y z : V) : B x (y-z) = B x y - B x z := by
  simpa only [B_comm _ x] using B_sub₁ y z x

lemma B_smul₁ (c : ℂ) (x y : V) : B (c • x) y = c * B x y := by
  simp only [B_dot, smul_dotProduct, smul_eq_mul]
lemma B_smul₂ (x : V) (c : ℂ) (y : V) : B x (c • y) = c * B x y := by
  simpa only [B_comm _ x] using B_smul₁ c y x

lemma B_neg₁ (x y : V) : B (-x) y = -B x y := by simp only [B_dot, neg_dotProduct]
lemma B_neg₂ (x y : V) : B x (-y) = -B x y := by rw [B_comm, B_neg₁, B_comm]

lemma B_star (x y : V) : B (star x) (star y) = star (B x y) := by
  simp [B_dot, dotProduct, mv_eta, apply_ite (starRingEnd ℂ)]

def up (x : X 4) : V := fun i => x i

lemma B_up (x y : X 4) : B (up x) (up y) = (mink 3).bil x y := by
  simp [B, Raw.bil, up, Mat.bil, unpack_eta, mink, apply_ite Complex.ofReal]

def k (L : Label) : V := up L.cov

lemma star_up (x : X 4) : star (up x) = up x := by funext; simp [up]
lemma star_k (L : Label) : star (k L) = k L := star_up _

lemma B_cons (s t : ℝ) (x y : X 3) :
    B (up (X.cons s x)) (up (X.cons t y)) = ((-s*t + x ⬝ᵥ y : ℝ) : ℂ) := by
  rw [B_dot]
  simp only [dotProduct, mv_eta, up, Fin.sum_univ_succ (n := 3)]
  simp

abbrev frame (L : Label) : Basis2 ℂ := complexify (axes L)

variable {L M : Label}

lemma star_frame (L : Label) (j) : star (frame L j) = frame L j := star_up _

lemma mv_frame (L : Label) (j) : Raw.mv eta (frame L j) = frame L j := by
  funext i
  rw [mv_eta]; split
  · subst i; fin_cases j <;> simp [frame, axes, complexify]
  rfl

lemma B_frame (L : Label) (j) (x) : B x (frame L j) = x ⬝ᵥ frame L j := by rw [B_dot, mv_frame]

lemma null (h : L.Ok) : B (k L) (k L) = 0 := by rw [k, B_up, h.null_cov, Complex.ofReal_zero]

lemma B_ne (h : L.Ok) (g : M.Ok) (d : L.dir ≠ M.dir) : B (k L) (k M) ≠ 0 := by
  rw [k, k, B_up]; exact_mod_cast h.bil_cov_ne g d

lemma frame_zero (L : Label) : frame L 0 = up (X.cons 0 L.e₁) := rfl
lemma frame_one (L : Label) : frame L 1 = up (X.cons 0 L.e₂) := rfl

lemma ortho (h : L.Ok) (i j) :
    B (frame L i) (frame L j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [frame_zero, frame_one, B_cons, h.e₁_dot_e₁, h.e₁_dot_e₂, h.e₂_dot_e₁, h.e₂_dot_e₂]

lemma ker (h : L.Ok) (j) : B (k L) (frame L j) = 0 := by
  fin_cases j <;> simp [frame_zero, frame_one, k, Label.cov, B_cons, smul_dotProduct,
    h.dir_dot_e₁, h.dir_dot_e₂]

lemma screen (h : L.Ok) : Raw.Screen eta (k L) (frame L) :=
  ⟨fun i => by rw [← B_frame, ker h], ortho h⟩

lemma screen_mul (h : L.Ok) (c : ℂ) : Raw.Screen eta (c • k L) (frame L) :=
  ⟨fun i => by rw [← B_frame, B_smul₁, ker h, mul_zero], ortho h⟩

lemma partner (h : L.Ok) :
    ∃ v, Raw.PairNull eta (k L) v ∧ Raw.Screen eta v (frame L) := by
  refine ⟨(2*(L.freq : ℂ))⁻¹ • up (X.cons 1 L.dir), ⟨null h, ?_, ?_⟩, ⟨?_, ortho h⟩⟩
  · change B _ _ = 0
    rw [B_smul₁, B_smul₂, B_cons]; simp [h.dir_dot_dir]
  · change B _ _ = 1
    rw [B_smul₂, k, Label.cov, B_cons, smul_dotProduct, h.dir_dot_dir, smul_eq_mul]
    push_cast
    have : (L.freq : ℂ) ≠ 0 := by exact_mod_cast h.freq_ne
    field_simp
    ring
  · intro i
    rw [← B_frame, B_smul₁]
    fin_cases i <;> simp [frame_zero, frame_one, B_cons, h.dir_dot_e₁, h.dir_dot_e₂]

lemma transverse (h : L.Ok) {x y : V} (hx : B x (k L) = 0) (hy : B y (k L) = 0) :
    B x y =
      B x (frame L 0) * B y (frame L 0) +
      B x (frame L 1) * B y (frame L 1) := by
  obtain ⟨v, hv, hs⟩ := partner h
  simp only [B_frame]
  unfold B
  rw [Raw.decomposition eta_inv hv (screen h) hs]
  ein_tensor [B, Raw.symMul, Raw.mv, Raw.bil, dotProduct] with [hx, hy]

/-! ## Reading helicities and gauge tensors -/

lemma symC_linear (p : V) : IsLinearMap ℂ (Raw.symC eta p) := Raw.symC_linear ..
lemma symJ_linear (p : V) : IsLinearMap ℂ (Raw.symJ eta p) := Raw.symJ_linear ..

def lc (p : V) : T →ₗ[ℂ] V := (symC_linear p).mk' _
def jop (p : V) : V →ₗ[ℂ] T := (symJ_linear p).mk' _

lemma lc_apply (p v) : lc p v = Raw.symC eta p v := rfl
lemma jop_apply (p v) : jop p v = Raw.symJ eta p v := rfl

lemma lorenz_iff (L : Label) (x : T) : Lorenz L x ↔ lc (k L) x = 0 := Iff.rfl

lemma lc_mul (c : ℂ) (p : V) (x : T) : lc (c • p) x = c • lc p x := by
  ein_tensor [lc_apply, Raw.symC, Raw.mv]

lemma jop_mul (c : ℂ) (p v : V) : jop (c • p) v = c • jop p v := by
  ein_tensor [jop_apply, Raw.symJ, Raw.symMul]

lemma lc_symMul (p v : V) : lc p (Raw.symMul p v) = (half * B p p) • v := by
  ein_tensor [lc_apply, Raw.symC, Raw.mv, Raw.tr, Raw.symMul, B, Raw.bil]

lemma gauge_symMul (p v : V) : ∃ w, Raw.symMul p v = jop p w := by
  refine ⟨(half : ℂ) • Raw.mv eta v, ?_⟩
  rw [map_smul, jop_apply, Raw.symJ, eta_inv.mv_mv, smul_smul]
  rw [mul_two, half_add_half, one_smul]

def ι : Hel → ℂ
  | .pos => -I
  | .neg => I

lemma split_apply (x j) : split x j = (x 0 - ι j * x 1) / 2 := by
  cases j <;> simp [split, ι]

lemma read_linear (e : Basis2 ℝ) : IsLinearMap ℂ (read e) :=
  ((split_linear.mk' _).comp ((Raw.readTT_linear (complexify e)).mk' _)).isLinear

def listen (L : Label) : T →ₗ[ℂ] Amp := (read_linear (axes L)).mk' _

lemma listen_apply (L : Label) (x : T) : listen L x = split (Raw.readTT (frame L) x) := rfl

lemma listen_symMul (h : L.Ok) (c : ℂ) (v : V) :
    listen L (Raw.symMul (c • k L) v) = 0 := by
  obtain ⟨w, hw⟩ := gauge_symMul (c • k L) v
  rw [hw, jop_apply, listen_apply, Raw.readTT_symJ (screen_mul h c)]
  exact map_zero (split_linear.mk' _)

lemma gauge_of_listen (h : L.Ok) {x : T} (hx : Lorenz L x) (he : listen L x = 0)
    {c : ℂ} (hc : c ≠ 0) : ∃ v, x = jop (c • k L) v := by
  obtain ⟨v, hv, -⟩ := partner h
  have q := Raw.gauge_of_read_zero eta_inv hv (screen h) hx (helicities.map_eq_zero_iff.mp he)
  refine ⟨c⁻¹ • Raw.readX eta (k L) v x, ?_⟩
  rw [jop_mul, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  exact q

lemma ι_sq (j) : ι j ^ 2 = -1 := by cases j <;> simp [ι]
lemma ι_flip (j) : ι j.flip = -ι j := by cases j <;> simp [ι, Hel.flip]
lemma star_ι (j) : star (ι j) = -ι j := by cases j <;> simp [ι]

lemma flip_flip (j : Hel) : j.flip.flip = j := by cases j <;> rfl
lemma flip_ne (j : Hel) : j.flip ≠ j := by cases j <;> decide

lemma sqr_lorenz {x} (hx : B x x = 0) (h : B x (k L) = 0) : Lorenz L (sqr x) := by
  rw [lorenz_iff]
  ein_tensor [lc_apply, Raw.symC, Raw.mv, Raw.tr, sqr_val, B, Raw.bil] with [hx, h]

lemma bil_sqr (x) (L : Label) (i j) :
    Raw.bil (sqr x) (frame L i) (frame L j) = B x (frame L i) * B x (frame L j) := by
  rw [B_frame, B_frame]
  ein_tensor [Raw.bil, sqr_val, dotProduct]

lemma listen_sqr {x} {i} {z} (h₁ : B x (frame L 0) = z) (h₂ : B x (frame L 1) = ι i * z)
    (j : Hel) : listen L (sqr x) j = if j = i then z^2 else 0 := by
  rw [listen_apply, Raw.readTT, bil_sqr, bil_sqr, bil_sqr, h₁, h₂, half_complex]
  simp only [split_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  split
  · subst j; linear_combination -3 / 4 * z ^ 2 * ι_sq i
  · have : j = i.flip := by cases i <;> cases j <;> first | rfl | contradiction
    rw [this, ι_flip]
    linear_combination z ^ 2 * ι_sq i / 4

def circ (L : Label) (i : Hel) : V := frame L 0 + ι i • frame L 1

lemma pol_sqr (L : Label) (i : Hel) : pol L i = sqr (circ L i) := by
  have u : basis i 0 = 1 := by cases i <;> rfl
  have v : basis i 1 = ι i := by cases i <;> rfl
  change Raw.liftTT eta (frame L) (basis i) = _
  simp only [Raw.liftTT, mv_frame, u, v]
  ein_tensor [Raw.symMul, sqr_val, circ] with [ι_sq i]

lemma circ_zero (h : L.Ok) (i) : B (circ L i) (frame L 0) = 1 := by
  simp [circ, B_add₁, B_smul₁, ortho h]
lemma circ_one (h : L.Ok) (i) : B (circ L i) (frame L 1) = ι i := by
  simp [circ, B_add₁, B_smul₁, ortho h]

lemma circ_ker (h : L.Ok) (i) : B (k L) (circ L i) = 0 := by
  simp [circ, B_add₂, B_smul₂, ker h]

lemma circ_null (h : L.Ok) (i) : B (circ L i) (circ L i) = 0 := by
  conv_lhs => arg 2; unfold circ
  rw [B_add₂, B_smul₂, circ_zero h, circ_one h, ← pow_two, ι_sq, add_neg_cancel]

lemma star_circ (L : Label) (i) : star (circ L i) = circ L i.flip := by
  rw [circ, star_add, star_smul, star_ι, star_frame, star_frame, circ, ι_flip]

lemma circ_star (h : L.Ok) (i) : B (circ L i) (star (circ L i)) = 2 := by
  rw [star_circ]
  conv_lhs => arg 2; unfold circ
  rw [ι_flip, B_add₂, B_smul₂, circ_one h, circ_zero h,
    neg_mul, ← pow_two, ι_sq]
  norm_num

lemma pol_lorenz (h : L.Ok) (i) : Lorenz L (pol L i) := by
  rw [pol_sqr]
  exact sqr_lorenz (circ_null h i) ((B_comm ..).trans (circ_ker h i))

lemma listen_pol (h : L.Ok) (i j) : listen L (pol L i) j = if j = i then 1 else 0 := by
  rw [pol_sqr, listen_sqr (i := i) (circ_zero h _) (by rw [circ_one h, mul_one]), one_pow]

lemma star_sqr (x : V) : star (sqr x) = sqr (star x) := by
  apply ext_ten
  intro i j
  change star (sqr x s(i, j)) = sqr (star x) s(i, j)
  simp [sqr_val]

lemma star_pol (L : Label) (i) : star (pol L i) = pol L i.flip := by
  rw [pol_sqr, pol_sqr, star_sqr, star_circ]

def signed (i : Fin n) (j : Hel) := if Far.sign i < 0 then j.flip else j

lemma signed_signed (i : Fin n) (j : Hel) : signed i (signed i j) = j := by
  unfold signed; split
  · rw [flip_flip]
  · rfl

lemma signed_eq (i : Fin n) (a b) : a = signed i b ↔ b = signed i a := by
  constructor <;> rintro rfl <;> rw [signed_signed]

lemma input_eq (P : Collision n) (hv) :
    input P hv = fun i => pol (P.leaf i) (signed i (hv i)) := by
  funext i j
  unfold input signed Far.signAct
  split
  · exact congrFun (star_pol ..) j
  · rfl

abbrev Inputs (n : ℕ) := Fin n → T

def Physical (P : Collision n) (v : Inputs n) : Prop := ∀ i, Lorenz (P.leaf i) (v i)

/-! ## A common null plane

Fix reference direction M and helicity i. The totally null complex plane
spanned by M and a circular covector e of helicity i.flip at M gives
representatives of helicity i at every *other* ray.
-/

structure Pole where
  label : Label
  ok : label.Ok
  hel : Hel

namespace Pole

variable (p : Pole)

abbrev m : V := k p.label

def e : V := circ p.label p.hel.flip

/-- Transverse covector at `q`. -/
def u (q : V) : V := B p.m q • p.e - B p.e q • p.m

lemma mm : B p.m p.m = 0 := null p.ok
lemma me : B p.m p.e = 0 := circ_ker p.ok _
lemma em : B p.e p.m = 0 := (B_comm ..).trans p.me
lemma ee : B p.e p.e = 0 := circ_null p.ok _

lemma u_perp (x : V) : B (p.u x) x = 0 := by rw [u, B_sub₁, B_smul₁, B_smul₁]; ring

lemma u_neg (x : V) : p.u (-x) = -p.u x := by simp only [u, B_neg₂, neg_smul]; abel

lemma e_listen (j) : listen p.label (sqr p.e) j = if j = p.hel.flip then 1 else 0 := by
  rw [e, ← pol_sqr, listen_pol p.ok]

private lemma minors {D : Mat 3} (h : D.IsRot) :
    (D 2 2-1)*(D 0 0+D 1 1) = D 0 2*D 2 0 + D 1 2*D 2 1 ∧
    (D 2 2-1)*(D 0 1-D 1 0) = D 0 2*D 2 1 - D 1 2*D 2 0 := by
  have e (i j) : D.toMatrix.adjugate i j = D j i := by
    have det : D.toMatrix.det = 1 := h.2
    have f := congrFun (congrFun h.inv_eq i) j
    rwa [Mat.inv, Matrix.inv_def, det, Ring.inverse_one, one_smul] at f
  rw [Matrix.adjugate_fin_three] at e
  have a : D 1 1*D 2 2-D 1 2*D 2 1 = D 0 0 := e 0 0
  have b : D 0 0*D 2 2-D 0 2*D 2 0 = D 1 1 := e 1 1
  have c : -(D 0 1*D 2 2)+D 0 2*D 2 1 = D 1 0 := e 0 1
  have d : -(D 1 0*D 2 2)+D 1 2*D 2 0 = D 0 1 := e 1 0
  constructor
  · linear_combination a + b
  · linear_combination d - c

private def entry (D : Mat 3) (i j : Fin 3) : ℂ :=
  (((D 2 2-1)*D i j - D i 2*D 2 j : ℝ) : ℂ)

lemma orientation (h : L.Ok) :
    B (p.u (k L)) (frame L 1) = ι p.hel * B (p.u (k L)) (frame L 0) := by
  let D := p.label.rows.mm L.rows.tp
  obtain ⟨a, b⟩ := minors (D := D) (p.ok.2.mm h.2.tp)
  have t : entry D 1 1 = -entry D 0 0 := by
    unfold entry; norm_cast; linear_combination a
  have s : entry D 0 1 = entry D 1 0 := by
    unfold entry; norm_cast; linear_combination b
  have row (Q : Label) (j : Fin 2) :
      frame Q j = up (X.cons 0 (Q.rows j.castSucc)) := by fin_cases j <;> rfl
  have dir (Q : Label) : Q.dir = Q.rows 2 := rfl
  have r (i j) : p.label.rows i ⬝ᵥ L.rows j = D i j := rfl
  have proj (j : Fin 2) : B (p.u (k L)) (frame L j) =
      p.label.freq * (L.freq : ℂ) * (entry D 0 j.castSucc - ι p.hel * entry D 1 j.castSucc) := by
    simp only [u, e, circ, ι_flip, B_sub₁, B_add₁, B_smul₁]
    simp only [row, m, k, Label.cov, dir, B_cons, smul_dotProduct, dotProduct_smul, r,
      smul_eq_mul, entry, Fin.castSucc_zero, Fin.castSucc_one]
    push_cast; ring

  rw [proj, proj, Fin.castSucc_zero, Fin.castSucc_one, t, s]
  linear_combination p.label.freq * (L.freq : ℂ) * entry D 1 0 * ι_sq p.hel

/-- Complex polarization factor at any other ray. -/
def α (L : Label) := B (p.u (k L)) (frame L 0) ^ 2

lemma u_listen (h : L.Ok) (j) :
    listen L (sqr (p.u (k L))) j = if j = p.hel then p.α L else 0 :=
  listen_sqr rfl (p.orientation h) j

lemma star_m : star p.m = p.m := star_k _

lemma norm_α (h : L.Ok) : ‖p.α L‖ = ‖B p.m (k L)‖^2 := by
  let x := p.u (k L)
  have hs (i) : B (star x) (frame L i) = star (B x (frame L i)) := by rw [← B_star, star_frame]
  have hx : B x (k L) = 0 := p.u_perp _
  have hy : B (star x) (k L) = 0 := by
    calc
      _ = star (B x (k L)) := by rw [← B_star, star_k]
      _ = 0 := by rw [hx, star_zero]
  have q : B x (star x) = 2 * B p.m (k L) * star (B p.m (k L)) := by
    have t : B p.m (star p.e) = 0 := by
      calc
        _ = star (B p.m p.e) := by rw [← B_star, p.star_m]
        _ = 0 := by rw [p.me, star_zero]
    have e : B p.e (star p.e) = 2 := circ_star p.ok _
    simp only [x, u, star_sub, star_smul, B_sub₁, B_sub₂, B_smul₁, B_smul₂, t, e,
      p.star_m, p.em, p.mm]
    ring

  have ori : B x (frame L 1) = _ := p.orientation h
  rw [transverse h hx hy, hs, hs, ori, star_mul, star_ι] at q
  rw [α, norm_pow]
  change ‖B x (frame L 0)‖^2 = _
  rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_pow,
    ← Complex.mul_conj', ← Complex.mul_conj']
  simp only [← Complex.star_def]
  linear_combination
    (q + B x (frame L 0) * star (B x (frame L 0)) * ι_sq p.hel) / 2

lemma α_ne (h : L.Ok) (d : p.label.dir ≠ L.dir) : p.α L ≠ 0 := by
  rw [← norm_ne_zero_iff, p.norm_α h]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (B_ne p.ok h d))

lemma norm_skew (h : L.Ok) (g : M.Ok) :
    ‖B (p.u (k L)) (k M)‖^2 =
      ‖B p.m (k L)‖ * ‖B p.m (k M)‖ * ‖2 * B (k L) (k M)‖ := by
  let v := B p.m (k L) • k M - B p.m (k M) • k L
  have real : star v = v := by simp only [v, star_sub, star_smul, ← B_star, p.star_m, star_k]
  have t : B v p.m = 0 := by rw [B_comm]; simp only [v, B_sub₂, B_smul₂]; ring
  have skew : B (p.u (k L)) (k M) = B v p.e := by
    rw [B_comm v]
    simp only [u, v, B_sub₁, B_smul₁, B_sub₂, B_smul₂]
    ring
  have q : B v p.e * star (B v p.e) = B v v := by
    rw [← B_star, real, transverse p.ok t t]
    rw [e, star_circ, flip_flip]
    simp only [circ, B_add₂, B_smul₂, ι_flip]
    linear_combination -(B v (frame p.label 1))^2 * ι_sq p.hel

  have len : B v v = -(B p.m (k L) * B p.m (k M) * (2 * B (k L) (k M))) := by
    simp only [v, B_sub₁, B_smul₁, B_sub₂, B_smul₂, null h, null g]
    rw [B_comm (k M) (k L)]
    ring
  rw [len] at q
  rw [skew, pow_two]
  simpa only [norm_mul, norm_star, norm_neg] using congrArg norm q

end Pole

/-! ## Momenta and symbols -/

open Finset

abbrev Subs (n : ℕ) := Finset (Fin n)

def leg (P : Collision n) (i : Fin n) : V :=
  (Far.sign i : ℂ) • k (P.leaf i)

def mom (P : Collision n) (s : Subs n) := ∑ i ∈ s, leg P i

def freq (P : Collision n) (s : Subs n) := ∑ i ∈ s, weights P i

abbrev sym (P : Collision n) := symbol (weights P)

lemma sign_ne (i : Fin n) : (Far.sign i : ℂ) ≠ 0 := by
  unfold Far.sign; split <;> norm_num

lemma weights_eq (P : Collision n) (i) : weights P i = I • leg P i := by
  funext a
  simp only [weights, leg, k, up, Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma mom_one (P : Collision n) (i) : mom P {i} = leg P i := sum_singleton ..

lemma freq_eq (P : Collision n) (s) : freq P s = I • mom P s := by
  simp only [freq, weights_eq, mom, Finset.smul_sum]

lemma freq_one (P : Collision n) (i) :
    freq P {i} = (I * Far.sign i) • k (P.leaf i) := by rw [freq_eq, mom_one, leg, smul_smul]

lemma sym_freq (P : Collision n) (s) :
    sym P s = B (freq P s) (freq P s) := rfl

lemma sym_mom (P : Collision n) (s) :
    sym P s = -B (mom P s) (mom P s) := by
  rw [sym_freq, freq_eq, B_smul₁, B_smul₂, ← mul_assoc, ← pow_two, Complex.I_sq, neg_one_mul]

lemma mom_union (P : Collision n) {s t} (h : Disjoint s t) :
    mom P (s ∪ t) = mom P s + mom P t := sum_union h

variable {P : Collision n}

lemma mom_full (h : P.Ok) : mom P univ = k P.out := by
  funext i
  simp only [mom, leg, k, up, ← h.resonance, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [zsmul_eq_mul]
  push_cast; rfl

lemma freq_full (h : P.Ok) : freq P univ = I • k P.out := by rw [freq_eq, mom_full h]

lemma sym_full (h : P.Ok) : sym P univ = 0 := by rw [sym_mom, mom_full h, null h.out, neg_zero]

lemma leg_null (h : P.Ok) (i) : B (leg P i) (leg P i) = 0 := by
  simp [leg, B_smul₁, B_smul₂, null (h.leaf i)]

lemma sym_one (h : P.Ok) (i) : sym P {i} = 0 := by rw [sym_mom, mom_one, leg_null h, neg_zero]

lemma sym_pair (h : P.Ok) {i j} (d : i ≠ j) :
    sym P {i, j} = -(2 * B (leg P i) (leg P j)) := by
  rw [sym_mom, mom, sum_pair d, B_add₁, B_add₂, B_add₂, leg_null h, leg_null h, B_comm]
  rw [two_mul, zero_add, add_zero]

abbrev Middle (s : Subs n) := 2 ≤ s.card ∧ s.card < n

lemma proper {s : Subs n} : s ⊂ univ ↔ s.card < n := by
  constructor
  · intro h; simpa using card_lt_card h
  intro h; rw [Finset.ssubset_iff_subset_ne]; exact ⟨subset_univ s, by rintro rfl; simp at h⟩

lemma proper_cases {s : Subs n} (hs : s ⊂ univ) :
    s = ∅ ∨ (∃ i, s = {i}) ∨ Middle s := by
  rw [← card_eq_zero, ← card_eq_one]
  rw [proper] at hs
  unfold Middle; omega

private lemma sym_legs (hn : n = 3 ∨ n = 4) {s : Subs n} (hs : Middle s) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ i j : Far.RayId n, i ≠ j ∧
      ∀ Q : Collision n, Q.Ok → sym Q s = c * B (k (Q.atLeg i)) (k (Q.atLeg j)) := by
  by_cases h : s.card = 2
  · obtain ⟨i, j, d, rfl⟩ := card_eq_two.mp h
    refine ⟨-2 * (Far.sign i : ℂ) * Far.sign j, ?_, some i, some j, by simpa using d, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (sign_ne i)) (sign_ne j)
    · intro Q g
      rw [sym_pair g d, leg, leg, B_smul₁, B_smul₂, Collision.atLeg_some, Collision.atLeg_some]
      ring
  · obtain ⟨i, hi⟩ : ∃ i, sᶜ = {i} := by
      apply card_eq_one.mp
      rw [card_compl, Fintype.card_fin]
      obtain ⟨_, _⟩ := hs; omega
    refine ⟨2 * (Far.sign i : ℂ), mul_ne_zero (by norm_num) (sign_ne i),
      none, some i, by simp, ?_⟩
    intro Q g
    have sum := mom_union Q (s := s) (t := sᶜ) disjoint_compl_right
    rw [union_compl, mom_full g, hi, mom_one] at sum
    rw [sym_mom, eq_sub_iff_add_eq.mpr sum.symm, B_sub₁, B_sub₂, B_sub₂, null g.out,
      leg_null g, B_comm (leg Q i), leg, B_smul₂, Collision.atLeg_none, Collision.atLeg_some]
    ring

lemma leg_ne (h : P.Ok) {i j} (d : i ≠ j) : B (k (P.atLeg i)) (k (P.atLeg j)) ≠ 0 :=
  B_ne (h.atLeg i) (h.atLeg j) (h.dir_ne d)

lemma sym_ne (h : P.Ok) {s} (hs : Middle s) : sym P s ≠ 0 := by
  obtain ⟨_, hc, _, _, d, he⟩ := sym_legs h.arity hs
  rw [he P h]; exact mul_ne_zero hc (leg_ne h d)

section
variable {K : Scale} {P : ℋ (Collision n)}

lemma leg_mag (h : Collision.Reg K P) {i j} (d : i ≠ j) :
    K.Mag 0 (B (k (P.atLeg i)) (k (P.atLeg j))) := by
  have t : K.Mag 0 ((mink 3).bil (P.atLeg i).cov (P.atLeg j).cov) :=
    ⟨by simpa using (K.const_bd (mink 3)).bil (h.atLeg i).cov.1 (h.atLeg j).cov.1,
      (h.atLeg i).bil_cov (h.atLeg j) (h.sep i j d)⟩
  apply Scale.Mag.of_norm
  simpa only [k, B_up, Complex.norm_real] using t.norm

lemma sym_mag (h : Collision.Reg K P) {s} (hs : Middle s) : K.Mag 0 (sym P s) := by
  have hn : n = 3 ∨ n = 4 := Ev.const_iff.mp (h.ok.mono fun g => g.arity)
  obtain ⟨_, hc, _, _, d, he⟩ := sym_legs hn hs
  have m := (K.const_mag hc).mul (leg_mag h d)
  rw [add_zero] at m
  exact m.congr (h.ok.mono fun g => (he _ g).symm)

end

/-! ## Polynomial dependence

We treat multilinearity of the full output, continuity, and bounds
via the same elementary fact that our fixed finite iteration respects
subset-graded families, given good scalar parameters.
-/

abbrev Cloud (n : ℕ) := Nil (Fin n) ℂ

end

open Finset

variable {X : Type}

structure Grade (X : Type) (n : ℕ) where
  has : Subs n → (X → ℂ) → Prop
  const (c) : has ∅ (fun _ => c)
  zero {s} : has s (fun _ => 0)
  add {s} {f g} : has s f → has s g → has s (fun x => f x + g x)
  product {s t} {f g} : Disjoint s t → has s f → has t g → has (s∪t) (fun x => f x * g x)

namespace Grade

variable (G : Grade X n) {s : Subs n}

lemma mul {f g} (hf : G.has ∅ f) (hg : G.has s g) : G.has s (fun x => f x * g x) := by
  simpa using G.product (by simp) hf hg

lemma sub {f g} (hf : G.has s f) (hg : G.has s g) : G.has s (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using G.add hf (G.mul (G.const (-1)) hg)

lemma sum {ι : Type} {u : Finset ι} {f : X → ι → ℂ}
    (h : ∀ i ∈ u, G.has s (fun x => f x i)) : G.has s (fun x => ∑ i ∈ u, f x i) := by
  simpa only [Finset.sum_fn] using
    sum_induction (fun i x => f x i) (G.has s) (fun _ _ => G.add) G.zero h

def scalarRel : PolyRel X ℂ ℂ where
  rel _ f _ := G.has ∅ f
  zero _ := G.zero
  rat _ := G.const _
  add := G.add
  mul := G.mul

def cloudRel : PolyRel X (Cloud n) ℂ where
  rel _ f _ := ∀ s, G.has s (fun x => (f x).coeff s)
  zero _ _ := G.zero
  rat q s := by
    simp only [Nil.algebraMap_apply, Nil.coeff_C]
    split
    · subst s; exact G.const _
    exact G.zero
  add hf hg s := G.add (hf s) (hg s)
  mul hf hg s := by
    simp only [Nil.coeff_mul]
    refine G.sum (fun t ht => ?_)
    simpa only [union_sdiff_of_subset (mem_powerset.mp ht)] using
      G.product disjoint_sdiff (hf t) (hg (s \ t))

variable {P : X → Collision n}

structure Coords (P : X → Collision n) : Prop where
  weight (i j) : G.has ∅ (fun x => weights (P x) i j)
  inv (s : Subs n) : G.has ∅ (fun x => invSym (P x) s)

def fits {ι : Type} (g : X → ι → Cloud n) : Prop :=
  ∀ i s, G.has s (fun x => (g x i).coeff s)

lemma num {f : X → Inp (Cloud n)} (hf : G.fits f) : G.fits (fun x => (f x).num) :=
  Inp.num.polyrel G.cloudRel 0 f 0 hf

lemma residuals (h : G.Coords P) {g : X → Ten (Cloud n)} (hg : G.fits g) :
    G.fits (fun x => residual (weights (P x)) (g x)) := by
  have H : G.fits (fun x => inp (weights (P x)) (g x)) := by
    rintro a s
    have p (i) : G.has ∅ (fun x => (∑ j ∈ s, weights (P x) j) i) := by
      simp only [Finset.sum_apply]
      exact G.sum (fun _ _ => h.weight _ _)
    cases a with
    | g a => exact hg a s
    | p i a => exact G.mul (p i) (hg a s)
    | q i j a => exact G.mul (p i) (G.mul (p j) (hg a s))
    | data => exact G.zero
  exact G.num H

lemma step (h : G.Coords P) {g : X → Ten (Cloud n)} (hg : G.fits g) :
    G.fits (fun x => improve (weights (P x)) (invSym (P x)) (g x)) := by
  intro i s
  simp only [improve, Pi.sub_apply, Nil.coeff_sub]
  refine G.sub (hg i s) ?_
  split
  · exact G.mul (h.inv s) (G.residuals h hg i s)
  · exact G.zero

variable {v : X → Fin n → T}

lemma seeds (hv : ∀ i j, G.has {i} (fun x => v x i j)) : G.fits (fun x => seed (v x)) := by
  intro i s
  simp only [seed, Nil.coeff_add, Nil.coeff_C, Nil.coeff_sum, Nil.coeff_single]
  apply G.add
  · split
    · subst s; exact G.const _
    exact G.zero
  apply G.sum
  intro j _
  split
  · subst s; exact hv j i
  exact G.zero

lemma solves (h : G.Coords P) (hv : ∀ i j, G.has {i} (fun x => v x i j)) :
    G.fits (fun x => solve (weights (P x)) (invSym (P x)) (v x)) := by
  unfold solve
  generalize Fintype.card (Fin n) = m
  induction m with
  | zero => exact G.seeds hv
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact G.step h ih

lemma fills (h : G.Coords P) (hv : ∀ i j, G.has {i} (fun x => v x i j)) (s a) :
    G.has s (fun x => fill (P x) (v x) s a) :=
  G.solves h hv a s

lemma fires (h : G.Coords P) (hv : ∀ i j, G.has {i} (fun x => v x i j)) (a) :
    G.has univ (fun x => fire (P x) (v x) a) :=
  G.residuals h (G.solves h hv) a univ

lemma on_split {f : X → Two ℂ} (hf : ∀ i, G.has ∅ (fun x => f x i)) (j) :
    G.has ∅ (fun x => split (f x) j) := by
  simp only [split_apply, div_eq_mul_inv]
  exact G.mul (G.sub (hf 0) (G.mul (G.const _) (hf 1))) (G.const _)

lemma on_listen {L : X → Label} (he : ∀ i j, G.has ∅ (fun x => frame (L x) i j))
    {f : X → T} (hf : ∀ i, G.has ∅ (fun x => f x i)) (j) :
    G.has ∅ (fun x => listen (L x) (f x) j) :=
  G.on_split (Raw.readTT.polyrel G.scalarRel 0 0 (fun x => frame (L x)) 0 he f 0 hf) j

lemma on_pol {L : X → Label} (he : ∀ i j, G.has ∅ (fun x => frame (L x) i j)) (i j) :
    G.has ∅ (fun x => pol (L x) i j) :=
  Raw.liftTT.polyrel G.scalarRel 0 0 0 (fun _ => eta) 0 (fun _ => G.const _) (fun x => frame (L x))
    0 he (fun _ => basis i) 0 (fun _ => G.const _) j

end Grade

public lemma coeff_formula (P : Collision n) (hv) :
    P.coeff hv = (I/2) • listen P.out (fire P (input P hv)) := by
  unfold Collision.coeff
  rfl

lemma Grade.coeffs (G : Grade X n) (forget : ∀ {s t f}, G.has s f → G.has t f)
    {P : X → Collision n} (h : G.Coords P)
    (he : ∀ i j k, G.has ∅ (fun x => frame ((P x).atLeg i) j k))
    (hv ho) : G.has ∅ (fun x => (P x).coeff hv ho) := by
  simp only [coeff_formula, input_eq, Pi.smul_apply, smul_eq_mul]
  apply G.mul (G.const _)
  apply G.on_listen (L := fun x => (P x).out) (he none)
  intro i
  apply forget
  apply G.fires h
  intro a j
  exact forget (G.on_pol (he (some a)) _ _)

/-! ### Multilinearity -/

lemma lin_prod {f g : T → ℂ} (hf : IsLinearMap ℂ f) (hg : ∀ x y, g x = g y) :
    IsLinearMap ℂ (fun x => f x * g x) where
  map_add x y := by rw [hf.map_add, hg x (x+y), hg y (x+y), add_mul]
  map_smul c x := by rw [hf.map_smul, hg (c • x) x, smul_eq_mul, smul_eq_mul, mul_assoc]

def lin (i : Fin n) : Grade T n where
  has s f := (i ∈ s → IsLinearMap ℂ f) ∧ (i ∉ s → ∀ x y, f x = f y)
  const c := ⟨by simp, fun _ _ _ => rfl⟩
  zero := ⟨fun _ => (0 : T →ₗ[ℂ] ℂ).isLinear, fun _ _ _ => rfl⟩
  add hf hg := by
    constructor
    · intro h
      exact ((hf.1 h).mk' _ + (hg.1 h).mk' _).isLinear
    · intro h x y
      simp only [hf.2 h x y, hg.2 h x y]
  product := by
    intro s t f g d hf hg
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact lin_prod (hf.1 h) (hg.2 (disjoint_left.mp d h))
      · simp only [mul_comm (f _)]
        exact lin_prod (hg.1 h) (hf.2 (disjoint_right.mp d h))
    · intro h x y
      simp only [mem_union, not_or] at h
      simp only [hf.2 h.1 x y, hg.2 h.2 x y]

open Function

lemma linear [DecidableEq (Fin n)] (P : Collision n) (v : Fin n → T) (i) (j) :
    IsLinearMap ℂ (fun x => fire P (update v i x) j) := by
  have hv (a b) : (lin i).has {a} (fun x => update v i x a b) := by
    constructor
    · intro e
      obtain rfl := mem_singleton.mp e
      simp only [update_self]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · intro e x y
      have d : a ≠ i := Ne.symm (by simpa using e)
      simp only [update_of_ne d]
  have hc : (lin i).Coords (fun _ => P) :=
    ⟨fun _ _ => (lin i).const _, fun _ => (lin i).const _⟩
  exact ((lin i).fires (v := fun x => update v i x) hc hv j).1 (mem_univ _)

public lemma multilinear (P : Collision n) :
    ∃ M : MultilinearMap ℂ (fun _ : Fin n => T) T, fire P = M := by
  refine ⟨⟨fire P, ?_, ?_⟩, rfl⟩
  · intro _ v i x y; exact funext fun j => (linear P v i j).map_add x y
  · intro _ v i c x; exact funext fun j => (linear P v i j).map_smul c x

/-! ### Continuity and bounds -/

def cont (P : Collision n) : Grade (Collision n) n where
  has _ f := ContinuousAt f P
  const _ := continuousAt_const
  zero {_} := continuousAt_const
  add hf hg := hf.add hg
  product _ hf hg := hf.mul hg

lemma continuous_frame (i j) : Continuous (fun L => frame L i j) := by
  have h (e : Label → StableAttractors.X 3) (he : Continuous e) :
      Continuous (fun L => up (StableAttractors.X.cons 0 (e L)) j) :=
    Complex.continuous_ofReal.comp ((continuous_apply _).comp
      (StableAttractors.X.continuous_cons.comp (continuous_const.prodMk he)))
  fin_cases i
  · exact h _ Label.continuous_e₁
  · exact h _ Label.continuous_e₂

public lemma coeff_continuous {P : Collision n} (h : P.Ok) : ContinuousAt Collision.coeff P := by
  have w (i j) : Continuous (fun Q : Collision n => weights Q i j) :=
    continuous_const.mul <| Complex.continuous_ofReal.comp <| (continuous_apply j).comp <|
      Label.continuous_cov.comp <| Collision.continuous_atLeg (some i)
  have symb (s) : Continuous (fun Q : Collision n => sym Q s) := by
    have f (i) : Continuous (fun Q : Collision n => freq Q s i) := by
      simp only [freq, Finset.sum_apply]
      exact continuous_finsetSum s (fun _ _ => w _ _)
    simp only [sym_freq, B, Raw.bil]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (f i)).mul (f j)

  have hc : (cont P).Coords (fun Q => Q) := by
    refine ⟨fun i j => (w i j).continuousAt, ?_⟩
    intro s
    change ContinuousAt (fun Q => invSym Q s) P
    unfold invSym
    split
    · exact (symb s).continuousAt.inv₀ (sym_ne h ‹_›)
    · exact continuousAt_const
  simp only [continuousAt_pi]
  exact (cont P).coeffs (fun hf => hf) hc (fun a i j =>
    ((continuous_frame i j).comp (Collision.continuous_atLeg a)).continuousAt)

variable {K : Scale}

lemma bd_cast {z : ℋ ℝ} (h : K.Bd 0 z) : K.Bd 0 (Complex.ofReal z) :=
  h.mono_left (Ev.all (Complex.norm_real _).le)

def budget (K : Scale) (n : ℕ) : Grade Cur n where
  has _ f := K.Bd 0 (fun [c : Cur] => f c)
  const _ := K.const_bd _
  zero {_} := K.const_bd _
  add hf hg := hf.add hg
  product _ hf hg := by simpa using hf.mul hg

lemma bd_frame {L : ℋ Label} (h : Label.Reg K L) (i j) : K.Bd 0 (frame L i j) := by
  have u {z : ℋ (StableAttractors.X 3)} (hz : K.Bd 0 z) : K.Bd 0 (up (StableAttractors.X.cons 0 z) j) :=
    bd_cast ((Scale.Bd.cons .zero hz).coord j)
  fin_cases i
  · exact u h.e₁
  · exact u h.e₂

section
variable {P : ℋ (Collision n)} {v : ℋ (Fin n → T)}

lemma bd_coords (h : Collision.Reg K P) : (budget K n).Coords @P where
  weight i j := by
    change K.Bd 0 (weights P i j)
    unfold weights
    have c := (h.leaf i).cov.bd.coord j
    simpa using (K.const_bd (I * Far.sign i)).mul (bd_cast c)
  inv s := by
    change K.Bd 0 (invSym P s)
    unfold invSym
    split
    · simpa using (sym_mag h ‹_›).inv.bd
    · exact K.const_bd _

public lemma bd_fill (h : Collision.Reg K P) (hv : K.Bd 0 v) : K.Bd 0 (fill P v) :=
  .pi fun s => .pi <|
    (budget K n).fills (v := @v) (bd_coords h) (fun i j => (hv.coord i).coord j) s

public lemma bd_fire (h : Collision.Reg K P) (hv : K.Bd 0 v) : K.Bd 0 (fire P v) :=
  .pi <| (budget K n).fires (v := @v) (bd_coords h) (fun i j => (hv.coord i).coord j)

public lemma bd_coeff (h : Collision.Reg K P) : K.Bd 0 P.coeff :=
  .pi fun hv => .pi <|
    (budget K n).coeffs (fun h => h) (bd_coords h) (fun i => bd_frame (h.atLeg i)) hv

end

/-! ### Also difference bounds -/

structure Close (K : Scale) (d : ℝ) (x y : ℋ ℂ) : Prop where
  left : K.Bd 0 x
  right : K.Bd 0 y
  sub : K.Bd d (x-y)

lemma Close.refl {x : ℋ ℂ} {d : ℝ} (h : K.Bd 0 x) : Close K d x x :=
  ⟨h, h, by simp only [sub_self]; exact .zero⟩

def pair (K : Scale) (d : ℝ) (n : ℕ) : Grade (Cur × Bool) n where
  has _ f := Close K d (fun [c : Cur] => f (c, false)) (fun [c : Cur] => f (c, true))
  const _ := .refl (K.const_bd _)
  zero {_} := .refl (K.const_bd _)
  add h k := ⟨h.left.add k.left, h.right.add k.right,
    (h.sub.add k.sub).congr (Ev.all (by intro; ring))⟩
  product _ h k := ⟨by simpa using h.left.mul k.left, by simpa using h.right.mul k.right, by
    have x := h.sub.mul k.left
    have y := h.right.mul k.sub
    rw [add_zero] at x
    rw [zero_add] at y
    exact (x.add y).congr (Ev.all (by intro; ring))⟩

public lemma bd_fire_sub {d : ℝ} {P : ℋ (Collision n)} {v w : ℋ (Inputs n)}
    (h : Collision.Reg K P) (hv : K.Bd 0 v) (hw : K.Bd 0 w) (he : K.Bd d (v-w)) :
    K.Bd d (fire P v - fire P w) := by
  have hc := bd_coords h
  have k : (pair K d n).Coords (fun x => @P x.1) :=
    ⟨fun i j => Close.refl (hc.weight i j), fun s => Close.refl (hc.inv s)⟩
  let z (x : Cur × Bool) := if x.2 then @w x.1 else @v x.1
  have hz (i j) : (pair K d n).has {i} (fun x => z x i j) :=
    ⟨(hv.coord i).coord j, (hw.coord i).coord j, (he.coord i).coord j⟩
  exact .pi fun j => ((pair K d n).fires k hz j).sub

/-! ## Linear covariance in harmonic gauge -/

section
open ER.Raw
variable {R : Type} [CommRing R] [Algebra ℚ R]

public lemma harmonic (g u : Ten R) (p : Four (Ten R)) (q : Four (Four (Ten R))) :
    (Inp.mk g p q 0).reduced u = wave u q - (2 : R) • quadratic u p := by
  change reduced g u p q 0 0 0 0 = _
  have d : physD g p (z 0) = p := by ein_tensor [physD, z]
  rw [reduced, low, d]
  ein_tensor [reduced, low, physDDlow, wave, dGSource, gSource, b, mv, gSourceUpper, conn,
    tr, z, Raw.T, rev, symMul]

namespace Linear

open Matrix
abbrev M (R : Type) := Matrix (Fin 4) (Fin 4) R

def pull (A : M R) (g : Ten R) : Ten R :=
  pack fun i j => ∑ k, ∑ l, A k i * A l j * unpack g k l

lemma component (A : M R) (g : Ten R) (i j) :
    pull A g s(i, j) = ∑ k, ∑ l, A k i * A l j * g s(k, l) := by
  ein_tensor [pull]

lemma matrix_pull (A : M R) (g : Ten R) :
    matrix (pull A g) = Aᵀ * matrix g * A := by
  ext; ein_tensor [matrix, of_apply, Matrix.mul_apply, transpose_apply, component]

lemma det_pull (A : M R) (g : Ten R) :
    Raw.det (pull A g) = A.det ^ 2 * Raw.det g := by
  rw [Raw.det, matrix_pull, det_mul, det_mul, det_transpose, Raw.det]
  ring

def first (A : M R) (r : R) (p : Four (Ten R)) (i : Fin 4) :=
  ∑ k, (r * A k i) • pull A (p k)

def second (A : M R) (r : R) (q : Four (Four (Ten R))) (i j : Fin 4) :=
  ∑ k, (r * A k i) • first A r (q k) j

variable {A C : M R} (h : ∀ i j, ∑ k, A i k * C j k = if i = j then 1 else 0)
include h

lemma inv {g u : Ten R} (hu : IsInv g u) : IsInv (pull A g) (pull C u) := by
  have hc : A * Cᵀ = 1 := by ext i j; rw [Matrix.one_apply]; exact h i j
  have rev (i j) : ∑ k, C k i * A k j = if i = j then 1 else 0 := by
    rw [← Matrix.one_apply, ← mul_eq_one_comm.mp hc]; rfl
  ein_tensor [component] with [h, hu, rev]

lemma wave_cov (r : R) (u : Ten R) (q : Four (Four (Ten R))) :
    wave (pull C u) (second A r q) = (r^2) • pull A (wave u q) := by
  ein_tensor [wave, second, first, component] with [h]

lemma gamma_cov (r : R) (u : Ten R) (p : Four (Ten R)) (i : Fin 4) :
    gamma (pull C u) (first A r p) i =
      ∑ k, (r * C k i) • pull A (gamma u p k) := by
  ein_tensor [gamma, first, component] with [h]

lemma lorenz_cov (r : R) (u : Ten R) (p : Four (Ten R)) (i : Fin 4) :
    lorenz (pull C u) (first A r p) i =
      ∑ k, r * A k i * lorenz u p k := by
  ein_tensor [lorenz, first, component] with [h]

lemma raise_cov (r : R) (u : Ten R) (p : Four (Ten R)) (i : Fin 4) :
    raiseBoth (pull C u) (first A r p i) =
      ∑ k, (r * A k i) • pull C (raiseBoth u (p k)) := by
  ein_tensor [raiseBoth, first, component] with [h]

lemma quadratic_cov (r : R) (u : Ten R) (p : Four (Ten R)) :
    quadratic (pull C u) (first A r p) = (r^2) • pull A (quadratic u p) := by
  simp only [quadratic, raise_cov h, gamma_cov h, lorenz_cov h]
  ein_tensor [first, component] with [h]

lemma num_cov {g u : Ten R} (hu : IsInv g u) (r : R) (p : Four (Ten R)) (q : Four (Four (Ten R))) :
    (Inp.mk (pull A g) (first A r p) (second A r q) 0).num =
      (A.det ^ 4 * r^2) • pull A (Inp.mk g p q 0).num := by
  rw [Inp.num_eq_reduced (u := pull C u), Inp.num_eq_reduced (u := u), harmonic, harmonic,
    wave_cov h, quadratic_cov h]
  · change (Raw.det (pull A g)^2) • _ = _ • pull A ((Raw.det g^2) • _)
    rw [det_pull]
    ein_tensor [component]
  · exact hu
  · exact inv h hu

end Linear
end

namespace Linear
open Matrix ER.Raw

def boost (A : Mat 4) : M (Cloud n) :=
  Matrix.of (fun i j => Nil.C (A i j : ℂ))

lemma det_boost (A : Mat 4) :
    (boost (n := n) A).det = Nil.C (A.det : ℂ) :=
  ((Nil.C.comp Complex.ofRealHom).map_det A.toMatrix).symm

lemma boost_apply (A : Mat 4) (i j) :
    boost (n := n) A i j = Nil.C (A i j : ℂ) := rfl

lemma partner (A : Mat 4) (hd : A.det ≠ 0) : ∃ C : M (Cloud n),
    ∀ i j, ∑ k, boost A i k * C j k = if i = j then 1 else 0 := by
  have u : IsUnit (boost (n := n) A).det := by
    rw [det_boost]
    exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (by exact_mod_cast hd))
  refine ⟨(boost A)⁻¹ᵀ, fun i j => ?_⟩
  rw [← Matrix.one_apply, ← Matrix.mul_nonsing_inv _ u]; rfl

lemma pull_eq (A : Mat 4) (g : Ten (Cloud n)) :
    pull (boost A) g = pullAll A g := by
  apply ext_ten
  intro i j
  rw [unpack, component]
  ext s
  change _ = unpack (pullSymℂ A (fun k => (g k).coeff s)) i j
  rw [unpack_pullSymℂ]
  simp only [boost_apply, mul_assoc, Nil.coeff_sum, Nil.coeff_C_mul, unpack]

lemma freq_cov (A : Mat 4) (r : ℂ) (p : Fin n → V) (s : Subs n) :
    ∑ i ∈ s, r • pullVec A (p i) = r • pullVec A (∑ i ∈ s, p i) := by
  rw [← smul_sum]
  congr 1
  funext j
  simp only [Finset.sum_apply, pullVec, Finset.mul_sum]
  rw [Finset.sum_comm]

def dg (p : Fin n → V) (g : Ten (Cloud n)) (i : Fin 4) : Ten (Cloud n) :=
  fun a => d p i (g a)

def ddg (p : Fin n → V) (g : Ten (Cloud n)) (i j : Fin 4) : Ten (Cloud n) :=
  fun a => d p i (d p j (g a))

lemma jet_cov (A : Mat 4) (r : ℂ) (p : Fin n → V) (g : Ten (Cloud n)) :
    let q i := r • pullVec A (p i)
    dg q (pull (boost A) g) = first (boost A) (Nil.C r) (dg p g) ∧
    ddg q (pull (boost A) g) = second (boost A) (Nil.C r) (ddg p g) := by
  dsimp only
  constructor
  case' left => funext i
  case' right => funext i j
  all_goals
    apply ext_ten
    intro k l
    ext s
    conv_lhs => simp only [unpack, ddg, dg, d, Nil.coeff_mk, freq_cov]
    simp only [second, first, unpack, ddg, dg, d, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      component, boost_apply, mul_assoc, Nil.coeff_sum, Nil.coeff_C_mul, Nil.coeff_mk]
    ein_tensor [pullVec]

lemma residual_eq (p : Fin n → V) (g : Ten (Cloud n)) :
    residual p g = (Inp.mk g (dg p g) (ddg p g) 0).num := rfl

lemma cov {A : Mat 4} (hd : A.det ≠ 0) (r : ℂ) (p : Fin n → V)
    {g u : Ten (Cloud n)} (hu : IsInv g u) :
    residual (fun i => r • pullVec A (p i)) (pullAll A g) =
      Nil.C (ι := Fin n) ((A.det : ℂ)^4 * r^2) • pullAll A (residual p g) := by
  obtain ⟨C, h⟩ := partner (n := n) A hd
  obtain ⟨d, dd⟩ := jet_cov A r p g
  rw [residual_eq, residual_eq, ← pull_eq, d, dd, num_cov h hu, det_boost,
    pull_eq, map_mul, map_pow, map_pow]

lemma extract_cov (A : Mat 4) {g k : Ten (Cloud n)} {z : ℂ}
    (h : k = Nil.C (ι := Fin n) z • pullAll A g) (s) (i) :
    (k i).coeff s = z * pullSymℂ A (fun j => (g j).coeff s) i := by
  rw [h, Pi.smul_apply, smul_eq_mul, Nil.coeff_C_mul]; rfl

end Linear

public lemma coeff_cov {A : Mat 4} (hd : A.det ≠ 0) (r : ℂ) (p : Fin n → V)
    {g u : Ten (Cloud n)} (hu : Raw.IsInv g u) (s) (i) :
    (residual (fun j => r • pullVec A (p j)) (pullAll A g) i).coeff s =
      ((A.det : ℂ)^4 * r^2) * pullSymℂ A (fun j => (residual p g j).coeff s) i :=
  Linear.extract_cov A (Linear.cov hd r p hu) s i

open Linear Matrix

def act (A : M ℂ) (p : V) : V := fun i => ∑ j, A j i * p j

lemma symC_cov {A C : M ℂ} (h : ∀ i j, ∑ k, A i k * C j k = if i = j then 1 else 0)
    (ν : ℂ) (p : V) (x : T) :
    Raw.symC (pull C eta) (ν • act A p) (pull A x) =
      ν • act A (Raw.symC eta p x) := by
  ein_tensor [Raw.symC, Raw.mv, Raw.tr, component, act] with [h]

lemma act_zero {A C : M ℂ} (h : ∀ i j, ∑ k, A i k * C j k = if i = j then 1 else 0)
    (p : V) : act A p = 0 ↔ p = 0 := by
  have left : act Cᵀ (act A p) = p := by ein_tensor [act, transpose_apply] with [h]
  constructor
  · intro e; rw [← left, e]; simp [act, funext_iff]
  · rintro rfl; simp [act, funext_iff]

public lemma lorenz_pull {A : Mat 4} (hd : A.det ≠ 0) {u : Ten ℂ}
    (hu : Raw.IsInv (pullSymℂ A eta) u) {ν : ℂ} (hν : ν ≠ 0) (p : Four ℂ) (v : Ten ℂ) :
    Raw.symC u (ν • pullVec A p) (pullSymℂ A v) = 0 ↔ Raw.symC eta p v = 0 := by
  let L : M ℂ := Matrix.of fun i j => A i j
  have det : (A.det : ℂ) = L.det := Complex.ofRealHom.map_det A.toMatrix
  have m : IsUnit L.det := by rw [← det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hd)
  have h (i j) : ∑ k, L i k * L⁻¹ᵀ j k = if i = j then 1 else 0 := by
    rw [← Matrix.one_apply, ← Matrix.mul_nonsing_inv _ m]; rfl
  rw [pullSymℂ_pack] at hu ⊢
  change Raw.IsInv (pull L eta) u at hu
  change Raw.symC u (ν • act L p) (pull L v) = 0 ↔ _
  rw [hu.unique (Linear.inv h eta_inv), symC_cov h, smul_eq_zero, or_iff_right hν, act_zero h]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane.Proof
