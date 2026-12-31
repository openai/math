module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Rules
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket

/-!
# Horizontal motion

Common to the fast and slow detuned lanes. Here we work in `Qpkt`,
packet fields on the emission panel (including time, area and speed
parameters). Everything is **horizontal**: spatial derivatives just
in axial position and angle. In particular the speed parameter is
frozen along the flow.

* `grad` and `Closed`.
* Transport operators: on scalars (`along`), densities (`cont`) and
  horizontal one-forms (`lie`).
* `Material`: label coordinates; conjugation of all three.
* Structural lemmas for real macros, Good packets and discs.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Two-component notation for horizontal vectors and covectors

The first coordinate is axial; the second angular (angle, **not** arc length).
We use pairs with the max norm everywhere. Matrices are stored by rows.
-/

namespace HarmonicTransfer.HamiltonJacobi

open Analysis.AsymptoticField

abbrev Vec (R : Type*) := R × R
abbrev Mat (R : Type*) := Vec (Vec R)

/-! ## Horizontal algebra -/

variable {R : Type*}

def idMat [Zero R] [One R] : Mat R := ((1, 0), (0, 1))

/-- Matrix transpose. -/
def transp (A : Mat R) : Mat R := ((A.1.1, A.2.1), (A.1.2, A.2.2))

theorem transp_add [Add R] (A B : Mat R) : transp (A + B) = transp A + transp B := rfl

section Algebra
variable [CommRing R]

def dot (x y : Vec R) := x.1 * y.1 + x.2 * y.2
def mv (A : Mat R) (x : Vec R) : Vec R := (dot A.1 x, dot A.2 x)

theorem dot_comm (x y : Vec R) : dot x y = dot y x := by
  simp only [dot, mul_comm]

@[simp] theorem dot_zero (x : Vec R) : dot x 0 = 0 := by simp [dot]
@[simp] theorem zero_dot (x : Vec R) : dot 0 x = 0 := by simp [dot]

theorem dot_add (x y z : Vec R) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Prod.fst_add, Prod.snd_add, mul_add]
  exact add_add_add_comm ..

theorem add_dot (x y z : Vec R) : dot (x + y) z = dot x z + dot y z := by
  rw [dot_comm, dot_add, dot_comm z x, dot_comm z y]

theorem dot_neg (x y : Vec R) : dot x (-y) = -dot x y := by
  simp [dot, add_comm]

theorem neg_dot (x y : Vec R) : dot (-x) y = -dot x y := by
  rw [dot_comm, dot_neg, dot_comm]

theorem dot_sub (x y z : Vec R) : dot x (y - z) = dot x y - dot x z := by
  simp only [sub_eq_add_neg, dot_add, dot_neg]

theorem sub_dot (x y z : Vec R) : dot (x - y) z = dot x z - dot y z := by
  simp only [sub_eq_add_neg, add_dot, neg_dot]

variable {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R]

theorem smul_dot (a : 𝕜) (x y : Vec R) : dot (a • x) y = a • dot x y := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, smul_add]

theorem dot_smul (a : 𝕜) (x y : Vec R) : dot x (a • y) = a • dot x y := by
  rw [dot_comm, smul_dot, dot_comm]

@[simp] theorem zero_mv (x : Vec R) : mv 0 x = 0 := by simp [mv]

theorem mv_add (A : Mat R) (x y : Vec R) : mv A (x + y) = mv A x + mv A y :=
  Prod.ext (dot_add ..) (dot_add ..)

theorem add_mv (A B : Mat R) (x : Vec R) : mv (A + B) x = mv A x + mv B x :=
  Prod.ext (add_dot ..) (add_dot ..)

theorem mv_sub (A : Mat R) (x y : Vec R) : mv A (x - y) = mv A x - mv A y :=
  Prod.ext (dot_sub ..) (dot_sub ..)

theorem sub_mv (A B : Mat R) (x : Vec R) :
    mv (A - B) x = mv A x - mv B x :=
  Prod.ext (sub_dot ..) (sub_dot ..)

theorem smul_mv (a : 𝕜) (A : Mat R) (x : Vec R) : mv (a • A) x = a • mv A x :=
  Prod.ext (smul_dot ..) (smul_dot ..)

theorem mv_smul (a : 𝕜) (A : Mat R) (x : Vec R) : mv A (a • x) = a • mv A x :=
  Prod.ext (dot_smul ..) (dot_smul ..)

theorem dot_mv (x : Vec R) (A : Mat R) (y : Vec R) :
    dot x (mv A y) = dot (mv (transp A) x) y := by
  simp only [dot, mv, transp, mul_add, add_mul, ← mul_assoc]
  rw [add_add_add_comm]
  simp only [mul_comm]

theorem dot_transp_mv (x : Vec R) (A : Mat R) (y : Vec R) :
    dot x (mv (transp A) y) = dot (mv A x) y :=
  dot_mv ..

theorem transp_mv (A : Mat R) (x : Vec R) :
    mv (transp A) x = x.1 • A.1 + x.2 • A.2 := by
  apply Prod.ext <;> simp [mv, transp, dot, mul_comm]

/-- Matrix multiplication, computed on rows. -/
def mm (A B : Mat R) : Mat R := (mv (transp B) A.1, mv (transp B) A.2)

theorem mm_mv (A B : Mat R) (x : Vec R) :
    mv (mm A B) x = mv A (mv B x) :=
  Prod.ext (dot_mv A.1 B x).symm (dot_mv A.2 B x).symm

theorem id_mv (x : Vec R) : mv idMat x = x := by
  simp [mv, idMat, dot]

end Algebra

/-! ## Linear maps and multiplicative change of variables -/

section Map
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup R] [NormedSpace 𝕜 R]

/-- Apply a linear map componentwise. -/
def vmap (f : R →L[𝕜] R) : Vec R →L[𝕜] Vec R := f.prodMap f

def mmap (f : R →L[𝕜] R) : Mat R →L[𝕜] Mat R := vmap (vmap f)

theorem vmap_iso {f : R →L[𝕜] R} (h : ∀ x, ‖f x‖ = ‖x‖) (x : Vec R) :
    ‖vmap f x‖ = ‖x‖ :=
  congrArg₂ max (h x.1) (h x.2)

theorem mmap_iso {f : R →L[𝕜] R} (h : ∀ x, ‖f x‖ = ‖x‖) (A : Mat R) :
    ‖mmap f A‖ = ‖A‖ :=
  vmap_iso (vmap_iso h) A

theorem vmap_left {f g : R →L[𝕜] R} (h : ∀ x, f (g x) = x) (x : Vec R) :
    vmap f (vmap g x) = x :=
  Prod.ext (h x.1) (h x.2)

theorem mmap_left {f g : R →L[𝕜] R} (h : ∀ x, f (g x) = x) (A : Mat R) :
    mmap f (mmap g A) = A :=
  vmap_left (vmap_left h) A

end Map

section MapRing
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable [NormedCommRing R] [NormedSpace 𝕜 R]

theorem map_dot {f : R →L[𝕜] R} (hf : ∀ x y, f (x * y) = f x * f y) (x y : Vec R) :
    f (dot x y) = dot (vmap f x) (vmap f y) := by
  rw [dot, map_add, hf, hf]
  rfl

theorem vmap_mv {f : R →L[𝕜] R} (hf : ∀ x y, f (x * y) = f x * f y)
    (A : Mat R) (x : Vec R) :
    vmap f (mv A x) = mv (mmap f A) (vmap f x) :=
  Prod.ext (map_dot hf A.1 x) (map_dot hf A.2 x)

theorem vmap_smul {f : R →L[𝕜] R} (hf : ∀ x y, f (x * y) = f x * f y)
    (a : R) (x : Vec R) :
    vmap f (a • x) = f a • vmap f x :=
  Prod.ext (hf a x.1) (hf a x.2)

end MapRing

/-! ## Adjugate and inverse -/

section Inverse
variable [CommRing R]

/-- Determinant. -/
def det (A : Mat R) : R := A.1.1 * A.2.2 - A.1.2 * A.2.1

def adj (A : Mat R) : Mat R := ((A.2.2, -A.1.2), (-A.2.1, A.1.1))

/-- Matrix inverse (for units). -/
def mi (A : Mat R) : Mat R := Ring.inverse (det A) • adj A

theorem adj_adj (A : Mat R) : adj (adj A) = A := by simp [adj]
theorem det_adj (A : Mat R) : det (adj A) = det A := by simp [adj, det, mul_comm]
theorem det_transp (A : Mat R) : det (transp A) = det A := by simp [det, transp, mul_comm]

theorem mv_adj (A : Mat R) (x : Vec R) : mv A (mv (adj A) x) = det A • x := by
  apply Prod.ext <;> simp only [mv, adj, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, det]
    <;> ring

theorem adj_mv (A : Mat R) (x : Vec R) : mv (adj A) (mv A x) = det A • x := by
  simpa only [adj_adj, det_adj] using mv_adj (adj A) x

theorem mv_mi {A : Mat R} (h : IsUnit (det A)) (x : Vec R) :
    mv A (mv (mi A) x) = x := by
  rw [mi, smul_mv, mv_smul, mv_adj, smul_smul, Ring.inverse_mul_cancel _ h, one_smul]

theorem mi_mv {A : Mat R} (h : IsUnit (det A)) (x : Vec R) :
    mv (mi A) (mv A x) = x := by
  rw [mi, smul_mv, adj_mv, smul_smul, Ring.inverse_mul_cancel _ h, one_smul]

theorem det_id_add (A : Mat R) :
    det (idMat + A) - 1 = A.1.1 + A.2.2 + det A := by
  simp only [det, idMat, Prod.fst_add, Prod.snd_add, zero_add]
  ring

end Inverse

/-! ## Norms and matrices near identity -/

@[spend_rule ↓]
theorem norm_transp [Norm R] (A : Mat R) : ‖transp A‖ = ‖A‖ :=
  max_max_max_comm ..

section Near

variable [NormedCommRing R]

theorem norm_adj (A : Mat R) : ‖adj A‖ = ‖A‖ := by
  simp only [Prod.norm_def, adj, norm_neg, max_comm, max_left_comm, max_assoc]

def NearId (A : Mat R) : Prop := ‖A - idMat‖ < 1

variable [IsUltrametricDist R] {A : Mat R}
variable {a b : ℝ}

@[spend_rule]
theorem norm_dot_le {x y : Vec R} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖dot x y‖ ≤ a * b := by
  unfold dot
  spend2? [hx, hy]
  rw [max_self]

@[spend_rule]
theorem norm_mv_le {x : Vec R} (hA : ‖A‖ ≤ a) (hx : ‖x‖ ≤ b) :
    ‖mv A x‖ ≤ a * b := by
  unfold mv
  spend2? [hA, hx]
  rw [max_self]

@[spend_rule]
theorem norm_mm_le {B : Mat R} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) :
    ‖mm A B‖ ≤ a * b := by
  unfold mm
  spend2? [hA, hB]
  rw [max_self, mul_comm]

@[spend_rule]
theorem norm_det (hA : ‖A‖ ≤ a) : ‖det A‖ ≤ a * a := by
  unfold det
  spend2? [hA]
  rw [max_self]

omit [IsUltrametricDist R] in
@[spend_rule]
theorem norm_idMat [NormOneClass R] : ‖(idMat : Mat R)‖ ≤ 1 := by
  simp [idMat, Prod.norm_def]

namespace NearId

omit [IsUltrametricDist R] in
theorem transpose (h : NearId A) : NearId (transp A) :=
  (norm_transp (A - idMat)).trans_lt h

theorem det_bound (h : NearId A) : ‖det A - 1‖ ≤ ‖A - idMat‖ := by
  let B := A - idMat
  have e : A = idMat + B := (add_sub_cancel ..).symm
  change ‖det A - 1‖ ≤ ‖B‖
  rw [e, det_id_add]
  spend2? [le_refl ‖B‖]
  exact max_le (max_le le_rfl le_rfl) (mul_le_of_le_one_right (norm_nonneg _) (le_of_lt h))

theorem det_near (h : NearId A) : ‖det A - 1‖ < 1 := h.det_bound.trans_lt h

theorem unit [CompleteSpace R] (h : NearId A) : IsUnit (det A) := near_unit h.det_near

variable [NormOneClass R]

theorem norm (h : NearId A) : ‖A‖ ≤ 1 := by
  rw [← sub_add_cancel A idMat]
  spend2 [le_of_lt h]

theorem norm_det_le (h : NearId A) : ‖det A‖ ≤ 1 := by spend2 [h.norm]

theorem norm_det_inverse_le [CompleteSpace R] (h : NearId A) :
    ‖Ring.inverse (det A)‖ ≤ 1 :=
  norm_inverse_le h.det_near

theorem norm_mi [CompleteSpace R] (h : NearId A) : ‖mi A‖ ≤ 1 := by
  unfold mi
  spend2 [h.norm_det_inverse_le, (norm_adj _).trans_le h.norm]

end NearId
end Near
end HarmonicTransfer.HamiltonJacobi

/-! ## Disc operations -/

namespace HarmonicTransfer.Asymptotic.Disc

open HamiltonJacobi

variable {R : Type*} [Scale] [NormedCommRing R] [NormedAlgebra 𝓡 R]
variable {x y : 𝓡 → Vec R} {A : 𝓡 → Mat R}

theorem dot_pair (hx : Disc x) (hy : Disc y) : Disc (fun z => dot (x z) (y z)) :=
  (hx.fst.mul hy.fst).add (hx.snd.mul hy.snd)

theorem mv (hA : Disc A) (hx : Disc x) : Disc (fun z => mv (A z) (x z)) :=
  (dot_pair hA.fst hx).prodMk (dot_pair hA.snd hx)

theorem transp (h : Disc A) : Disc (fun z => transp (A z)) :=
  (h.fst.fst.prodMk h.snd.fst).prodMk (h.fst.snd.prodMk h.snd.snd)

theorem det_pair (h : Disc A) : Disc (fun z => det (A z)) :=
  (h.fst.fst.mul h.snd.snd).sub (h.fst.snd.mul h.snd.fst)

theorem mi [IsUltrametricDist R] [CompleteSpace R] (h : Disc A) (hn : ∀ z, ‖z‖ < 1 → NearId (A z)) :
    Disc (fun z => mi (A z)) :=
  ((det_pair h).inverse (fun z hz => (hn z hz).det_near)).smul
    ((h.snd.snd.prodMk h.fst.snd.neg).prodMk (h.snd.fst.neg.prodMk h.fst.fst))

end HarmonicTransfer.Asymptotic.Disc

namespace HarmonicTransfer.HamiltonJacobi

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

/-- Point of the emission `qSlab`. -/
abbrev StripPoint := ((𝓡 × 𝓡) × 𝓡) × 𝓡

abbrev V := Vec Qpkt
abbrev M := Mat Qpkt

-- Concrete cache for horizontal calculations: shortens many expressions.
fast_pack Qpkt

def axial (f : Qpkt) : V := (f, 0)

/-! ## Horizontal derivatives -/

def grad : Qpkt →L[𝓒] V := dz.prod da

/-- Gradient from a reduced pressure. -/
def gpred : Qpkt →L[𝓒] V := gz.prod da

/-- Gradient times speed. -/
def pgrad (p : Qpkt) : Qpkt →L[𝓒] V := p • grad

def vt : V →L[𝓒] V := vmap dt

/-- Jacobian of a horizontal vector field (rows = gradients). -/
def vgrad : V →L[𝓒] M := grad.prodMap grad

/-- Horizontally closed one-form. -/
def Closed (k : V) : Prop := dz k.2 = da k.1

section

variable (a b : Qpkt) (x : V)

@[simp] theorem grad_fst : (grad a).1 = dz a := rfl
@[simp] theorem grad_snd : (grad a).2 = da a := rfl
@[simp] theorem gpred_fst : (gpred a).1 = gz a := rfl
@[simp] theorem gpred_snd : (gpred a).2 = da a := rfl
@[simp] theorem vt_fst : (vt x).1 = dt x.1 := rfl
@[simp] theorem vt_snd : (vt x).2 = dt x.2 := rfl
theorem pgrad_apply : pgrad a b = a • grad b := rfl

@[simp] theorem vgrad_fst : (vgrad x).1 = grad x.1 := rfl
@[simp] theorem vgrad_snd : (vgrad x).2 = grad x.2 := rfl

@[simp] theorem gpred_red : gpred (red a) = grad a :=
  Prod.ext (gz_red _) (da_red _)

theorem grad_mul : grad (a * b) = b • grad a + a • grad b :=
  Prod.ext ((pd_mul ..).trans (congrArg (· + _) (mul_comm ..)))
    ((da_mul ..).trans (congrArg (· + _) (mul_comm ..)))

theorem grad_one : grad 1 = 0 := Prod.ext (pd_one _) da_one

theorem grad_mul_const {a} (ha : grad a = 0) (b) : grad (a * b) = a • grad b := by
  simp only [grad_mul, ha, smul_zero, zero_add]

theorem vgrad_const {a} (ha : grad a = 0) (x : V) : vgrad (a • x) = a • vgrad x :=
  Prod.ext (grad_mul_const ha _) (grad_mul_const ha _)

theorem grad_dot (x y : V) :
    grad (dot x y) = mv (transp (vgrad x)) y + mv (transp (vgrad y)) x := by
  rw [dot, map_add, grad_mul, grad_mul, add_add_add_comm, transp_mv, transp_mv]
  rfl

theorem vt_grad : vt (grad a) = grad (dt a) :=
  Prod.ext (pd_comm ..) (pd_da ..)

theorem vt_gpred : vt (gpred a) = gpred (dt a) :=
  Prod.ext (pd_gz ..) (pd_da ..)

theorem vt_smul : vt (a • x) = dt a • x + a • vt x :=
  Prod.ext (pd_mul ..) (pd_mul ..)

theorem Closed.grad : Closed (grad a) := pd_da ..
theorem Closed.gpred : Closed (gpred a) := (da_gz ..).symm

variable {x y : V}

theorem Closed.add (hx : Closed x) (hy : Closed y) : Closed (x + y) := by
  unfold Closed at hx hy
  simp only [Closed, Prod.snd_add, Prod.fst_add, map_add, hx, hy]

theorem Closed.neg (hx : Closed x) : Closed (-x) := by
  unfold Closed at hx
  simp only [Closed, Prod.snd_neg, Prod.fst_neg, map_neg, hx]

theorem Closed.sub (hx : Closed x) (hy : Closed y) : Closed (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Closed.smul (hx : Closed x) {a} (ha : HamiltonJacobi.grad a = 0) : Closed (a • x) :=
  ((congrArg Prod.fst (grad_mul_const ha x.2)).trans (congrArg (a * ·) hx)).trans
    (congrArg Prod.snd (grad_mul_const ha x.1)).symm

end

/-! ## Transport -/

/-- Material derivative ∂ₜ + v·∇. -/
def along (v : V) : Qpkt →L[𝓒] Qpkt :=
  dt + (v.1 • dz + v.2 • da)

theorem along_apply (v : V) (f : Qpkt) :
    along v f = dt f + dot v (grad f) := rfl

theorem along_formula (v : V) (f : Qpkt) :
    along v f = dt f + (v.1 * dz f + v.2 * da f) := rfl

def valong (v : V) : V →L[𝓒] V :=
  vmap (along v)

@[simp] theorem valong_fst (v k : V) : (valong v k).1 = along v k.1 := rfl
@[simp] theorem valong_snd (v k : V) : (valong v k).2 = along v k.2 := rfl

theorem along_mul (v : V) (f g : Qpkt) :
    along v (f * g) = along v f * g + f * along v g := by
  simp only [along_apply, pd_mul, grad_mul, dot_add, dot_smul, smul_eq_mul]
  rw [mul_comm g, add_mul, mul_add, add_add_add_comm]

theorem along_one (v) : along v 1 = 0 := by
  rw [along_apply, grad_one, dot_zero, add_zero, pd_one]

theorem along_axial (p f : Qpkt) : along (axial p) f = dt f + p * dz f := by
  simp [along_apply, axial, dot]

theorem valong_eq (v k : V) :
    valong v k = vt k + mv (vgrad k) v := by
  apply Prod.ext <;> simp [along_apply, mv, dot_comm v]

theorem valong_smul (v : V) (a : Qpkt) (k : V) :
    valong v (a • k) = along v a • k + a • valong v k :=
  Prod.ext (along_mul ..) (along_mul ..)

theorem valong_delta (u v f : V) : valong u f - valong v f = mv (vgrad f) (u - v) := by
  simp only [valong_eq, mv_sub, add_sub_add_left_eq_sub]

/-- Continuity residual. -/
def cont (v : V) (m : Qpkt) : Qpkt :=
  dt m + dz (m * v.1) + da (m * v.2)

theorem cont_eq (v m) : cont v m = along v m + m * (dz v.1 + da v.2) := by
  simp only [cont, pd_mul, da_mul, along_apply, dot, grad_fst, grad_snd,
    add_assoc (dt m), mul_add, mul_comm v.1, mul_comm v.2]
  exact congrArg (dt m + ·) (add_add_add_comm ..)

theorem cont_add (v : V) (m n : Qpkt) :
    cont v (m + n) = cont v m + cont v n := by
  simp only [cont_eq, map_add, add_mul]
  exact add_add_add_comm ..

/-! ## Lie derivative -/

/-- Contraction ιᵥ dk. -/
def curlAct (v k : V) : V :=
  (dz k.2 - da k.1) • (-v.2, v.1)

/-- ∂ₜ + Lie derivative of a one-form. -/
def lie (v k : V) : V :=
  vt k + grad (dot v k) + curlAct v k

theorem Closed.curlAct {k} (hk : Closed k) (v) : curlAct v k = 0 := by
  unfold Closed at hk
  simp only [HamiltonJacobi.curlAct, hk, sub_self, zero_smul]

theorem add_curlAct (u v k) : curlAct (u + v) k = curlAct u k + curlAct v k := by
  simp only [curlAct, ← smul_add, Prod.snd_add, Prod.fst_add, neg_add]
  rfl

theorem curlAct_add (v k l) : curlAct v (k + l) = curlAct v k + curlAct v l := by
  simp only [curlAct, Prod.snd_add, Prod.fst_add, map_add, add_sub_add_comm, add_smul]

omit [Scale] in
private theorem skew {R : Type*} [CommRing R] (A : Mat R) (x : Vec R) :
    mv A x = mv (transp A) x + (A.2.1 - A.1.2) • (-x.2, x.1) := by
  apply Prod.ext <;>
    simp only [mv, transp, dot, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring

theorem valong_skew (v k : V) :
    valong v k = vt k + mv (transp (vgrad k)) v + curlAct v k := by
  rw [valong_eq, skew, add_assoc]
  rfl

theorem lie_eq (v k) : lie v k = valong v k + mv (transp (vgrad v)) k := by
  rw [lie, grad_dot, valong_skew, add_comm (mv _ k), ← add_assoc, add_right_comm]

theorem lie_grad (v f) : lie v (grad f) = grad (along v f) := by
  simp only [lie, vt_grad, (Closed.grad f).curlAct, add_zero, along_apply, map_add]

theorem lie_add (v x y) : lie v (x + y) = lie v x + lie v y := by
  simp only [lie_eq, map_add, mv_add]
  exact add_add_add_comm ..

theorem lie_smul (v : V) (f : Qpkt) (k) :
    lie v (f • k) = along v f • k + f • lie v k := by
  simp only [lie_eq, valong_smul, smul_add, add_assoc, mv_smul]

/-! ## Conjugation

If x + δ is a pair of material coordinates, its Jacobian rows
satisfy Lie transport. Its determinant satisfies density transport.
This gives conjugations of both equations to scalar transport.
-/

section

/-- x+δ is a material coordinate pair. -/
def Material (v δ : V) : Prop :=
  valong v δ = -v

/-- Jacobian of the horizontal map x ↦ x + δ(x). -/
def Jac (δ : V) : M := idMat + vgrad δ

theorem Jac_sub (δ : V) : Jac δ - idMat = vgrad δ := add_sub_cancel_left ..

theorem lie_base_fst (v) : lie v (1, 0) = grad v.1 := by
  rw [lie_eq]
  apply Prod.ext <;> simp [mv, transp, dot, along_one]

theorem lie_base_snd (v) : lie v (0, 1) = grad v.2 := by
  rw [lie_eq]
  apply Prod.ext <;> simp [mv, transp, dot, along_one]

variable {v δ : V}

theorem Material.fst (h : Material v δ) : along v δ.1 = -v.1 := congrArg Prod.fst h
theorem Material.snd (h : Material v δ) : along v δ.2 = -v.2 := congrArg Prod.snd h

theorem Material.lie_rows (h : Material v δ) :
    lie v (Jac δ).1 = 0 ∧ lie v (Jac δ).2 = 0 := by
  change lie v ((1, 0) + grad δ.1) = 0 ∧ lie v ((0, 1) + grad δ.2) = 0
  simp [lie_add, lie_grad, h.fst, h.snd, lie_base_fst, lie_base_snd]

theorem Material.lie_mv (h : Material v δ) (k) :
    lie v (mv (transp (Jac δ)) k) = mv (transp (Jac δ)) (valong v k) := by
  obtain ⟨h₁, h₂⟩ := h.lie_rows
  simp only [transp_mv, lie_add, lie_smul, h₁, h₂, smul_zero, add_zero, valong_fst, valong_snd]

theorem Material.valong_mi (h : Material v δ) (hu : IsUnit (det (Jac δ))) (k) :
    valong v (mv (mi (transp (Jac δ))) k) = mv (mi (transp (Jac δ))) (lie v k) := by
  have u : IsUnit (det (transp (Jac δ))) := by rwa [det_transp]
  calc
    _ = mv (mi (transp (Jac δ))) (lie v (mv (transp (Jac δ)) (mv (mi (transp (Jac δ))) k))) := by
      rw [h.lie_mv, mi_mv u]
    _ = _ := by rw [mv_mi u]

omit [Scale] in
private theorem wedge_lemma {R : Type*} [CommRing R] (A : Mat R) (b c : Vec R) :
    ((-dot b A.1 * A.2.2 + A.1.1 * -dot c A.2) -
      (-dot c A.1 * A.2.1 + A.1.2 * -dot b A.2)) +
      det A * (b.1 + c.2) = 0 := by
  unfold det dot
  ring

theorem cont_det_of_rows {A : M}
    (h₁ : lie v A.1 = 0) (h₂ : lie v A.2 = 0) :
    cont v (det A) = 0 := by
  simp only [lie_eq, add_eq_zero_iff_eq_neg] at h₁ h₂
  simp only [cont_eq, det, map_sub, along_mul, ← valong_fst, ← valong_snd, h₁, h₂]
  exact wedge_lemma A (dz v.1, dz v.2) (da v.1, da v.2)

theorem Material.cont_det (h : Material v δ) : cont v (det (Jac δ)) = 0 :=
  cont_det_of_rows h.lie_rows.1 h.lie_rows.2

theorem Material.cont_det_mul (h : Material v δ) (f) :
    cont v (det (Jac δ) * f) = det (Jac δ) * along v f := by
  rw [cont_eq, along_mul, mul_right_comm _ f, add_right_comm, ← add_mul,
    ← cont_eq, h.cont_det, zero_mul, zero_add]

theorem Material.along_det_inverse_mul (h : Material v δ) (hu : IsUnit (det (Jac δ))) (m) :
    along v (Ring.inverse (det (Jac δ)) * m) = Ring.inverse (det (Jac δ)) * cont v m := by
  apply hu.mul_left_cancel
  simp only [← h.cont_det_mul, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

/-- Equation for a correction to material coordinates when changing velocity. -/
theorem Material.change {v δ : V} (h : Material v δ) (u f : V) :
    Material u (δ + f) ↔ valong u f = mv (Jac δ) (v - u) := by
  have e : mv (Jac δ) (v - u) = -u - valong u δ := by
    rw [Jac, add_mv, id_mv, ← valong_delta, h]
    abel
  rw [e, Material, ContinuousLinearMap.map_add, eq_sub_iff_add_eq']

end

/-! ## Derivative costs -/

section

variable {a : ℝ} {x : Qpkt}

@[scoped spend_rule] theorem dtCost (h : ‖x‖ ≤ a) : ‖dt x‖ ≤ ‖K‖ * a :=
  (dt_bound _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

@[scoped spend_rule] theorem dzCost (h : ‖x‖ ≤ a) : ‖dz x‖ ≤ ‖K‖ * a :=
  (dz_bound _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

@[scoped spend_rule] theorem gzCost (h : ‖x‖ ≤ a) : ‖gz x‖ ≤ ‖K‖ * a :=
  (gz_bound _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

private theorem angular (h : ‖x‖ ≤ a) : ‖da x‖ ≤ ‖K‖ * a :=
  (da_bound _).trans (h.trans (le_mul_of_one_le_left ((norm_nonneg _).trans h) (by tfast)))

@[scoped spend_rule] theorem gradCost (h : ‖x‖ ≤ a) : ‖grad x‖ ≤ ‖K‖ * a :=
  max_le (dzCost h) (angular h)

@[scoped spend_rule] theorem gpredCost (h : ‖x‖ ≤ a) : ‖gpred x‖ ≤ ‖K‖ * a :=
  max_le (gzCost h) (angular h)

@[scoped spend_rule] theorem vtCost {v : V} (h : ‖v‖ ≤ a) : ‖vt v‖ ≤ ‖K‖ * a :=
  max_le (dtCost ((norm_fst_le _).trans h)) (dtCost ((norm_snd_le _).trans h))

@[scoped spend_rule] theorem vgradCost {v : V} (h : ‖v‖ ≤ a) : ‖vgrad v‖ ≤ ‖K‖ * a :=
  max_le (gradCost ((norm_fst_le _).trans h)) (gradCost ((norm_snd_le _).trans h))

end

/-! ## Symbolic calculus

`RMacro` means real and macro, `Good` adds silence at early times.
Corresponding `V` predicates on vectors, `MMacro` on matrices.

The product rules use that real macros form a ring, goods an ideal:
`Macro` has width parameter (common to the factors), `Silent`
does not.
-/

/-- Real macro field (need not be silent). -/
structure RMacro (ω : Width) (x : Qpkt) : Prop where
  «macro» : Macro ω x
  real : star x = x

def VMacro (ω : Width) (x : V) : Prop := RMacro ω x.1 ∧ RMacro ω x.2
def MMacro (ω : Width) (x : M) : Prop := VMacro ω x.1 ∧ VMacro ω x.2
def VGood (ω : Width) (x : V) : Prop := Good ω x.1 ∧ Good ω x.2

def VSilent (x : V) : Prop := Silent x.1 ∧ Silent x.2

end HarmonicTransfer.HamiltonJacobi

namespace HarmonicTransfer
open Analysis.AsymptoticField HamiltonJacobi Packet
open scoped FastPack

variable [Scale] {ω : Width}

section
variable {a b : Qpkt}

theorem Packet.Good.rm (ha : Good ω a) : RMacro ω a := ⟨ha.macro, ha.real⟩

namespace HamiltonJacobi.RMacro

theorem good (ha : RMacro ω a) (h : Silent a) : Good ω a := ⟨ha.macro, h, ha.real⟩
theorem zero : RMacro ω 0 := ⟨.zero, star_zero _⟩
theorem one : RMacro ω 1 := ⟨.one, star_one _⟩

theorem add (ha : RMacro ω a) (hb : RMacro ω b) : RMacro ω (a + b) :=
  ⟨ha.macro.add hb.macro, IsSelfAdjoint.add ha.real hb.real⟩

theorem neg (ha : RMacro ω a) : RMacro ω (-a) :=
  ⟨ha.macro.neg, IsSelfAdjoint.neg ha.real⟩

theorem sub (ha : RMacro ω a) (hb : RMacro ω b) : RMacro ω (a - b) :=
  ⟨ha.macro.sub hb.macro, IsSelfAdjoint.sub ha.real hb.real⟩

theorem mul (ha : RMacro ω a) (hb : RMacro ω b) : RMacro ω (a * b) :=
  ⟨ha.macro.mul hb.macro, IsSelfAdjoint.mul ha.real hb.real⟩

theorem mul_good (ha : RMacro ω a) (hb : Good ω b) : Good ω (a * b) :=
  hb.mul_left ha.macro ha.real

theorem pow (ha : RMacro ω a) (n : ℕ) : RMacro ω (a ^ n) :=
  ⟨ha.macro.pow n, IsSelfAdjoint.pow ha.real n⟩

theorem smul (ha : RMacro ω a) (s : 𝓡) : RMacro ω (s • a) :=
  ⟨ha.macro.smul _, by rw [star_smul, ha.real, star_trivial]⟩

theorem dt (ha : RMacro ω a) : RMacro ω (dt a) :=
  ⟨ha.macro.dt, by rw [← pd_star, ha.real]⟩
theorem dz (ha : RMacro ω a) : RMacro ω (dz a) :=
  ⟨ha.macro.dz, by rw [← pd_star, ha.real]⟩
theorem da (ha : RMacro ω a) : RMacro ω (da a) :=
  ⟨ha.macro.da, by rw [← da_star, ha.real]⟩

theorem inverse (ha : RMacro ω a) (h : ‖a - 1‖ < 1) : RMacro ω (Ring.inverse a) :=
  ⟨ha.macro.inverse h, IsSelfAdjoint.ringInverse ha.real⟩

theorem widen (ha : RMacro .narrow a) : RMacro ω a :=
  ⟨ha.macro.widen, ha.real⟩

end HamiltonJacobi.RMacro

theorem Packet.Good.mul_rm (ha : Good ω a) (hb : RMacro ω b) : Good ω (a * b) :=
  ha.mul_right hb.macro hb.real

end

namespace HamiltonJacobi

variable {x y : V} {A B : M} {a : Qpkt}

theorem VGood.rm (hx : VGood ω x) : VMacro ω x := ⟨hx.1.rm, hx.2.rm⟩
theorem VGood.silent (hx : VGood ω x) : VSilent x := ⟨hx.1.silent, hx.2.silent⟩
theorem VMacro.good (hx : VMacro ω x) (h : VSilent x) : VGood ω x :=
  ⟨hx.1.good h.1, hx.2.good h.2⟩

theorem VMacro.zero : VMacro ω 0 := ⟨.zero, .zero⟩
theorem VMacro.add (hx : VMacro ω x) (hy : VMacro ω y) : VMacro ω (x + y) :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩
theorem VMacro.sub (hx : VMacro ω x) (hy : VMacro ω y) : VMacro ω (x - y) :=
  ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

theorem VGood.zero : VGood ω 0 := ⟨.zero, .zero⟩
theorem VGood.add (hx : VGood ω x) (hy : VGood ω y) : VGood ω (x + y) :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩
theorem VGood.sub (hx : VGood ω x) (hy : VGood ω y) : VGood ω (x - y) :=
  ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩
theorem VGood.neg (hx : VGood ω x) : VGood ω (-x) := ⟨hx.1.neg, hx.2.neg⟩
theorem VGood.smul (hx : VGood ω x) (s : 𝓡) : VGood ω (s • x) :=
  ⟨hx.1.smul _, hx.2.smul _⟩

theorem VSilent.add (hx : VSilent x) (hy : VSilent y) : VSilent (x + y) :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩
theorem VSilent.sub (hx : VSilent x) (hy : VSilent y) : VSilent (x - y) :=
  ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

theorem MMacro.zero : MMacro ω 0 := ⟨.zero, .zero⟩
theorem MMacro.add (hA : MMacro ω A) (hB : MMacro ω B) : MMacro ω (A + B) :=
  ⟨hA.1.add hB.1, hA.2.add hB.2⟩

theorem VMacro.dot (hx : VMacro ω x) (hy : VMacro ω y) : RMacro ω (dot x y) :=
  (hx.1.mul hy.1).add (hx.2.mul hy.2)

theorem MMacro.mv (hA : MMacro ω A) (hx : VMacro ω x) : VMacro ω (mv A x) :=
  ⟨hA.1.dot hx, hA.2.dot hx⟩

theorem RMacro.vmul (ha : RMacro ω a) (hx : VMacro ω x) : VMacro ω (a • x) :=
  ⟨ha.mul hx.1, ha.mul hx.2⟩

theorem RMacro.mmul (ha : RMacro ω a) (hA : MMacro ω A) : MMacro ω (a • A) :=
  ⟨ha.vmul hA.1, ha.vmul hA.2⟩

theorem VMacro.dot_good (hx : VMacro ω x) (hy : VGood ω y) : Good ω (HamiltonJacobi.dot x y) :=
  (hx.1.mul_good hy.1).add (hx.2.mul_good hy.2)
theorem MMacro.mv_good (hA : MMacro ω A) (hx : VGood ω x) : VGood ω (HamiltonJacobi.mv A x) :=
  ⟨hA.1.dot_good hx, hA.2.dot_good hx⟩
theorem RMacro.vmul_good (ha : RMacro ω a) (hx : VGood ω x) : VGood ω (a • x) :=
  ⟨ha.mul_good hx.1, ha.mul_good hx.2⟩

theorem VGood.dot_rm (hx : VGood ω x) (hy : VMacro ω y) : Good ω (dot x y) :=
  (hx.1.mul_rm hy.1).add (hx.2.mul_rm hy.2)

theorem RMacro.grad (ha : RMacro ω a) : VMacro ω (grad a) := ⟨ha.dz, ha.da⟩

theorem VGood.vt (hx : VGood ω x) : VGood ω (vt x) := ⟨hx.1.dt, hx.2.dt⟩

end HamiltonJacobi

namespace Packet

variable {a : Qpkt} {x : V}

theorem Good.grad (ha : Good ω a) : VGood ω (grad a) := ⟨ha.dz, ha.da⟩
theorem Good.gpred (ha : Good ω a) : VGood ω (gpred a) := ⟨ha.gz, ha.da⟩

theorem Good.vmul_rm (ha : Good ω a) (hx : VMacro ω x) : VGood ω (a • x) :=
  ⟨ha.mul_rm hx.1, ha.mul_rm hx.2⟩

end Packet

namespace HamiltonJacobi

variable {v u : V} {A B : M}

theorem VMacro.star_eq (h : VMacro ω v) : star v = v :=
  Prod.ext h.1.real h.2.real

theorem VMacro.jac (h : VMacro ω v) : MMacro ω (Jac v) :=
  MMacro.add ⟨⟨.one, .zero⟩, .zero, .one⟩ ⟨h.1.grad, h.2.grad⟩

theorem MMacro.transpose (h : MMacro ω A) : MMacro ω (transp A) :=
  ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩

theorem MMacro.det (h : MMacro ω A) : RMacro ω (det A) :=
  .sub (h.1.1.mul h.2.2) (h.1.2.mul h.2.1)

theorem MMacro.inv_matrix (h : MMacro ω A) (ha : NearId A) : MMacro ω (mi A) :=
  (h.det.inverse ha.det_near).mmul ⟨⟨h.2.2, h.1.2.neg⟩, h.2.1.neg, h.1.1⟩

theorem VMacro.curlAct_good (h : VMacro ω u) (g : VGood ω v) :
    VGood ω (curlAct u v) :=
  (g.2.dz.sub g.1.da).vmul_rm ⟨h.2.neg, h.1⟩

theorem MMacro.mm (ha : MMacro ω A) (hb : MMacro ω B) : MMacro ω (mm A B) :=
  ⟨hb.transpose.mv ha.1, hb.transpose.mv ha.2⟩

end HamiltonJacobi
end HarmonicTransfer

/-! ## Discs -/

namespace HarmonicTransfer.Asymptotic.Disc

open HarmonicTransfer HamiltonJacobi Packet
open scoped FastPack

variable [Scale] {v k : 𝓡 → V} {f : 𝓡 → Qpkt}

theorem Jac (hv : Disc v) : Disc (fun z => Jac (v z)) :=
  (Disc.const idMat).add (hv.cmap vgrad)

theorem curlAct (hv : Disc v) (hk : Disc k) :
    Disc (fun z => curlAct (v z) (k z)) :=
  ((hk.snd.cmap dz).sub (hk.fst.cmap da)).smul (hv.snd.neg.prodMk hv.fst)

theorem lie (hv : Disc v) (hk : Disc k) : Disc (fun z => lie (v z) (k z)) :=
  ((hk.cmap vt).add ((dot_pair hv hk).cmap grad)).add (curlAct hv hk)

theorem cont (hv : Disc v) (hf : Disc f) : Disc (fun z => cont (v z) (f z)) :=
  ((hf.cmap dt).add ((hf.mul hv.fst).cmap dz)).add ((hf.mul hv.snd).cmap da)

end HarmonicTransfer.Asymptotic.Disc

/-! ## A helper for preserving analytic parameter dependence -/
namespace HarmonicTransfer.HamiltonJacobi
open Analysis.AsymptoticField Filter Topology

/-- Analyticity along an arc, by passage to the limit through an iteration. -/
theorem disc_iter [Scale] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [IsUltrametricDist Y] {F : 𝓡 → Y → Y} {g : 𝓡 → Y}
    (t : ∀ z, ‖z‖ < 1 → Tendsto (fun n => (F z)^[n] 0) atTop (𝓝 (g z)))
    (p : Y → Prop) (b : p 0)
    (s : ∀ f, Disc f → (∀ z, ‖z‖ < 1 → p (f z)) →
      Disc (fun z => F z (f z)) ∧ ∀ z, ‖z‖ < 1 → p (F z (f z))) :
    Disc g := by
  apply Disc.of_tendsto _ t
  suffices ∀ n : ℕ, Disc (fun z => (F z)^[n] 0) ∧ ∀ z, ‖z‖ < 1 → p ((F z)^[n] 0)
    from fun n => (this n).1
  intro n
  induction n with
  | zero => exact ⟨.const _, fun _ _ => b⟩
  | succ n ih => simpa only [Function.iterate_succ_apply'] using s _ ih.1 ih.2

end HarmonicTransfer.HamiltonJacobi

end

end OAI.MathematicalPhysics.NavierStokes
