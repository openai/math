module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.System
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Lin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import all Mathlib.Basic.Complex.Basic -- complex mul reduction in vring
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanOps

/-!
# Pointwise algebra for the Cartesian–angular bridge

See `Ancient.Bridge` for context and notation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Bridge

open scoped Extensions.Matrix

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff ComplexConjugate
sb_fix_matrix

noncomputable section

@[expose] public section
open SmoothBranching
open scoped SmoothBranching.TensorRing.Gen SmoothBranching.VRing

/-!
## Null-frame algebra

We calculate with scalar indices in the standard Lorentz space
(complexified over ℂ) and directions `d n p q` of a complex null
frame. Indices on tensors are covariant unless noted.

This file records matrix relations of an arbitrary null frame, slot
conventions, and some algebraic formulas for the Schwarzschild
connection in the angular system.
-/

section
open SmoothBranching.CEFE Dir Bi Slot

/-! For coordinate vring calculations we'll sometimes pack an entire tensor into
a single identity (after precomposition into real vectors). -/

class Coordinates (T : Type) where
  Space : Type
  coord : T → Space
  inj : Function.Injective coord

namespace Coordinates

instance : Coordinates ℂ := ⟨ℝ × ℝ, fun z => (z.re, z.im),
  fun _ _ h => Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

instance : Coordinates ℝ := ⟨_, id, fun _ _ => id⟩

instance (k : ℕ) {T : Type} [Coordinates T] : Coordinates (Fin k → T) :=
  ⟨Fin k → Space T, fun f i => coord (f i), fun _ _ h => funext fun i => inj (congrFun h i)⟩

instance {T : Type} [Coordinates T] : Coordinates (Dir → T) :=
  ⟨_, fun f => (coord (f d), coord (f n), coord (f p), coord (f q)),
    fun _ _ h => by
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hd, hn, hp, hq⟩
      funext i
      apply inj
      cases i <;> assumption⟩

instance {T : Type} [Coordinates T] : Coordinates (Bi → T) :=
  ⟨_, fun f => (coord (f dn), coord (f dp), coord (f dq),
        coord (f np), coord (f nq), coord (f pq)),
    fun _ _ h => by
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hdn, hdp, hdq, hnp, hnq, hpq⟩
      funext b
      apply inj
      cases b <;> assumption⟩

/-- Turn an equation into a vring hint. -/
lemma hint {T : Type} [Coordinates T] {x y : T} (h : x = y) :
    coord x = coord y := congrArg _ h

end Coordinates

open Coordinates

def η : Dir → Dir → ℂ
  | d, n | n, d | p, q | q, p => 1
  | _, _ => 0

lemma η_sym (i j : Dir) : η i j = η j i := by cases i <;> cases j <;> rfl

def hs (a : Fin 4) : ℂ := if a = 0 then -1 else 1

lemma hs_sq (a : Fin 4) : hs a * hs a = 1 := by unfold hs; split <;> tensor_ring

lemma sum_dir (f : Dir → ℂ) : ∑ i, f i = f d + (f n + (f p + f q)) := by
  have uu : Finset.univ = {d, n, p, q} := by decide
  rw [uu, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    <;> decide

lemma sum_mirror (f : Dir → ℂ) : ∑ i, f i = ∑ i : Dir, f i.mirror := by
  rw [sum_dir, sum_dir, add_comm (f p)]; rfl

lemma η_inv : ∀ i j, ∑ k, η i k * η k j = if i = j then 1 else 0 := by
  simp only [sum_dir, ← funext_iff]
  apply inj; vring

lemma conj_η (i j : Dir) : conj (η i j) = η i.mirror j.mirror := by
  revert i j
  simp only [← funext_iff]
  apply inj; vring

lemma conj_hs (a : Fin 4) : conj (hs a) = hs a := by unfold hs; split <;> simp

/-- Rectangular left and right inverses are interchangeable here. -/
lemma left_inv {X : Dir → Fin 4 → ℂ} {Y : Fin 4 → Dir → ℂ}
    (hyp : ∀ i j, ∑ a, X i a * Y a j = if i = j then 1 else 0) :
    ∀ a b, ∑ i, Y a i * X i b = if a = b then 1 else 0 := by
  have r : Matrix.of X * Matrix.of Y = 1 := by
    ext i j : 2
    rw [Matrix.one_apply]; exact hyp i j
  have c : Fintype.card Dir = Fintype.card (Fin 4) := by decide
  have l := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ c).mp r
  intro a b
  rw [← Matrix.one_apply, ← l]; rfl

abbrev Basis := Dir → Fin 4 → ℂ

def dual (E : Basis) (a : Fin 4) (i : Dir) : ℂ := hs a * ∑ j, E j a * η j i

structure Frame (E : Basis) : Prop where
  dot : ∀ i j, ∑ a, E i a * hs a * E j a = η i j
  real : ∀ i a, conj (E i a) = E i.mirror a

variable {E : Basis}

lemma Frame.right (fr : Frame E) : ∀ i j,
    ∑ a, E i a * dual E a j = if i = j then 1 else 0 := by
  intro i j
  unfold dual
  tensor_ring [fr.dot, η_sym, η_inv]

lemma Frame.left (fr : Frame E) : ∀ a b,
    ∑ i, dual E a i * E i b = if a = b then 1 else 0 := left_inv fr.right

lemma Frame.complete (fr : Frame E) : ∀ a b,
    ∑ i, ∑ j, E i a * η i j * E j b =
      hs a * (if a = b then 1 else 0) := by
  intro a b
  rw [← fr.left a b]
  unfold dual
  tensor_ring [hs_sq]

lemma Frame.dual_real (fr : Frame E) (a : Fin 4) (i : Dir) :
    conj (dual E a i) = dual E a i.mirror := by
  unfold dual
  simp only [map_mul, map_sum, conj_hs, fr.real, conj_η]
  rw [sum_mirror (fun j => E j a * η j i.mirror)]

/-! Bivector slot convention -/

def rotAt (z : Z ℂ) : Dir → Dir → ℂ
  | d, n => z dn
  | d, p => z dp
  | d, q => z dq
  | n, p => z np
  | n, q => z nq
  | p, q => z pq
  | n, d => -z dn
  | p, d => -z dp
  | q, d => -z dq
  | p, n => -z np
  | q, n => -z nq
  | q, p => -z pq
  | _, _ => 0

lemma rotAt_bi (z : Z ℂ) (b : Bi) : rotAt z b.left b.right = z b := by cases b <;> rfl

lemma rotAt_skew (z : Z ℂ) : ∀ i j, rotAt z i j = -rotAt z j i := by
  simp only [← funext_iff]
  apply inj; vring

lemma rotAt_eq (z : Z ℂ) (r : Dir → Dir → ℂ)
    (skew : ∀ i j, r i j = -r j i) (eq : ∀ b : Bi, z b = r b.left b.right) :
    ∀ i j, rotAt z i j = r i j := by
  simp only [← funext_iff] at skew eq ⊢
  apply inj; vring_mod [hint skew, hint eq]

lemma rotAt_real {z : Z ℂ} (hz : ∀ b : Bi, conj (z b) = Z.mirror z b) :
    ∀ i j, conj (rotAt z i j) = rotAt z i.mirror j.mirror := by
  simp only [← funext_iff] at hz ⊢
  apply inj; vring_mod [hint hz]

lemma rotAt_mirror (z : Z ℂ) :
    ∀ b : Bi, Z.mirror z b = rotAt z b.left.mirror b.right.mirror := by
  intro b; cases b <;> rfl

/-! Scaled connection coefficients in the EF frame. The argument u
is x = 1/r. F = 1/2−x. The metric η splits into radial and angular
blocks; the normalized curvature is the algebraic tensor of this
splitting. -/

def radial : Dir → Dir → ℂ
  | d, n | n, d => 1
  | _, _ => 0

/-- Normalized Weyl tensor of Schwarzschild from the radial metric. -/
def sch {ι : Type} (g rad : ι → ι → ℂ) (i j k l : ι) : ℂ :=
  -(g i k * g j l - g i l * g j k) +
    3 * ((rad i k * rad j l - rad i l * rad j k) +
      ((g i k - rad i k) * (g j l - rad j l) -
       (g i l - rad i l) * (g j k - rad j k)))

/-- d log r -/
def dil (u : ℂ) : Dir → ℂ
  | d => 1/2 - u
  | n => 1
  | p | q => 0

/-- Γ i j k such that ∇ along i of E_j = Γ i j k E_k. -/
def Γ (u : ℂ) : Dir → Dir → Dir → ℂ
  | d, d, d => u
  | d, n, n => -u
  | p, d, p | q, d, q => 1/2 - u
  | p, n, p | q, n, q => 1
  | p, q, d | q, p, d => -1
  | p, q, n | q, p, n => -(1/2 - u)
  | _, _, _ => 0

/-- Projected commutator of scaled directions. -/
def br (u : ℂ) : Dir → Dir → Dir → ℂ
  | n, d, d => 1
  | n, d, n => u - (1/2 - u)
  | d, n, d => -1
  | d, n, n => -(u - (1/2 - u))
  | _, _, _ => 0

lemma Γ_metric (u : ℂ) : ∀ i j k,
    ∑ l, Γ u i j l * η l k = -∑ l, Γ u i k l * η l j := by
  simp only [sum_dir, ← funext_iff]
  apply inj; vring

lemma Γ_torsion (u : ℂ) : ∀ i j k,
    br u i j k =
      Γ u i j k - Γ u j i k +
      dil u i * (if j = k then 1 else 0) -
      dil u j * (if i = k then 1 else 0) := by
  simp only [← funext_iff]
  apply inj; vring

/-- Dummy derivative; used to evaluate the connection term pointwise. -/
def staticOps (u : ℂ) : Ops ℂ :=
  ⟨fun _ _ => 0, u • LinearMap.id⟩

lemma conn_vec (u : ℂ) (z : Z ℂ) : ∀ (i j : Dir),
    (staticOps u).conn i z j =
      dil u i * z j - (∑ l : Dir, Γ u i j l * z l) + rotAt z i j := by
  simp only [sum_dir, ← funext_iff]
  apply inj; vring

lemma conn_rot (u : ℂ) (z : Z ℂ) : ∀ i (b : Bi),
    (staticOps u).conn i z b =
      -(∑ l, Γ u i b.left l * rotAt z l b.right) -
       (∑ l, Γ u i b.right l * rotAt z b.left l) +
       u * ∑ k, ∑ l : Dir, sch η radial b.left b.right k i * η k l * z l := by
  simp only [sum_dir, ← funext_iff]
  apply inj; vring

lemma bracket_static (u : ℂ) (a : A ℂ) (k : Slot) : ∀ b : Bi,
    (staticOps u).bracket a b k =
      -∑ l, br u b.left b.right l * a l k := by
  simp only [sum_dir, ← funext_iff]
  apply inj; vring

lemma rotAt_combo {ι : Type} [Fintype ι] (c : ι → ℂ) (z : ι → Z ℂ) (i j : Dir) :
    rotAt (fun k => ∑ a, c a * z a k) i j = ∑ a, c a * rotAt (z a) i j := by
  refine rotAt_eq _ (fun i j => ∑ a, c a * rotAt (z a) i j) ?_ ?_ i j
  · intro i j
    simp only [show ∀ a, rotAt (z a) i j = -rotAt (z a) j i from fun _ => rotAt_skew ..,
      mul_neg, Finset.sum_neg_distrib]
  · intro b; simp only [rotAt_bi]

lemma conn_combo {ι : Type} [Fintype ι] (u : ℂ) (c : ι → ℂ) (z : ι → Z ℂ)
    (i : Dir) (k : Slot) :
    (staticOps u).conn i (fun l => ∑ a, c a * z a l) k =
      ∑ a, c a * (staticOps u).conn i (z a) k := by
  cases k <;> simp only [conn_vec, conn_rot, rotAt_combo] <;> tensor_ring

end

/-!
## Encoding Poincaré components in null slots

Covariant components of real vectors/bivectors in a complex null frame,
and the inverse map using the dual frame.
-/

section
open SmoothBranching.CEFE Dir Bi Slot Coordinates

/-- Internal covariant components. -/
def low (M : LorAlg) (a b : Fin 4) : ℂ := hs a * M.act (e4 b) a

lemma conj_low (M : LorAlg) (a b : Fin 4) : conj (low M a b) = low M a b := by
  simp only [low, map_mul, conj_hs, Complex.conj_ofReal]

lemma low_add (M N : LorAlg) (a b : Fin 4) :
    low (M + N) a b = low M a b + low N a b := by
  simp only [low, OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan.cartan_lin, Pi.add_apply, Complex.ofReal_add, mul_add]

lemma low_smul (t : ℝ) (M : LorAlg) (a b : Fin 4) :
    low (t • M) a b = t * low M a b := by
  simp only [low, OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan.cartan_lin, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  tensor_ring

def lowL (a b : Fin 4) : LorAlg →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => low M a b
      map_add' := fun M N => low_add M N a b
      map_smul' := fun t M => low_smul t M a b }

lemma low_skew (M : LorAlg) : ∀ a b, low M a b = -low M b a := by
  simp only [← funext_iff]; apply inj; vring

lemma low_act (M : LorAlg) (v : V 4) : ∀ a,
    (M.act v a : ℂ) = hs a * ∑ b, low M a b * v b := by
  simp only [Fin.sum_univ_four, ← funext_iff]
  apply inj; vring

lemma low_br (M N : LorAlg) : ∀ a b,
    low (M.br N) a b =
      ∑ c, hs c * (low M a c * low N c b - low N a c * low M c b) := by
  simp only [Fin.sum_univ_four, ← funext_iff]
  apply inj; vring

lemma low_on₂ (w : Two LorAlg) (v u : V 4) (a b : Fin 4) :
    low (on₂ w v u) a b =
      ∑ c, ∑ e, v c * (u e * low (w.get c e) a b) := by
  simp only [Fin.sum_univ_four, on₂, sum4, low_add, low_smul]

def high (f : Fin 4 → Fin 4 → ℂ) : LorAlg :=
  (fun i => (f i.succ 0).re, row3 (f 3 2).re (f 1 3).re (f 2 1).re)

lemma high_low (M : LorAlg) : high (low M) = M := by vring

lemma low_high {f : Fin 4 → Fin 4 → ℂ} (sk : ∀ a b, f a b = -f b a)
    (rl : ∀ a b, conj (f a b) = f a b) : low (high f) = f := by
  simp only [← funext_iff] at sk rl
  apply inj; vring_mod [hint sk, hint rl]

/-- Passing to the null-frame slots; vector slots scaled by x = 1/r. -/
def enc (x : ℝ) (E : Basis) (v : PA) : Z ℂ
  | .vec i => x * ∑ a, E i a * hs a * v.1 a
  | .rot b => ∑ a, ∑ c, E b.left a * E b.right c * low v.2 a c

def decV (x : ℝ) (E : Basis) (z : Z ℂ) (a : Fin 4) : ℂ :=
  (x : ℂ)⁻¹ * hs a * ∑ i : Dir, dual E a i * z i

def decR (E : Basis) (z : Z ℂ) (a b : Fin 4) : ℂ :=
  ∑ i, ∑ j, dual E a i * dual E b j * rotAt z i j

def dec (x : ℝ) (E : Basis) (z : Z ℂ) : PA :=
  (fun a => (decV x E z a).re, high (decR E z))

section

variable (x : ℝ) (E : Basis)

lemma enc_add (v w : PA) (k : Slot) :
    enc x E (v + w) k = enc x E v k + enc x E w k := by
  cases k <;> simp only [enc, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Complex.ofReal_add, low_add] <;> tensor_ring

lemma enc_smul (t : ℝ) (v : PA) (k : Slot) :
    enc x E (t • v) k = t * enc x E v k := by
  cases k <;> simp only [enc, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_mul, low_smul] <;> tensor_ring

lemma enc_sub (v w : PA) (k : Slot) :
    enc x E (v - w) k = enc x E v k - enc x E w k := by
  rw [eq_sub_iff_add_eq, ← enc_add, sub_add_cancel]

lemma rotAt_enc (v : PA) : ∀ i j,
    rotAt (enc x E v) i j = ∑ a, ∑ b, E i a * E j b * low v.2 a b :=
  rotAt_eq _ _ (fun _ _ => by tensor_ring [low_skew v.2]) (fun _ => rfl)

end

variable {x : ℝ} {E : Basis}

lemma enc_real (fr : Frame E) (x : ℝ) (v : PA) (k : Slot) :
    conj (enc x E v k) = Z.mirror (enc x E v) k := by
  cases k with
  | vec i =>
    change _ = enc x E v i.mirror
    simp only [enc, map_mul, map_sum, Complex.conj_ofReal, fr.real, conj_hs]
  | rot b =>
    rw [rotAt_mirror, rotAt_enc]
    simp only [enc, map_sum, map_mul, fr.real, conj_low]

lemma dec_enc (hx : x ≠ 0) (fr : Frame E) (v : PA) :
    dec x E (enc x E v) = v := by
  have hxi : (x : ℂ)⁻¹ * x = 1 := inv_mul_cancel₀ (by exact_mod_cast hx)
  have vproj (a : Fin 4) : decV x E (enc x E v) a = v.1 a := by
    simp only [decV, enc]
    tensor_ring [hxi, fr.left, hs_sq]
  have rproj : decR E (enc x E v) = low v.2 := by
    funext a b
    simp only [decR, rotAt_enc]
    tensor_ring [fr.left]
  simp only [dec, vproj, rproj, high_low, Complex.ofReal_re]

lemma enc_inj (hx : x ≠ 0) (fr : Frame E) : Function.Injective (enc x E) :=
  Function.LeftInverse.injective (dec_enc hx fr)

private lemma sum_mirror₂ (f : Dir → Dir → ℂ) :
    ∑ i, ∑ j, f i j = ∑ i : Dir, ∑ j : Dir, f i.mirror j.mirror := by
  rw [sum_mirror]
  exact Finset.sum_congr rfl (fun _ _ => sum_mirror _)

lemma enc_dec (hx : x ≠ 0) (fr : Frame E) {z : Z ℂ}
    (hz : ∀ k, conj (z k) = Z.mirror z k) :
    enc x E (dec x E z) = z := by
  have realV (i : Dir) : conj (z i) = z i.mirror := hz _
  have realR := rotAt_real (z := z) (fun b => hz b)
  have vproj (a : Fin 4) : ((dec x E z).1 a : ℂ) = decV x E z a := by
    change ((decV x E z a).re : ℂ) = _
    apply Complex.conj_eq_iff_re.mp
    simp only [decV, map_mul, map_inv₀, Complex.conj_ofReal, conj_hs, map_sum,
      fr.dual_real, realV]
    rw [sum_mirror (fun i : Dir => dual E a i * z i)]
  have rproj : low (dec x E z).2 = decR E z := by
    apply low_high
    · intro a b
      unfold decR
      tensor_ring [rotAt_skew z]
    · intro a b
      simp only [decR, map_sum, map_mul, fr.dual_real, realR]
      symm
      apply sum_mirror₂
  have hxi : (x : ℂ)⁻¹ * x = 1 := inv_mul_cancel₀ (by exact_mod_cast hx)
  funext k
  cases k with
  | vec i =>
    simp only [enc, vproj, decV]
    tensor_ring [hxi, hs_sq, fr.right]
  | rot b =>
    simp only [enc, rproj, decR]
    rw [← rotAt_bi z b]
    tensor_ring [fr.right]

end

/-!
## Null-frame Weyl components

Verify the Weyl slot relations after expressing covariant components
in an arbitrary null frame.
-/

section
open SmoothBranching.CEFE Dir Bi Slot Coordinates

def slotW (w : Two LorAlg) (a b c e : Fin 4) : ℂ :=
  low (w.get c e) a b

def nullW (E : Basis) (w : Two LorAlg) (i j k l : Dir) : ℂ :=
  ∑ a, ∑ b, ∑ c, ∑ e, slotW w a b c e * E i a * E j b * E k c * E l e

private lemma slot_calculation {z : W ℂ} (tor : ∀ b (i : Dir), z b i = 0)
    (R : Dir → Dir → Dir → Dir → ℂ)
    (hR : ∀ b c : Bi, z b c = R c.left c.right b.left b.right)
    (sk : ∀ i j k l, R i j k l = -R j i k l)
    (pair : ∀ i j k l, R i j k l = R k l i j)
    (cyc : ∀ i j k l, R i j k l + R i k l j + R i l j k = 0)
    (tr : ∀ j l, ∑ i, ∑ k, R i j k l * η i k = 0) :
    IsWeyl z := by
  have useTr (j l : Dir) (c : ℂ) {a b : ℂ}
      (h : a - b = c * (R d j n l + (R n j d l + (R p j q l + R q j p l)))) : a = b := by
    simp only [sum_dir, η, mul_zero, mul_one, add_zero, zero_add] at tr
    rw [← sub_eq_zero, h, tr, mul_zero]
  have dn_tr : z dp nq + z dq np = z dn dn := by
    simp only [hR, Bi.left, Bi.right]
    apply useTr d n 1
    tensor_ring [sk, pair]
  refine ⟨tor, ?_,
    useTr d d (1/2) ?_, useTr n n (1/2) ?_, useTr p p (1/2) ?_, useTr q q (1/2) ?_,
    dn_tr, Eq.trans (useTr p q (-1) ?_) dn_tr,
    sub_eq_zero.mp (Eq.trans ?_ (cyc d p n q)),
    useTr d p (-1) ?_, useTr n p 1 ?_, useTr d q (-1) ?_, useTr n q 1 ?_⟩
  · intro b c; rw [hR, hR, pair]
  all_goals
    simp only [hR, Bi.left, Bi.right]
    tensor_ring [sk, pair]

lemma slotW_skew (w : Two LorAlg) (a b c e : Fin 4) :
    slotW w a b c e = -slotW w b a c e := low_skew ..

private lemma low_dot (M : LorAlg) : ∀ a b,
    low M a b = -(mdot (M.act (e4 a)) (e4 b) : ℂ) := by
  simp only [← funext_iff]
  apply inj; vring

variable {w : Two LorAlg}

lemma slotW_pair (hw : Kerr.IsWeyl w) (a b c e : Fin 4) :
    slotW w a b c e = slotW w c e a b := by
  simp only [slotW, low_dot, ← on₂_e4]
  rw [hw.pair]

lemma slotW_cyc (hw : Kerr.IsWeyl w) (a b c e : Fin 4) :
    slotW w a b c e + slotW w a c e b + slotW w a e b c = 0 := by
  simp only [slotW, low, ← on₂_e4, ← mul_add, ← Complex.ofReal_add, ← Pi.add_apply]
  rw [hw.cyc, Pi.zero_apply, Complex.ofReal_zero, mul_zero]

lemma slotW_tr (hw : Kerr.IsWeyl w) (b e : Fin 4) :
    ∑ a, slotW w a b a e * hs a = 0 := by
  simp only [slotW, low, ← on₂_e4]
  calc
    _ = ∑ a, (((on₂ w (e4 a) (e4 e)).act (e4 b) a : ℝ) : ℂ) := by tensor_ring [hs_sq]
    _ = 0 := by rw [← Complex.ofReal_sum, ← sum4_eq, hw.trace, Complex.ofReal_zero]

theorem isWeyl_nullW {E : Basis} (fr : Frame E) (hw : Kerr.IsWeyl w)
    (z : W ℂ) (tor : ∀ b (i : Dir), z b i = 0) (c : ℂ)
    (hz : ∀ a b : Bi, z a b = c * nullW E w b.left b.right a.left a.right) :
    IsWeyl z := by
  apply slot_calculation tor (fun i j k l => c * nullW E w i j k l) hz
  · intro i j k l
    unfold nullW
    tensor_ring [slotW_skew w]
  · intro i j k l
    unfold nullW
    tensor_ring [slotW_pair hw]
  · intro i j k l
    unfold nullW
    calc
      _ = c * ∑ a, ∑ b, ∑ s, ∑ t,
          (slotW w a b s t + slotW w a s t b + slotW w a t b s) *
          E i a * E j b * E k s * E l t := by tensor_ring
      _ = 0 := by simp only [slotW_cyc hw, zero_mul, Finset.sum_const_zero, mul_zero]
  · intro j l
    unfold nullW
    tensor_ring [fr.complete, slotW_tr hw]

def flat (a b : Fin 4) : ℂ := hs a * (if a = b then 1 else 0)

/-- In particular the static curvature formula is covariant when the
radial sector is preserved. -/
lemma nullW_sch {E : Basis} (fr : Frame E) (rad : Fin 4 → Fin 4 → ℂ)
    (hw : slotW w = sch flat rad)
    (hr : ∀ i j, ∑ a, ∑ b, E i a * rad a b * E j b = radial i j) :
    nullW E w = sch η radial := by
  funext i j k l
  simp only [nullW, hw, sch, flat]
  tensor_ring [fr.dot, hr, η_sym]

end

/-!
## Connection in aligned frames

The connection transformation calculation at a point:
* `Aligned`: scaled directions match via the coframe and
  the curvature components are the Schwarzschild values.
* `frame_law`: derive the connection coefficients from
  metric compatibility and torsion.
* `Aligned.dEnc_conn`: the change-of-frame contribution plus
  the connection term of the slot system is exactly the physical
  Killing connection term.

Later we will combine with the product rule in actual fields.
-/

section
open SmoothBranching.CEFE Dir Bi Slot

structure Aligned (x : ℝ) (r : Raw) (E X : Basis) : Prop where
  nz : x ≠ 0
  om : r.I.Ω = x
  frame : Frame E
  co : ∀ i a, ∑ m, X i m * (r.A m).e a = E i a
  curvature : nullW E (weyl r) = sch η radial

variable {x : ℝ} {r : Raw} {E X : Basis}

lemma Aligned.theta (al : Aligned x r E X) (i : Dir) (a : Fin 4) :
    ∑ m, (x : ℂ) * X i m * pcof r m a = E i a := by
  have ix := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr al.nz)
  simp only [pcof, Pi.smul_apply, smul_eq_mul, al.om, Complex.ofReal_mul, Complex.ofReal_inv]
  tensor_ring [ix, al.co]

lemma Aligned.cancel (al : Aligned x r E X) (f g : Fin 4 → ℂ)
    (h : ∀ i, ∑ m, X i m * f m = ∑ m, X i m * g m) (m : Fin 4) :
    f m = g m := by
  let Y (l : Fin 4) (i : Dir) := ∑ a, (r.A l).e a * dual E a i
  have le : ∀ l k, ∑ i, Y l i * X i k = if l = k then 1 else 0 := by
    apply left_inv
    intro i j
    unfold Y
    tensor_ring [al.co, al.frame.right]
  calc
    _ = ∑ i, Y m i * ∑ k, X i k * f k := by tensor_ring [le]
    _ = g m := by simp only [h]; tensor_ring [le]

/-- Uniqueness of the metric torsion-free coefficient. -/
private lemma unique_coeff (fr : Frame E) (u : ℂ) (G : Dir → Basis)
    (met : ∀ i j k, ∑ a, G i j a * hs a * E k a =
      -∑ a, G i k a * hs a * E j a)
    (tor : ∀ i j a, G i j a - G j i a =
      -dil u i * E j a + dil u j * E i a + ∑ k, br u i j k * E k a) :
    ∀ i j a, G i j a = ∑ k, Γ u i j k * E k a := by
  let H i j a := G i j a - ∑ k, Γ u i j k * E k a
  have sym (i j : Dir) (a : Fin 4) : H i j a = H j i a := by
    unfold H
    rw [sub_eq_iff_eq_add.mp (tor i j a)]
    simp only [Γ_torsion]
    tensor_ring
  let K i j k := ∑ a, H i j a * hs a * E k a
  have swap (i j k) : K i j k = K j i k := by unfold K; simp only [sym i j]
  have eq (i j k) : K i j k =
      (∑ a, G i j a * hs a * E k a) - ∑ l, Γ u i j l * η l k := by
    unfold K H
    tensor_ring [fr.dot, η_sym]
  have skew (i j k) : K i j k = -K i k j := by
    rw [eq, eq, met, Γ_metric]
    tensor_ring
  have zero (i j k) : K i j k = 0 := by tensor_ring [swap, skew]
  intro i j a
  apply sub_eq_zero.mp
  change H i j a = 0
  calc
    _ = hs a * ∑ k, dual E a k * K i j k := by
      unfold K
      tensor_ring [fr.left, hs_sq]
    _ = 0 := by simp only [zero, mul_zero, Finset.sum_const_zero]

def frameTerm (x : ℝ) (r : Raw) (E X : Basis) (i : Dir) : Basis := fun j a =>
    (∑ k, Γ x i j k * E k a) -
      ∑ m, ∑ b, X i m * hs a * low (pconn r m) a b * E j b

/-- Determine dE from compatibility with θ and the frame condition. -/
theorem frame_law (al : Aligned x r E X)
    (dE dX : Dir → Basis) (dθ : Fin 4 → Fin 4 → V 4)
    (tor : ∀ m l, dθ m l + (pconn r m).act (pcof r l) =
      dθ l m + (pconn r l).act (pcof r m))
    (met : ∀ i j k, ∑ a, (dE i j a * hs a * E k a + E j a * hs a * dE i k a) = 0)
    (co : ∀ i j a, dE i j a =
      ∑ m, (((-dil x i * x) * X j m + x * dX i j m) * pcof r m a +
            (x : ℂ) * X j m * ∑ l, X i l * dθ l m a))
    (brk : ∀ i j m, dX i j m - dX j i m = ∑ k, br x i j k * X k m) :
    dE = frameTerm x r E X := by
  let G i j a := dE i j a + ∑ m, ∑ b, X i m * hs a * low (pconn r m) a b * E j b
  let T m l a := ((dθ m l + (pconn r m).act (pcof r l)) a : ℂ)
  have sym (m l a) : T m l a = T l m a := by unfold T; rw [tor]
  have geq (i j a) : G i j a =
      -dil x i * E j a + (x : ℂ) * (∑ m, dX i j m * pcof r m a) +
      (x : ℂ) * ∑ m, ∑ l, X i m * X j l * T m l a := by
    simp only [G, co, T, Pi.add_apply, Complex.ofReal_add, low_act]
    tensor_ring [al.theta]
  funext i j a
  apply eq_sub_iff_add_eq.mpr
  apply unique_coeff al.frame x G
  · intro i j k
    rw [← add_eq_zero_iff_eq_neg, ← met i j k]
    unfold G
    tensor_ring [low_skew, hs_sq]
  · intro i j a
    rw [geq, geq]
    simp only [show ∀ m, dX i j m = _ from fun m =>
      sub_eq_iff_eq_add.mp (brk i j m)]
    tensor_ring [sym, al.theta]

/-- Change of encoding due just to change in x and E. -/
def dEnc (x : ℝ) (E : Basis) (dx : ℂ) (dE : Basis) (v : PA) : Z ℂ
  | .vec i => ∑ a, (dx * E i a + x * dE i a) * hs a * v.1 a
  | .rot b => ∑ a, ∑ c,
      (dE b.left a * E b.right c + E b.left a * dE b.right c) * low v.2 a c

private lemma low_curv (al : Aligned x r E X) (v : V 4) (m a b : Fin 4) :
    low (on₂ (pweyl r) v (pcof r m)) a b =
      (x : ℂ)^3 * ∑ c, ∑ e, slotW (weyl r) a b c e * v c * pcof r m e := by
  simp only [pweyl, al.om, OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan.cartan_lin, low_smul, Complex.ofReal_pow, low_on₂, slotW]
  tensor_ring

theorem Aligned.dEnc_conn (al : Aligned x r E X) (i : Dir) (v : PA) (k : Slot) :
    dEnc x E (-dil x i * x) (frameTerm x r E X i) v k +
    (staticOps x).conn i (enc x E v) k =
      ∑ m, X i m * enc x E (pkw r m v) k := by
  cases k with
  | vec j =>
    simp only [dEnc, frameTerm, conn_vec, rotAt_enc, enc, pkw, Pi.sub_apply,
      Complex.ofReal_sub, low_act]
    tensor_ring [al.theta, hs_sq, low_skew]
  | rot b =>
    simp only [dEnc, frameTerm, conn_rot, rotAt_enc, enc, pkw,
      low_add, low_br, low_curv al, ← al.curvature, nullW]
    tensor_ring [al.theta, al.frame.complete, hs_sq, low_skew]

end

end -- public

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Bridge
