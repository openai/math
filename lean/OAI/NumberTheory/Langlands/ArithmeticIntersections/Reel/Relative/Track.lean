module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Role
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Relative comparisons with auxiliary references

Original factor A, pad by an auxiliary family of harmonic
valuation. Rate p and cost c in **total length** units of A.

The Track rules are our statement of the relative proposition:
build by arbitrary finite tensor products; end with the mean
inequality, error explicitly 4 times cost times center height.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative

open BLine Set Filter Topology MeasureTheory Theater

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}


variable {s : Stage K S}

namespace Backdrop

lemma const (x : S A) : Backdrop s (fun _ => x) (fun _ => x) := by
  refine ⟨fun _ => .const _, fun _ => harmOn_const _, ?_, fun _ _ => ?_⟩ <;>
    simp only [Close, gap_self] <;> exact High.const _

variable {f : s.Site → S A} {g : s.Site → S B} {u : ℕ × K → S A} {v : ℕ × K → S B}

lemma tensor (x : Backdrop s f u) (y : Backdrop s g v) :
    Backdrop s (fun q => S.mul (f q) (g q)) (fun i => S.mul (u i) (v i)) where
  pos n := (x.pos n).mul (y.pos n)
  harm n := by simpa only [S.rk_mul] using (x.harm n).add (y.harm n)
  center := x.center.tensor y.center
  bd w h := (x.bd w h).tensor (y.bd w h)

lemma act (x : Backdrop s f u) (i : A.Iso B) :
    Backdrop s (fun q => S.act i (f q)) (fun j => S.act i (u j)) where
  pos n := (x.pos n).act i
  harm n := by simpa only [S.rk_act] using x.harm n
  center := by simpa only [Close, S.gap_act] using x.center
  bd w h := by simpa only [Close, S.gap_act] using x.bd w h

end Backdrop

/-- Padding scheme with moving references. -/
structure Pack (s : Stage K S) (A : Row C) where
  aux : Row C
  out : Row C
  iso : Row.Iso (A * aux) out
  leaf : s.Site → S aux
  moving : ℕ × K → S aux

namespace Pack

variable (P : Pack s A)

abbrev Valid := Backdrop s P.leaf P.moving

def atSite (q : s.Site) (x : S A) := S.act P.iso (S.mul x (P.leaf q))

def extend (E : s.Site → S A) (q : s.Site) := P.atSite q (E q)

def atMov (i : ℕ × K) (x : S A) := S.act P.iso (S.mul x (P.moving i))

def ref (i : ℕ × K) := P.atMov i 0

lemma gap_site (q) (x y : S A) : gap (P.atSite q x) (P.atSite q y) = gap x y := by
  simp [atSite]

def id (s : Stage K S) (A : Row C) : Pack s A :=
  ⟨1, A, .mulOne _, 0, 0⟩

lemma id_extend (E : s.Site → S A) : (id s A).extend E = E :=
  funext fun _ => S.act_mulOne _

lemma id_ref : (id s A).ref = 0 := funext fun _ => S.act_mulOne _

lemma valid_id : (id s A).Valid := Backdrop.const _

def simple {I : Row C} (f : s.Site → S I) (u : ℕ × K → S I) : Pack s A :=
  ⟨I, A * I, .refl _, f, u⟩

def switch (A B I J : Row C) : Row.Iso (A * B * (I * J)) (A * I * (B * J)) :=
  let k := (Row.Iso.mulComm B (I * J)).trans ((Row.Iso.mulAssoc I J B).trans
    ((Row.Iso.refl I).mul (.mulComm ..)))
  let m := (Row.Iso.mulAssoc A B (I * J)).trans ((Row.Iso.refl A).mul k)
  m.trans (Row.Iso.mulAssoc A I (B * J)).symm

private lemma switch_act {I J : Row C} (a : S A) (b : S B) (x : S I) (y : S J) :
    S.act (switch A B I J) (S.mul (S.mul a b) (S.mul x y)) =
      S.mul (S.mul a x) (S.mul b y) := by
  simp only [switch, S.act_trans, S.act_mulAssoc, S.act_mul, S.act_refl, S.act_mulComm]
  rw [← S.act_mulAssoc, S.act_symm_act]

variable (Q : Pack s B)

def tensor : Pack s (A * B) where
  aux := P.aux * Q.aux
  out := P.out * Q.out
  iso := (switch ..).trans (P.iso.mul Q.iso)
  leaf q := S.mul (P.leaf q) (Q.leaf q)
  moving i := S.mul (P.moving i) (Q.moving i)

lemma extend_tensor (E : s.Site → S A) (F : s.Site → S B) :
    (P.tensor Q).extend (fun q => S.mul (E q) (F q)) =
    (fun q => S.mul (P.extend E q) (Q.extend F q)) := by
  funext q
  simp only [tensor, extend, atSite, S.act_trans, switch_act, S.act_mul]

lemma ref_tensor :
    (P.tensor Q).ref = (fun i => S.mul (P.ref i) (Q.ref i)) := by
  funext i
  simp only [tensor, ref, atMov, S.act_trans]
  rw [← S.mul_zero_zero, switch_act, S.act_mul]

lemma valid_tensor (x : P.Valid) (y : Q.Valid) : (P.tensor Q).Valid := Backdrop.tensor x y

end Pack

variable [IsAlgClosed K]

/-- Stage-local tensor certificate in total units.
`E` the actual tails, `h` displacement cap, p mass bound, c cost. -/
def Track (s : Stage K S) (E : s.Site → S A) (h : s.Site → ℝ) (p c : ℝ) :=
  ∃ P : Pack s A, P.Valid ∧
    Role s h (p / A.dim) (c / A.dim) (P.extend 0) (P.extend E) P.ref

namespace Track

open Geometry.Langlands

variable {E : s.Site → S A} {F : s.Site → S B}
    {h j : s.Site → ℝ} {p p' c c' : ℝ}

lemma unpadded (x : Role s h (p / A.dim) (c / A.dim) 0 E 0) :
    Track s E h p c := by
  refine ⟨Pack.id .., Pack.valid_id, ?_⟩
  rwa [Pack.id_extend, Pack.id_extend, Pack.id_ref]

lemma cap (x : Track s E h p c) (q) : E q ≤ shift 0 (h q) := by
  obtain ⟨P, _, r⟩ := x
  have a := (r.tail q).upper
  unfold Pack.extend Pack.atSite at a
  rwa [← S.act_shift, ← S.shift_mul, S.act_le_act, S.mul_le_mul_left_iff] at a

theorem gap_zero (x : Track s E s.H p c) {q} (hq : s.H q = 0) {G : S A} (hg : 0 ≤ G) :
    gap (E q) G = 0 := by
  have a := x.cap q
  rw [hq, shift_zero] at a
  exact gap_eq_zero.mpr (a.trans hg)

variable (g : s.Good)
include g

theorem tensor (x : Track s E h p c) (y : Track s F j p' c') :
    Track s (fun q => S.mul (E q) (F q)) (h + j) (p * p') (c * p' + p * c') := by
  obtain ⟨P, v, r⟩ := x
  obtain ⟨Q, w, t⟩ := y
  refine ⟨_, P.valid_tensor Q v w, ?_⟩
  have z : (0 : s.Site → S (A * B)) =
      (fun q => S.mul ((0 : s.Site → S A) q) ((0 : s.Site → S B) q)) :=
    funext (fun _ => (S.mul_zero_zero ..).symm)
  rw [z, Pack.extend_tensor, Pack.extend_tensor, Pack.ref_tensor,
    Row.dim_mul, add_div, ← div_mul_div_comm, ← div_mul_div_comm, ← div_mul_div_comm]
  exact Role.tensor g r t

/-- Relative mean inequality in original total lengths.
Pair with `gap_zero` on the outer vertex. -/
theorem relative (x : Track s E s.H p c) {G : S A} (hg : 0 ≤ G) :
    A.dim * gap (E none) G ≤
      s.mean (fun v => A.dim * gap (E (some v)) G) + 4 * c * s.H none := by
  obtain ⟨P, v, r⟩ := x
  have bg : Backdrop s (fun q => P.atSite q G) (fun i => P.atMov i G) :=
    ((Backdrop.const G).tensor v).act P.iso
  have a := r.compare g bg (fun _ => S.act_mono _ (S.mul_mono hg le_rfl))
    (fun _ => S.act_mono _ (S.mul_mono hg le_rfl))
  simp only [Pack.extend, P.gap_site] at a
  rw [Stage.mean_const_mul]
  refine (mul_le_mul_of_nonneg_left a A.dim_pos.le).trans_eq ?_
  rw [mul_add]
  congr 1
  have := A.dim_pos
  field_simp

/-- A passive input, such as the ramp. -/
theorem passive
    (bound : ∀ q, E q ≤ shift 0 (h q))
    (mass : ∀ q, A.dim * (displacement 0 (E q)).real (Ioi (h q - s.H q)) ≤ p)
    {u : ℕ × K → S A}
    (lit : ∀ n, (s.T n).Lit (fun z => u (n, z)))
    (pos : ∀ n, (s.T n).Pos (fun z => u (n, z)))
    (center : Close atTop (fun _ => E none) (fun n => u (n, s.x)))
    (vertices : ∀ v, Close (s.readout v) u (fun _ => E (some v))) :
    Track s E h p 0 := by
  apply unpadded
  rw [zero_div]
  exact Role.passive g (fun q => pose (bound q) ((le_div_iff₀' A.dim_pos).mpr (mass q)))
    lit pos center vertices

theorem origin (A : Row C) : Track s 0 0 A.dim 0 (A := A) := by
  refine passive g (u := fun _ => 0) (fun _ => (shift_zero _).ge)
    (fun _ => mul_le_of_le_one_right A.dim_pos.le
      ((measureReal_mono (subset_univ _)).trans (by rw [displacement_univ, S.mass])))
    (fun _ => ?_) (fun _ => .const _) ?_ (fun _ => ?_)
  · refine ⟨.const _, fun _ _ => ⟨0, Eventually.of_forall (fun _ => ?_)⟩⟩
    simp [Between]
  all_goals
    simp only [Close, Pi.zero_apply, gap_self]
    exact High.const _

/-- In particular at the last tensor, with the ramp. -/
theorem ramp (x : Track s E 0 p c) (r : Track s F s.H p' 0) :
    Track s (fun q => S.mul (E q) (F q)) s.H (p * p') (c * p') := by
  simpa only [zero_add, mul_zero, add_zero] using x.tensor g r

end Track

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative
