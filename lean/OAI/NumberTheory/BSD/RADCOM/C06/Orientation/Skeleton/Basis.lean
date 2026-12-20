module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Skeleton.Gap

/-! Live page and basis of quaternions from anchor B. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Eul Loop Moves Shapes
open scoped Quaternion RealInnerProductSpace

private lemma quat_eq {x y : ℍ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ⟪x,y⟫ = 1) :
    x = y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_sub_sq_real x y, norm_nonneg x, norm_nonneg y]

variable {κ : Type*} [Deck κ]

structure LivePage (P : Page κ) (a : Compass κ) : Prop extends Skeleton P where
  alive : a.token.Live (trace P)

namespace Compass

def val (a : Compass κ) (P : Page κ) : Move κ → ℍ :=
  a.token.val (trace P)

abbrev pins (a : Compass κ) (i j : Pick) : Move κ :=
  ⟨a.pick .M,i,j⟩

/-- Four quaternions giving a basis. -/
def vector (a : Compass κ) (P : Page κ) (i : Pick) : ℍ :=
  a.val P (a.pins .a i)

lemma pins_src (a : Compass κ) (i j) : src (a.pins i j) = .M := by
  simp [pins]
  cases i <;> rfl

lemma pins_tgt (a : Compass κ) (i j) : tgt (a.pins i j) = .M :=
  a.pins_src j i

end Compass

namespace LivePage
variable {P : Page κ} {a : Compass κ} (h : LivePage P a)
include h

lemma val_rv (m : Move κ) : a.val P (rv m) = star (a.val P m) :=
  h.alive.val_rv m

lemma norm_le (m : Move κ) : ‖a.val P m‖ ≤ 1 :=
  h.norm_bound h.alive m

lemma saturated {m : Move κ} {q : ℍ} (hq : ‖q‖ ≤ 1)
    (hi : ⟪a.val P m, q⟫ = 1) : a.val P m = q :=
  quat_eq (h.norm_le _) hq hi

lemma trace_val {m : Move κ} (e : src m = tgt m) :
    trace P [m] = 2 * (a.val P m).re := by
  have w : Walk (tgt m) [m] (tgt m) := by simp [e]
  simpa using! ((eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mp (h.alive.eval_re w)).symm.trans
    (mul_comm _ _)

lemma trace_pair {x y : Move κ} (s : src x = src y) (t : tgt x = tgt y) :
    trace P [rv x,y] = 2 * ⟪a.val P x, a.val P y⟫ := by
  have w : Walk (tgt x) [y] (src x) := by simp [s,t]
  simpa using! ((eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mp
    (h.alive.eval_inner (.one x) w)).symm.trans (mul_comm _ _)

lemma val_diag (k : κ) (p : Pick) : a.val P ⟨k,p,p⟩ = 1 := by
  apply h.saturated (le_of_eq (norm_one))
  rw [qRe_inner]
  have e := h.trace_axis k p
  rw [h.trace_val rfl] at e
  linarith

lemma trace_back_unit {x : Move κ} (hx : ‖a.val P x‖ = 1) :
    trace P [rv x,x] = 2 := by
  rw [h.trace_pair rfl rfl, real_inner_self_eq_norm_sq, hx]; norm_num

lemma val_x : a.val P (fwd (a.pick .E)) = 1 := h.alive.val_x

lemma pins_diag (i) : a.val P (a.pins i i) = 1 := h.val_diag _ _

lemma pins_rv (i j) : a.val P (a.pins j i) = star (a.val P (a.pins i j)) :=
  h.val_rv (a.pins i j)

lemma pins_lit (i) {j : Pick} (hp : j.phased = false) :
    a.val P (a.pins i j.lit) = qi * a.val P (a.pins i j) :=
  h.val_lit h.alive (x:=a.pins i j) (b:=a.pick .M) (by simp) rfl (a.pins_tgt i j) hp

lemma vector_lit {i : Pick} (hp : i.phased = false) :
    a.vector P i.lit = qi * a.vector P i :=
  h.pins_lit .a hp

lemma vector_a : a.vector P .a = 1 := h.pins_diag _

lemma vector_ia : a.vector P .ia = qi := h.alive.val_i

lemma vector_ib : a.vector P .ib = qi * a.vector P .b :=
  h.vector_lit (i:=.b) rfl

lemma norm_b : ‖a.vector P .b‖ = 1 := h.alive.val_unit _ h.alive.b_back

lemma vector_norm (i) : ‖a.vector P i‖ = 1 := by
  cases i <;> simp [h.vector_a,h.vector_ia,h.norm_b,h.vector_ib]

lemma pins_value (i j) : a.val P (a.pins i j) = a.vector P j * star (a.vector P i) := by
  have row (k) : a.val P (a.pins .a k) = a.vector P k := rfl
  have same : a.val P (a.pins .b .b) = a.vector P .b * star (a.vector P .b) := by
    rw [h.pins_diag, Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,h.norm_b]; simp
  have col (k) : a.val P (a.pins k .b) = a.vector P .b * star (a.vector P k) := by
    rw [h.pins_rv]
    have back : a.val P (a.pins .b .a) = star (a.vector P .b) :=
      (h.pins_rv ..).trans (congrArg star (row _))
    rw [← star_star (a.vector P .b), ← star_mul]
    apply congrArg star
    cases k with
    | a => rw [back,h.vector_a,one_mul]
    | b => exact same
    | ia =>
      exact (h.pins_lit _ (j:=.a) rfl).trans (by rw [back,h.vector_ia])
    | ib =>
      exact (h.pins_lit _ (j:=.b) rfl).trans (by rw [same,h.vector_ib,mul_assoc])
  have first : a.val P (a.pins i .a) = star (a.vector P i) :=
    (h.pins_rv ..).trans (congrArg star (row _))
  cases j with
  | a => rw [first,h.vector_a,one_mul]
  | b => exact col i
  | ia => exact (h.pins_lit i (j:=.a) rfl).trans (by rw [first,h.vector_ia])
  | ib => exact (h.pins_lit i (j:=.b) rfl).trans (by rw [col,h.vector_ib,mul_assoc])

omit h in
private lemma coords (β : ℍ) (pos : 0 < β.imJ) (k : β.imK = 0) (q : ℍ) :
    ∃ x y z t : ℝ, x • (1:ℍ) + (y • β + (z • qi + t • (qi * β))) = q := by
  let y := q.imJ/β.imJ
  let t := q.imK/β.imJ
  refine ⟨q.re - y * β.re + t * β.imI, y, q.imI - y * β.imI - t * β.re, t, ?_⟩
  ext
  · simp; ring
  · simp
  · simp [k,y,pos.ne']
  · simp [k,t,pos.ne']

lemma span (q : ℍ) : ∃ r : Pick → ℝ, ∑ i, r i • a.vector P i = q := by
  obtain ⟨x,y,z,t,e⟩ := coords (a.vector P .b) h.alive.b_pos h.alive.b_normed.2 q
  refine ⟨fun | .a => x | .b => y | .ia => z | .ib => t, ?_⟩
  rw [show (Finset.univ : Finset Pick) = {.a,.b,.ia,.ib} from rfl]
  simpa [h.vector_a,h.vector_ia,h.vector_ib] using e

lemma inner_ext {p q : ℍ} (e : ∀ i, ⟪p, a.vector P i⟫ = ⟪q, a.vector P i⟫) : p = q := by
  apply ext_inner_right ℝ
  intro x
  obtain ⟨r,rfl⟩ := h.span x
  simp_rw [inner_sum,real_inner_smul_right,e]

lemma bra_vector {x : Tile κ} (hx : x.kind = a.pick .M) (i j : Pick) :
    (bra (i.row x.face) (j.row x.face) • P [x]) 0 =
      -2 * ⟪a.vector P i, a.vector P j⟫ := by
  have t := h.trace_one ⟨x,i,j⟩
  rw [Move.blue_mk,hx] at t
  change trace P [a.pins i j] = -((bra (i.row x.face) (j.row x.face) • P [x]) 0) at t
  rw [h.trace_val (by rw [a.pins_src,a.pins_tgt]), h.pins_value] at t
  rw [real_inner_quat_def', re_mul_comm]
  rw [neg_mul]
  exact (neg_eq_iff_eq_neg).mp t.symm

lemma bra_vector_sum {x : Tile κ} (hx : x.kind = a.pick .M) (r t : Pick → ℝ) :
    (bra (∑ i, r i • i.row x.face) (∑ i, t i • i.row x.face) • P [x]) 0 =
      -2 * ⟪∑ i, r i • a.vector P i, ∑ i, t i • a.vector P i⟫ := by
  rw [bra_sum_left,sum_inner]
  simp_rw [bra_sum_right, bra_smul_left, bra_smul_right,
    Finset.sum_smul, smul_assoc, Poly.sum_apply, Poly.smul_apply, h.bra_vector hx,
    inner_sum, real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma ux_vector_sum {x : Tile κ} (hx : x.kind = a.pick .M) (r : Pick → ℝ) :
    (ux (∑ i, r i • i.row x.face) • P [x]) 0 = ‖∑ i, r i • a.vector P i‖ ^ 2 := by
  have e := h.bra_vector_sum hx r r
  rw [real_inner_self_eq_norm_sq, bra_self, two_mul, neg_smul,add_smul,
      Poly.neg_apply,Poly.add_apply] at e
  linarith

lemma diag_vector_sum {x : Tile κ} (hx : x.kind = a.pick .M)
    {r : Pick → ℝ} (hq : ‖∑ i, r i • a.vector P i‖ = 1) (s t : ℝ) :
    P [x] (s • (Pick.a.row x.face).sq + t • (∑ i, r i • i.row x.face).sq) = s+t := by
  have g : (P [x]).Homog 1 := h.homog (by simp)
  have e (W) : P [x] W = (d W • P [x]) 0 := by
    rw [← (g.d W).const W,g.d_self]
    simp
  rw [e,map_add,map_smul,map_smul,← ux,← ux,add_smul,smul_assoc,smul_assoc,Poly.add_apply,
    Poly.smul_apply,Poly.smul_apply,h.ux_pick,h.ux_vector_sum hx,hq]
  simp

lemma cross {x y : Mark κ} (d : Disjoint x.edge.supp y.edge.supp)
    (s : src x = src y) (t : tgt x = tgt y) :
    ((bra x.inRow y.inRow * bra x.outRow y.outRow) • P [x.edge,y.edge]) 0 =
      -2 * ⟪a.val P x.blue, a.val P y.blue⟫ := by
  rw [h.mixed_bra d,h.trace_pair (by simp [s]) (by simp [t]),neg_mul,real_inner_comm]

lemma cross_vector {x y : Tile κ} (d : Disjoint x.supp y.supp)
    (hx : x.kind = a.pick .M) (hy : y.kind = a.pick .M)
    (i j : Pick) :
    ((bra (Pick.a.row x.face) (Pick.a.row y.face) * bra (i.row x.face) (j.row y.face)) •
      P [x,y]) 0 = -2 * ⟪a.vector P i, a.vector P j⟫ := by
  have ci (o : Pick) : o.col ⟨.M,.M⟩ = .M := by cases o <;> rfl
  have e := h.cross (x:=⟨x,.a,i⟩) (y:=⟨y,.a,j⟩) d (by simp [hx,hy])
    (by simp [hx,hy,ci,-Pick.col])
  rw [Move.blue_mk,Move.blue_mk,hx,hy] at e
  exact e

lemma cross_vector_sum {x y : Tile κ} (d : Disjoint x.supp y.supp)
    (hx : x.kind = a.pick .M) (hy : y.kind = a.pick .M)
    (r : Pick → ℝ) (j : Pick) :
    ((bra (Pick.a.row x.face) (Pick.a.row y.face) *
      bra (∑ i, r i • i.row x.face) (j.row y.face)) • P [x,y]) 0 =
      -2 * ⟪∑ i, r i • a.vector P i, a.vector P j⟫ := by
  rw [bra_sum_left,Finset.mul_sum,Finset.sum_smul, Poly.sum_apply,sum_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bra_smul_left, mul_smul_comm, smul_assoc,Poly.smul_apply,
      h.cross_vector d hx hy, real_inner_smul_left]
  ring

end LivePage
end OAI.NumberTheory.BSD.RADCOM.Ori
