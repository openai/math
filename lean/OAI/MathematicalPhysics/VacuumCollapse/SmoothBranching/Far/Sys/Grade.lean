module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.Maxwell
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Far system: grading and extraction

This proves `SystemAPI` (`makeSystem`). We check the grading on the source
terms (`exists_profile`), then on the geometric observables we want to
extract from a controlled physical solution (`regular_output`).

All calculations take place on the locus `Physical`, i.e., triples of
(metric, frame, point) satisfying interior conditions. `Lifts` signifies
smooth dependence on some variables **on this locus**; `Bound` is the
same after multiplying by a weight.

`Force` signifies good grading for an error in a given equation. We multiply
by the target power of η and look for smooth dependence on the state,
more precisely membership in the ideal as needed for `Profile.Factors`.

We collect rules and prove estimates on building blocks including the
(corrected) connection coefficients. Organizing the errors by total
boost, we check the grading with small tables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith TensorRing.Gen
open Coord _root_.Filter
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section Grading

abbrev Obs (G : Type) := Data → V 4 → G

def Live (u : Field) : Prop := ∃ X z, Physical X z ∧ u X z ≠ 0

variable {u v : Field}

lemma Live.mul (h : Live (fun X z ↦ u X z * v X z)) : Live u ∧ Live v := by
  obtain ⟨X, z, hp, hn⟩ := h
  exact ⟨⟨X, z, hp, left_ne_zero_of_mul hn⟩, ⟨X, z, hp, right_ne_zero_of_mul hn⟩⟩

section Lifts

variable {J G G' : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']

def Lifts (src : Obs J) (a : Obs G) :=
  ∃ p : J → G, ContDiff ℝ ∞ p ∧ ∀ X z, Physical X z → p (src X z) = a X z

namespace Lifts
variable {s : Obs J} {a : Obs G}

lemma congr {b : Obs G} (h : Lifts s a) (he : ∀ X z, Physical X z → b X z = a X z) :
    Lifts s b := by
  obtain ⟨p, hp, he'⟩ := h
  exact ⟨p, hp, fun X z h ↦ (he' X z h).trans (he X z h).symm⟩

lemma const (c : G) : Lifts s (fun _ _ ↦ c) := ⟨_, contDiff_const, fun _ _ _ ↦ rfl⟩

lemma refl (s : Obs J) : Lifts s s := ⟨_, contDiff_id, fun _ _ _ ↦ rfl⟩

lemma trans {b : Obs G'} (ha : Lifts s a) (hb : Lifts a b) : Lifts s b := by
  obtain ⟨p, hp, hpa⟩ := ha
  obtain ⟨q, hq, hqb⟩ := hb
  refine ⟨_, hq.comp hp, fun X z h ↦ ?_⟩
  rw [Function.comp_apply, hpa X z h, hqb X z h]

lemma map {f : G → G'} (h : Lifts s a) (hf : ContDiff ℝ ∞ f) :
    Lifts s (fun X z ↦ f (a X z)) :=
  h.trans ⟨f, hf, fun _ _ _ ↦ rfl⟩

lemma prod {b : Obs G'} (ha : Lifts s a) (hb : Lifts s b) :
    Lifts s (fun X z ↦ (a X z, b X z)) := by
  obtain ⟨p, hp, hpa⟩ := ha
  obtain ⟨q, hq, hqb⟩ := hb
  exact ⟨_, hp.prodMk hq, fun X z h ↦ Prod.ext (hpa X z h) (hqb X z h)⟩

lemma add {b : Obs G} (ha : Lifts s a) (hb : Lifts s b) :
    Lifts s (fun X z ↦ a X z + b X z) :=
  (ha.prod hb).map (contDiff_fst.add contDiff_snd)

lemma neg (ha : Lifts s a) : Lifts s (fun X z ↦ -a X z) := ha.map contDiff_id.neg

lemma mul (ha : Lifts s u) (hb : Lifts s v) : Lifts s (fun X z ↦ u X z * v X z) :=
  (ha.prod hb).map (contDiff_fst.mul contDiff_snd)

lemma pow (ha : Lifts s u) (n : ℕ) : Lifts s (fun X z ↦ u X z ^ n) :=
  ha.map (contDiff_id.pow n)

end Lifts

end Lifts

def feed (s : Obs State) : Obs Input := fun X z ↦ (η (z 0), s X z)

def Bound (s : Obs State) (q : ℤ) (u : Field) :=
  Lifts (feed s) (fun X z ↦ η (z 0) ^ q * u X z)

variable {p q : ℤ} {d : Bool} {i : Slot}

lemma feed_eta (s : Obs State) {q : ℤ} (hq : 0 ≤ q) :
    Lifts (feed s) (fun _ z ↦ η (z 0) ^ q) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
  simp only [zpow_natCast]
  exact ((Lifts.refl _).map contDiff_fst).pow _

namespace Bound

variable {s : Obs State}

lemma congr (h : Bound s q u) (he : ∀ X z, Physical X z → v X z = u X z) :
    Bound s q v :=
  Lifts.congr h (fun X z h ↦ by rw [he X z h])

lemma at_zero : Bound s 0 u ↔ Lifts (feed s) u := by simp [Bound]

lemma zero : Bound s q (fun _ _ ↦ 0) := by
  simp only [Bound, mul_zero]
  exact Lifts.const _

lemma const (c : ℝ) : Bound s 0 (fun _ _ ↦ c) := at_zero.mpr (Lifts.const c)

lemma mono (h : Bound s p u) (le : p ≤ q) : Bound s q u := by
  refine ((feed_eta s (sub_nonneg.mpr le)).mul h).congr fun X z _ ↦ ?_
  rw [← mul_assoc, ← zpow_add₀ (η_pos _).ne', sub_add_cancel]

lemma mul (h : Bound s p u) (g : Bound s q v) :
    Bound s (p + q) (fun X z ↦ u X z * v X z) := by
  refine (Lifts.mul h g).congr fun X z _ ↦ ?_
  rw [zpow_add₀ (η_pos _).ne']
  rarith

lemma c_mul (h : Bound s q u) (c : ℝ) : Bound s q (fun X z ↦ c * u X z) :=
  ((const c).mul h).mono (zero_add q).le

lemma add (h : Bound s q u) (g : Bound s q v) :
    Bound s q (fun X z ↦ u X z + v X z) :=
  (Lifts.add h g).congr (fun _ _ _ ↦ mul_add ..)

lemma neg (h : Bound s q u) : Bound s q (fun X z ↦ -u X z) :=
  (Lifts.neg h).congr (fun _ _ _ ↦ mul_neg ..)

lemma sub (h : Bound s q u) (g : Bound s q v) :
    Bound s q (fun X z ↦ u X z - v X z) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

lemma sum {ι : Type} {a : ι → Field} {t : Finset ι} (ha : ∀ j, Bound s q (a j)) :
    Bound s q (fun X z ↦ ∑ j ∈ t, a j X z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (ha j).add ih

lemma Y : Bound s (-16) (fun _ z ↦ z 0) := by
  refine (Lifts.const 1).congr fun X z h ↦ ?_
  change η (z 0) ^ (-16 : ℤ) * z 0 = _
  rw [zpow_neg, zpow_ofNat, η_pow h.pos, inv_mul_cancel₀ h.pos.ne']

lemma live (h : Live u → Bound s q u) : Bound s q u := by
  by_cases hu : Live u
  · exact h hu
  exact zero.congr (fun X z hp ↦ by_contra fun hn ↦ hu ⟨X, z, hp, hn⟩)

end Bound

abbrev Rough (d : Bool) := Bound (state d)

private def factor (i : Slot) : Field := fun X z ↦ i.factor (-F X z)

lemma lifts_coord (s : Obs State) (i : Slot) :
    Lifts (feed s) (fun X z ↦ s X z i) :=
  ⟨_, contDiff_pi.mp contDiff_snd i, fun _ _ _ ↦ rfl⟩

lemma lifts_F (d : Bool) : Lifts (feed (state d)) F :=
  (lifts_coord _ .lapse).congr (fun _ _ _ ↦ (state_F d).symm)

private lemma lifts_factor (d : Bool) (i : Slot) :
    Lifts (feed (state d)) (factor i) :=
  (lifts_F d).neg.map i.cd_factor

lemma scaled_raw (d : Bool) (i : Slot) (X : Data) (z : V 4) :
    η (z 0) ^ (i.q d : ℤ) * i.raw X z =
      i.factor (-F X z) * state d X z i := by
  rw [state, ← mul_assoc, mul_left_comm _ (η _ ^ _), i.factor_mul, mul_one, zpow_natCast]

lemma raw (d : Bool) (i : Slot) : Rough d (i.q d) i.raw :=
  ((lifts_factor d i).mul (lifts_coord _ i)).congr (fun _ _ _ ↦ scaled_raw ..)

lemma rough_f (d : Bool) : Rough d 0 (fun X z ↦ f (X.K z)) :=
  Bound.at_zero.mpr (((lifts_F d).map contDiff_id.exp).congr fun _ _ h ↦ h.expF.symm)

/-! ### The source ideal -/

def gain (tier : ℕ) : ℕ := if tier = 0 then 1 else 2

abbrev Generator := (Slot × Slot) ⊕ Option Slot

def term (d : Bool) (i : Slot) : Generator → Input → ℝ
 | .inl (k, j), a => a.2 k * a.2 j
 | .inr (some j), a => a.1 * a.2 j
 | .inr none, a => a.1 ^ gain (i.tier d)

def allowed (d : Bool) (i : Slot) : Generator → Prop
 | .inl (k, j) =>
   i.incoming = true ∧ j.incoming = true ∧ i.tier d = j.tier d ∧ 1 ≤ k.refPow d
 | .inr (some j) => i.tier d = 2 ∧ j.tier d = 1
 | .inr none => True

/-- A good source term for a given equation. -/
def Force (d : Bool) (i : Slot) (u : Field) : Prop :=
  ∃ c : Generator → Input → ℝ,
    (∀ g, ContDiff ℝ ∞ (c g)) ∧
    (∀ g, ¬allowed d i g → ∀ a, c g a = 0) ∧
    ∀ X z, Physical X z →
      η (z 0) ^ (i.target d : ℤ) * u X z =
        ∑ g, c g (feed (state d) X z) * term d i g (feed (state d) X z)

namespace Force

lemma congr (h : Force d i u) (he : ∀ X z, Physical X z → v X z = u X z) :
    Force d i v := by
  obtain ⟨c, hc, hz, hv⟩ := h
  exact ⟨c, hc, hz, fun X z h ↦ by rw [he X z h, hv X z h]⟩

lemma zero : Force d i (fun _ _ ↦ 0) :=
  ⟨_, fun _ ↦ contDiff_const, fun _ _ _ ↦ rfl, by simp⟩

lemma add (hu : Force d i u) (hv : Force d i v) : Force d i (fun X z ↦ u X z + v X z) := by
  obtain ⟨a, ha, hz, he⟩ := hu
  obtain ⟨b, hb, hz', he'⟩ := hv
  refine ⟨_, fun g ↦ (ha g).add (hb g), fun g hg x ↦ ?_, fun X z h ↦ ?_⟩
  · simp [hz g hg, hz' g hg]
  · rw [mul_add, he X z h, he' X z h]
    simp only [add_mul, Finset.sum_add_distrib]

lemma mul_left (hu : Force d i u) (hv : Lifts (feed (state d)) v) :
    Force d i (fun X z ↦ v X z * u X z) := by
  obtain ⟨a, ha, hz, he⟩ := hu
  obtain ⟨b, hb, hv⟩ := hv
  refine ⟨_, fun g ↦ hb.mul (ha g), fun g hg x ↦ ?_, fun X z h ↦ ?_⟩
  · simp [hz g hg]
  · rw [mul_left_comm, he X z h, Finset.mul_sum]
    simp only [hv X z h, mul_assoc]

lemma c_mul (h : Force d i u) (r : ℝ) : Force d i (fun X z ↦ r * u X z) :=
  h.mul_left (Lifts.const r)

lemma sub (hu : Force d i u) (hv : Force d i v) : Force d i (fun X z ↦ u X z - v X z) :=
  (hu.add (hv.c_mul (-1))).congr fun _ _ _ ↦ by rw [neg_one_mul, sub_eq_add_neg]

lemma sum {ι : Type} {a : ι → Field} {t : Finset ι} (ha : ∀ j, Force d i (a j)) :
    Force d i (fun X z ↦ ∑ j ∈ t, a j X z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (ha j).add ih

lemma live (h : Live u → Force d i u) : Force d i u := by
  by_cases hu : Live u
  · exact h hu
  exact zero.congr (fun X z hp ↦ by_contra fun hn ↦ hu ⟨X, z, hp, hn⟩)

private lemma gen (g) (hg : allowed d i g) (hv : Lifts (feed (state d)) v)
    (he : ∀ X z, Physical X z →
      η (z 0) ^ (i.target d : ℤ) * u X z =
      v X z * term d i g (feed (state d) X z)) :
    Force d i u := by
  obtain ⟨c, hc, hv⟩ := hv
  refine ⟨fun g' a ↦ if g' = g then c a else 0, fun g' ↦ ?_,
    fun g' hg' a ↦ ite_eq_right (by rintro rfl; contradiction), fun X z h ↦ ?_⟩
  · dsimp only; split_ifs
    · exact hc
    · exact contDiff_const
  · rw [he X z h]; simp [ite_mul, hv X z h]

lemma basic (h : Rough d p u) (le : p + gain (i.tier d) ≤ i.target d) :
    Force d i u := by
  refine gen (.inr none) trivial (h.mono (le_sub_iff_add_le.mpr le)) fun X z _ ↦ ?_
  simp only [term, feed]
  rw [mul_right_comm _ (u X z), ← zpow_natCast, ← zpow_add₀ (η_pos _).ne', sub_add_cancel]

private lemma link {j : Slot} (hi : i.tier d = 2) (hj : j.tier d = 1)
    (h : Rough d p u) (le : p + j.q d + 1 ≤ i.target d) :
    Force d i (fun X z ↦ u X z * j.raw X z) := by
  let r : ℤ := i.target d - 1 - j.q d
  have hv := Lifts.mul (h.mono (q := r) (by unfold r; omega)) (lifts_factor d j)
  refine gen (.inr (some j)) ⟨hi, hj⟩ hv fun X z _ ↦ ?_
  simp only [factor, term, feed]
  rw [show (i.target d : ℤ) = r + j.q d + 1 by unfold r; omega,
    zpow_add₀ (η_pos _).ne', zpow_add₀ (η_pos _).ne', zpow_one]
  rw [mul_assoc _ (j.factor _), mul_left_comm (j.factor _), ← scaled_raw]
  rarith

private lemma rot {k j : Slot} (hi : i.incoming = true) (hj : j.incoming = true)
    (ht : i.tier d = j.tier d) (hk : 1 ≤ k.refPow d) (hk' : k.q d = 0)
    (hq : i.q d = j.q d) :
    Force d i (fun X z ↦ k.raw X z * j.raw X z) := by
  refine gen (.inl (k, j)) ⟨hi, hj, ht, hk⟩ ((lifts_factor d k).mul (lifts_factor d j))
    fun X z _ ↦ ?_
  simp only [factor, term, feed, Slot.target, hi, ↓reduceIte, add_zero, hq]
  rw [mul_mul_mul_comm (k.factor _), ← scaled_raw, ← scaled_raw, hk',
    Int.ofNat_zero, zpow_zero, one_mul, mul_left_comm]

end Force

private lemma cd_term (d : Bool) (i : Slot) (g) : ContDiff ℝ ∞ (term d i g) := by
  have s (j) : ContDiff ℝ ∞ (fun x : Input ↦ x.2 j) := contDiff_pi.mp contDiff_snd j
  rcases g with ⟨k, j⟩ | (_|j)
  · exact (s k).mul (s j)
  · exact contDiff_fst.pow _
  · exact contDiff_fst.mul (s j)

/-- Grading implies the existence of sources and the required factorization. -/
lemma profile_of_force (h : ∀ i, Force d i (error i)) :
    ∃ source, SourceOk d source ∧ (profile d source).Good d := by
  have hf (i) := (h i).mul_left ((lifts_F d).map (cd_pref i))
  choose c cd cz ce using hf
  let s (a : Input) (i : Slot) :=
    -i.damp d * a.2 i + ∑ g, c i g a * term d i g a
  refine ⟨s, fun X z hx i ↦ ?_, good ?_ ?_⟩
  · change -_ * _ + ∑ g, c i g (feed (state d) X z) * term d i g (feed (state d) X z) = _
    rw [← ce i X z hx, zpow_natCast]
    rarith
  · exact contDiff_pi.mpr fun i ↦ (contDiff_const.mul (contDiff_pi.mp contDiff_snd i)).add
      (ContDiff.sum fun g _ ↦ (cd i g).mul (cd_term d i g))
  · have allowed' {i g a} (h : c i g a ≠ 0) : allowed d i g :=
      by_contra fun hn ↦ h (cz i g hn a)
    refine ⟨{
      R := fun a k i j ↦ c i (.inl (k, j)) a
      C := fun a i j ↦ c i (.inr (some j)) a
      F := fun a i ↦ c i (.inr none) a
      smooth_R := contDiff_pi.mpr fun _ ↦ contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun _ ↦ cd i _
      smooth_C := contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun _ ↦ cd i _
      smooth_F := contDiff_pi.mpr fun i ↦ cd i _
      rot := fun _ _ _ _ h ↦ allowed' h
      link := fun _ _ _ h ↦ allowed' h
      eq := fun y a i ↦ ?_ }⟩
    simp only [profile, s, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type,
      term, gain]
    tensor_ring!

/-! ### Representation by a single slot

We can gain a power even at the tight links, using a tier-one
representative. Likewise we can absorb a multiplication by a
coefficient without gaining any power, if the coefficient is of
rotation type.
-/

def Rep (d inc : Bool) (pow tier : ℕ) (u : Field) :=
  ∃ (j : Slot) (c : ℝ), j.incoming = inc ∧ j.q d = pow ∧ j.tier d = tier ∧
    ∀ X z, Physical X z → u X z = c * j.raw X z

def Rotation (d : Bool) (u : Field) :=
  ∃ (k : Slot) (c : ℝ), k.q d = 0 ∧ 1 ≤ k.refPow d ∧
    ∀ X z, Physical X z → u X z = c * k.raw X z

variable {inc : Bool} {pow tier : ℕ}

lemma Rep.bound (h : Rep d inc pow tier u) : Rough d pow u := by
  obtain ⟨j, c, -, rfl, -, he⟩ := h
  exact ((raw d j).c_mul c).congr he

/-- The allowed gap between the power in a term and the target. Usually
`gain`, but just one power at a tier link. -/
def gap (tierEq tierRep : ℕ) : ℕ :=
  if tierEq = 2 ∧ tierRep = 1 then 1 else gain tierEq

lemma Rep.mul (h : Rep d inc pow tier v) (g : Rough d p u)
    (le : p + pow + gap (i.tier d) tier ≤ i.target d) :
    Force d i (fun X z ↦ u X z * v X z) := by
  unfold gap at le
  split at le
  · rename_i hl
    obtain ⟨j, c, -, rfl, rfl, he⟩ := h
    refine ((Force.link hl.1 hl.2 g le).c_mul c).congr ?_
    intro X z hp; rw [he X z hp, mul_left_comm]
  · exact Force.basic (g.mul h.bound) le

lemma Rep.force (h : Rep d inc pow tier u)
    (le : pow + gap (i.tier d) tier ≤ i.target d) :
    Force d i u := by
  refine (h.mul (Bound.const 1) ?_).congr fun _ _ _ ↦ (one_mul _).symm
  omega

lemma Rotation.mul (h : Rotation d u) (hi : i.incoming = true)
    (g : Rep d true (i.q d) (i.tier d) v) :
    Force d i (fun X z ↦ u X z * v X z) := by
  obtain ⟨k, a, hk, hk', he⟩ := h
  obtain ⟨j, b, hj, hq, ht, he'⟩ := g
  refine ((Force.rot hi hj ht.symm hk' hk hq.symm).c_mul (a * b)).congr fun X z hp ↦ ?_
  rw [he X z hp, he' X z hp, mul_mul_mul_comm]

lemma Rotation.bound (h : Rotation d u) : Rough d 0 u := by
  obtain ⟨k, c, hk, -, he⟩ := h
  exact (((raw d k).c_mul c).congr he).mono (by omega)

lemma repS (d : Bool) (i j : Idx) :
    Rep d true (qS d (i.boost + j.boost)) (tierS (i.boost + j.boost)) (S i j) :=
  ⟨.sch i j, 1, rfl, rfl, rfl, fun _ _ _ ↦ (one_mul _).symm⟩

/-- Canonical choice of direction (use the cheaper power). -/
def canon (d : Bool) (v : ℤ) : Bool :=
  decide (if d then 0 < v else 0 ≤ v)

def qC (d : Bool) (v : ℤ) : ℕ := qW d (canon d v) v

section
variable [CurvatureAPI] {a b c k : Idx}

private lemma Live.Wne (h : Live (W a b c k)) : a ≠ b ∧ c ≠ k := by
  obtain ⟨_, _, hp, hn⟩ := h
  constructor
  · rintro rfl; rw [hp.W_swap, hp.W_diag] at hn; contradiction
  · rintro rfl; exact hn (hp.W_diag ..)

lemma Live.Wrange (h : Live (W a b c k)) :
    -2 ≤ boost4 a b c k ∧ boost4 a b c k ≤ 2 :=
  boost4_range h.Wne.1 h.Wne.2

lemma Live.repW (h : Live (W a b c k)) (d : Bool)
    (hc : if inc then -1 ≤ boost4 a b c k else boost4 a b c k ≤ 1) :
    Rep d inc (qW d inc (boost4 a b c k)) (tierW (boost4 a b c k)) (W a b c k) := by
  obtain ⟨r, t, s, hi, hb, he⟩ := rep h.Wne.1 h.Wne.2 hc
  rw [← hb, ← hi]
  exact ⟨.weyl r t, s, rfl, rfl, rfl, he⟩

lemma Live.repC (h : Live (W a b c k)) (d : Bool) :
    Rep d (canon d (boost4 a b c k)) (qC d (boost4 a b c k))
      (tierW (boost4 a b c k)) (W a b c k) :=
  h.repW d (by simp only [canon, decide_eq_true_eq]; split_ifs <;> omega)

lemma Live.Srange [BianchiAPI] (h : Live (S a b)) :
    0 ≤ a.boost + b.boost ∧ a.boost + b.boost ≤ 2 := by
  obtain ⟨_, _, hp, hn⟩ := h
  have ha : a ≠ .N := by rintro rfl; rw [hp.S_sym, hp.S_N] at hn; contradiction
  have hb : b ≠ .N := by rintro rfl; exact hn (hp.S_N _)
  exact (by decide : ∀ i j : Idx, i ≠ .N → j ≠ .N →
    0 ≤ i.boost + j.boost ∧ i.boost + j.boost ≤ 2) a b ha hb

end

/-! ### Connection-coefficient grading

Γ itself has power at most 10 (only possible in wide mode at boost
one); otherwise it has power zero. The trickier estimate is for the
connection with the diagonal boost removed. At boost −1 we extract
the N rotation; everything else there has extra decay.
-/

def boost3 (i j k : Idx) : ℤ := i.boost + j.boost + k.boost

def clean (d : Bool) (w : ℤ) : ℤ :=
  if w = -1 then -14 else qG d w

def Mild (d : Bool) (rot : Prop) (w : ℤ) (u : Field) :=
  Live u →
    (-1 ≤ w ∧ w ≤ 1) ∧
    (Rough d (clean d w) u ∨ (w = -1 ∧ rot ∧ Rotation d u))

namespace Mild
variable {w : ℤ} {r r' : Prop}

lemma bound (h : Mild d r w u) : Rough d (qG d w) u := by
  apply Bound.live
  intro hu
  rcases (h hu).2 with hb | ⟨-, -, he⟩
  · refine hb.mono ?_; unfold clean; split <;> omega
  · exact he.bound.mono (Int.natCast_nonneg ..)

lemma mono (h : Mild d r w u) (hr : r → r') : Mild d r' w u := by
  intro hu
  refine ⟨(h hu).1, ?_⟩
  rcases (h hu).2 with hb | ⟨hw, h', he⟩
  · exact .inl hb
  · exact .inr ⟨hw, hr h', he⟩

lemma zero (he : ∀ X z, Physical X z → u X z = 0) : Mild d r w u := by
  rintro ⟨X, z, h, hn⟩
  exact False.elim (hn (he X z h))

lemma skew (h : Mild d r w u) (he : ∀ X z, Physical X z → v X z = -u X z) :
    Mild d r w v := by
  rintro ⟨X, z, hp, hn⟩
  rw [he X z hp, neg_ne_zero] at hn
  obtain ⟨hw, hb⟩ := h ⟨X, z, hp, hn⟩
  refine ⟨hw, ?_⟩
  rcases hb with hb | ⟨hw', hr, j, c, hj, hj', he'⟩
  · exact .inl (hb.neg.congr he)
  · exact .inr ⟨hw', hr, j, -c, hj, hj', fun _ _ h ↦ by rw [he _ _ h, he' _ _ h, neg_mul]⟩

end Mild

def diag (i j : Idx) : ℝ := gram i j * i.boost

lemma diag_skew (i j : Idx) : diag i j = - diag j i := by
  cases i <;> cases j <;> simp [diag, gram, Idx.dual, Idx.sign, Idx.boost]

lemma hat_screen (i j : Idx) (a : A) : connHat i j (.S a) = Γ i j (.S a) := by
  funext X z
  cases j <;> simp [connHat, gram, Idx.dual, Idx.boost]

private lemma mild_slot (d : Bool) (m n : Option A) (a : A) :
    Mild d (fstIdx m = .N) (boost3 (fstIdx m) (sndIdx n) (.S a))
      (connHat (fstIdx m) (sndIdx n) (.S a)) := by
  rw [hat_screen]
  rw [boost3, show (Idx.S a).boost = 0 from rfl, add_zero]
  intro h; clear h
  refine ⟨by decide +revert, ?_⟩
  unfold clean
  split
  · rename_i h
    cases m <;> cases n <;> simp [fstIdx, sndIdx, Idx.boost] at h
    rename_i b
    right
    exact ⟨rfl, rfl, .gamma none (some b) a, 1, by cases d <;> rfl, by decide +revert,
      fun _ _ _ ↦ (one_mul _).symm⟩
  · exact .inl (raw d (.gamma m n a))

section
variable [CurvatureAPI]

omit [CurvatureAPI] in
lemma snd_ne (n : Option A) : sndIdx n ≠ .N := by cases n <;> simp [sndIdx]

private lemma mild_last (d : Bool) (i : Idx) (n : Option A) (a : A) :
    Mild d (i = .N) (boost3 i (sndIdx n) (.S a)) (connHat i (sndIdx n) (.S a)) := by
  cases i with
  | L =>
    rw [hat_screen]
    exact Mild.zero (fun _ _ h ↦ h.Γ_L _ _ (snd_ne _))
  | N => exact mild_slot d none n a
  | S b => exact mild_slot d (some b) n a

lemma hat_skew {X : Data} {z : V 4} (h : Physical X z) (i j k) :
    connHat i j k X z = -connHat i k j X z := by
  change Γ i j k X z - diag j k * _ = -(Γ i k j X z - diag k j * _)
  rw [h.skew, diag_skew]
  rarith

private lemma mild_swap {i j k : Idx}
    (h : Mild d (i = .N) (boost3 i j k) (connHat i j k)) :
    Mild d (i = .N) (boost3 i k j) (connHat i k j) := by
  rw [show boost3 i k j = boost3 i j k by unfold boost3; omega]
  exact h.skew (fun _ _ h ↦ hat_skew h ..)

variable [BianchiAPI]

lemma hat_N {X : Data} {z : V 4} (h : Physical X z) (i j) :
    connHat i .N j X z = -(z 0 * S i j X z) := by
  cases j <;> simp [connHat, gram, Idx.dual, Idx.boost, Idx.sign, h.Γ_NL, h.Γ_NS, h.diag, h.S_N]

private lemma mild_N (d : Bool) (i j : Idx) :
    Mild d (i = .N) (boost3 i .N j) (connHat i .N j) := by
  have le : -16 + (qS d (i.boost + j.boost) : ℤ) ≤ clean d (boost3 i .N j) := by
    revert d i j; decide
  rintro ⟨X, z, h, hn⟩
  rw [hat_N h, neg_ne_zero] at hn
  have hs : Live (S i j) := ⟨X, z, h, right_ne_zero_of_mul hn⟩
  refine ⟨?_, .inl (((Bound.Y.mul (repS d i j).bound).neg.mono le).congr
    fun _ _ h ↦ hat_N h i j)⟩
  have := hs.Srange
  rw [boost3, show Idx.N.boost = -1 from rfl]
  omega

lemma mild (d : Bool) (i j k : Idx) :
    Mild d (i = .N) (boost3 i j k) (connHat i j k) := by
  cases j with
  | N => exact mild_N d i k
  | L =>
    cases k with
    | L =>
      apply Mild.zero
      intro X z h
      rarith [hat_skew h i .L .L]
    | N => exact mild_swap (mild_N d i .L)
    | S a => exact mild_last d i none a
  | S a =>
    cases k with
    | L => exact mild_swap (mild_last d i none a)
    | N => exact mild_swap (mild_N d i (.S a))
    | S b => exact mild_last d i (some a) b

omit [CurvatureAPI] [BianchiAPI] in
private lemma rough_e (d : Bool) (i : Idx) : Rough d 0 (fun X z ↦ e i X z 1) := by
  by_cases hi : i = .N
  · subst i
    refine Bound.at_zero.mpr (((lifts_F d).neg.map contDiff_id.exp).congr fun X z h ↦ ?_)
    rw [e_N, N1, id_eq, Real.exp_neg, h.expF]
  exact Bound.zero.congr fun _ _ _ ↦ Physical.e1 hi

lemma roughΓ (d : Bool) (i j k : Idx) : Rough d (qG d (boost3 i j k)) (Γ i j k) :=
  (((mild d i j k).bound.add
    (((rough_e d i).c_mul (diag j k)).mono (Int.natCast_nonneg ..))).congr
    fun _ _ _ ↦ (sub_add_cancel ..).symm)

lemma roughΓ10 (d : Bool) (i j k : Idx) : Rough d 10 (Γ i j k) :=
  (roughΓ d i j k).mono (by unfold qG; split <;> decide)

lemma roughF (d : Bool) (m : Idx) (hm : m ≠ .N) :
    Rough d (qG d m.boost) (diff m F) := by
  have h₁ := roughΓ d .N .L m
  have h₂ := roughΓ d m .N .L
  rw [show boost3 .N .L m = m.boost by cases m <;> rfl] at h₁
  rw [show boost3 m .N .L = m.boost by cases m <;> rfl] at h₂
  exact (h₁.add h₂).congr fun _ _ h ↦ h.diff_F m hm

lemma mildF (d : Bool) (m : Idx) (hm : m ≠ .N) (r : Prop) :
    Mild d r m.boost (diff m F) := by
  have h : m.boost ≠ -1 := by revert m; decide
  intro _
  refine ⟨m.boost_range, .inl ?_⟩
  rw [clean, ite_eq_right h]
  exact roughF d m hm

end

/-! ### Checking the grading of each equation

All tables have at most two free boosts. Use `five` and `decide` to
check them.
-/

private def v5 (i : Fin 5) : ℤ := i.val - 2

private lemma five {x : ℤ} (h : -2 ≤ x ∧ x ≤ 2) : ∃ i, x = v5 i :=
  ⟨⟨(x + 2).toNat, by omega⟩, by simp only [v5]; omega⟩

private lemma Force.correction {m k : Idx} {a : Idx → Field}
    (h : ∀ j, Force d i (fun X z ↦ connHat m k j X z * a j.dual X z)) :
    Force d i (corr m k a) := by
  unfold corr
  refine Force.sum fun j ↦ ?_
  exact ((h j).c_mul j.sign).congr (fun _ _ _ ↦ mul_assoc ..)

/-! #### Weyl equations

* Transport and angular components get connection coefficient
  corrections (with the diagonal N boost removed) as in `dW`.
  In addition there is a correction for the symmetrizing factor.
* Every one of those corrections is a Γ-type coefficient times
  a Weyl coefficient, with the same total boost: the boost on
  this equation's Weyl component, minus one (incoming) or plus
  one (outgoing).
* A single table handles all such products, except the N rotation.
  That remaining case works for structural reasons: we can only
  encounter it in an incoming equation, and it couples to a Weyl
  component of the original boost.
-/

namespace Wave

private def lo (c : Bool) : ℤ := if c then -1 else -2
private def hi (c : Bool) : ℤ := if c then  2 else  1

private lemma range (r t : Row) :
    lo r.incoming ≤ r.boost + t.boost ∧ r.boost + t.boost ≤ hi r.incoming := by
  revert r t; decide

private lemma table (d c : Bool) {x g w : ℤ} (hx : lo c ≤ x ∧ x ≤ hi c)
    (hg : -1 ≤ g ∧ g ≤ 1) (hw : -2 ≤ w ∧ w ≤ 2)
    (eq : g + w = x + (dir c).boost) :
    clean d g + qC d w + gain (tierW x) ≤
      (↑(qW d c x + if c then 0 else 16 : ℕ) : ℤ) := by
  have he : x = g + w - (dir c).boost := by omega
  subst x
  clear eq
  obtain ⟨j, rfl⟩ := five hw
  obtain ⟨k, rfl⟩ := five (x := g) (by omega)
  decide +revert

private def total (r t : Row) := r.boost + t.boost + (dir r.incoming).boost

variable [CurvatureAPI] {r t : Row}

private lemma product {i j k l : Idx} {g : ℤ} (hg : Mild d (r.incoming = true) g u)
    (eq : g + boost4 i j k l = total r t) :
    Force d (.weyl r t) (fun X z ↦ u X z * W i j k l X z) := by
  apply Force.live
  intro h
  obtain ⟨hu, hw⟩ := h.mul
  obtain ⟨hr, hb | ⟨rfl, hi, rot⟩⟩ := hg hu
  · exact Force.basic (hb.mul (hw.repC d).bound)
      (table d r.incoming (range r t) hr hw.Wrange eq)
  · rw [total, hi, show (dir true).boost = -1 from rfl] at eq
    have he : boost4 i j k l = r.boost + t.boost := by omega
    refine rot.mul hi ?_
    simp only [Slot.q, Slot.tier, hi, ← he]
    refine hw.repW d ?_
    have h := (range r t).1
    rw [hi, ← he] at h
    exact h

variable [BianchiAPI]

private lemma corrections {m i j k l : Idx}
    (eq : m.boost + boost4 i j k l = total r t)
    (hm : m = .N → r.incoming = true) :
    Force d (.weyl r t) (fun X z ↦
      diff m (W i j k l) X z -
        ((boost4 i j k l + 1 : ℤ) : ℝ) * e m X z 1 * W i j k l X z -
        DW m i j k l X z) := by
  suffices h : Force d (.weyl r t) (fun X z ↦
      corr m i (W · j k l) X z +
      corr m j (W i · k l) X z +
      corr m k (W i j · l) X z +
      corr m l (W i j k) X z) from h.congr
        (fun _ _ hp ↦ by rw [boost4, hp.dW]; rarith)
  refine Force.add (Force.add (Force.add ?_ ?_) ?_) ?_ <;>
    refine Force.correction fun p ↦ product ((mild d m _ p).mono hm) ?_ <;>
    unfold boost4 at eq <;>
    rw [boost3, boost4, Idx.dual_boost] <;>
    omega

private def junk (m : Idx) (r t : Row) : Field := fun X z ↦
  twist m (.weyl r t) X z - DW m r.fst r.snd t.fst t.snd X z

private lemma junk_ok {m : Idx} {s : Row}
    (eq : m.boost + (s.boost + t.boost) = total r t)
    (hm : m = .N → r.incoming = true ∧ s.incoming = true) :
    Force d (.weyl r t) (junk m s t) := by
  have he : boost4 s.fst s.snd t.fst t.snd = s.boost + t.boost := add_assoc ..
  rw [← he] at eq
  have h := corrections (d := d) eq (fun h ↦ (hm h).1)
  cases hs : s.incoming with
  | true =>
    refine h.congr fun _ _ _ ↦ ?_
    simp [junk, twist, Slot.raw, Slot.p, Slot.outWave, hs, he]
  | false =>
    have hn : m ≠ .N := fun hc ↦ Bool.false_ne_true (hs.symm.trans (hm hc).2)
    refine (h.add ((product (mildF d m hn _) eq).c_mul (1 / 2))).congr fun _ _ _ ↦ ?_
    simp only [junk, twist, Slot.raw, Physical.e1 hn, Slot.outWave, hs, Bool.not_false,
      ↓reduceIte]
    rarith

private lemma ok (d : Bool) (r t : Row) :
    Force d (.weyl r t) (error (.weyl r t)) := by
  have h : Force d (.weyl r t) (junk (dir r.incoming) r t) :=
    junk_ok (add_comm ..) (by cases r.incoming <;> decide)
  have ha (a) : Force d (.weyl r t) (junk (.S a) (r.next a) t) := by
    refine junk_ok ?_ (by simp)
    rw [Row.next_boost, total, show (Idx.S a).boost = 0 from rfl]
    omega
  refine (h.sub (Force.sum (t := Finset.univ) (fun a ↦ (ha a).c_mul (r.coeff a)))).congr
    fun _ _ hp ↦ ?_
  rw [error]
  simp only [Slot.incoming, Slot.coeff, Slot.next, junk, hp.maxwell,
    mul_sub, Finset.sum_sub_distrib]
  rarith

end Wave

/-! #### Schouten

Total boost again suffices. Recall that for negative boost the Schouten
tensor vanishes. The incoming quadratic Schouten term gains `Y`; the Weyl
term has a boost two lower, and we use a tier link for the tight case.
-/

namespace Sch

private lemma wave_gap (d : Bool) {x w : ℤ}
    (hw : -2 ≤ w ∧ w ≤ 2) (eq : w = x - 2) (hx : x ≤ 2) :
    qC d w + gap (tierS x) (tierW w) ≤ qS d x := by
  have he : x = w + 2 := by omega
  subst x
  obtain ⟨j, rfl⟩ := five hw
  decide +revert

private lemma quadratic_gap (d : Bool) {x v w : ℤ}
    (hv : 0 ≤ v ∧ v ≤ 2) (hw : 0 ≤ w ∧ w ≤ 2)
    (eq : v + w = x) (hx : x ≤ 2) :
    -16 + ((qS d v : ℤ) + qS d w) + gain (tierS x) ≤ qS d x := by
  subst x
  obtain ⟨j, rfl⟩ := five (x := v) (by omega)
  obtain ⟨k, rfl⟩ := five (x := w) (by omega)
  decide +revert

private lemma conn_gap (d : Bool) {x g w : ℤ}
    (hg : -1 ≤ g ∧ g ≤ 1) (hw : 0 ≤ w ∧ w ≤ 2)
    (eq : g + w = x - 1) (hx : x ≤ 2) :
    clean d g + qS d w + gain (tierS x) ≤ qS d x := by
  have he : x = g + w + 1 := by omega
  subst x
  obtain ⟨j, rfl⟩ := five (x := g) (by omega)
  obtain ⟨k, rfl⟩ := five (x := w) (by omega)
  decide +revert

private lemma le (i j : Idx) : i.boost + j.boost ≤ 2 := by decide +revert

variable [CurvatureAPI] [BianchiAPI] {i j : Idx}

private lemma conn {a b c k : Idx}
    (eq : boost3 .N a b + (c.boost + k.boost) = i.boost + j.boost - 1) :
    Force d (.sch i j) (fun X z ↦ connHat .N a b X z * S c k X z) := by
  apply Force.live
  intro h
  obtain ⟨hv, hw⟩ := h.mul
  obtain ⟨hr, hb | ⟨he, -, rot⟩⟩ := mild d .N a b hv
  · exact Force.basic (hb.mul (repS d c k).bound)
      (conn_gap d hr hw.Srange eq (le i j))
  · refine rot.mul rfl ?_
    rw [Slot.q, Slot.tier, show i.boost + j.boost = c.boost + k.boost by omega]
    exact repS d c k

private lemma quad (p : Idx) :
    Force d (.sch i j) (fun X z ↦ z 0 * (S i p.dual X z * S p j X z)) := by
  apply Force.live
  intro h
  obtain ⟨h₁, h₂⟩ := h.mul.2.mul
  refine Force.basic (Bound.Y.mul ((repS d i _).bound.mul (repS d p j).bound))
    (quadratic_gap d h₁.Srange h₂.Srange ?_ (le i j))
  rw [Idx.dual_boost]
  omega

private lemma ok (d : Bool) (i j : Idx) : Force d (.sch i j) (error (.sch i j)) := by
  have hw : Force d (.sch i j) (W .N i .N j) := by
    apply Force.live
    intro h
    refine (h.repC d).force (wave_gap d h.Wrange ?_ (le i j))
    rw [boost4, show Idx.N.boost = -1 from rfl]; omega
  have hp : Force d (.sch i j) (fun X z ↦
      z 0 * ∑ p, p.sign * S i p.dual X z * S p j X z) := by
    simp only [Finset.mul_sum]
    exact Force.sum fun p ↦ ((quad p).c_mul p.sign).congr (fun _ _ _ ↦ by rarith)
  have hc : Force d (.sch i j) (corr .N i (S · j)) := by
    refine Force.correction fun p ↦ conn ?_
    rw [boost3, show Idx.N.boost = -1 from rfl, Idx.dual_boost]; omega
  have hc' : Force d (.sch i j) (corr .N j (S i)) := by
    refine Force.correction fun p ↦ conn ?_
    rw [boost3, show Idx.N.boost = -1 from rfl, Idx.dual_boost]; omega
  refine (((hw.add hp).add hc).add hc').congr fun _ _ h ↦ ?_
  simp only [error, Slot.coeff, zero_mul, Finset.sum_const_zero, sub_zero,
    twist, Slot.outWave, Bool.false_eq_true, ↓reduceIte, add_zero, Slot.incoming, dir,
    Slot.p, Slot.raw, e_N, N1, h.NS]

end Sch

/-! #### Outgoing transport

For the connection slots the curvature term is of one higher boost.
In the tight case (wide system, χ equation), the curvature terms
involve a boost-two Weyl or Schouten component; we use a tier link.
-/

private lemma outgoing (d : Bool) (i : Slot) (hi : i.incoming = false)
    (hw : i.wave = false) (h : Force d i (diff .L i.raw)) :
    Force d i (error i) := by
  have c (a) : i.coeff a = 0 :=
    by_contra fun hn ↦ Bool.false_ne_true (hw.symm.trans (i.coeff_wave a hn))
  have ho : i.outWave = false := by cases i <;> simp [Slot.wave, Slot.outWave] at *
  refine h.congr fun _ _ _ ↦ ?_
  simp [error, twist, c, hi, dir, i.p_zero hi, ho]

def R (i j k l : Idx) : Field := fun X z ↦
  riemannApply X.K z (e i X z) (e j X z) (e k X z) (e l X z)

namespace Connection

private lemma quadratic_gap {d : Bool} {x v w : ℤ} (eq : v + w = x + 1) :
    qG d v + qG d w + gain (tierG d x) ≤ qG d x + 16 := by
  unfold qG tierG
  cases d <;> simp only [Bool.true_eq_false, false_and, true_and, ↓reduceIte]
  · split_ifs <;> first | decide | omega
  · decide

private def total (i j : Option A) := (fstIdx i).boost + (sndIdx j).boost + 1

private lemma wave_gap (d : Bool) (i j : Option A) (a : A) :
    -16 + (qC d (total i j) : ℤ) +
      gap ((Slot.gamma i j a).tier d) (tierW (total i j)) ≤
      (Slot.gamma i j a).target d := by decide +revert

private lemma sch_gap (d : Bool) (i j : Option A) (a : A) :
    qS d (total i j) + gap ((Slot.gamma i j a).tier d) (tierS (total i j)) ≤
      (Slot.gamma i j a).target d := by decide +revert

variable {i j : Option A} {a : A} {k l m n : Idx}

private lemma sch
    (eq : k.boost + l.boost + m.boost + n.boost = total i j) :
    Force d (.gamma i j a) (fun X z ↦ gram k l * S m n X z) := by
  by_cases h : l = k.dual
  · rw [h, Idx.dual_boost, add_neg_cancel, zero_add] at eq
    refine ((repS d m n).force ?_).c_mul _
    rw [eq]
    exact sch_gap ..
  exact Force.zero.congr fun _ _ _ ↦ by rw [gram, ite_eq_right h, zero_mul]

variable [CurvatureAPI]

private lemma curv (eq : boost4 k l m n = total i j) :
    Force d (.gamma i j a) (R k l m n) := by
  have hw : Force d (.gamma i j a) (fun X z ↦ z 0 * W k l m n X z) := by
    apply Force.live
    intro h
    refine (h.mul.2.repC d).mul Bound.Y ?_
    rw [eq]
    exact wave_gap ..
  refine Force.congr ?_ (fun _ _ hp ↦ hp.curv k l m n)
  unfold boost4 at eq
  exact hw.add ((((sch (by omega)).add (sch (by omega))).sub (sch (by omega))).sub
    (sch (by omega)))

variable [BianchiAPI]

private lemma quad {r s : Idx}
    (eq : boost3 k l m + boost3 n r s = total i j) :
    Force d (.gamma i j a) (fun X z ↦ Γ k l m X z * Γ n r s X z) := by
  refine Force.basic ((roughΓ d k l m).mul (roughΓ d n r s)) ?_
  have h :
      qG d (boost3 k l m) + qG d (boost3 n r s) + gain ((Slot.gamma i j a).tier d) ≤
        (Slot.gamma i j a).target d :=
    quadratic_gap eq
  omega

private lemma ok (d : Bool) (i j : Option A) (a : A) :
    Force d (.gamma i j a) (error (.gamma i j a)) := by
  refine outgoing _ _ rfl rfl ?_
  refine Force.congr ?_ (fun _ _ hp ↦ hp.LΓ (fstIdx i) _ a (snd_ne j))
  refine Force.add ?_ (Force.sum fun p ↦ ?_)
  · refine curv ?_
    rw [total, boost4, show (Idx.S a).boost = 0 from rfl, show Idx.L.boost = 1 from rfl]
    omega
  · simp only [sub_mul]
    refine (Force.sub (Force.add (Force.sub ?_ ?_) ?_) ?_).c_mul _ <;>
      refine quad ?_ <;>
      simp only [boost3, Idx.dual_boost, total, show (Idx.S a).boost = 0 from rfl,
        show Idx.L.boost = 1 from rfl] <;> omega

end Connection

lemma roughE (d : Bool) (a b : A) : Rough d 0 (E a b) := raw d (.frame a b)

lemma roughH (d : Bool) (a b : A) : Rough d 0 (H a b) := raw d (.co a b)

variable [CurvatureAPI] [BianchiAPI]

private lemma force (d : Bool) (i : Slot) : Force d i (error i) := by
  cases i with
  | weyl r t => exact Wave.ok ..
  | sch i j => exact Sch.ok ..
  | gamma => exact Connection.ok ..
  | frame a b =>
    refine outgoing _ _ rfl rfl (Force.basic (p := 10) ?_ (by decide +revert))
    refine Bound.congr ?_ (fun _ _ h ↦ h.LE a b)
    exact Bound.sum fun _ ↦ (roughΓ10 d _ _ _).neg.mul (roughE d _ _)
  | co a b =>
    refine outgoing _ _ rfl rfl (Force.basic (p := 10) ?_ (by decide +revert))
    refine Bound.congr ?_ (fun _ _ h ↦ h.LH a b)
    exact Bound.sum fun _ ↦ (roughH d _ _).mul (roughΓ10 d _ _ _)
  | shift a =>
    refine outgoing _ _ rfl rfl (Force.basic (p := 10) ?_ (by decide +revert))
    refine Bound.congr ?_ (fun _ _ h ↦ h.Lb a)
    exact Bound.sum fun _ ↦ ((rough_f d).mul
      ((roughΓ10 d _ _ _).sub (roughΓ10 d _ _ _))).mul (roughE d _ _)
  | lapse =>
    exact outgoing _ _ rfl rfl (Force.basic (roughF d .L (by decide)) (by decide +revert))

public theorem exists_profile (d : Bool) :
    ∃ source, SourceOk d source ∧ (profile d source).Good d :=
  profile_of_force (force d)

end Grading

/-!
## Extraction

This proves `SystemAPI`. The last step is to recover metric quantities
smoothly from the η-tier-adjusted state and its conormal Y derivative.

For first derivatives, use the transport equations for the coframe,
shift, and lapse. For second derivatives in strong mode, we need

* control over L derivatives of connection coefficients, using
  Cartan and the stronger weights on curvature;
* the observation that for quantities already gaining a power
  η ^ 8, the conormal derivative suffices.

The algebras `Once` and `Regular` track control with one and up to
two derivatives, respectively.
-/

section
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] {s : Obs J}

lemma Lifts.pi {ι : Type} [Fintype ι] {a : Obs (ι → ℝ)}
    (h : ∀ i, Lifts s (fun X z ↦ a X z i)) : Lifts s a := by
  choose p hp he using h
  exact ⟨_, contDiff_pi.mpr hp, fun X z h ↦ funext fun i ↦ he i X z h⟩

lemma Lifts.matrix {n : ℕ} {a : Obs (Mat n n)}
    (h : ∀ i j, Lifts s (fun X z ↦ a X z i j)) : Lifts s a := by
  choose p hp he using h
  exact ⟨fun y ↦ Matrix.of (fun i j ↦ p i j y),
    contDiff_matrix.mpr hp, fun X z h ↦ Matrix.ext fun i j ↦ he i j X z h⟩
end

variable {d : Bool} {u v : Field} {X : Data} {z : V 4}

def sharp (d : Bool) : Obs State := fun X z i ↦ state d X z i / η (z 0) ^ i.tier d

abbrev Sharp (d : Bool) := Bound (sharp d)
abbrev coords (d : Bool) := feed (sharp d)

def jet (d : Bool) : Obs (ℝ × State × State) :=
  fun X z ↦ (η (z 0), sharp d X z, z 0 • pd 0 (sharp d X) z)

lemma fromJet : Lifts (jet d) (coords d) :=
  ⟨_, contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd), fun _ _ _ ↦ rfl⟩

lemma fromSharp : Lifts (coords d) (feed (state d)) := by
  refine ((Lifts.refl _).map contDiff_fst).prod (Lifts.pi fun i ↦ ?_)
  refine ((lifts_coord _ i).mul (((Lifts.refl _).map contDiff_fst).pow (i.tier d))).congr
    fun X z _ ↦ ?_
  exact (div_mul_cancel₀ _ (pow_ne_zero _ (η_pos (z 0)).ne')).symm

lemma improve {q : ℤ} (h : Rough d q u) : Sharp d q u :=
  fromSharp.trans h

lemma sharp_raw (d : Bool) (i : Slot) : Sharp d (i.q d - (i.tier d : ℤ)) i.raw := by
  have f := fromSharp.trans (lifts_F d)
  refine ((f.neg.map i.cd_factor).mul (lifts_coord _ i)).congr fun X z _ ↦ ?_
  rw [zpow_sub₀ (η_pos _).ne', div_mul_eq_mul_div, scaled_raw, zpow_natCast, sharp,
    mul_div_assoc]

lemma d_sharp (d : Bool) (h : Physical X z) : DifferentiableAt ℝ (sharp d X) z := by
  apply differentiableAt_pi.mpr
  intro i
  have he := (h.cd_eta.pow (i.tier d)).inv (by exact pow_ne_zero _ (η_pos _).ne')
  simp only [sharp, div_eq_mul_inv]
  exact (((contDiffAt_pi.mp (h.cd_state d)) i).mul he).differentiableAt one_ne_zero

lemma d_coords (d : Bool) (h : Physical X z) : DifferentiableAt ℝ (coords d X) z :=
  (h.cd_eta.differentiableAt one_ne_zero).prodMk (d_sharp d h)

lemma Lifts.diff (hu : Lifts (coords d) u) (h : Physical X z) :
    DifferentiableAt ℝ (u X) z := by
  obtain ⟨p, hp, he⟩ := hu
  exact ((hp.differentiable (by decide) _).comp z (d_coords d h)).congr_of_eventuallyEq
    (h.near.mono fun _ h ↦ (he _ _ h).symm)

lemma pd_eta (hz : 0 < z 0) (n : ℕ) :
    z 0 * pd 0 (fun x ↦ η (x 0) ^ n) z = n / 16 * η (z 0) ^ n := by
  change z 0 * D _ z (Pi.single 0 1) = _
  rw [D_eta_pow hz, Pi.single_eq_same]
  tensor_ring! [mul_inv_cancel₀ hz.ne']

lemma jet_coords :
    Lifts (jet d) (fun X z ↦ z 0 • pd 0 (coords d X) z) := by
  refine ⟨fun p ↦ (1 / 16 * p.1, p.2.2),
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd),
    fun X z h ↦ ?_⟩
  unfold coords feed
  dsimp only
  rw [pd_prodMk (h.cd_eta.differentiableAt one_ne_zero) (d_sharp d h)]
  refine Prod.ext ?_ rfl
  change 1 / 16 * η (z 0) = z 0 * _
  simpa using (pd_eta h.pos 1).symm

def dot (u : Field) : Field := fun X ↦ pd 0 (u X)

lemma dot_congr (he : ∀ X z, Physical X z → u X z = v X z)
    (h : Physical X z) : dot u X z = dot v X z :=
  Filter.EventuallyEq.pd_eq (h.near.mono fun _ ↦ he _ _)

lemma dot_L (u : Field) : dot u X z = -diff .L u X z := by
  rw [diff, e_L, D_L, neg_neg]
  rfl

lemma Lifts.conormal (hu : Lifts (coords d) u) :
    Lifts (jet d) (fun X z ↦ z 0 * dot u X z) := by
  obtain ⟨p, hp, he⟩ := hu
  refine ((fromJet.prod jet_coords).map (((hp.fderiv_right le_rfl).comp contDiff_fst).clm_apply
    contDiff_snd)).congr fun X z h ↦ ?_
  have e : u X =ᶠ[𝓝 z] p ∘ coords d X := h.near.mono fun _ h ↦ (he _ _ h).symm
  change z 0 * pd _ _ _ = fderiv ℝ p _ (z 0 • _)
  rw [e.pd_eq, pd_comp ((hp.differentiable (by decide)) _) (d_coords d h), map_smul]
  rfl

/-! ### Two algebras of regular observables -/

structure Once (d : Bool) (u : Field) : Prop where
  val : Lifts (coords d) u
  derivative : Lifts (jet d) (fun X z ↦ η (z 0) ^ 8 * dot u X z)

structure Regular (d : Bool) (u : Field) : Prop extends Once d u where
  strong : d = true → Once d (dot u)

namespace Once

lemma congr (hu : Once d u) (he : ∀ X z, Physical X z → v X z = u X z) :
    Once d v :=
  ⟨hu.val.congr he, hu.derivative.congr fun _ _ h ↦ by rw [dot_congr he h]⟩

lemma of_dot (hu : Sharp d 0 u) (hd : Sharp d 8 (dot u)) : Once d u :=
  ⟨Bound.at_zero.mp hu,
    (fromJet.trans hd).congr (fun _ _ _ ↦ by rw [zpow_ofNat])⟩

lemma of_diff (hu : Sharp d 0 u) (hd : Sharp d 8 (diff .L u)) : Once d u :=
  of_dot hu (hd.neg.congr fun _ _ _ ↦ dot_L u)

lemma const (c : ℝ) : Once d (fun _ _ ↦ c) :=
  of_dot (Bound.const c) (Bound.zero.congr fun _ _ _ ↦ pd_const c)

lemma add (hu : Once d u) (hv : Once d v) : Once d (fun X z ↦ u X z + v X z) :=
  ⟨hu.val.add hv.val,
    (hu.derivative.add hv.derivative).congr (fun _ _ h ↦ by
      simp only [dot, pd_fun_add (hu.val.diff h) (hv.val.diff h), mul_add])⟩

lemma mul (hu : Once d u) (hv : Once d v) : Once d (fun X z ↦ u X z * v X z) := by
  refine ⟨hu.val.mul hv.val,
    ((hu.derivative.mul (fromJet.trans hv.val)).add
      ((fromJet.trans hu.val).mul hv.derivative)).congr fun _ _ h ↦ ?_⟩
  simp only [dot, pd_fun_mul (hu.val.diff h) (hv.val.diff h)]
  rarith

lemma neg (hu : Once d u) : Once d (fun X z ↦ -u X z) :=
  ((const (-1)).mul hu).congr (fun _ _ _ ↦ (neg_one_mul _).symm)

lemma exp (hu : Once d u) : Once d (fun X z ↦ Real.exp (u X z)) := by
  have e : Lifts (coords d) (fun X z ↦ Real.exp (u X z)) := hu.val.map contDiff_id.exp
  refine ⟨e, ((fromJet.trans e).mul hu.derivative).congr fun X z h ↦ ?_⟩
  have he :
      dot (fun X z ↦ Real.exp (u X z)) X z = Real.exp (u X z) * dot u X z :=
    D_exp (hu.val.diff h) _
  rw [he, mul_left_comm]

lemma sum {ι : Type} {a : ι → Field} {t : Finset ι} (ha : ∀ i, Once d (a i)) :
    Once d (fun X z ↦ ∑ i ∈ t, a i X z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

private lemma vanishing (hu : Lifts (coords d) u) :
    Once d (fun X z ↦ η (z 0) ^ 8 * u X z) := by
  refine ⟨(((Lifts.refl _).map contDiff_fst).pow 8).mul hu,
    (((Lifts.const (1 / 2)).mul (fromJet.trans hu)).add hu.conormal).congr fun X z h ↦ ?_⟩
  simp only [dot, pd_fun_mul ((h.cd_eta.pow 8).differentiableAt one_ne_zero) (hu.diff h)]
  have sq : η (z 0) ^ 8 * η (z 0) ^ 8 = z 0 := by rw [← pow_add]; exact η_pow h.pos
  have hp := pd_eta h.pos 8
  push_cast at hp
  have hp' :
      η (z 0) ^ 8 * pd 0 (fun x ↦ η (x 0) ^ 8) z = 1 / 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 8 (η_pos (z 0)).ne')
    rw [← mul_assoc, sq, hp]
    rarith
  rw [mul_add, ← mul_assoc, hp', ← mul_assoc (η _ ^ _), sq]

lemma decay (hu : Sharp d (-8) u) : Once d u :=
  (vanishing hu).congr fun _ _ _ ↦ by
    rw [zpow_neg, zpow_ofNat, mul_inv_cancel_left₀ (pow_ne_zero 8 (η_pos _).ne')]

end Once

namespace Regular

lemma congr (hu : Regular d u) (he : ∀ X z, Physical X z → v X z = u X z) :
    Regular d v :=
  ⟨hu.toOnce.congr he, fun hd ↦ (hu.strong hd).congr fun _ _ ↦ dot_congr he⟩

lemma const (c : ℝ) : Regular d (fun _ _ ↦ c) :=
  ⟨Once.const _, fun _ ↦ (Once.const 0).congr fun _ _ _ ↦ pd_const _⟩

lemma add (hu : Regular d u) (hv : Regular d v) :
    Regular d (fun X z ↦ u X z + v X z) :=
  ⟨hu.toOnce.add hv.toOnce,
    fun hd ↦ ((hu.strong hd).add (hv.strong hd)).congr
      fun _ _ h ↦ pd_fun_add (hu.val.diff h) (hv.val.diff h)⟩

lemma mul (hu : Regular d u) (hv : Regular d v) :
    Regular d (fun X z ↦ u X z * v X z) :=
  ⟨hu.toOnce.mul hv.toOnce, fun hd ↦
    (((hu.strong hd).mul hv.toOnce).add (hu.toOnce.mul (hv.strong hd))).congr
      fun _ _ h ↦ pd_fun_mul (hu.val.diff h) (hv.val.diff h)⟩

lemma sub (hu : Regular d u) (hv : Regular d v) :
    Regular d (fun X z ↦ u X z - v X z) :=
  (hu.add ((const (-1)).mul hv)).congr fun _ _ _ ↦ by rw [neg_one_mul, sub_eq_add_neg]

lemma exp (hu : Regular d u) : Regular d (fun X z ↦ Real.exp (u X z)) :=
  ⟨hu.toOnce.exp, fun hd ↦ (hu.toOnce.exp.mul (hu.strong hd)).congr
    fun _ _ h ↦ D_exp (hu.val.diff h) _⟩

lemma sum {ι : Type} {a : ι → Field} {t : Finset ι} (ha : ∀ i, Regular d (a i)) :
    Regular d (fun X z ↦ ∑ i ∈ t, a i X z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

lemma Y : Regular d (fun _ z ↦ z 0) := by
  refine ⟨Once.decay (Bound.Y.mono (by decide)),
    fun _ ↦ (Once.const 1).congr fun _ z _ ↦ ?_⟩
  exact (D_proj 0 z _).trans (Pi.single_eq_same ..)

end Regular

/-! ### Strong-mode connection transport -/

lemma sharpS (i j : Idx) : Sharp true 8 (S i j) :=
  (sharp_raw true (.sch i j)).mono (by decide +revert)

lemma q_true (i : Slot) : (i.q true : ℤ) - i.tier true ≤ 24 := by
  cases i <;> decide +revert

section
variable [CurvatureAPI]

lemma sharpW (i j k l : Idx) : Sharp true 24 (W i j k l) := by
  apply Bound.live
  intro h
  obtain ⟨s, c, -, -, -, he⟩ := h.repC true
  exact (((sharp_raw true s).mono (q_true s)).c_mul c).congr he

lemma sharpR (i j k l : Idx) : Sharp true 8 (R i j k l) := by
  refine Bound.congr ?_ (fun _ _ hp ↦ hp.curv i j k l)
  exact (Bound.Y.mul (sharpW i j k l)).add
    (((((sharpS _ _).c_mul _).add ((sharpS _ _).c_mul _)).sub
      ((sharpS _ _).c_mul _)).sub ((sharpS _ _).c_mul _))

variable [BianchiAPI]

lemma sharpΓ (i j k : Idx) : Sharp true 0 (Γ i j k) :=
  (improve (roughΓ true i j k)).mono (by decide +revert)

lemma onceΓ (i j : Idx) (a : A) (hj : j ≠ .N) :
    Once true (Γ i j (.S a)) := by
  refine Once.of_diff (sharpΓ ..) (Bound.congr ?_ fun _ _ hp ↦ hp.LΓ i j a hj)
  refine (sharpR ..).add (Bound.sum fun p ↦ Bound.c_mul ?_ _)
  refine (Bound.sub (q := 0 + 0) (Bound.add ?_ ?_) ?_).mono (by decide)
  · exact ((sharpΓ ..).sub (sharpΓ ..)).mul (sharpΓ ..)
  · exact (sharpΓ ..).mul (sharpΓ ..)
  · exact (sharpΓ ..).mul (sharpΓ ..)

end

lemma onceYS (i j : Idx) : Once true (fun X z ↦ z 0 * S i j X z) :=
  Once.decay (Bound.Y.mul (sharpS i j))

/-! ### Both modes -/

lemma sharpSLL (d : Bool) : Sharp d 24 (S .L .L) :=
  (sharp_raw d (.sch .L .L)).mono (by decide +revert)

lemma sharpex (d : Bool) (a b : A) : Sharp d 8 (Γ (.S a) .L (.S b)) :=
  (sharp_raw d (.gamma (some a) none b)).mono (by decide +revert)

lemma onceE (d : Bool) (a b) : Once d (E a b) := by
  refine Once.of_diff (improve (roughE ..)) (Bound.congr ?_ fun _ _ hp ↦ hp.LE ..)
  exact Bound.sum fun _ ↦ (sharpex ..).neg.mul (improve (roughE ..))

lemma onceH (d : Bool) (a b) : Once d (H a b) := by
  refine Once.of_diff (improve (roughH ..)) (Bound.congr ?_ fun _ _ hp ↦ hp.LH ..)
  exact Bound.sum fun _ ↦ (improve (roughH ..)).mul (sharpex ..)

lemma regH [CurvatureAPI] [BianchiAPI] (d : Bool) (a b) : Regular d (H a b) := by
  refine ⟨onceH .., ?_⟩
  rintro rfl
  exact (Once.sum (t := Finset.univ) fun i ↦
    (onceH true a i).mul (onceΓ (.S i) .L b (by decide))).neg.congr
      fun _ _ hp ↦ by rw [dot_L, hp.LH]

lemma sharpb (d : Bool) (i) : Sharp d 0 (b i) :=
  improve (raw d (.shift i))

section
variable [CurvatureAPI]

lemma regF (d : Bool) : Regular d F := by
  have hd : ∀ X z, Physical X z → dot F X z = z 0 * S .L .L X z :=
    fun _ _ hp ↦ by rw [dot_L, hp.LF, neg_neg]
  refine ⟨Once.of_dot (improve (raw d .lapse)) ((Bound.Y.mul (sharpSLL d)).congr hd), ?_⟩
  rintro rfl
  exact (onceYS ..).congr hd

lemma regf (d : Bool) : Regular d (fun X z ↦ f (X.K z)) :=
  (regF d).exp.congr fun _ _ hp ↦ hp.expF.symm

lemma onceQ (a : A) : Once true (Γ .L .N (.S a)) :=
  (onceYS .L (.S a)).neg.congr fun _ _ hp ↦ hp.Γ_NS .L a

def gapB (a : A) : Field := fun X z ↦ Γ .L .N (.S a) X z - Γ .N .L (.S a) X z

lemma db_eq (i : A) (hp : Physical X z) :
    dot (b i) X z = - ∑ a, f (X.K z) * gapB a X z * E a i X z := by
  rw [dot_L, hp.Lb]
  rfl

variable [BianchiAPI]

lemma sharpGap (d : Bool) (a : A) : Sharp d 0 (gapB a) :=
  ((improve (roughΓ d .L .N (.S a))).mono (by decide +revert)).sub
    ((improve (roughΓ d .N .L (.S a))).mono (by decide +revert))

lemma sharpdb (d : Bool) (i) : Sharp d 0 (dot (b i)) := by
  refine Bound.congr ?_ (fun _ _ ↦ db_eq i)
  refine Bound.neg (Bound.sum fun a ↦ ?_)
  exact ((improve (rough_f d)).mul (sharpGap d a)).mul (improve (roughE d a i))

lemma regb (d : Bool) (i) : Regular d (b i) := by
  refine ⟨Once.of_dot (sharpb ..) ((sharpdb ..).mono (by decide)), ?_⟩
  rintro rfl
  have g (a) : Once true (gapB a) := by
    unfold gapB
    simp only [sub_eq_add_neg]
    exact (onceQ a).add (onceΓ .N .L a (by decide)).neg
  refine Once.congr ?_ (fun _ _ ↦ db_eq i)
  exact (Once.sum fun a ↦ ((regf true).toOnce.mul (g a)).mul (onceE ..)).neg

lemma regσ (d : Bool) (a b) : Regular d (fun X z ↦ σ (X.K z) a b) :=
  (Regular.sum (t := Finset.univ) fun i ↦ (regH d a i).mul (regH d b i)).congr
    fun _ _ hp ↦ by rw [hp.sigma_eq]; rfl

lemma regBil (d : Bool) (v w : V 4) : Regular d (fun X z ↦ bil (X.K z) v w) := by
  have r (v : V 4) (i) :
      Regular d (fun X z ↦ (sp (sp v) - v 1 • bsh (X.K z)) i) :=
    (Regular.const _).sub ((Regular.const _).mul (regb d i))
  refine Regular.congr ?_ (fun _ _ hp ↦ hp.shape.bil_eq v w)
  unfold form
  refine Regular.add ((regf d).mul ?_) ?_
  · have h (v : V 4) : Regular d (fun _ z ↦ v 0 + z 0 * v 1) :=
      (Regular.const _).add (Regular.Y.mul (Regular.const _))
    exact ((Regular.const _).mul (h w)).add ((h v).mul (Regular.const _))
  · simp only [bil, Matrix.mulVec, dotProduct]
    exact Regular.sum fun i ↦ (r v i).mul (Regular.sum fun j ↦ (regσ d i j).mul (r w j))

lemma regK (d : Bool) (i j) : Regular d (fun X z ↦ X.K z i j) :=
  (regBil d (Pi.single i 1) (Pi.single j 1)).congr fun _ _ _ ↦ (bil_single ..).symm

end

/-! ### Schouten components -/

lemma Syy_eq : Syy X.K z = S .L .L X z := by
  rw [S, e_L, L, bil_neg_left, bil_neg_right, neg_neg, bil_single]
  rfl

lemma Saa_eq (hp : Physical X z) (i j) :
    Saa X.K z i j =
      ∑ a, ∑ c, H i a X z * H j c X z * S (.S a) (.S c) X z := by
  simp only [Saa, S, e_S, bil_up]
  simp only [bil, Matrix.mulVec, dotProduct]
  have he (i j) := hp.HE_sum i j
  unfold E at he
  tensor_ring! [he]

lemma Sya_eq (hp : Physical X z) (i) :
    Sya X.K z i = - ∑ a, H i a X z * S .L (.S a) X z := by
  have e (a) :
      S .L (.S a) X z = - ∑ j, Sya X.K z j * E a j X z := by
    rw [S, e_L, L, e_S, bil_neg_left, bil_single_left]
    conv_lhs =>
      simp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [up, tx_zero, tx_succ, mul_zero, zero_add]
    rfl
  simp only [e]
  tensor_ring! [hp.HE_sum]

lemma sharpSyy (d : Bool) : Sharp d 24 (fun X z ↦ Syy X.K z) :=
  (sharpSLL d).congr fun _ _ _ ↦ Syy_eq

lemma sharpSaa (d : Bool) (i j) : Sharp d 0 (fun X z ↦ Saa X.K z i j) := by
  refine Bound.congr ?_ (fun _ _ hp ↦ Saa_eq hp i j)
  refine Bound.sum fun a ↦ Bound.sum fun c ↦ ?_
  have s : Sharp d 0 (S (.S a) (.S c)) :=
    (sharp_raw d (.sch (.S a) (.S c))).mono (by decide +revert)
  exact ((improve (roughH d i a)).mul (improve (roughH d j c))).mul s

lemma sharpSya (d : Bool) (i) : Sharp d 9 (fun X z ↦ Sya X.K z i) := by
  refine Bound.congr ?_ (fun _ _ hp ↦ Sya_eq hp i)
  refine Bound.neg (Bound.sum fun a ↦ ?_)
  have s : Sharp d 9 (S .L (.S a)) :=
    (sharp_raw d (.sch .L (.S a))).mono (by decide +revert)
  exact (improve (roughH d i a)).mul s

/-! ### Extraction -/

lemma dk_eq (i j) (hp : Physical X z) :
    pd 0 X.K z i j = dot (fun X z ↦ X.K z i j) X z :=
  (pd_matrix_elem (hp.vac.cd.differentiableAt (by decide)) i j).symm

lemma ddk_eq (i j) (hp : Physical X z) :
    pd 0 (pd 0 X.K) z i j = dot (dot (fun X z ↦ X.K z i j)) X z := by
  have h := (hp.vac.cd.pd (m := 1) 0 (by decide)).differentiableAt one_ne_zero
  exact (pd_matrix_elem h i j).symm.trans (dot_congr (fun _ _ ↦ dk_eq i j) hp)

lemma jet0 (hu : Sharp d 0 u) : Lifts (jet d) u :=
  fromJet.trans (Bound.at_zero.mp hu)

variable [CurvatureAPI] [BianchiAPI]

lemma jetK (d : Bool) :
    Lifts (jet d) (fun X z ↦ η (z 0) ^ 8 • pd 0 X.K z) := by
  refine Lifts.matrix fun i j ↦ (regK d i j).derivative.congr fun _ _ hp ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, dk_eq i j hp]

lemma jetKK :
    Lifts (jet true) (fun X z ↦ η (z 0) ^ 8 • pd 0 (pd 0 X.K) z) := by
  refine Lifts.matrix fun i j ↦ ((regK true i j).strong rfl).derivative.congr fun _ _ hp ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, ddk_eq i j hp]

lemma extracts (d : Bool) : Lifts (jet d) (fun X z ↦ observables d X.K z) := by
  unfold observables
  refine (Lifts.matrix fun i j ↦ fromJet.trans (regK d i j).val).prod ?_
  refine (jetK d).prod ?_
  refine (Lifts.pi fun i ↦ jet0 (sharpb d i)).prod ?_
  refine Lifts.prod (Lifts.pi fun i ↦ ?_) ?_
  · exact (jet0 (sharpdb d i)).congr fun _ _ hp ↦ (pd_apply hp.db i).symm
  refine Lifts.prod ((fromJet.trans (sharpSyy d)).congr fun _ _ _ ↦ by rw [zpow_ofNat]) ?_
  refine Lifts.prod (Lifts.pi fun i ↦ ?_) ?_
  · exact (fromJet.trans (sharpSya d i)).congr fun _ _ _ ↦ by rw [zpow_ofNat]; rfl
  refine (Lifts.matrix fun i j ↦ jet0 (sharpSaa d i j)).prod ?_
  cases d
  · exact Lifts.const 0
  · exact jetKK

public lemma regular_output (d : Bool) (source) :
    (profile d source).RegularOutput d (packing d) := by
  obtain ⟨p, hp, he⟩ := extracts d
  exact ⟨p, hp, fun K E z hz h ↦ he ⟨K, E⟩ z (Physical.mk' hz h)⟩

public theorem makeSystem : SystemAPI where
  system d := by
    obtain ⟨source, hs, hp⟩ := exists_profile d
    exact ⟨Slot, inferInstance, profile d source, packing d,
      hp, supports hs, Seed.regular_input d rfl, regular_output d source⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Far.Sys.makeSystem

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys
