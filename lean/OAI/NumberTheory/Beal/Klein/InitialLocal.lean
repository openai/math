module

public import OAI.NumberTheory.Beal.Klein.LatticeConditions
public import OAI.NumberTheory.Beal.Klein.InitialScan
import OAI.NumberTheory.Beal.Klein.Linear
import OAI.NumberTheory.Beal.Klein.Map
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# From local checker to local goal

-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Initial

section Loops
variable {α : Type}

lemma every_spec (xs : List α) (f : α → Bool) :
    every xs f = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => simp [every]
  | cons x xs ih => change (f x && every xs f) = _ ↔ _; simp [ih]

lemma keep_filter (xs : List α) (f : α → Bool) : keep xs f = xs.filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (bif f x then x :: keep xs f else keep xs f) = _
    rw [ih, List.filter_cons]
    cases f x <;> simp

lemma bits_mem {n k : ℕ} {xs : List (InvData ℤ)} {d} (mem : d ∈ xs) :
    maskTest n k (bits n k xs) d.q d.h d.t = true := by
  change (bits n k xs).testBit (index n k d.q d.h d.t) = true
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    change (_ ||| bits n k xs).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl | tl
    · left; simp [Nat.testBit_shiftLeft]
    · right; exact ih tl

end Loops

/-! ## Raw arithmetic -/

section
variable {n m : ℕ}

def ρ (a : R n) : ZMod n := a.val

lemma map_raw (hn : 0 < n) : IsMap (@ρ n) := by
  have add (a b : R n) : ρ (a + b) = ρ a + ρ b := Nat.cast_add a.val b.val
  have neg (a : R n) : ρ (-a) = -ρ a := by
    change (↑((n - 1) * a.val) : ZMod n) = -↑a.val
    rw [Nat.cast_mul, Nat.cast_sub hn, ZMod.natCast_self]
    simp
  refine ⟨Nat.cast_zero, Nat.cast_one, add, fun a b => Nat.cast_mul _ _, neg,
    ?_, fun a e => Nat.cast_pow _ _, fun _ => rfl⟩
  intro a b
  change ρ (a + -b) = _
  rw [add, neg, sub_eq_add_neg]

lemma ρ_norm (a : R n) : ρ a.norm = ρ a := ZMod.natCast_mod a.val _

lemma res_int (hm : 0 < m) {a : R n} {x : ℤ}
    (h : (a.val : ZMod m) = x) :
    a.res m = residue m x := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [R.res, ← ZMod.val_natCast, h, residue, ← ZMod.val_intCast, Int.toNat_natCast]

lemma zero_iff (a : R n) : a.zeroMod m = true ↔ (a.val : ZMod m) = 0 := by
  rw [R.zeroMod, R.res, beq_iff_eq, ← ZMod.val_natCast, ZMod.val_eq_zero]

lemma zero_iff_ρ (a : R n) : a.zeroMod n = true ↔ ρ a = 0 := zero_iff a

lemma zero_imp (dm : m ∣ n) {a : R n} {x : ℤ} (h : ρ a = x) (hz : a.zeroMod m = true) :
    (x : ZMod m) = 0 := by
  rw [← ZMod.cast_intCast dm, ← h, ρ, ZMod.cast_natCast dm]
  exact (zero_iff a).mp hz

lemma Primitive.not_zero {v : Vec ℤ} (hp : Primitive v) (hm : 1 < m) (dm : m ∣ n)
    {a : Vec (R n)} (h : a.map ρ = v.map (↑)) :
    ¬ zeroVec m a = true := by
  intro hz
  simp only [zeroVec, Bool.and_eq_true] at hz
  have zero : v.map (↑) = (0 : Vec (ZMod m)) := Vec.ext
    (zero_imp dm (congrArg Vec.x h) hz.1.1)
    (zero_imp dm (congrArg Vec.y h) hz.1.2)
    (zero_imp dm (congrArg Vec.z h) hz.2)
  have : Fact (1 < m) := ⟨hm⟩
  obtain ⟨w,hw⟩ := hp
  apply one_ne_zero (α := ZMod m)
  rw [← Int.cast_one, ← hw, (IsMap.intCast _).dot, zero, Vec.zero_dot]

lemma eq_vec (hn : 0 < n) {a b : Vec (R n)} (hz : zeroVec n (a-b) = true) :
    a.map ρ = b.map ρ := by
  simp only [zeroVec, Bool.and_eq_true, Vec.sub_x, Vec.sub_y, Vec.sub_z, zero_iff_ρ,
    (map_raw hn).sub, sub_eq_zero] at hz
  exact Vec.ext hz.1.1 hz.1.2 hz.2

def rep (k : ℕ) (x : ℤ) : R k := ⟨(x : ZMod k).val⟩

def reps (k : ℕ) (v : Vec ℤ) : Vec (R k) := v.map (rep k)

lemma rep_lt (hn : 0 < n) (x : ℤ) : (rep n x).val < n := by
  have : NeZero n := ⟨hn.ne'⟩
  exact ZMod.val_lt (x : ZMod n)

lemma ρ_rep (hn : 0 < n) (x : ℤ) : ρ (rep n x) = x := by
  have : NeZero n := ⟨hn.ne'⟩
  exact ZMod.natCast_zmod_val (x : ZMod n)

lemma reps_mem (hn : 0 < n) (v : Vec ℤ) : reps n v ∈ vectors n := by
  simp only [vectors, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨_, rep_lt hn v.x, _, rep_lt hn v.y, _, rep_lt hn v.z, rfl⟩

lemma reps_map (hn : 0 < n) (v : Vec ℤ) : (reps n v).map ρ = v.map (↑) :=
  Vec.ext (ρ_rep hn _) (ρ_rep hn _) (ρ_rep hn _)

end

/-! ## Configuration and consequences for the scanned model -/

variable {C : Config} {A : Form ℤ}

structure Valid (C : Config) : Prop where
  hn : 0 < C.n
  hp : 1 < C.p
  dp : C.p ∣ C.n
  hk : 0 < C.k
  cancel (x : ℤ) : (C.n:ℤ) ∣ 3*x → (C.k:ℤ) ∣ x

lemma Valid.third_res (h : Valid C) {a : R C.n} {x : ℤ}
    (he : 3 * ρ a = 3 * (x:ZMod C.n)) :
    a.res C.k = residue C.k x := by
  apply res_int h.hk
  rw [← Int.cast_natCast a.val, ZMod.intCast_eq_intCast_iff_dvd_sub]
  apply h.cancel
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [mul_sub, sub_eq_zero]
  exact he.symm

structure Scanned (C : Config) (A : Form ℤ) extends Valid C where
  B : Form (R C.n)
  reduction : B.map ρ = A.map (↑)
  scan : C.scan B = true

namespace Scanned
variable (h : Scanned C A)

lemma each (v : Vec ℤ) :
    (A.g3 v).map (↑) = ((ghat h.B (reps C.n v)).map ρ).scale 3 ∧
    (Primitive v → C.mask.testBit (C.idx h.B (reps C.n v)) = true) := by
  have chk := h.scan
  rw [Config.scan, Config.survey, Bool.and_eq_true, every_spec] at chk
  have good := chk.1 _ (reps_mem h.hn v)
  simp only [Config.flags, Bool.and_eq_true, Bool.or_eq_true] at good
  constructor
  · have map := map_raw h.hn
    have eq := eq_vec h.hn good.1
    rw [map.g3, reps_map h.hn, h.reduction, ← (IsMap.intCast _).g3, map.vec_scale,
      map.ofNat] at eq
    exact eq
  · intro prim
    exact good.2.resolve_left (prim.not_zero h.hp h.dp (reps_map h.hn v))

include h in
lemma integral (d : 3 ∣ C.n) : Integral A := by
  intro v
  have aux (x : ℤ) (y : ZMod C.n) (he : (x : ZMod C.n) = 3*y) : x = 3 * (x/3) := by
    symm
    apply Int.mul_ediv_cancel'
    have z : (3:ZMod 3) = 0 := by decide
    have q := congrArg (ZMod.castHom d (ZMod 3)) he
    rw [map_intCast, map_mul, map_ofNat, z, zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at q
    exact q
  have e := (h.each v).1
  exact Vec.ext (aux _ _ (congrArg Vec.x e))
    (aux _ _ (congrArg Vec.y e))
    (aux _ _ (congrArg Vec.z e))

/-- If 3x = 3y, then three times a bilinear form evaluated at (x,x) and at
(y,y) agree. So computing t with an approximate g mod n only loses one
factor of 3. -/
lemma three_bilinear (M : Mat (ZMod C.n)) (x y : Vec (ZMod C.n))
    (he : x.scale 3 = y.scale 3) :
    3 * x.dot (M.mulVec x) = 3 * y.dot (M.mulVec y) := by
  rw [← Vec.scale_dot, he, Vec.scale_dot, ← Vec.dot_scale, ← Mat.mulVec_scale,
    he, Mat.mulVec_scale, Vec.dot_scale]

lemma idx_eq (int : Integral A) (v : Vec ℤ) :
    C.idx h.B (reps C.n v) = index C.n C.k (A.q v) (A.h v) (t A v) := by
  have m := map_raw h.hn
  have i := IsMap.intCast (ZMod C.n)
  have qeq : ρ (h.B.q (reps C.n v)) = A.q v := by
    rw [m.q, h.reduction, reps_map h.hn, i.q]
  have heq : ρ (h.B.h (reps C.n v)) = A.h v := by
    rw [m.h, h.reduction, reps_map h.hn, i.h]
  have teq : 3 * ρ (that h.B (reps C.n v)) = 3 * ↑(t A v) := by
    rw [that, m.dot, m.mulVec, m.adj, m.M, h.reduction, reps_map h.hn,
      t, i.dot, i.mulVec, i.adj, i.M]
    apply three_bilinear
    rw [← (h.each v).1, int v, i.vec_scale, i.ofNat]
  rw [Config.idx, index, res_int h.hn qeq, res_int h.hn heq, h.third_res teq]

include h

lemma ok (int : Integral A) (v : Vec ℤ) (prim : Primitive v) :
    maskTest C.n C.k C.mask (A.q v) (A.h v) (t A v) = true := by
  have m := (h.each v).2 prim
  rw [h.idx_eq int] at m
  exact m

lemma obstruction (int : Integral A) {v w : Vec ℤ} (prim : Primitive (v.cross w))
    (l : maskTest C.n C.k C.left (A.q v) (A.h v) (t A v) = true)
    (r : maskTest C.n C.k C.right (A.q w) (A.h w) (t A w) = true) :
    False := by
  have map : ((reps C.n v).cross (reps C.n w)).map ρ = (v.cross w).map (↑) := by
    rw [(map_raw h.hn).cross, reps_map h.hn, reps_map h.hn, (IsMap.intCast _).cross]
  apply prim.not_zero h.hp h.dp map
  have chk := h.scan
  simp only [Config.scan, Config.survey, Bool.and_eq_true, every_spec, keep_filter,
    List.mem_filter, Config.flags] at chk
  refine chk.2 _ ⟨reps_mem h.hn v, ?_⟩ _ ⟨reps_mem h.hn w, ?_⟩
  · rw [h.idx_eq int]; exact l
  · rw [h.idx_eq int]; exact r

end Scanned

lemma swap {v w : Vec ℤ} (p : Primitive (v.cross w)) : Primitive (w.cross v) := by
  obtain ⟨u,hu⟩ := p
  exact ⟨-u, by rw [← Vec.cross_anticomm v, Vec.neg_dot, Vec.dot_neg, hu, neg_neg]⟩

lemma legal (h4 : Scanned c4 A) (h5 : Scanned c5 A) (h9 : Scanned c9 A) : Legal A := by
  have int := h9.integral (by decide)
  refine ⟨int, fun v p => ⟨h4.ok int v p, h5.ok int v p, h9.ok int v p⟩, ?_⟩
  -- First mod 5 rules out one of the exceptions having q = 3.
  have ne {v w : Vec ℤ} {i j : ℤ} (p : Primitive (v.cross w))
      (hv : row A v i ∈ exceptions) (hw : row A w j ∈ exceptions) :
      (row A v i).q ≠ 3 := by
    intro q3
    refine h5.obstruction int p ?_ ?_ <;> simp only [c5]
    · exact bits_mem (d := row A v i) (List.mem_filter.mpr ⟨hv, beq_iff_eq.mpr q3⟩)
    · exact bits_mem (d := row A w j) hw
  -- Now mod 9 rules out the remaining pairs.
  intro v w i j p hv hw
  refine h9.obstruction int p ?_ ?_ <;> simp only [c9]
  · exact bits_mem (d := row A v i) (List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr (ne p hv hw)⟩)
  · exact bits_mem (d := row A w j) (List.mem_filter.mpr ⟨hw, bne_iff_ne.mpr (ne (swap p) hw hv)⟩)

/-! ## Initial label, and Bezout correction -/

def label (s : Solution) : Vec ℤ := ⟨s.z, s.v, s.u^2⟩

lemma cop (s : Solution) : IsCoprime (s.u^2) s.v :=
  (Int.isCoprime_iff_gcd_eq_one.mpr s.gcd).pow_left

lemma bezout (s : Solution) : IsCoprime (s.z^3) (s.u^2) := by
  have h : IsCoprime (s.z^7) (s.u^2) := by
    rw [← s.eqn, show s.u^4 = s.u^2 * s.u^2 from pow_add s.u 2 2]
    exact (cop s).symm.pow_left.mul_add_left_left _
  exact h.of_isCoprime_of_dvd_left (pow_dvd_pow _ (by decide))

lemma relevant (h : Valid C) (s : Solution) :
    C.relevant (reps C.n (label s)) = true := by
  have m := map_raw h.hn
  simp only [Config.relevant, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    reps, label, Vec.map]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [zero_iff_ρ, m.sub, m.add, m.pow, m.pow, m.pow, ρ_rep h.hn, ρ_rep h.hn, ρ_rep h.hn,
      sub_eq_zero, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add, ← Int.cast_pow,
      ← pow_mul, s.eqn]
  · rw [← Bool.not_eq_true]
    intro hz
    obtain ⟨hu, hv⟩ := Bool.and_eq_true _ _ |>.mp hz
    have cp : IsCoprime (↑(s.u^2):ZMod C.p) (↑s.v) :=
      (cop s).map (Int.castRingHom (ZMod C.p))
    rw [zero_imp h.dp (ρ_rep h.hn _) hu, zero_imp h.dp (ρ_rep h.hn _) hv] at cp
    have : Fact (1 < C.p) := ⟨h.hp⟩
    exact not_isCoprime_zero_zero cp
  · refine ⟨_, List.mem_range.mpr (rep_lt h.hn s.u), ?_⟩
    change (_ - (rep _ s.u)^2).zeroMod _ = _
    rw [zero_iff_ρ, m.sub, m.pow, ρ_rep h.hn, ρ_rep h.hn, Int.cast_pow, sub_self]

/-
Correct a0 and b0 to exact Bezout coefficients, adding multiples of the
error. The checker verifies error = 0 mod n, so the correction preserves
coefficients mod n.
-/

def a1 (d : Vec ℤ) (r : ℤ) := a0 d + error d * r
def b1 (d : Vec ℤ) (s : ℤ) := b0 d + error d * s

lemma correct {d : Vec ℤ} {r s : ℤ} (h : r*d.x^3 + s*d.z = 1) :
    a1 d r * d.x^3 + b1 d s * d.z = 1 := by
  unfold a1 b1
  have he : error d = 1 - (a0 d * d.x^3 + b0 d * d.z) := rfl
  linear_combination error d * h + he

lemma tensor_map {n : ℕ} (hn : 0 < n) (d : Vec ℤ) (r s : ℤ)
    (hz : (error (reps n d)).zeroMod n = true) :
    (tensor (reps n d)).map ρ =
      ((start d).mainForm (a1 d r) (b1 d s)).map (↑) := by
  have m := map_raw hn
  have init : (start (reps n d)).map ρ = (start d).map (↑) := by
    simp [start, InvData.map, reps, m.zero, ρ_rep hn]
  have ha : ρ (a0 (reps n d)) = a0 d := by simp [a0, m.pow, reps, ρ_rep hn]
  have hb : ρ (b0 (reps n d)) = b0 d := by
    simp [b0, a0, m.mul, m.sub, m.one, m.pow, reps, ρ_rep hn]
  have he : ρ (error (reps n d)) = error d := by
    rw [error, m.sub, m.one, m.add, m.mul, m.mul, ha, hb, m.pow]
    simp [error, reps, ρ_rep hn]
  rw [zero_iff_ρ, he] at hz
  rw [tensor, m.mainForm, init, ρ_norm, ρ_norm, ha, hb, (IsMap.intCast _).mainForm]
  simp [a1, b1, hz]

def scanned (s : Solution) (a b : ℤ) (chk : C.check = true) (h : Valid C) :
    Scanned C ((initial s).mainForm (a1 (label s) a) (b1 (label s) b)) := by
  rw [Config.check, every_spec] at chk
  have good := chk _ (reps_mem h.hn (label s))
  rw [relevant h s, Bool.not_true, Bool.false_or, Bool.and_eq_true] at good
  exact ⟨h, _, tensor_map h.hn (label s) a b good.1, good.2⟩

public theorem local_of_checked (chk : Checked) : LocalGoal := by
  intro s
  obtain ⟨a,b,bez⟩ := bezout s
  refine ⟨_, _, correct (d := label s) (r := a) (s := b) bez,
    legal (scanned _ _ _ chk.1 ?_) (scanned _ _ _ chk.2.1 ?_) (scanned _ _ _ chk.2.2 ?_)⟩
  all_goals
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro x
    dsimp only [c4,c5,c9]
    omega

end OAI.NumberTheory.Beal.Klein.Initial
