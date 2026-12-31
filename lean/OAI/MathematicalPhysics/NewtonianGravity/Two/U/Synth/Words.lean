module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Model
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Chart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Generate
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Synth

open Stage Symp

section

@[expose] public section

/-- The quarter turn. -/
def J : P4 ≃ P4 where
  toFun z := (z.2, -z.1)
  invFun z := (-z.2, z.1)
  left_inv z := Prod.ext (neg_neg z.1) rfl
  right_inv z := Prod.ext rfl (neg_neg z.2)

theorem J_apply (z : P4) : J z = (z.2, -z.1) := rfl

theorem J_cube (z : P4) : J (J (J z)) = J.symm z :=
  Prod.ext rfl (neg_neg z.1)

theorem J_chart : Canonical J :=
  isChart_of_pairs (isSymp_canon Q) one_ne_zero fun u v => by
    rw [canon_apply, canon_apply, J_apply, J_apply]
    vector

def dilate (k : ℝ) (z : P4) : P4 :=
  (k • z.1, k⁻¹ • z.2)

def dilateEquiv {k : ℝ} (hk : k ≠ 0) : P4 ≃ P4 where
  toFun := dilate k
  invFun z := (k⁻¹ • z.1, k • z.2)
  left_inv _ := Prod.ext (inv_smul_smul₀ hk _) (smul_inv_smul₀ hk _)
  right_inv _ := Prod.ext (smul_inv_smul₀ hk _) (inv_smul_smul₀ hk _)

theorem dilateEquiv_chart {k : ℝ} (hk : k ≠ 0) : Canonical (dilateEquiv hk) :=
  isChart_of_pairs (isSymp_canon Q) one_ne_zero fun u v => by
    change canon Q (dilate k u) (dilate k v) = _
    rw [canon_apply, canon_apply]
    unfold dilate
    vector [hk]

/-- The site gradient at physical position `k • x`, multiplied by k,
for nonzero k, when the site parameter is `a/k`. -/
def grad (k a : ℝ) (x : Q) : Q :=
  k ^ 3 • sqs x + k ^ 2 • (x - swap x) - diag a

/-- Normalized positive step; meaningful in the zero-scale limit too. -/
def step (k a : ℝ) : P4 ≃ P4 :=
  (kick (grad k a)).symm.trans J

theorem step_apply (k a : ℝ) (z : P4) :
    step k a z = (z.2 - grad k a z.1, -z.1) := rfl

theorem step_zero : step 0 0 = J := by
  refine Equiv.ext fun z => ?_
  rw [step_apply, J_apply, grad, show diag 0 = 0 from rfl]
  vector

open scoped ContDiff in
theorem step_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {k : E → ℝ} (hk : ContDiff ℝ n k) (a : ℝ) {z : E → P4} (hz : ContDiff ℝ n z) :
    ContDiff ℝ n (fun x => step (k x) a (z x)) := by
  have h₁ := (hk.pow 3).smul (contDiff_iff_contDiffAt.mpr fun _ =>
    cdQ_sqs hz.fst.contDiffAt)
  have h₂ := (hk.pow 2).smul (hz.fst.sub (swapL.contDiff.comp hz.fst))
  exact (hz.snd.sub ((h₁.add h₂).sub contDiff_const)).prodMk hz.fst.neg

/-- A station. k: scale with sign; a: scaled site parameter. -/
structure Letter where
  k : ℝ
  ne : k ≠ 0
  a : ℝ

/-- Map of a word in execution order (first letter at head). -/
def eval : List Letter → (P4 ≃ P4)
  | [] => Equiv.refl _
  | c :: w => (step c.k c.a).trans (eval w)

theorem eval_nil : eval [] = Equiv.refl _ := rfl

theorem eval_cons (c : Letter) (w : List Letter) :
    eval (c :: w) = (step c.k c.a).trans (eval w) := rfl

theorem eval_append (u v : List Letter) :
    eval (u ++ v) = (eval u).trans (eval v) := by
  induction u with
  | nil => rw [List.nil_append, eval_nil, Equiv.refl_trans]
  | cons c u ih =>
    rw [List.cons_append, eval_cons, eval_cons, ih, Equiv.trans_assoc]

/-- Word map in chosen direction. -/
def act (rev : Bool) (w : List Letter) : P4 ≃ P4 :=
  if rev then (eval w).symm else eval w

/-- Normalized directional access output: for reverse access,
this incorporates one more backward step. -/
def face (rev : Bool) (z : P4) : P4 :=
  if rev then (-z.2, -z.1) else z

end

/-! ### Realization on a cycle -/

variable {n : ℕ} (L : ZMod n → Letter)

private def dyn : Dyn n where
  A i := (L i).k⁻¹ * (L i).a
  t i := (L i).k⁻¹ * (L (i + 1)).k⁻¹
  c := 1
  b := 0

private theorem good : (dyn L).Good :=
  fun i => mul_ne_zero (inv_ne_zero (L i).ne) (inv_ne_zero (L (i + 1)).ne)

/-- Normalized coordinates at each phase: dilate into forward arrival gauge. -/
private def coords (i : ZMod n) : P4 ≃ P4 :=
  (dilateEquiv (L i).ne).trans ((dyn L).arrive false i).symm

private theorem coords_chart (i : ZMod n) : Canonical (coords L i) :=
  (dilateEquiv_chart _).trans_one
    (((dyn L).arrive_isChart false i).symm_one (isSymp_canon Q))

private theorem forward (i : ZMod n) (z : P4) :
    (dyn L).arrive false i (coords L i z) = dilate (L i).k z :=
  Equiv.apply_symm_apply _ _

/-- The backward arrival after one more reverse hop, given the input
in forward arrival normalization. The site kicks drop out of both ends. -/
private theorem backward (i : ZMod n) (z : P4) :
    (dyn L).arrive true i (((dyn L).step i).symm (coords L (i + 1) z)) =
      dilate (L i).k (face true z) := by
  rw [← Equiv.eq_symm_apply, Equiv.symm_apply_eq, eq_comm, Dyn.step_eq_iff]
  have hb : (dyn L).b = 0 := rfl
  rw [Dyn.mix_of_zero _ _ hb, Dyn.mixT_of_zero _ _ hb, Dyn.wt_eq _ (good L)]
  let r := L i
  let s := L (i + 1)
  change - (r.k⁻¹ • -z.1 - _) = _ + (r.k⁻¹ * s.k⁻¹) • s.k • z.1 ∧
    -(s.k⁻¹ • z.2 - _) = _ + (r.k⁻¹ * s.k⁻¹) • r.k • -z.2
  constructor
  · rw [mul_smul, inv_smul_smul₀ s.ne, neg_sub, smul_neg, sub_neg_eq_add]
    rfl
  · rw [mul_comm, mul_smul, inv_smul_smul₀ r.ne, smul_neg, neg_sub, sub_eq_add_neg]
    rfl

private theorem grad_eq (i : ZMod n) (x : Q) :
    (dyn L).grad i ((L i).k • x) = (L i).k⁻¹ • grad (L i).k (L i).a x := by
  let k := (L i).k
  let a := (L i).a
  have h : sqs (k • x) = k ^ 2 • sqs x :=
    PiLp.ext fun _ => mul_pow k _ 2
  change sqs (k • x) - k⁻¹ • diag a + (1 : ℝ) • (k • x - swap (k • x)) +
    (0 : ℝ) • _ = k⁻¹ • grad k a x
  rw [swap_smul, h, grad]
  vector [show k ≠ 0 from (L i).ne]

private theorem one_step (i : ZMod n) (z : P4) :
    (dyn L).step i (coords L i z) = coords L (i + 1) (step (L i).k (L i).a z) := by
  rw [← Equiv.eq_symm_apply]
  apply ((dyn L).arrive true i).injective
  rw [backward]
  refine Prod.ext ?_ ?_
  · exact congrArg ((L i).k • ·) (neg_neg z.1).symm
  · let g := (dyn L).half i ((L i).k • z.1)
    change -((L i).k⁻¹ • z.2 - g) + g =
      (L i).k⁻¹ • -(z.2 - grad (L i).k (L i).a z.1)
    unfold g Dyn.half
    vector [grad_eq L i z.1]

private def Segment (i : ZMod n) (w : List Letter) : Prop :=
  ∀ j (hj : j < w.length), L (i + j) = w[j]

variable {L} {i : ZMod n} {u v : List Letter}

private theorem Segment.split (h : Segment L i (u ++ v)) :
    Segment L i u ∧ Segment L (i + u.length) v := by
  constructor
  · intro j hj
    rw [h j (by rw [List.length_append]; exact hj.trans_le (Nat.le_add_right ..)),
      List.getElem_append_left hj]
  · intro j hj
    rw [add_assoc, ← Nat.cast_add, h _ (by rw [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right ..)]
    simp only [Nat.add_sub_cancel_left]

private theorem Segment.walk (h : Segment L i u) (z : P4) :
    (dyn L).walk false i u.length (coords L i z) =
      coords L (i + u.length) (eval u z) := by
  induction u generalizing i z with
  | nil => rw [List.length_nil, Nat.cast_zero, add_zero, Dyn.walk_zero, eval_nil]; rfl
  | cons c u ih =>
    have h₀ : L i = c := by
      simpa only [Nat.cast_zero, add_zero, List.getElem_cons_zero] using (h 0 (Nat.zero_lt_succ _))
    change Segment L i ([c] ++ u) at h
    have h₁ := h.split.2
    rw [List.length_singleton, Nat.cast_one] at h₁
    rw [List.length_cons, Dyn.walk_succ', Dyn.hop_false, sign_false, Nat.cast_one,
      Equiv.trans_apply, one_step, h₀, ih h₁, Nat.cast_succ, add_comm (u.length : ZMod n) 1,
      ← add_assoc, eval_cons, Equiv.trans_apply]

private def cut (rev : Bool) (u : List Letter) : ZMod n :=
  if rev then - (u.length : ZMod n) else 0

private def seedLength (rev : Bool) (u : List Letter) : ℕ :=
  if rev then u.length + 1 else u.length

private theorem Segment.access {rev : Bool} (h : Segment L (cut rev u) u) (z : P4) :
    let l := seedLength rev u
    (dyn L).arrive rev (sign rev l) ((dyn L).walk rev 0 l (coords L 0 z)) =
      dilate (L (sign rev l)).k (face rev (act rev u z)) := by
  cases rev
  · change Segment L 0 u at h
    simpa only [seedLength, Bool.false_eq_true, ↓reduceIte, h.walk, zero_add, sign_false]
      using! forward L (u.length) (eval u z)
  · have e : (dyn L).walk true 0 u.length (coords L 0 z) =
        coords L (- (u.length : ZMod n)) ((eval u).symm z) := by
      change Segment L (- (u.length : ZMod n)) u at h
      rw [← Equiv.eq_symm_apply, Dyn.symm_walk, Bool.not_true, zero_add, sign_true,
        h.walk, neg_add_cancel, Equiv.apply_symm_apply]
    simp only [seedLength, ↓reduceIte]
    rw [Dyn.walk_succ, Equiv.trans_apply, e, Dyn.hop_true, zero_add, sign_true, sign_true,
      Nat.cast_succ, neg_add, ← sub_eq_add_neg]
    simpa only [sub_add_cancel] using!
      backward L (- (u.length : ZMod n) - 1) ((eval u).symm z)

/-! ### Light words -/

private def size (c : Letter) : ℝ := max |c.k| (max |c.k⁻¹| |c.a|)

private theorem light {rev : Bool} {m : ℝ} (hm : 2 < m)
    (h : ∀ j : ℕ, size (L (i + sign rev j)) ≤ m ^ (j + 1)) :
    (dyn L).Light (m ^ 4) rev i := by
  have m1 := one_lt_two.trans hm
  have m0 := zero_lt_one.trans m1
  refine ⟨?_, fun j => ?_⟩
  · rw [show (dyn L).c = 1 from rfl, abs_one]
    exact one_lt_pow₀ m1 (by decide)
  let a := i + sign rev j
  let b := i + sign rev (j + 1)
  have e : (dyn L).t (edge rev a) = (L a).k⁻¹ * (L b).k⁻¹ := by
    cases rev
    · have : b = a + 1 := by unfold a b; rw [sign_add, ← add_assoc, sign_false 1, Nat.cast_one]
      rw [this]
      rfl
    · have : b = a - 1 := by
        unfold a b; rw [sign_add, ← add_assoc, sign_true 1, Nat.cast_one, sub_eq_add_neg]
      rw [this, mul_comm]
      change _ * (L (a - 1 + 1)).k⁻¹ = _
      rw [sub_add_cancel, edge_true]
  dsimp only
  rw [e, mul_inv, inv_inv, inv_inv, ← pow_mul]
  simp only [size, max_le_iff] at h
  have bound {x y : ℝ} (hx : |x| ≤ m ^ (j + 1)) (hy : |y| ≤ m ^ (j + 1 + 1)) :
      |x * y| < m ^ (4 * (j + 1)) := by
    rw [abs_mul]
    apply (mul_le_mul hx hy (abs_nonneg y) (pow_nonneg m0.le _)).trans_lt
    rw [← pow_add]
    exact pow_lt_pow_right₀ m1 (by omega)
  obtain ⟨ha, ha', ha''⟩ := h j
  obtain ⟨hb, hb', _⟩ := h (j + 1)
  exact ⟨bound ha' (ha''.trans (pow_le_pow_right₀ m1.le (Nat.le_succ _))),
    bound ha' hb', bound ha hb⟩

/-! ### Padding -/

@[expose] public section

/-- Sequence of scales used in the padding (m > 2). We use four
successive occurrences of each to give blocks near the identity.
The decay exponent is one plus distance (in blocks) to nearest end. -/
def padLetter (m : ℝ) (N j : ℕ) : Letter where
  k := ((max m 2) ^ (min j (N - 1 - j) + 1))⁻¹
  ne := inv_ne_zero (pow_ne_zero _ (zero_lt_two.trans_le (le_max_right m 2)).ne')
  a := 0

def pad (m : ℝ) (N : ℕ) : List Letter :=
  (List.range N).flatMap (fun j => List.replicate 4 (padLetter m N j))

end

private theorem blocks (b : ℕ → Letter) (N : ℕ) :
    let l := (List.range N).flatMap (fun j => List.replicate 4 (b j))
    l.length = 4 * N ∧ ∀ i (hi : i < l.length), l[i] = b (i / 4) := by
  induction N with
  | zero => exact ⟨rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ N ih =>
    rcases ih with ⟨hl, ih⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [List.length_append, hl, List.length_replicate, Nat.mul_succ]
    · by_cases h : i < 4 * N
      · rw [List.getElem_append_left (hl.symm ▸ h), ih]
      · rw [List.getElem_append_right (hl.trans_le (Nat.le_of_not_gt h)),
          List.getElem_replicate]
        rw [List.length_append, hl, List.length_replicate] at hi
        congr 1
        omega

private theorem pad_length (m : ℝ) (N : ℕ) : (pad m N).length = 4 * N :=
  (blocks _ _).1

variable {m : ℝ} {N : ℕ}

private theorem pad_size (hm : 2 < m) (j : ℕ) (hj : j < (pad m N).length) :
    ∃ d ≤ j, d ≤ (pad m N).length - 1 - j ∧
      (pad m N)[j].k = (m ^ (d + 1))⁻¹ ∧ size ((pad m N)[j]) ≤ m ^ (d + 1) := by
  let d := min (j / 4) (N - 1 - j / 4)
  refine ⟨d, by unfold d; omega, by rw [pad_length]; unfold d; omega, ?_⟩
  unfold pad
  rw [(blocks (padLetter m N) N).2 j]
  have hp := one_lt_pow₀ (one_lt_two.trans hm) (Nat.succ_ne_zero d)
  have hp' : 0 < m ^ (d + 1) := zero_lt_one.trans hp
  simp only [size, padLetter, max_eq_left hm.le, inv_inv]
  rw [abs_of_pos hp', abs_of_pos (inv_pos.mpr hp'), abs_zero]
  exact ⟨rfl, max_le ((inv_lt_one_of_one_lt₀ hp).trans hp).le
    (max_le le_rfl hp'.le)⟩

private theorem seed_bounds (rev : Bool) (hm : 2 < m)
    (hN : 0 < N) (h : Segment L i (pad m N))
    (hall : ∀ j, size (L j) ≤ m ^ (pad m N).length)
    (s : ZMod n) (hs : s = if rev then i + (pad m N).length - 1 else i) :
    (dyn L).Light (m ^ 4) rev s ∧ (L s).k = m⁻¹ := by
  have ht (j : ℕ) (hj : j < (pad m N).length) :
      ∃ d ≤ j, (L (s + sign rev j)).k = (m ^ (d + 1))⁻¹ ∧
        size (L (s + sign rev j)) ≤ m ^ (d + 1) := by
    subst s
    cases rev
    · obtain ⟨d, hd, _, e⟩ := pad_size hm j hj
      rw [ite_eq_right (by decide), sign_false, h j hj]
      exact ⟨d, hd, e⟩
    · let q := (pad m N).length - 1 - j
      have hq : q < (pad m N).length := by omega
      obtain ⟨d, _, hd, e⟩ := pad_size hm q hq
      have eq : i + q = i + (pad m N).length - 1 + - (j : ZMod n) := by
        unfold q
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one,
          ← add_sub_assoc, ← add_sub_assoc]
        exact sub_eq_add_neg ..
      rw [ite_eq_left rfl, sign_true, ← eq, h q hq]
      exact ⟨d, by omega, e⟩
  constructor
  · have h1 := (one_lt_two.trans hm).le
    refine light hm fun j => ?_
    rcases lt_or_ge j (pad m N).length with hj | hj
    · obtain ⟨d, hd, _, hb⟩ := ht j hj
      exact hb.trans (pow_le_pow_right₀ h1 (Nat.succ_le_succ hd))
    · exact (hall _).trans (pow_le_pow_right₀ h1 (hj.trans (Nat.le_succ _)))
  · obtain ⟨d, hd, hk, _⟩ := ht 0 (by rw [pad_length]; omega)
    rwa [Stage.sign_zero, add_zero, Nat.eq_zero_of_le_zero hd, pow_one] at hk

private theorem pad_exists (hm : 2 < m) (a b : List Letter) :
    ∃ N > 0, ∀ c ∈ a ++ (pad m N ++ b), size c ≤ m ^ (pad m N).length := by
  obtain ⟨C, hC⟩ := ((a ++ b).finite_toSet.image size).bddAbove
  have h1 := one_lt_two.trans hm
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C h1
  have bound : C ≤ m ^ (pad m (N + 1)).length := by
    rw [pad_length]
    exact hN.le.trans (pow_le_pow_right₀ h1.le (by omega))
  refine ⟨N + 1, Nat.succ_pos _, fun c hc => ?_⟩
  simp only [List.mem_append] at hc
  rcases hc with hc | hc | hc
  · exact (hC ⟨c, List.mem_append.mpr (.inl hc), rfl⟩).trans bound
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨d, hd, _, _, hb⟩ := pad_size hm j hj
    exact hb.trans (pow_le_pow_right₀ h1.le (hd.trans_lt hj))
  · exact (hC ⟨c, List.mem_append.mpr (.inr hc), rfl⟩).trans bound

private theorem on_cycle (w : List Letter) (hw : 0 < w.length) :
    ∃ L : ZMod w.length → Letter, Segment L 0 w ∧ ∀ i, L i ∈ w := by
  have : NeZero w.length := ⟨hw.ne'⟩
  refine ⟨fun i => w[i.val]'(ZMod.val_lt i), ?_, fun i => List.getElem_mem _⟩
  intro j hj
  simp only [zero_add, ZMod.val_natCast_of_lt hj]

/-! ### Installation result -/

@[expose] public section

variable (w : Bool → List Letter)

/-- Return in normalized coordinates. -/
def trip (p : List Letter) (z : P4) : P4 :=
  (act true (w true)).symm (eval p (act false (w false) z))

/-- Return and access at padding boundaries. See `install`. -/
def Installed (m : ℝ) (p : List Letter) : Prop :=
  ∃ (n : ℕ) (D : Dyn n) (C : P4 ≃ P4),
    2 ≤ n ∧ D.Good ∧ D.b = 0 ∧ Canonical C ∧
    (∀ z, D.full (C z) = C (trip w p z)) ∧
    ∀ rev, ∃ l,
      D.Light (m ^ 4) rev (sign rev l) ∧ ∀ z,
      D.arrive rev (sign rev l) (D.walk rev 0 l (C z)) =
        dilate m⁻¹ (face rev (act rev (w rev) z))

private theorem install_aux (hm : 2 < m) (hN : 0 < N)
    (hn : (w false ++ (pad m N ++ w true)).length = n)
    (h : Segment L 0 (w false ++ (pad m N ++ w true)))
    (hall : ∀ i, size (L i) ≤ m ^ (pad m N).length) :
    Installed w m (pad m N) := by
  refine ⟨n, dyn L, coords L 0, ?_, good L, rfl, coords_chart L 0, ?_, ?_⟩
  · rw [← hn, List.length_append, List.length_append, pad_length]
    omega
  · intro z
    have e := h.walk z
    rw [hn, ZMod.natCast_self, add_zero, eval_append, eval_append] at e
    exact e
  · have hend : ((w false).length : ZMod n) + (pad m N).length =
        - ((w true).length : ZMod n) := by
      rw [eq_neg_iff_add_eq_zero, add_assoc, ← Nat.cast_add, ← Nat.cast_add,
        ← List.length_append, ← List.length_append, hn, ZMod.natCast_self]
    obtain ⟨hf, hp⟩ := h.split
    rw [zero_add] at hp
    obtain ⟨hp, hb⟩ := hp.split
    rw [hend] at hb
    intro rev
    have hs : Segment L (cut rev (w rev)) (w rev) := by
      cases rev
      · exact hf
      · exact hb
    let l := seedLength rev (w rev)
    have e : (sign rev l : ZMod n) =
        if rev then (w false).length + ((pad m N).length : ZMod n) - 1 else (w false).length := by
      cases rev
      · rfl
      · rw [ite_eq_left rfl, hend]
        change - (((w true).length + 1 : ℕ) : ZMod n) = _
        rw [Nat.cast_add, Nat.cast_one, neg_add, sub_eq_add_neg]
    obtain ⟨hl, hk⟩ := seed_bounds rev hm hN hp hall _ e
    exact ⟨l, hl, fun z => by rw [← hk]; exact hs.access z⟩

/-- Install prescribed words as prefix and suffix of a cycle.

Return: the full cycle acts on normalized coordinates as execution of
the concatenated word, `trip`.

Access: in each direction, the output in arrival gauge at the first
seed (padding boundary) is that of the prescribed word acting in that
direction, up to `face` and the dilation by `m⁻¹`. From there on
we satisfy the required coefficient bounds `Light` at scale `m^4`. -/
theorem install (hm : 2 < m) : ∃ N, Installed w m (pad m N) := by
  obtain ⟨N, hN, hall⟩ := pad_exists hm (w false) (w true)
  have hpos : 0 < (w false ++ (pad m N ++ w true)).length := by
    rw [List.length_append, List.length_append, pad_length]
    omega
  obtain ⟨L, h, hL⟩ := on_cycle _ hpos
  exact ⟨N, install_aux w hm hN rfl h (fun i => hall _ (hL i))⟩

end

end

/-!
## Algebra of the free words

The zero-scale limit separates off quarter turns. Opposite scales
give unipolar linear shears in the difference plane, whose inverses
are then generated as well; this leaves pure cubic kicks.

This leads to generation as needed for equivariant approximation.
Broadly as in §Umaps; here we can work with availability at the
infinitesimal level. Swap invariance allows coupling the sum and
difference planes via a mixed cubic term, which we will isolate from
the original cubic by scaling the difference plane.

More precisely:

* Our sum/difference position coordinates q,r (`plus`, `delta` on position)
  omit the normalization 1/√2 of q,z in the manuscript.
* `Close` packages smooth approximability by positive words and canonicity.
  For shear inversion we arrange positive shears with an order-four product
  (`spin`, `spin_twice`) rather than use recurrence; we can thus make their
  inverses directly. Pure cubic kicks are then in `Close` in both directions.
* Hence `av_H`: availability of the cubic (see `Symp.Available`). Spins
  composed give scalings (`spin_scale`) so we separate the two terms of
  H = (q³ + 3qr²)/4. Translation differences give lower degrees in q,
  and r².
* This supplies squares of coordinates on both parity planes, using
  the quarter turn also for momentum. Their brackets give the mixed
  products within each plane; hence squares of arbitrary linear forms
  within a parity. With q, q³, qr², this is the input to the general
  Lie-generation lemma `generates_of_quadratic` for involutions.
-/

open Filter
open scoped ContDiff Topology

/-- Semigroup for approximation. -/
@[expose] public def words : Set (P4 → P4) :=
  Set.range fun w => ⇑(eval w)

public theorem words_comp : ClosedComp words := by
  rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
  exact ⟨v ++ u, by simp only [eval_append, Equiv.coe_trans]⟩

public theorem words_id : InClosure words id :=
  ⟨fun _ => id, fun _ => ⟨[], rfl⟩, fun _ _ => cConv_id⟩

private def shift (a : ℝ) : P4 ≃ P4 := Equiv.addRight (diag a, 0)

private theorem step_zero_k (a : ℝ) : step 0 a = J.trans (shift a) := by
  refine Equiv.ext fun z => ?_
  rw [step_apply, grad, Equiv.trans_apply, J_apply]
  change _ = (z.2, -z.1) + (diag a, 0)
  vector

private theorem step_chart (k a : ℝ) : Canonical (step k a) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [step_zero_k]
    exact J_chart.trans_one (IsChart.addRight ..)
  let L : ZMod 1 → Letter := fun _ => ⟨k, hk, a⟩
  have e : step k a = ((coords L 0).trans ((dyn L).step 0)).trans (coords L (0 + 1)).symm := by
    refine Equiv.ext fun z => ?_
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.eq_symm_apply, one_step]
  rw [e]
  exact ((coords_chart L 0).trans_one ((dyn L).step_isChart _)).trans_one
    ((coords_chart L _).symm_one (isSymp_canon Q))

private def Close (f : P4 ≃ P4) : Prop :=
  Canonical f ∧ InClosure words f

private abbrev Rev (f : P4 ≃ P4) :=
  Reversible (canon Q) words f f.symm

private theorem rev {f : P4 ≃ P4} (h : Close f) (hi : Close f.symm) :
    Rev f :=
  ⟨h.2, hi.2, f.left_inv, f.right_inv, fun z => by simpa only [one_smul] using h.1.preserves z⟩

private theorem Close.trans {f g} (hf : Close f) (hg : Close g) : Close (f.trans g) := by
  refine ⟨hf.1.trans_one hg.1, ?_⟩
  obtain ⟨u, hu, hc⟩ := hf.2
  obtain ⟨v, hv, hd⟩ := hg.2
  exact ⟨fun i => v i ∘ u i, fun i => words_comp (hv i) (hu i),
    hd.comp hc (fun _ _ => Set.mem_univ _)⟩

private theorem Close.congr {f g} (hf : Close f) (he : ∀ z, f z = g z) : Close g :=
  Equiv.ext he ▸ hf

private theorem step_close (k a : ℝ) : Close (step k a) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (dense_compl_singleton 0 k)
  refine ⟨step_chart k a, fun i => step (u i) a, fun i => ⟨[⟨u i, hu i, a⟩], rfl⟩, fun z _ => ?_⟩
  exact cConv_param
    (.of_forall fun _ => (step_contDiff contDiff_fst a contDiff_snd).contDiffAt) ht

private theorem J_close : Close J := step_zero ▸ step_close 0 0

private theorem Ji_close : Close J.symm :=
  ((J_close.trans J_close).trans J_close).congr J_cube

private theorem J_rev : Rev J := rev J_close Ji_close

private theorem K_close (k : ℝ) : Close (kick (grad k 0)).symm :=
  ((step_close k 0).trans Ji_close).congr fun _ => J.symm_apply_apply _

private theorem shift_close (a : ℝ) : Close (shift a) :=
  (Ji_close.trans (step_close 0 a)).congr fun z => by
    rw [step_zero_k, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]

private theorem shift_rev (a : ℝ) : Rev (shift a) :=
  rev (shift_close a) ((shift_close (-a)).congr fun z => by
    change z + (-diag a, 0) = z - (diag a, 0)
    vector)

/-! ### Shears in the difference plane -/

private def D (t : ℝ) : P4 ≃ P4 :=
  (kick fun x => (t / 2) • (x - swap x)).symm

/-- Positive-time difference shear: cubic kicks cancel at opposite scales. -/
private theorem D_close {t : ℝ} (ht : 0 ≤ t) : Close (D t) := by
  let k := Real.sqrt (t / 4)
  have hk : k ^ 2 = t / 4 := Real.sq_sqrt (by positivity)
  refine ((K_close k).trans (K_close (-k))).congr fun z => Prod.ext rfl ?_
  change z.2 - grad k 0 z.1 - grad (-k) 0 z.1 = z.2 - (t / 2) • (z.1 - swap z.1)
  rw [grad, grad, show diag 0 = 0 from rfl]
  vector [hk]

private def upper (t : ℝ) : P4 ≃ P4 :=
  ((J.trans (D t)).trans J.symm)

private theorem upper_apply (t : ℝ) (z : P4) :
    upper t z = (z.1 + (t / 2) • (z.2 - swap z.2), z.2) := by
  refine Prod.ext ?_ rfl
  change -(-z.1 - _) = _
  rw [neg_sub, sub_neg_eq_add, add_comm]
  rfl

private theorem upper_close {t : ℝ} (ht : 0 ≤ t) : Close (upper t) :=
  (J_close.trans (D_close ht)).trans Ji_close

/-- A scaled quarter turn in the difference plane (t > 0). -/
private def spin (t : ℝ) : P4 ≃ P4 :=
  ((upper t⁻¹).trans (D t)).trans (upper t⁻¹)

private def plus : Q →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + EuclideanSpace.proj 1

@[expose] public def delta : Q →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 - EuclideanSpace.proj 1

private theorem plus_swap (x : Q) : plus (swap x) = plus x := add_comm ..

public theorem delta_swap (x : Q) : delta (swap x) = -delta x := (neg_sub ..).symm

private theorem pm_ext {x y : Q} (hp : plus x = plus y) (hd : delta x = delta y) :
    x = y := by
  change x 0 + x 1 = y 0 + y 1 at hp
  change x 0 - x 1 = y 0 - y 1 at hd
  apply ext₂ <;> vector [hp, hd]

private theorem spin_coords {t : ℝ} (ht : t ≠ 0) (z : P4) :
    plus (spin t z).1 = plus z.1 ∧ plus (spin t z).2 = plus z.2 ∧
      delta (spin t z).1 = t⁻¹ * delta z.2 ∧ delta (spin t z).2 = -(t * delta z.1) := by
  simp only [spin, Equiv.trans_apply, upper_apply, D, kick_symm_apply,
    map_add, map_sub, map_smul, plus_swap, delta_swap]
  exact ⟨by vector, by vector, by vector [ht], by vector [ht]⟩

private theorem spin_twice {t : ℝ} (ht : t ≠ 0) (z : P4) :
    spin t (spin t z) = (swap z.1, swap z.2) := by
  obtain ⟨ha, hb, hc, hd⟩ := spin_coords ht z
  obtain ⟨ha', hb', hc', hd'⟩ := spin_coords ht (spin t z)
  refine Prod.ext (pm_ext ?_ ?_) (pm_ext ?_ ?_) <;> dsimp only
  · rw [ha', ha, plus_swap]
  · rw [hc', hd, mul_neg, inv_mul_cancel_left₀ ht, delta_swap]
  · rw [hb', hb, plus_swap]
  · rw [hd', hc, mul_inv_cancel_left₀ ht, delta_swap]

private theorem spin_close {t : ℝ} (ht : 0 < t) : Close (spin t) :=
  let hu := upper_close (inv_nonneg.mpr ht.le)
  (hu.trans (D_close ht.le)).trans hu

private theorem spin_inv_close {t : ℝ} (ht : 0 < t) : Close (spin t).symm :=
  let h := spin_close ht
  ((h.trans h).trans h).congr fun z => by
    rw [Equiv.eq_symm_apply, Equiv.trans_apply, Equiv.trans_apply, spin_twice ht.ne',
      spin_twice ht.ne']
    exact Prod.ext (swap_swap _) (swap_swap _)

private theorem spin_rev {t : ℝ} (ht : 0 < t) : Rev (spin t) :=
  rev (spin_close ht) (spin_inv_close ht)

/-- Cancellation now grants the negative-time difference shear as well. -/
private theorem Di_close {t : ℝ} (ht : 0 ≤ t) : Close (D t).symm := by
  rcases ht.eq_or_lt with he | ht
  · subst t
    refine (show Close (Equiv.refl _) from ⟨IsChart.refl _, words_id⟩).congr fun z => ?_
    rw [D, Equiv.symm_symm, kick_apply, zero_div, zero_smul, add_zero]
    rfl
  · have h := upper_close (inv_nonneg.mpr ht.le)
    refine ((h.trans (spin_inv_close ht)).trans h).congr fun z => ?_
    rw [Equiv.trans_apply, Equiv.trans_apply, spin, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply]

/-! ### Cubic Hamiltonian velocity -/

private def C (t : ℝ) : P4 ≃ P4 :=
  (kick fun x => t • sqs x).symm

private theorem C_pow_close (k : ℝ) : Close (C (k ^ 3)) := by
  let t := k ^ 2 + k ^ 2
  have ht : 0 ≤ t := add_nonneg (sq_nonneg k) (sq_nonneg k)
  refine ((K_close k).trans (Di_close ht)).congr fun z => ?_
  rw [Equiv.trans_apply, D, Equiv.symm_symm, kick_apply, kick_symm_apply,
    C, kick_symm_apply]
  dsimp only
  rw [grad, show diag 0 = 0 from rfl, sub_zero, ← sub_sub,
    show t / 2 = k ^ 2 by unfold t; rw [add_self_div_two], sub_add_cancel]

private theorem C_close (t : ℝ) : Close (C t) := by
  obtain ⟨x, hx⟩ := ((tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually
    (eventually_ge_atTop |t|)).exists
  have h := abs_le.mp hx
  rw [← (show Odd 3 from ⟨1, rfl⟩).neg_pow] at h
  obtain ⟨k, rfl⟩ := intermediate_value_univ (-x) x (continuous_pow 3) h
  exact C_pow_close k

private theorem C_rev (t : ℝ) : Rev (C t) :=
  rev (C_close _) ((C_close (-t)).congr fun z => by
    rw [C, C, Equiv.symm_symm, kick_symm_apply, kick_apply, neg_smul, sub_neg_eq_add])

private def X (i : Fin 2) : P4 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ..)

private def H (z : P4) : ℝ := X 0 z ^ 3 + X 1 z ^ 3

private theorem ham_H (z : P4) :
    ham (fun _ => canon Q) H z = (0, -((3 : ℝ) • sqs z.1)) := by
  have h := (((X 0).hasFDerivAt (x := z)).pow 3).add ((X 1).hasFDerivAt.pow 3)
  simp only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat] at h
  refine ham_eq (isSymp_canon _) (h.congr_fderiv ?_)
  refine ContinuousLinearMap.ext fun u => ?_
  rw [canon_apply]
  dsimp only
  rw [inner_zero_left, inner_neg_right, zero_sub, neg_neg, real_inner_smul_right,
    real_inner_comm, innerQ, mul_add, ← mul_assoc, ← mul_assoc]
  rfl

private abbrev Av := Available (canon Q) words

private theorem av_H : Av H :=
  .velocity <| velocity_of_line
    (((X 0).contDiff.pow 3).add ((X 1).contDiff.pow 3)) fun t => by
      have e : (fun z => z + t • ham (fun _ => canon Q) H z) = C (t * 3) := by
        funext z
        rw [ham_H, C, kick_symm_apply]
        vector
      rw [e]
      exact ⟨_, C_rev _⟩

/-! ### Isolating Hamiltonians -/

private theorem combine {f g h} (hf : Av f) (hg : Av g) (a b : ℝ)
    (e : ∀ z, a * f z + b * g z = h z) : Av h :=
  ((hf.smul a).add (hg.smul b)).congr e

private def q : P4 →L[ℝ] ℝ :=
  plus.comp (ContinuousLinearMap.fst ..)

private def r : P4 →L[ℝ] ℝ :=
  delta.comp (ContinuousLinearMap.fst ..)

private theorem H_eq (z : P4) : H z = (q z ^ 3 + 3 * q z * r z ^ 2) / 4 := by
  have e (x y : ℝ) : x ^ 3 + y ^ 3 = ((x + y) ^ 3 + 3 * (x + y) * (x - y) ^ 2) / 4 := by ring
  exact e ..

private theorem spin_scale (z : P4) :
    q (spin 1 (spin 2 z)) = q z ∧
      r (spin 1 (spin 2 z)) = -(2 * r z) := by
  have a := spin_coords one_ne_zero (spin 2 z)
  have b := spin_coords two_ne_zero z
  refine ⟨a.1.trans b.1, a.2.2.1.trans ?_⟩
  rw [inv_one, one_mul]
  exact b.2.2.2

private theorem av_mix : Av (fun z => q z * r z ^ 2) :=
  combine ((av_H.comp (spin_rev zero_lt_one)).comp (spin_rev zero_lt_two)) av_H
    (4 / 9) (-(4 / 9)) fun z => by
      rw [Function.comp_apply, Function.comp_apply, H_eq, H_eq, (spin_scale z).1,
        (spin_scale z).2]
      ring

private theorem av_cube : Av (fun z => q z ^ 3) :=
  combine av_H av_mix 4 (-3) fun z => by
    rw [H_eq]; ring

private theorem shift_q (z : P4) : q (shift (1 / 2) z) = q z + 1 :=
  (map_add q z (diag (1 / 2), 0)).trans (congrArg (q z + ·) (add_halves (1 : ℝ)))

private theorem shift_r (z : P4) : r (shift (1 / 2) z) = r z := by
  refine (map_add r z (diag (1 / 2), 0)).trans ?_
  change r z + (1 / 2 - 1 / 2) = r z
  rw [sub_self, add_zero]

private theorem diff {f g} (h : Av f) (c : ℝ)
    (e : ∀ z, f (shift (1 / 2) z) - f z - c = g z) : Av g :=
  (((h.comp (shift_rev (1 / 2))).sub h).sub (.const c)).congr e

private theorem av_r_square : Av (fun z => r z ^ 2) :=
  diff av_mix 0 fun z => by
    rw [shift_q, shift_r, sub_zero, add_mul, one_mul, add_sub_cancel_left]

private theorem av_q_aux : Av (fun z => 3 * q z ^ 2 + 3 * q z) :=
  diff av_cube 1 fun z => by
    rw [shift_q]; ring

private theorem av_q : Av q := by
  have h : Av (fun z => 6 * q z) := diff av_q_aux 6 fun z => by rw [shift_q]; ring
  exact h.scale (by norm_num : (6 : ℝ) ≠ 0) (fun _ => rfl)

private theorem av_q_square : Av (fun z => q z ^ 2) :=
  combine av_q_aux av_q (1 / 3) (-1) fun _ => by ring

/-! ### Generation -/

@[expose] public def mirror : P4 →L[ℝ] P4 :=
  swapL.prodMap swapL

public theorem mirror_apply (z : P4) : mirror z = (swap z.1, swap z.2) := rfl

public theorem mirror_invol : Function.Involutive mirror :=
  fun z => Prod.ext (swap_swap z.1) (swap_swap z.2)

public theorem mirror_preserves : Preserves (canon Q) (canon Q) mirror :=
  fun u v => by simp only [canon_apply, mirror_apply, inner_swap, swap_swap]

/- There are two parity blocks. -/

private def axis (odd : Bool) : Q :=
  !₂[1, side odd 1]

private def pr : Bool → (Q →L[ℝ] ℝ)
  | false => plus
  | true => delta

section
variable (o : Bool)

private theorem axis_proj (x : Q) :
    x + side o (swap x) = pr o x • axis o := by
  cases o
  · generalize hx : pr false x = t
    change x 0 + x 1 = t at hx
    refine ext₂ (hx.trans (mul_one _).symm)
      ((add_comm ..).trans (hx.trans (mul_one _).symm))
  · generalize hx : pr true x = t
    change x 0 - x 1 = t at hx
    rw [side_true, ← sub_eq_add_neg]
    refine ext₂ (hx.trans (mul_one _).symm) ?_
    change x 1 - x 0 = t * -1
    rw [mul_neg_one, ← hx, neg_sub]

private theorem inner_axis (x : Q) :
    inner ℝ (axis o) x = pr o x := by
  rw [innerQ]
  change 1 * x 0 + side o 1 * x 1 = _
  cases o <;> simp only [side_false, side_true, one_mul, neg_one_mul, ← sub_eq_add_neg] <;> rfl

private theorem pr_axis : pr o (axis o) = 2 := by
  cases o
  · exact one_add_one_eq_two
  · change (1 : ℝ) - (-1) = _
    rw [sub_neg_eq_add, one_add_one_eq_two]

private def fstForm : P4 →L[ℝ] ℝ :=
  (pr o).comp (ContinuousLinearMap.fst ..)

private def sndForm : P4 →L[ℝ] ℝ :=
  (pr o).comp (ContinuousLinearMap.snd ..)

private theorem fst_ne : fstForm o ≠ 0 := by
  intro he
  exact two_ne_zero ((pr_axis o).symm.trans (DFunLike.congr_fun he (axis o, 0)))

private theorem pairing :
    fstForm o ((canon Q).inverse (sndForm o)) = 2 := by
  have e : (canon Q).inverse (sndForm o) = (axis o, 0) :=
    (isSymp_canon Q).inverse_eq_iff.mpr <| ContinuousLinearMap.ext fun z => by
      rw [canon_apply]
      dsimp only
      rw [inner_zero_right, sub_zero, inner_axis]
      rfl
  rw [e]
  exact pr_axis o

private theorem fst_square : Av (fun z => fstForm o z ^ 2) := by
  cases o
  · exact av_q_square
  · exact av_r_square

private theorem snd_square : Av (fun z => sndForm o z ^ 2) :=
  (fst_square o).comp J_rev

private theorem spans (a : P4 →L[ℝ] ℝ)
    (ha : ∀ z, a (mirror z) = side o (a z)) :
    ∃ s t : ℝ, a = s • fstForm o + t • sndForm o := by
  refine ⟨a (axis o, 0) / 2, a (0, axis o) / 2, ContinuousLinearMap.ext fun z => ?_⟩
  have hx : a (side o (mirror z)) = a z := by
    cases o
    · exact ha z
    · rw [side_true, map_neg, ha, side_true, neg_neg]
  have e : z + side o (mirror z) =
      pr o z.1 • (axis o, (0 : Q)) + pr o z.2 • ((0 : Q), axis o) := by
    rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, Prod.mk_add_mk _ 0, add_zero, zero_add,
      ← axis_proj, ← axis_proj]
    cases o <;> rfl
  change a z = a (axis o, 0) / 2 * pr o z.1 + a (0, axis o) / 2 * pr o z.2
  vector [hx, congrArg a e]

private theorem av_square (a : P4 →L[ℝ] ℝ)
    (ha : ∀ z, a (mirror z) = side o (a z)) :
    Av (fun z => a z ^ 2) := by
  obtain ⟨s, t, rfl⟩ := spans o a ha
  have hf := fst_square o
  have hg := snd_square o
  have h := hf.mixed hg (by rw [dualPair_apply, pairing]; exact two_ne_zero)
  refine (((hf.const_mul (s ^ 2)).add (hg.const_mul (t ^ 2))).add
    (h.const_mul (2 * s * t))).congr fun z => ?_
  rw [Pi.add_apply, Pi.add_apply]
  vector

end

/-- Hamiltonian generation needed for mirror-equivariant patch approximation
(`Symp.EquivApprox`). -/
public theorem generates : Generates (canon Q) words mirror := by
  have hq : q ∈ evenDual mirror := mem_evenDual.mpr fun z => plus_swap z.1
  have hr : r ∈ oddDual mirror := mem_oddDual.mpr fun z => delta_swap z.1
  exact generates_of_quadratic (isSymp_canon Q) mirror_preserves mirror_invol
    (fun a ha => av_square false a (mem_evenDual.mp ha))
    (fun a ha => av_square true a (mem_oddDual.mp ha))
    ⟨q, hq, fst_ne false, av_q⟩
    ⟨q, hq, fst_ne false, av_cube⟩
    (fun _ => ⟨q, hq, fst_ne false, r, hr, fst_ne true, av_mix⟩)

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Synth
