module

public import OAI.NumberTheory.BSD.C14.Signed.Key
public import OAI.NumberTheory.BSD.C14.Signed.SubGate
public import OAI.NumberTheory.BSD.C14.Signed.Repair
public import OAI.NumberTheory.BSD.C14.Signed.Rounded
import OAI.NumberTheory.ShaFiniteness.Flags.Rare

/-!
# Hops on a word box

And the rounded readings giving the inputs for the collision argument.

These gate actions are controlled translations with a negligible wrap
probability in any of the coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Signed
open ShaFiniteness

variable {p : Param} {m : ℕ}

def dot (e : Fin p.d → ℤ) (r : Key p) : p.Γ := ∑ i, e i • r i

def increment (e : Fin p.d → ℤ) (b : Fin m) : p.Box :=
  fun i => ((b.val : ℤ) * e i) • 1

def hop (x : Reg p.Box) (z : Reg (Fin m)) (e : Fin p.d → ℤ) : Gate :=
  x.subGate (fun w => increment e (z w))

variable {x : Reg p.Box} {z : Reg (Fin m)}

lemma hop_on (x : Reg p.Box) (z : Reg (Fin m)) (e) :
    (hop x z e).On (x.bits ∪ z.bits : Finset ℕ) :=
  Reg.subGate_on (fun _ hi => Finset.mem_union_left _ hi)
    (fun _ _ h => congrArg _ (z.dep (fun _ hi => h _ (Finset.mem_union_right _ hi))))

lemma hop_rename (d : Disjoint x.bits z.bits) (f : ℕ ↪ ℕ) (e) :
    Gate.rename f (hop x z e) = hop (x.rename f) (z.rename f) e :=
  ((Reg.control_reg d).map (increment e)).rename_subGate f

lemma hop_x (d : Disjoint x.bits z.bits) (e) (w) :
    x ((hop x z e)⁻¹ w) = x w + increment e (z w) :=
  ((Reg.control_reg d).map (increment e)).apply_subGate_inv w

lemma hop_z (d : Disjoint x.bits z.bits) (e) (w) :
    z ((hop x z e)⁻¹ w) = z w :=
  (Reg.control_reg d).dep (fun _ hi => x.subGate_inv_out _ _ hi)

lemma hop_add (d : Disjoint x.bits z.bits) (a b) :
    hop x z (a + b) = hop x z a * hop x z b := by
  unfold hop
  rw [← ((Reg.control_reg d).map (increment a)).subGate_add
    ((Reg.control_reg d).map (increment b))]
  congr 1
  funext w i
  simp only [Pi.add_apply, increment, mul_add, add_smul]

lemma hop_zero (x : Reg p.Box) (z : Reg (Fin m)) :
    hop x z 0 = 1 := by
  rw [hop, show (fun w => increment (p := p) 0 (z w)) = 0 by
    ext; simp [increment], Reg.subGate_zero]

def hops (d : Disjoint x.bits z.bits) : Multiplicative (Fin p.d → ℤ) →* Gate where
  toFun e := hop x z e.toAdd
  map_one' := hop_zero x z
  map_mul' a b := hop_add d a.toAdd b.toAdd

lemma hop_zsmul (d : Disjoint x.bits z.bits) (a : Fin p.d → ℤ) (k : ℤ) :
    hop x z (k • a) = hop x z a ^ k :=
  map_zpow (hops d) (Multiplicative.ofAdd a) k

private lemma axis (x : Reg p.Box) (i : Fin p.d) :
    Balanced (fun w => x w i) where
  finite := inferInstance
  isLocal := ⟨_, fun _ _ h => congrFun (x.dep h) i⟩
  prob_eq a := (x.balanced.prob_eq_frac (fun y => y i = a)).trans
    (uniform_add (fun y : p.Box => y i) (fun _ _ => rfl)
      (fun b => ⟨fun _ => b, rfl⟩) a)

private lemma low_prob (x : Reg p.Box) :
    prob (fun w => ∃ i, (x w i).val < p.r) ≤ p.P ^ (-59000 : ℝ) := by
  let b : Fin p.W := ⟨p.r, by money⟩
  refine (prob_exists_le _).trans ?_
  calc
    _ = ∑ _i : Fin p.d, (p.r : ℝ) / p.W := by
      apply Finset.sum_congr rfl
      intro i _
      refine ((axis x i).prob_eq_frac (fun a => a < b)).trans ?_
      have h : Finset.univ.filter (fun a => a < b) = Finset.Iio b := by ext; simp
      rw [frac_card, h, Fin.card_Iio, Fintype.card_fin]
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      money

open scoped Fin.CommRing in
private lemma nowrap {r n : ℕ} [NeZero n] {x y : Fin n} {t : ℤ}
    (a : r ≤ x.val) (b : r ≤ y.val) (ht : |t| ≤ r) (e : y = x + t • 1) :
    (y : ℤ) = x + t := by
  let z := (x : ℤ) + t
  rw [abs_le] at ht
  have lo : 0 ≤ z := by dsimp [z]; omega
  have hi : z < (n : ℤ) + r := by dsimp [z]; omega
  have yz : y = z := by
    rw [e, zsmul_eq_mul, mul_one]
    dsimp [z]
    rw [Int.cast_add, Int.cast_natCast]
    simp
  have eq : y.val = (z % n).toNat := by rw [yz, Fin.val_intCast]
  change (y.val : ℤ) = z
  by_cases h : z < (n : ℤ)
  · rw [eq, Int.emod_eq_of_lt lo h, Int.toNat_of_nonneg lo]
  rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at eq
  omega

lemma hop_error (d : Disjoint x.bits z.bits) (hm : (m : ℝ) ≤ p.L)
    {e : Fin p.d → ℤ} (he : ∀ i, |(e i : ℝ)| ≤ p.L) (r : Key p) :
    prob (fun w => horiz r (x ((hop x z e)⁻¹ w)) ≠
      horiz r (x w) + ((z w).val : ℤ) • dot e r) ≤ p.P ^ (-58000 : ℝ) := by
  let g := (hop x z e)⁻¹
  let low w := ∃ i, (x w i).val < p.r
  refine le_trans (b := prob (fun w => low w ∨ low (g w))) (prob_mono ?_) ?_
  · intro w
    contrapose!
    rintro ⟨a, b⟩
    dsimp [low] at a b
    push Not at a b
    have hw := hop_x d e w
    rw [horiz, horiz, dot, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_smul, ← add_smul]
    congr 1
    exact nowrap (a i) (b i) (by
      have zl : ((z w).val : ℝ) < p.L := lt_of_lt_of_le (by exact_mod_cast (z w).isLt) hm
      have : |((z w).val : ℝ) * (e i : ℝ)| ≤ (p.r : ℝ) := by
        rw [abs_mul, Nat.abs_cast]
        specialize he i
        money
      exact_mod_cast this) (congrFun hw i)
  · refine (prob_or_le _ _).trans ?_
    rw [prob_gate]
    exact (add_le_add (low_prob x) (low_prob x)).trans (by money)

/-! ## Hit and bounce -/

open HeckeWeil.AR
universe u
variable {σ : Type u} {B : Bank σ} (M : Gauge B)

/-- Active sector input: rounded flag reading the dot product, after repair.
Bad keys are assigned zero. -/
def hit (x : Reg p.Box) (r : Key p) : B.X := by
  classical
  exact if GoodKey r then Gauge.round p (M.read (fun w => repaired r (x w))) else 0

/-- Auxiliary flag for bouncing between hops sharing the box. -/
def bounce (p : Param) (z : Reg (Fin m)) : B.X := Gauge.round p (M.read z)

lemma repaired_balanced (r : Key p) (x : Reg p.Box) :
    Balanced (fun w => repaired r (x w)) where
  finite := inferInstance
  isLocal := ⟨_, fun _ _ h => congrArg (repaired r) (x.dep h)⟩
  prob_eq a :=
    (x.balanced.prob_eq_frac (fun v => repaired r v = a)).trans (repaired_uniform r a)

lemma len_hit (x : Reg p.Box) (r : Key p) : len (hit M x r) = 0 := by
  unfold hit
  split <;> simp

lemma len_bounce (p : Param) (z : Reg (Fin m)) : len (bounce M p z) = 0 :=
  Gauge.len_round ..

lemma cap_hit (x : Reg p.Box) (r : Key p) :
    InCap (-(p.L ^ 2)) (p.L ^ 2) (hit M x r) := by
  unfold hit
  split
  · exact Gauge.cap_round ..
  rw [← anchor_zero]
  exact ⟨anchor_mono (neg_nonpos.mpr (sq_nonneg _)), anchor_mono (sq_nonneg _)⟩

lemma cap_bounce (p : Param) (z : Reg (Fin m)) :
    InCap (-(p.L ^ 2)) (p.L ^ 2) (bounce M p z) :=
  Gauge.cap_round ..

lemma split_hit (x : Reg p.Box) (r : Key p) :
    B.Split (bits x.bits) (hit M x r) := by
  unfold hit
  split
  · exact M.round_read_split _ (repaired_balanced r x)
      (fun _ _ h => congrArg _ (x.dep h))
  · exact B.split_zero _

lemma split_bounce (p : Param) (z : Reg (Fin m)) :
    B.Split (bits z.bits) (bounce M p z) :=
  M.round_read_split _ z.balanced z.dep

lemma hit_twins (x : Reg p.Box) {r s : Key p} (h : Twins r s) :
    hit M x r = hit M x s := by
  unfold hit
  by_cases hr : GoodKey r
  · rw [ite_eq_left hr, ite_eq_left ((goodKey_twins h).mp hr)]
    obtain ⟨e, he⟩ := repaired_twins h
    rw [← he]
    exact congrArg _ (M.read_equiv (repaired_balanced r x) e).symm
  · rw [ite_eq_right hr, ite_eq_right (fun c => hr ((goodKey_twins h).mpr c))]

lemma act_hit {x' : Reg p.Box} (r : Key p) {g : Gate} (h : ∀ w, x' (g w) = x w) :
    B.act g (hit M x r) = hit M x' r := by
  unfold hit
  split
  · rw [Gauge.act_round,
      M.bank_act_read g (repaired_balanced r x) (repaired_balanced r x') (by simp [h])]
  · exact B.act_zero _

lemma act_bounce (p : Param) {z' : Reg (Fin m)} {g : Gate} (h : ∀ w, z' (g w) = z w) :
    B.act g (bounce M p z) = bounce M p z' := by
  rw [bounce, bounce, Gauge.act_round,
    M.bank_act_read g z.balanced z'.balanced (by simp [h])]

lemma move_hit (x : Reg p.Box) (r : Key p) (e : Rename σ) :
    B.move e (hit M x r) = hit M (x.rename e.bit.toEmbedding) r := by
  unfold hit
  split
  · rw [Gauge.move_round, M.move_read (repaired_balanced r x)]
    rfl
  · exact B.move_zero _

lemma move_bounce (p : Param) (z : Reg (Fin m)) (e : Rename σ) :
    B.move e (bounce M p z) = bounce M p (z.rename e.bit.toEmbedding) := by
  rw [bounce, Gauge.move_round, M.move_read z.balanced]
  rfl

lemma dist_hit {r : Key p} (h : GoodKey r) (x : Reg p.Box) :
    dist (hit M x r) (M.read (fun w => repaired r (x w))) ≤ p.P ^ (-100000 : ℝ) := by
  rw [hit, ite_eq_left h]
  exact M.dist_round_read _ (repaired_balanced r x) (show p.g ≤ _ by money)

lemma log_bound (hm : (m : ℝ) ≤ p.L) (z : Reg (Fin m)) :
    Real.log m ≤ p.L := by
  have hn := (z (fun _ => false)).isLt
  exact (Real.log_le_self (by positivity)).trans hm

lemma dist_bounce (hm : (m : ℝ) ≤ p.L) (z : Reg (Fin m)) :
    dist (bounce M p z) (M.read z) ≤ p.P ^ (-100000 : ℝ) :=
  M.dist_round_read _ z.balanced (by
    rw [Nat.card_fin]
    exact (log_bound hm z).trans (by money))

lemma size_bounce (hm : (m : ℝ) ≤ p.L) (lo : 8 ≤ m) (z : Reg (Fin m)) :
    1 ≤ size (bounce M p z) := by
  have h : 1.2 ≤ size (M.read z) := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [← size, M.size_read_sq z.balanced, B.rate_eq, one_mul, Nat.card_fin]
    have log2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    apply le_trans _ (Real.log_le_log (by norm_num : (0 : ℝ) < 8) (by exact_mod_cast lo))
    rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    push_cast
    linarith
  have d : dist (bounce M p z) (M.read z) ≤ 0.1 :=
    (dist_bounce M hm z).trans (by money)
  rw [dist_comm] at d
  unfold size at *
  linarith [dist_triangle (M.read z) (bounce M p z) 0]

lemma hop_repaired (d : Disjoint x.bits z.bits) (hm : (m : ℝ) ≤ p.L)
    {e : Fin p.d → ℤ} (he : ∀ i, |(e i : ℝ)| ≤ p.L) {r : Key p} (h : GoodKey r) :
    prob (fun w => repaired r (x ((hop x z e)⁻¹ w)) ≠
      repaired r (x w) + ((z w).val : ℤ) • dot e r) ≤ p.P ^ (-57000 : ℝ) := by
  let g := (hop x z e)⁻¹
  let wrap w := horiz r (x (g w)) ≠ horiz r (x w) + ((z w).val : ℤ) • dot e r
  let err w := horiz r (x w) ≠ repaired r (x w)
  have l : prob err ≤ p.P ^ (-100000 : ℝ) :=
    (x.balanced.prob_eq_frac (fun v => horiz r v ≠ repaired r v)).le.trans (repaired_error h)
  refine le_trans (prob_mono (q := fun w => wrap w ∨ err w ∨ err (g w)) ?_) ?_
  · intro w; unfold wrap err
    contrapose!
    rintro ⟨a, b, c⟩
    rw [← b, ← c]
    exact a
  · refine (prob_or_le _ _).trans ((add_le_add (hop_error d hm he r)
      ((prob_or_le _ _).trans (add_le_add l ((prob_gate err g).le.trans l)))).trans ?_)
    money

lemma shifted_sum (d : Disjoint x.bits z.bits) (r : Key p)
    (f : Fin m → p.Γ) :
    Balanced (fun w => repaired r (x w) + f (z w)) ∧
    cadd (M.read (fun w => repaired r (x w) + f (z w))) (M.read z) =
      cadd (M.read (fun w => repaired r (x w))) (M.read z) := by
  let e : Equiv.Perm (p.Γ × Fin m) :=
    { toFun := fun a => (a.1 + f a.2, a.2)
      invFun := fun b => (b.1 - f b.2, b.2)
      left_inv := by intro; simp
      right_inv := by intro; simp }
  have h := (repaired_balanced r x).prod z.balanced
    (fun _ _ a => congrArg _ (x.dep a)) z.dep (Finset.disjoint_coe.mpr d)
  have k : Balanced (fun w => (repaired r (x w) + f (z w), z w)) := h.equiv e
  refine ⟨k.fst, ?_⟩
  rw [← M.read_prod k, ← M.read_prod h]
  exact M.read_equiv h e

lemma dist_shift (d : Disjoint x.bits z.bits) (hm : (m : ℝ) ≤ p.L)
    {e : Fin p.d → ℤ} (he : ∀ i, |(e i : ℝ)| ≤ p.L) {r : Key p} (h : GoodKey r) :
    dist (B.act (hop x z e) (hit M x r))
      (M.read (fun w => repaired r (x w) + ((z w).val : ℤ) • dot e r))
        ≤ p.P ^ (-13000 : ℝ) := by
  have a := M.tensor.dist_read_le ((repaired_balanced r x).gate _)
    (shifted_sum M d r (fun b => (b.val : ℤ) • dot e r)).1 (hop_repaired d hm he h)
  rw [← M.act_read_comp (repaired_balanced r x), B.rate_eq, ← Param.g] at a
  refine le_trans (dist_triangle ..)
    ((add_le_add ((B.dist_act _ _ _).le.trans (dist_hit M h x)) a).trans ?_)
  money

lemma root_error (d : Disjoint x.bits z.bits) (hm : (m : ℝ) ≤ p.L)
    {e : Fin p.d → ℤ} (he : ∀ i, |(e i : ℝ)| ≤ p.L) (r : Key p) :
    dist (B.act (hop x z e) (cadd (hit M x r) (bounce M p z)))
      (cadd (hit M x r) (bounce M p z)) ≤ p.P ^ (-12000 : ℝ) := by
  have hz : ∀ w, z ((hop x z e) w) = z w :=
    fun w => (by simpa using (hop_z d e ((hop x z e) w)).symm)
  rw [B.act_cadd, act_bounce M p hz]
  by_cases h : GoodKey r
  · have sum := (shifted_sum M d r (fun b => (b.val : ℤ) • dot e r)).2
    have a := (dist_cadd_le ..).trans (add_le_add (dist_shift M d hm he h) (dist_bounce M hm z))
    rw [sum] at a
    have b := (dist_cadd_le ..).trans (add_le_add (dist_hit M h x) (dist_bounce M hm z))
    exact (dist_triangle_right ..).trans ((add_le_add a b).trans (by money))
  · rw [hit, ite_eq_right h, B.act_zero, dist_self]
    exact Real.rpow_nonneg p.P_pos.le _

lemma diameter_error (d : Disjoint x.bits z.bits) (hm : (m : ℝ) ≤ p.L)
    {e f : Fin p.d → ℤ} (he : ∀ i, |(e i : ℝ)| ≤ p.L)
    (hf : ∀ i, |(f i : ℝ)| ≤ p.L) (r : Key p) (eq : dot e r = dot f r) :
    dist (B.act (hop x z e) (hit M x r))
      (B.act (hop x z f) (hit M x r)) ≤ p.P ^ (-12000 : ℝ) := by
  by_cases h : GoodKey r
  · have a := dist_shift M d hm he h
    rw [eq] at a
    exact (dist_triangle_right ..).trans
      ((add_le_add a (dist_shift M d hm hf h)).trans (by money))
  · rw [hit, ite_eq_right h, B.act_zero, B.act_zero, dist_self]
    exact Real.rpow_nonneg p.P_pos.le _

/-! ## Vertex actions, multiples, and changing registers -/

lemma size_bounce_eq (p : Param) (z b : Reg (Fin m)) :
    size (bounce M p z) = size (bounce M p b) := by
  obtain ⟨g, hg⟩ := z.balanced.exists_gate b.balanced
  rw [← act_bounce M p hg, B.size_act]

def vertex (i : Fin p.d → Bool) (t : Fin p.d) : ℤ :=
  if i t then 1 else 0

lemma vertex_le (i : Fin p.d → Bool) (t) :
    |(vertex i t : ℝ)| ≤ p.L := by
  unfold vertex
  split <;> norm_num <;> money

lemma vertex_edge {i j : Fin p.d → Bool} (h : i ≠ j) :
    IsEdge (vertex i - vertex j) := by
  refine ⟨fun t => ?_, fun h0 => h ?_⟩
  · rw [Pi.sub_apply, vertex, vertex]
    split <;> split <;> decide
  · funext t
    have ht := congrFun (sub_eq_zero.mp h0) t
    unfold vertex at ht
    cases a : i t <;> cases b : j t <;> simp [a, b] at *

lemma mul_edge_le {e : Fin p.d → ℤ} (he : IsEdge e) {k : ℤ}
    (hk : |(k : ℝ)| ≤ p.L) (i : Fin p.d) :
    |((k • e) i : ℝ)| ≤ p.L := by
  rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by exact_mod_cast he.1 i)).trans hk

lemma hop_mul_error (d : Disjoint x.bits z.bits) (hm : (m : ℝ) ≤ p.L)
    {e : Fin p.d → ℤ} (he : IsEdge e) {k : ℤ} (hk : |(k : ℝ)| ≤ p.L)
    (r : Key p) :
    prob (fun w => horiz r (x ((hop x z (k • e))⁻¹ w)) ≠
      horiz r (x w) + (k * (z w).val) • dot e r) ≤ p.P ^ (-58000 : ℝ) := by
  have eq : dot (k • e) r = k • dot e r := by
    simp [dot, Finset.smul_sum, mul_smul]
  simpa only [eq, ← mul_smul, mul_comm _ k] using hop_error d hm (mul_edge_le he hk) r

lemma dist_act_pow (g : Gate) (y : B.X) (n : ℕ) :
    dist (B.act (g ^ n) y) y ≤ n * dist (B.act g y) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', B.act_mul, Nat.cast_succ, add_mul, one_mul]
    exact (dist_triangle _ (B.act g y) _).trans (by rw [B.dist_act]; gcongr)

lemma dist_act_zpow (g : Gate) (y : B.X) (k : ℤ) :
    dist (B.act (g ^ k) y) y ≤ |(k : ℝ)| * dist (B.act g y) y := by
  cases k with
  | ofNat n => simpa using dist_act_pow g y n
  | negSucc n =>
    rw [zpow_negSucc, ← B.dist_act (g ^ (n+1)), B.act_act_inv, dist_comm]
    rw [show (Int.negSucc n : ℝ) = - (n.succ : ℝ) by exact_mod_cast rfl]
    rw [abs_neg, Nat.abs_cast]
    exact dist_act_pow ..

lemma dist_act_change {b : Reg (Fin m)}
    (dxz : Disjoint x.bits z.bits) (dxb : Disjoint x.bits b.bits)
    {y : B.X} {S} (hy : B.On S y)
    (dz : Disjoint S (bits z.bits)) (db : Disjoint S (bits b.bits)) (e) :
    dist (B.act (hop x b e) y) y = dist (B.act (hop x z e) y) y := by
  let w := z.bits ∪ b.bits
  obtain ⟨g, hg, he⟩ := z.balanced.exists_gate_on (I := w) b.balanced
    (z.dep.mono Finset.subset_union_left) (b.dep.mono Finset.subset_union_right)
  have gs : B.act g y = y := hy.act_fix hg (by
    rw [bits_union, Finset.disjoint_union_left]
    exact ⟨dz.symm, db.symm⟩)
  have gx : g.On (x.bits : Set ℕ)ᶜ := hg.mono <| by
    intro i hi hi'
    rcases Finset.mem_union.mp hi with h | h
    · exact Finset.disjoint_left.mp dxz hi' h
    · exact Finset.disjoint_left.mp dxb hi' h
  have eq : hop x z e * g = g * hop x b e := by
    rw [hop, hop, ((Reg.control_reg dxz).map (increment e)).subGate_mul gx]
    simp [Function.comp_def, he]
  rw [← B.dist_act g, ← B.act_mul, ← eq, B.act_mul, gs]

lemma dist_act_edge {b : Reg (Fin m)}
    (dxz : Disjoint x.bits z.bits) (dxb : Disjoint x.bits b.bits)
    {y : B.X} {S} (hy : B.On S y)
    (dz : Disjoint S (bits z.bits)) (db : Disjoint S (bits b.bits))
    {a a' : Fin p.d → ℤ}
    (col : dist (B.act (hop x z a) y) (B.act (hop x z a') y) ≤ 1 / p.P ^ 4)
    {s : ℝ} (s0 : 0 ≤ s) (hs : s ≤ p.P ^ 2)
    {k : ℤ} (hk : |(k : ℝ)| ≤ p.L) :
    dist (B.act (hop x b (k • (a - a'))) (dil s y)) (dil s y)
      ≤ p.P ^ (-1 : ℝ) := by
  have h : dist (B.act (hop x z (a - a')) y) y ≤ 1 / p.P ^ 4 := by
    rw [← B.dist_act (hop x z a'), ← B.act_mul, ← hop_add dxz, add_sub_cancel]
    exact col
  rw [B.act_dil, dist_dil s0, dist_act_change dxz dxb hy dz db, hop_zsmul dxz]
  refine le_trans (b := p.P^2 * (p.L * (1 / p.P ^ 4))) ?_ (by money)
  exact mul_le_mul hs ((dist_act_zpow ..).trans
    (mul_le_mul hk h dist_nonneg p.L_pos.le)) dist_nonneg (sq_nonneg _)

lemma reg_Γ_exists (p : Param) (s : Finset ℕ) :
    ∃ x : Reg p.Γ, Disjoint x.bits s :=
  Reg.exists_disjoint (n := _ * 2) (by rw [p.card_Γ, p.D_dyadic, ← pow_mul]) s

lemma reg_box_exists (p : Param) (s : Finset ℕ) :
    ∃ x : Reg p.Box, Disjoint x.bits s :=
  Reg.exists_disjoint (n := _ * _) (by
    rw [Param.Box, Nat.card_fun, Nat.card_fin, p.W_eq, p.r_eq, ← pow_mul, ← pow_mul]) s

end OAI.NumberTheory.BSD.C14.Signed
