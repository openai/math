module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Maps

/-!
# Exponential growth estimates

The class of growth bounded above by a fixed exponential rate integrates
tape scale, moduli, and amplification of operators; logarithmic and
operator bounds in this file don't need positivity of matrix sizes.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Tape

open Filter Topology Real OAI.NumberTheory.HeckeWeil NumberField
open scoped Classical

/-- Eventual growth at most exponential at rate `a`. -/
def Growth (f : ℕ → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in limFilter, f i ≤ exp (n i * (a + ε))

namespace Growth

variable {f g : ℕ → ℝ} {a b : ℝ}

lemma mono (h : Growth f a) (hab : a ≤ b) : Growth f b := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  refine hi.trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)

lemma of_le (h : Growth g a) (hfg : ∀ᶠ i in limFilter, f i ≤ g i) :
    Growth f a := by
  intro ε hε
  filter_upwards [hfg, h ε hε] with i hi gi
  exact hi.trans gi

lemma of_log (h : Tendsto (fun i => log (f i) / n i) limFilter (𝓝 a)) : Growth f a := by
  intro ε hε
  filter_upwards [h.eventually (ge_mem_nhds (lt_add_of_pos_right a hε))] with i hi
  obtain hf | hf := le_or_gt (f i) 0
  · exact hf.trans (exp_pos _).le
  rw [← log_le_iff_le_exp hf, mul_comm, ← div_le_iff₀ (n_pos_real i)]
  exact hi

lemma const (c : ℝ) : Growth (fun _ => c) 0 := of_log (tendsto_const_div_n _)

lemma exp_n (a : ℝ) : Growth (fun i => exp (n i * a)) a := by
  intro ε hε
  exact Eventually.of_forall fun _ =>
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (by positivity))

lemma mul (hf : Growth f a) (hg : Growth g b) (hg0 : ∀ i, 0 ≤ g i) :
    Growth (fun i => f i * g i) (a + b) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hg _ (half_pos hε)] with i hi gi
  rw [show a+b+ε = (a+ε/2)+(b+ε/2) by ring, mul_add, exp_add]
  exact mul_le_mul hi gi (hg0 i) (exp_pos _).le

lemma mul_const (hf : Growth f a) {c : ℝ} (hc : 0 ≤ c) : Growth (fun i => f i * c) a := by
  simpa only [add_zero] using hf.mul (const c) (fun _ => hc)

lemma const_mul (hf : Growth f a) {c : ℝ} (hc : 0 ≤ c) : Growth (fun i => c * f i) a := by
  simpa only [mul_comm c] using hf.mul_const hc

lemma max (hf : Growth f a) (hg : Growth g a) : Growth (fun i => max (f i) (g i)) a := by
  intro ε hε
  filter_upwards [hf _ hε, hg _ hε] with i hi gi
  exact max_le hi gi

lemma add (hf : Growth f a) (hg : Growth g a) : Growth (fun i => f i + g i) a :=
  ((hf.max hg).const_mul (show (0 : ℝ) ≤ 2 by norm_num)).of_le <|
    Eventually.of_forall fun _ => by rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..)

end Growth

variable {M : WeightPlan}

lemma Modulus.growth (N : Modulus) : Growth (fun i => N.val i) N.width :=
  Growth.of_log N.tendsto_width

lemma Modulus.growth_inv (N : Modulus) : Growth (fun i => (N.val i : ℝ)⁻¹) (-N.width) := by
  apply Growth.of_log
  simp only [log_inv, neg_div]
  exact N.tendsto_width.neg

lemma WeightPlan.growth (M : WeightPlan) : Growth (fun i => M.val i) 0 :=
  Growth.of_log M.subexp

lemma Dim.growth (d : Dim M) : Growth (fun i => Fintype.card (d.idx i)) 0 := by
  obtain ⟨C, h⟩ := d.bd
  refine (M.growth.const_mul (le_max_left 0 C)).of_le ?_
  filter_upwards [h] with i hi
  rw [← div_le_iff₀ (M.pos_real i)]
  exact hi.trans (le_max_right ..)

variable {F : Type} [Field F] [NumberField F] {d : Dim M} {i : ℕ}

lemma norm_arch_le_mag (x : Vec F d i) (j) (σ : F →+* ℂ) : ‖σ (x j)‖ ≤ mag x :=
  (mag_le (mag_nonneg x)).mp le_rfl j σ

lemma tile_le_mag (x : Vec F d i) (j) : ‖Tile.arch F (x j)‖ ≤ mag x :=
  norm_le_pi_norm (fun j => Tile.arch F (x j)) j

lemma mag_zero : mag (0 : Vec F d i) = 0 := by
  refine le_antisymm ((mag_le le_rfl).mpr ?_) (mag_nonneg _)
  simp

lemma mag_neg (x : Vec F d i) : mag (-x) = mag x := by
  unfold mag
  simp only [Pi.neg_apply, map_neg]
  exact norm_neg (fun j => Tile.arch F (x j))

lemma mag_add_le (x y : Vec F d i) : mag (x + y) ≤ mag x + mag y := by
  unfold mag
  simp only [Pi.add_apply, map_add]
  exact norm_add_le _ _

lemma mag_sub_le (x y : Vec F d i) : mag (x - y) ≤ mag x + mag y := by
  rw [sub_eq_add_neg]
  simpa only [mag_neg] using mag_add_le x (-y)

lemma mag_nsmul (x : Vec F d i) (k : ℕ) : mag (k • x) = k * mag x := by
  unfold mag
  simp only [Pi.smul_apply, map_nsmul]
  change ‖k • (fun j => Tile.arch F (x j))‖ = _
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]

lemma mag_single_le (j : d.idx i) : mag (Pi.single j 1 : Vec F d i) ≤ 1 := by
  apply (mag_le zero_le_one).mpr
  intro k σ
  obtain rfl | h := eq_or_ne k j <;> simp [*]

lemma coord_le_mag (x : Vec F d i) (j k) :
    |(Tile.coord F (x j) k : ℝ)| ≤ Tile.cd F * mag x :=
  (Tile.coord_le _ _).trans (mul_le_mul_of_nonneg_left (tile_le_mag _ _) (Tile.cd_pos F).le)

lemma mag_le_coord {x : Vec F d i} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j k, |(Tile.coord F (x j) k : ℝ)| ≤ a) : mag x ≤ Tile.cd F * a :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (Tile.cd_pos F).le ha)).mpr
    fun j => Tile.arch_le_coord _ ha (h j)

lemma mag_read {N : Modulus} (x : Cell F d N i) :
    mag (read x) ≤ Tile.cd F * N.val i :=
  mag_le_coord (by positivity) fun _ _ =>
    (Tile.coord_read_le _ _).trans (half_le_self (by positivity))

lemma read_encode_of_mag {N : Modulus} (x : Vec F d i)
    (h : Tile.cd F * mag x < N.val i / 2) :
    read (encode F d N i x) = x :=
  funext fun _ => Tile.read_code _ fun _ => (coord_le_mag _ _ _).trans_lt h


variable {K : Type} [Field K] [NumberField K] {e : Dim M}
variable {G : Type} [Field G] [NumberField G] {r : Dim M}
variable {a b : ℝ}

namespace Op

variable {A A' : Op F d K e}

lemma Bound.mono (h : A.Bound a) (hab : a ≤ b) : A.Bound b := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  intro x
  refine (hi x).trans (mul_le_mul_of_nonneg_right ?_ (mag_nonneg _))
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))

lemma Bound.of_growth {C : ℕ → ℝ} (h : Growth C a)
    (hA : ∀ᶠ i in limFilter, ∀ x, mag (A i x) ≤ C i * mag x) : A.Bound a := by
  intro ε hε
  filter_upwards [hA, h ε hε] with i hAi hi
  exact fun x => (hAi x).trans (mul_le_mul_of_nonneg_right hi (mag_nonneg _))

lemma id_bound : (Op.id F d).Bound 0 :=
  Bound.of_growth (Growth.const 1) <| Eventually.of_forall fun _ _ => by rw [one_mul]; exact le_rfl

lemma scalar_bound {k : ℕ → ℕ} (h : Growth (fun i => k i) a) : (Op.scalar F d k).Bound a :=
  Bound.of_growth h (Eventually.of_forall fun _ _ => (mag_nsmul _ _).le)

lemma Bound.add (h : A.Bound a) (h' : A'.Bound a) : Op.Bound (A + A') a := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε),
    Growth.const 2 _ (half_pos hε)] with i hi hi' hc
  intro x
  exact (mag_add_le _ _).trans <| (add_le_add (hi x) (hi' x)).trans (by
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right hc (mul_nonneg (exp_pos _).le (mag_nonneg _))).trans ?_
    rw [← mul_assoc, ← exp_add, ← mul_add, show 0 + ε/2 + (a + ε/2) = a + ε by ring])

lemma zero_bound : Op.Bound (0 : Op F d K e) a := by
  intro ε hε
  exact Eventually.of_forall fun _ _ =>
    mag_zero.le.trans (mul_nonneg (exp_pos _).le (mag_nonneg _))

lemma Bound.neg (h : A.Bound a) : Op.Bound (-A) a := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  exact fun x => (mag_neg _).le.trans (hi x)

lemma Bound.comp {B : Op K e G r} (hB : B.Bound b) (hA : A.Bound a) :
    (B.comp A).Bound (b+a) := by
  intro ε hε
  filter_upwards [hB _ (half_pos hε), hA _ (half_pos hε)] with i hi hi'
  intro x
  refine (hi (A i x)).trans ((mul_le_mul_of_nonneg_left (hi' x) (exp_pos _).le).trans ?_)
  rw [← mul_assoc, ← exp_add, ← mul_add, show b+ε/2+(a+ε/2) = b+a+ε by ring]

end Op

lemma Op.Bound.exists_growth {A : Op F d K e} (h : A.Bound a) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ Growth C a ∧
      ∀ᶠ i in limFilter, ∀ x, mag (A i x) ≤ C i * mag x := by
  let S i := {c : ℝ | 0 ≤ c ∧ ∀ x, mag (A i x) ≤ c * mag x}
  let C i := max 0 (sInf (S i))
  have hb i : BddBelow (S i) := ⟨0, fun _ h => h.1⟩
  refine ⟨C, fun _ => le_max_left .., ?_, ?_⟩
  · intro ε hε
    filter_upwards [h ε hε] with i hi
    have hm : exp (n i * (a + ε)) ∈ S i := ⟨(exp_pos _).le, hi⟩
    exact max_le hm.1 (csInf_le (hb i) hm)
  · filter_upwards [h 1 zero_lt_one] with i hi
    intro x
    rcases (mag_nonneg x).eq_or_lt with hm | hm
    · simpa only [← hm, mul_zero] using hi x
    rw [← div_le_iff₀ hm]
    have hne : (S i).Nonempty := ⟨_, (exp_pos _).le, hi⟩
    exact le_trans (le_csInf hne (fun c hc => (div_le_iff₀ hm).mpr (hc.2 x))) (le_max_right ..)

namespace Mat

variable {A A' : Mat F d e}

lemma Bound.op (h : A.Bound a) : (Op.ofMatrix A).Bound a := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), d.growth _ (half_pos hε)] with i hi hd
  intro x
  apply (mag_le (mul_nonneg (exp_pos _).le (mag_nonneg _))).mpr
  intro j σ
  change ‖σ ↑(∑ k, A i j k * x k)‖ ≤ _
  push_cast
  rw [map_sum]
  refine (norm_sum_le ..).trans ?_
  have hk (k) : ‖σ (↑(A i j k) * ↑(x k))‖ ≤ exp (n i * (a + ε/2)) * mag x := by
    rw [map_mul, norm_mul]
    exact mul_le_mul (hi _ _ _) (norm_arch_le_mag ..) (norm_nonneg _) (exp_pos _).le
  refine (Finset.sum_le_sum (fun k _ => hk k)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hd (mul_nonneg (exp_pos _).le (mag_nonneg _))).trans ?_
  rw [← mul_assoc, ← exp_add, ← mul_add, show 0 + ε/2 + (a + ε/2) = a + ε by ring]

lemma bound_of_op (h : (Op.ofMatrix A).Bound a) : A.Bound a := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  intro σ j k
  refine le_trans ?_ ((hi (Pi.single k 1)).trans
    (mul_le_of_le_one_right (exp_pos _).le (mag_single_le _)))
  have h1 := norm_arch_le_mag ((A i).mulVec (Pi.single k 1)) j σ
  change _ ≤ mag ((A i).mulVec _)
  simpa using h1

lemma Bound.mono (h : A.Bound a) (hab : a ≤ b) : A.Bound b :=
  bound_of_op (h.op.mono hab)

omit [NumberField F] in
lemma ofMatrix_mul (B : Mat F e r) (A : Mat F d e) :
    Op.ofMatrix (fun i => B i * A i) = (Op.ofMatrix B).comp (Op.ofMatrix A) := by
  funext i
  apply AddMonoidHom.ext
  intro x
  exact (Matrix.mulVec_mulVec ..).symm

lemma Bound.mul {B : Mat F e r} (hB : B.Bound b) (hA : A.Bound a) :
    Mat.Bound (fun i => B i * A i) (b+a) :=
  bound_of_op (by rw [ofMatrix_mul]; exact hB.op.comp hA.op)

omit [NumberField F] in
lemma ofMatrix_add (A A' : Mat F d e) :
    Op.ofMatrix (A+A') = Op.ofMatrix A + Op.ofMatrix A' := by
  funext i
  apply AddMonoidHom.ext
  intro x
  exact Matrix.add_mulVec _ _ _

lemma Bound.add (h : A.Bound a) (h' : A'.Bound a) : Mat.Bound (A+A') a :=
  bound_of_op (by rw [ofMatrix_add]; exact h.op.add h'.op)

lemma Bound.neg (h : A.Bound a) : Mat.Bound (-A) a := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  intro σ j k
  simpa using hi σ j k

omit [NumberField F] in
lemma Bound.transpose (h : A.Bound a) : Mat.Bound (fun i => (A i).transpose) a := by
  intro ε hε
  filter_upwards [h ε hε] with i hi
  exact fun σ j k => hi σ k j

omit [NumberField F] in
lemma bound_of_le_const (C : ℝ)
    (h : ∀ᶠ i in limFilter, ∀ (σ : F →+* ℂ) j k, ‖σ (A i j k)‖ ≤ C) : A.Bound 0 := by
  intro ε hε
  filter_upwards [h, Growth.const C ε hε] with i hi hc
  exact fun σ j k => (hi σ j k).trans hc

end Mat
end OAI.NumberTheory.BSD.RADCOM.Tape
