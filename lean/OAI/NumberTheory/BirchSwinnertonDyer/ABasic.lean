module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ACore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.Constructions

/-! Basic price API (in part parallel to TF Operations, Geometry):
action, product, geometry, uniform bounds, inheritance first consequences. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat
open scoped _root_.Matrix NNReal

variable {E Q K L : Type}

namespace BSD.Flat.Ker
open BSD.Ad

variable {a b c d : Box E}

theorem opNorm_le_iff (k : Ker b c ℂ) {r : ℝ} (hr : 0 ≤ r) :
    k.matrix.opNorm ≤ r ↔ ∀ x, l2 (k.act x) ≤ r * l2 x := by
  let := Fintype.ofFinite b.I
  simp [Matrix.opNorm_le_iff _ hr, mulVec_matrix]

theorem l2_act_le (k : Ker b c ℂ) (x) :
    l2 (k.act x) ≤ k.matrix.opNorm * l2 x :=
  (k.opNorm_le_iff k.matrix.opNorm_nonneg).mp le_rfl _

@[simp]
theorem transpose_matrix [CommMonoid K] (k : Ker b c K) :
    k.transpose.matrix = k.matrixᵀ := rfl

@[simp] theorem matrix_zero [CommSemiring K] : (0 : Ker b c K).matrix = 0 := rfl

@[simp]
theorem matrix_smul [CommSemiring K] (x : K) (k : Ker b c K) :
    (x • k).matrix = x • k.matrix := rfl

@[simp] theorem matrix_id [CommSemiring K] [DecidableEq b.I] :
    (id b K).matrix = 1 := by
  ext i j; simp [id, matrix, delta_val, Matrix.one_apply, eq_comm]

theorem matrix_trans [CommSemiring K] [Fintype b.I] (k : Ker a b K) (l : Ker b c K) :
    (k.trans l).matrix = l.matrix * k.matrix := by
  ext
  simp [matrix, trans, act, finsum_eq_sum_of_fintype, Matrix.mul_apply, mul_comm]

theorem opNorm_trans_le (k : Ker a b ℂ) (l : Ker b c ℂ) :
    (k.trans l).matrix.opNorm ≤ l.matrix.opNorm * k.matrix.opNorm := by
  let := Fintype.ofFinite b.I
  rw [matrix_trans]; exact Matrix.opNorm_mul_le ..

@[simp]
theorem opNorm_prod (k : Ker a b ℂ) (l : Ker c d ℂ) :
    (k.prod l).matrix.opNorm = k.matrix.opNorm * l.matrix.opNorm :=
  Matrix.opNorm_kronecker k.matrix l.matrix

theorem opNorm_delta {f : b.I → c.I} (hi : Function.Injective f)
    (hf : b.fmt.Morph c.fmt f) :
    (delta ℂ f hf).matrix.opNorm ≤ 1 := by
  rw [← Matrix.opNorm_transpose, ← transpose_matrix, opNorm_le_iff _ zero_le_one]
  intro x
  rw [one_mul, show (delta ℂ f hf).transpose.act x = (fun i => x (f i)) by funext; simp]
  exact l2_comp_injective hi x

theorem opNorm_id : (id b ℂ).matrix.opNorm ≤ 1 :=
  opNorm_delta Function.injective_id _

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Box.Emb.opNorm_ker (e : Box.Emb b c) :
    (e.ker ℂ).matrix.opNorm ≤ 1 := opNorm_delta e.injective _

end BSD.Flat.Ker

namespace BSD.Ad.Price

variable [PseudoMetricSpace E] {lam : ℝ} (P : Price E lam) {b c : Box E}

theorem apply_mk_congr {u v : b.I → ℂ} (h : u = v) :
    P (b.tensor u) = P (b.tensor v) := by rw [h]

@[simp] theorem apply_zero : P 0 = ⊥ := P.eq_bot_iff _ |>.mpr Ten.not_zero_nz

@[simp] theorem apply_one : P 1 = 0 := (P.scalar 1).trans (by simp)

theorem real_one : P.real 1 = 0 := by simp [real, ← WithBot.coe_zero]

theorem real_mul {t u : Ten E ℂ} (ht : t.NZ) (hu : u.NZ) :
    P.real (t*u) = P.real t + P.real u := by
  apply WithBot.coe_eq_coe.mp
  rw [P.coe_real (ht.mul hu), WithBot.coe_add, P.coe_real ht, P.coe_real hu, P.mul]

theorem act_le (k : Ker b c ℂ) (h : k.matrix.opNorm ≤ 1) (x) :
    P (c.tensor (k.act x)) ≤ P (b.tensor x) := by
  have h' (y) : (∑ _ : Unit, l2 (k.act y) ^ 2) ≤ l2 y ^ 2 := by
    simpa using pow_le_pow_left₀ (l2_nonneg _) ((k.opNorm_le_iff zero_le_one).mp h y) 2
  simpa only [lse_singleton _ _ ()] using P.kraus (fun _ => k) h' x

theorem read_le (v : c.I → ℂ) (f : b.I → c.I) (hi : Function.Injective f)
    (hf : b.fmt.Morph c.fmt f) :
    P (b.tensor fun i => v (f i)) ≤ P (c.tensor v) := by
  rw [show (fun i => v (f i)) = (Ker.delta ℂ f hf).transpose.act v by funext; simp]
  exact P.act_le _ (by simpa using Ker.opNorm_delta hi hf) _

theorem apply_extend (e : Box.Emb b c) (u : b.I → ℂ) :
    P (c.tensor (e.extend u)) = P (b.tensor u) := by
  apply le_antisymm
  · rw [← e.ker_act]
    exact P.act_le _ e.opNorm_ker _
  simpa using P.read_le (e.extend u) e e.injective e.morph

theorem iso_le {t u : Ten E ℂ} (e : Ten.Iso t u) : P t ≤ P u := by
  change P (t.toBox.tensor t.val) ≤ _
  rw [← e.act]
  exact P.act_le _ (by simpa using e.toEmb.opNorm_ker) _

theorem iso {t u : Ten E ℂ} (e : Ten.Iso t u) : P t = P u :=
  le_antisymm (P.iso_le e) (P.iso_le e.symm)

theorem real_iso {t u : Ten E ℂ} (e : Ten.Iso t u) : P.real t = P.real u := by
  rw [real, real, P.iso e]

@[simp] theorem apply_smul (x : ℂ) (t : Ten E ℂ) :
    P (x • t) = fee lam ‖x‖ + P t :=
  (P.iso (Ten.Iso.scalarMul x t).symm).trans (by simp)

theorem apply_tensor_smul (x : ℂ) (u : b.I → ℂ) :
    P (b.tensor (x • u)) = fee lam ‖x‖ + P (b.tensor u) :=
  P.apply_smul x (b.tensor u)

theorem pi [Finite L] (t : L → Ten E ℂ) : P (Ten.pi t) = ∑ᶠ l, P (t l) := by
  revert t
  suffices ∀ (_ : Finite L) (t : L → Ten E ℂ), P (Ten.pi t) = ∑ᶠ l, P (t l) from this _
  induction L using Finite.induction_empty_option with
  | @of_equiv A B e ih =>
    intro h t
    have : Finite A := Finite.of_equiv B e.symm
    rw [P.iso (Ten.Iso.piReindex t e), ih]
    exact finsum_comp_equiv e (f := fun l => P (t l))
  | h_empty =>
    intro _ t
    rw [P.iso (Ten.Iso.piEmpty t)]
    simp [finsum_eq_sum_of_fintype]
  | h_option ih =>
    intro _ t
    rw [P.iso (Ten.Iso.piOption t),P.mul,ih]
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_option]

theorem real_pi [Finite L] (t : L → Ten E ℂ) (ht : ∀ l, (t l).NZ) :
    P.real (Ten.pi t) = ∑ᶠ l, P.real (t l) := by
  let := Fintype.ofFinite L
  apply WithBot.coe_eq_coe.mp
  simp only [finsum_eq_sum_of_fintype,WithBot.coe_sum,P.coe_real ((Ten.pi_nz t).mpr ht),
    P.pi, fun l => P.coe_real (ht l)]

theorem pow (t : Ten E ℂ) (n : ℕ) : P (t^n) = n • P t :=
  (P.pi (fun _ : Fin n => t)).trans (by simp [finsum_eq_sum_of_fintype])

theorem real_pow (t : Ten E ℂ) (n : ℕ) : P.real (t^n) = n * P.real t := by
  by_cases ht : t.NZ
  · exact (P.real_pi (fun _ : Fin n => t) (fun _ => ht)).trans
      (by simp [finsum_eq_sum_of_fintype])
  by_cases hn : n = 0
  · simp [hn, real, P.pow, ← WithBot.coe_zero]
  · rw [P.real_eq_zero ht,P.real_eq_zero (t := t^n) (by simp [ht,hn]),mul_zero]

theorem kraus_le {c : L → Box E} [Fintype L] (k : ∀ i, Ker b (c i) ℂ)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, (∑ i, l2 ((k i).act x) ^ 2) ≤ (r * l2 x) ^ 2) (x) :
    lse (lam / 2) (fun i => P ((c i).tensor ((k i).act x))) ≤
    P (b.tensor x) + fee lam r := by
  rcases hr.eq_or_lt with e | hr
  · subst r
    simp only [fee_zero, WithBot.add_bot, le_bot_iff, lse_eq_bot, eq_bot_iff]
    intro i hn
    have : 0 < (0 * l2 x) ^ 2 := by
      apply lt_of_lt_of_le _ (h x)
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_pos (l2_pos.mpr hn)⟩
    simp at this
  have rn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have bound := P.kraus (fun i => (r:ℂ)⁻¹ • k i) ?_ ((r:ℂ) • x)
  · simp only [Ker.smul_act] at bound
    simp only [Ker.act_smul, inv_smul_smul₀ rn] at bound
    rw [P.apply_tensor_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, add_comm] at bound
    exact bound
  · intro y
    simp only [Ker.smul_act, l2_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, mul_pow, inv_pow, ← Finset.mul_sum]
    rw [inv_mul_le_iff₀ (sq_pos_of_pos hr), ← mul_pow]
    exact h y

theorem act_bound (k : Ker b c ℂ) (x) :
    P (c.tensor (k.act x)) ≤ P (b.tensor x) + fee lam k.matrix.opNorm := by
  have := P.kraus_le (fun _ : Unit => k) k.matrix.opNorm_nonneg
    (fun y => by simpa using pow_le_pow_left₀ (l2_nonneg _) (k.l2_act_le y) 2) x
  rwa [lse_singleton _ _ ()] at this

end BSD.Ad.Price

namespace BSD.Ad

theorem fee_half_sq (s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    fee (s / 2) (x ^ 2) = fee s x := by
  rw [sq, fee_mul _ hx, ← fee_add_left, add_halves]

theorem fee_sum {L : Type*} [Fintype L] {s : ℝ} (hs : 0 < s)
    {x : L → ℝ} (hx : ∀ i, 0 ≤ x i) :
    fee s (∑ i, x i) = lse s (fun i => fee s (x i)) := by
  apply (wbExpScaled s hs).injective
  apply NNReal.eq
  rw [coe_wbExpScaled_fee hs (Finset.sum_nonneg (fun i _ => hx i)),
    wbExpScaled_lse, finsum_eq_sum_of_fintype, NNReal.coe_sum]
  exact Finset.sum_congr rfl fun i _ => (coe_wbExpScaled_fee hs (hx i)).symm

theorem fee_l2 {L : Type*} [Finite L] {s : ℝ} (hs : 0 < s) (x : L → ℂ) :
    fee s (l2 x) = lse (s / 2) (fun i => fee s ‖x i‖) := by
  let := Fintype.ofFinite L
  rw [← fee_half_sq _ (l2_nonneg _), l2_sq, fee_sum (half_pos hs) (fun _ => sq_nonneg _)]
  simp only [fee_half_sq _ (norm_nonneg _)]

namespace Price

variable [PseudoMetricSpace E] {lam : ℝ} (P : Price E lam) {b c : Box E}

/-- Uniform lower bound. -/
theorem frob_le (t : Ten E ℂ) : fee lam t.frob ≤ P t := by
  let := Fintype.ofFinite t.I
  let k (i : t.I) : Ker t.toBox (Box.unit E) ℂ :=
    (Ker.delta ℂ (fun _ => i) (fun _ _ _ _ => t.fmt.refl ..)).transpose
  have hk i x : (k i).act x = fun _ => x i := by funext; simp [k]
  have eb i x : l2 ((k i).act x) = ‖x i‖ := by rw [hk]; exact Ten.frob_scalar _
  rw [Ten.frob, fee_l2 P.pos]
  have h := P.kraus k (fun x => by simp_rw [eb]; rw [l2_sq]) t.val
  refine le_trans (lse_mono _ ?_) h
  intro i
  rw [hk]
  exact (P.scalar _).ge

end Price

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Matrix.opNorm_col_eq {I J : Type*} [Finite I] [Finite J] [Unique J]
    (M : Matrix I J ℂ) :
    M.opNorm = l2 (M.col default) := by
  refine le_antisymm (M.opNorm_le_hsNorm.trans ?_) (M.l2_col_le_opNorm _)
  let := Fintype.ofFinite J
  rw [← sq_le_sq₀ M.hsNorm_nonneg (l2_nonneg _), Matrix.hsNorm_sq_col]
  simp

end BSD.Ad

namespace BSD.Flat

variable {b c : Box E}

def Ker.create [CommMonoid K] {t : Ten E K} (h : t.fmt.Sep t.val) :
    Ker (Box.unit E) t.toBox K :=
  ⟨fun _ => t.val, h.comp Prod.snd Format.morph_snd⟩

theorem Ker.act_create [CommSemiring K] {t : Ten E K} (h : t.fmt.Sep t.val) :
    (create h).act (fun _ => 1) = t.val := by
  funext i
  change ∑ᶠ _ : Unit, 1 * t.val i = _
  simp [finsum_eq_sum_of_fintype]

theorem Ten.le_one_of_sep [CommSemiring K] {t : Ten E K} (h : t.fmt.Sep t.val) : t ≤ 1 :=
  ⟨Ker.create h, Ker.act_create h⟩

theorem TF.Triv.sep_nonpos [Field K] {H : TF E K} (ht : H.Triv)
    {t : Ten E K} (h : t.fmt.Sep t.val) : H t ≤ 0 :=
  (ht.monotone (Ten.le_one_of_sep h)).trans_eq H.apply_one

end BSD.Flat

namespace BSD.Ad.Price

variable [PseudoMetricSpace E] {lam : ℝ} (P : Price E lam)

theorem sep_eq {t : Ten E ℂ} (h : t.fmt.Sep t.val) :
    P t = fee lam t.frob := by
  refine le_antisymm ?_ (P.frob_le t)
  let : Unique (Box.unit E).I := inferInstanceAs (Unique Unit)
  have bound := P.act_bound (Ker.create h) (fun _ => 1)
  rw [Ker.act_create, show (Box.unit E).tensor (fun _ => 1) = (1 : Ten E ℂ) from rfl,
    P.apply_one, zero_add, Matrix.opNorm_col_eq] at bound
  exact bound

theorem push_const (t : Ten Q ℂ) (p : E) :
    P (t.push (fun _ => p)) = fee lam t.frob :=
  P.sep_eq (t := t.push (fun _ => p)) (Format.Local.sep (p := p)
    (fun _ _ e => congrArg _ (t.fmt.sep (fun q => e q rfl))))

section

variable [Finite L] {I : Type} [Finite I] {f g : Format E I}
    {A : L → Type} [∀ l, Finite (A l)] {x y : L → E}

theorem real_teleport
    (a : I → ∀ l, A l) (ha : Function.Injective a)
    (hx : f.Morph (Format.legs x) a)
    (hy : g.Morph (Format.legs y) a)
    (u : I → ℂ) :
    P.real (Ten.of g u) ≤ P.real (Ten.of f u) +
      ∑ᶠ l, dist (x l) (y l) * Real.log (Nat.card (A l)) := by
  by_cases h : u ≠ 0
  · rw [← WithBot.coe_le_coe,WithBot.coe_add,
      P.coe_real (t := Ten.of g u) h,P.coe_real (t := Ten.of f u) h]
    exact P.teleport a ha hx hy u
  rw [P.real_eq_zero (t := Ten.of g u) h,P.real_eq_zero (t := Ten.of f u) h,zero_add]
  let := Fintype.ofFinite L
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg dist_nonneg (log_card_nonneg _)

theorem real_legs_le (x y : L → E) (u : (∀ l, A l) → ℂ) :
    P.real ((Box.legs y A).tensor u) ≤ P.real ((Box.legs x A).tensor u) +
      ∑ᶠ l, dist (x l) (y l) * Real.log (Nat.card (A l)) :=
  P.real_teleport id Function.injective_id (fun _ _ _ h => h) (fun _ _ _ h => h) u

end

theorem real_push_le (t : Ten Q ℂ) {s} (ht : t.On s) (x y : Q → E) :
    P.real (t.push y) ≤ P.real (t.push x) + ∑ q ∈ s, dist (x q) (y q) * t.rate q := by
  rw [← Finset.sum_attach,Finset.attach_eq_univ,← finsum_eq_sum_of_fintype]
  exact P.real_teleport _ (Format.On.inject ht) (t.coord_morph s x) (t.coord_morph s y) t.val

theorem abs_real_push_sub (t : Ten Q ℂ) {s} (ht : t.On s) (x y : Q → E) :
    |P.real (t.push x) - P.real (t.push y)| ≤ ∑ q ∈ s, dist (x q) (y q) * t.rate q := by
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  refine ⟨?_, P.real_push_le t ht x y⟩
  simpa only [fun q => dist_comm (y q) (x q)] using P.real_push_le t ht y x

theorem push_le (t : Ten Q ℂ) {s} (ht : t.On s) (x y : Q → E) :
    P (t.push y) ≤ P (t.push x) + ↑(∑ q ∈ s, dist (x q) (y q) * t.rate q) := by
  rw [← Finset.sum_attach,Finset.attach_eq_univ,← finsum_eq_sum_of_fintype]
  exact P.teleport _ (Format.On.inject ht) (t.coord_morph s x) (t.coord_morph s y) t.val

/-- Uniform upper bound. -/
theorem le_frob (t : Ten E ℂ) {s} (ht : t.On s) (p : E) :
    P t ≤ fee lam t.frob + ↑(∑ q ∈ s, dist p q * t.rate q) := by
  simpa [P.push_const] using P.push_le t ht (fun _ => p) id

variable {P}
variable [Field K] {H : TF E K} {σ : K →+* ℂ}

theorem Inherits.pullCoeff [Field L] (h : P.Inherits H σ) (τ : L →+* K) :
    P.Inherits (H.pullCoeff τ) (σ.comp τ) :=
  fun c b _ M x => h c b (M.map τ) x

theorem Inherits.le (h : P.Inherits H σ) (t : Ten E K) :
    P (t.mapCoeff σ) ≤ H t + fee lam (t.mapCoeff σ).frob := by
  let b := Box.unit E
  let : Unique b.I := inferInstanceAs (Unique Unit)
  let := Fintype.ofFinite b.I
  let M : Matrix t.I b.I K := Matrix.of fun i _ => t.val i
  have e : Ten.choi t.toBox b M = t * 1 :=
    congrArg (t.toBox.prod b).tensor (show (fun z => M z.1 z.2) = (t * 1).val from
      funext fun _ => (mul_one _).symm)
  have e' : M.map σ *ᵥ (fun _ => 1) = (t.mapCoeff σ).val := by
    funext; simp [M, Matrix.mulVec, dotProduct]
  have := h t.toBox b M (fun _ => 1)
  rw [e, e', Matrix.opNorm_col_eq, show b.tensor (fun _ => 1) = (1 : Ten E ℂ) from rfl,
    P.apply_one, zero_add, H.mul, H.apply_one, add_zero] at this
  exact this

theorem Inherits.real_le (h : P.Inherits H σ) (t : Ten E K) :
    P.real (t.mapCoeff σ) ≤ H.real t + lam * Real.log (t.mapCoeff σ).frob := by
  by_cases ht : t.NZ
  · rw [← WithBot.coe_le_coe, WithBot.coe_add, H.coe_real ht,
      P.coe_real ((t.mapCoeff_nz σ).mpr ht)]
    exact (h.le t).trans (add_le_add le_rfl (fee_le_log ..))
  have hn : ¬ (t.mapCoeff σ).NZ := mt (t.mapCoeff_nz σ).mp ht
  rw [H.real_eq_zero ht, P.real_eq_zero hn, (Ten.frob_eq_zero _).mpr hn]
  simp

end BSD.Ad.Price

end OAI.NumberTheory.BirchSwinnertonDyer
