module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Minimax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Wire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.RoundDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Laws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ApiGL

/-!
# Orbit minimax on Pads

Realization of the abstract minimax family. Grade compression: to compress
a state on many copies, grade by a block decomposition, compress each
part recursively, then mix in the block proportions.

Arity I includes a positive (nonempty) number of copies. In the replication
comparison of arities I, J, we number copies by J × I.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Maxwell

structure Arity where
  Ix : Type
  [fin : Fintype Ix]
  [de : DecidableEq Ix]
  [ne : Nonempty Ix]

instance : CoeSort Arity Type := ⟨Arity.Ix⟩
attribute [instance] Arity.fin Arity.de Arity.ne

namespace Orbit

open World Pad Multi Equiv

section
variable {S : World} {α : Type} [Finite α]

section Replicate

def power (I : Type) [Fintype I] (x : S.Pad .unit α) : S.Pad .unit (I × α) :=
  multi (fun _ => x)

lemma sq_power (I : Type) [Fintype I] (x y : S.Pad .unit α) :
    dist (power I x) (power I y) ^ 2 = Fintype.card I * dist x y ^ 2 := by
  simp [power, dist_sq_multi]

def row {I : Type} [Fintype I] (J : Type) [Fintype J] (z : S.Pad .unit (I × α)) :
    S.Pad .unit ((J × I) × α) :=
  (power J z).perm (prodAssoc ..).symm

def col (I : Type) [Fintype I] {J : Type} [Fintype J] (y : S.Pad .unit (J × α)) :
    S.Pad .unit ((J × I) × α) :=
  (row I y).perm (prodCongr (prodComm ..) (Equiv.refl _))

variable (I J : Type) [Fintype I] [Fintype J]

lemma row_power (x : S.Pad .unit α) :
    row J (power I x) = power (J × I) x := by
  rw [row, perm_eq_iff]
  exact (multi_curry (fun _ => x)).symm

lemma col_power (x : S.Pad .unit α) :
    col I (power J x) = power (J × I) x := by
  rw [col, row_power]
  exact multi_reindex (fun _ => x) (prodComm ..)

variable {I J} {L R : Type} [Fintype L] [Fintype R]

/-- Basic split of the whole wire bank into two blocks
J × (L × α) and J × (R × α). -/
def plate (e : L ⊕ R ≃ I) (J α : Type) :
    J × (L × α) ⊕ J × (R × α) ≃ (J × I) × α :=
  ((prodSumDistrib ..).symm.trans (prodCongr (.refl _) (weave e α))).trans
    (prodAssoc ..).symm

lemma row_plate (e : L ⊕ R ≃ I) (J : Type) [Fintype J] (z : S.Pad .unit (I × α)) :
    (row J z).perm (plate e J α).symm =
      (power J (z.perm (weave e α).symm)).perm (prodSumDistrib ..) := by
  simp only [plate, row, symm_trans, symm_symm, perm_trans, perm_perm_symm,
    prodCongr_symm, refl_symm, power, multi_perm_const]

lemma col_plate (e : L ⊕ R ≃ I) (y : S.Pad .unit (J × α)) :
    (col I y).perm (plate e J α).symm =
      ((col L y).perm (prodAssoc ..)).ten ((col R y).perm (prodAssoc ..)) := by
  rw [perm_eq_iff, symm_symm]
  apply tag_ext
  simp only [col, row, power, tag_perm, tag_multi, tag_ten]
  rw [← e.prod_comp, Fintype.prod_sum_type]
  rfl

lemma dist_row (z : S.Pad .unit (I × α)) (p : S.Pad .unit ((J × I) × α)) :
    dist (row J z) p = dist (power J z) (p.perm (prodAssoc ..)) := by
  rw [← dist_perm (prodAssoc ..), row, perm_perm_symm]

lemma split_grade (e : L ⊕ R ≃ I) (z : S.Pad .unit (I × α)) (y : S.Pad .unit (J × α)) :
    let a := z.perm (weave e α).symm
    dist (row J a.head) (col L y)^2 + dist (row J a.tail) (col R y)^2 ≤
      dist (row J z) (col I y)^2 := by
  dsimp only
  rw [← dist_perm (plate e J α).symm (row J z), row_plate, col_plate, dist_row, dist_row]
  apply le_trans _ (dist_grade _ _)
  simp [power, head_multi, tail_multi]

end Replicate

abbrev pair (I J : Arity) : Arity := ⟨J × I⟩

def family (S : World) (α : Type) [Finite α] :
    Family (S.Pad .unit α) (fun I : Arity => S.Pad .unit (I × α)) where
  n I := Fintype.card I
  pos I := by exact_mod_cast Fintype.card_pos
  pair := pair
  n_pair _ _ := by simp [pair, mul_comm]
  raise I := power I
  row J := row J
  col I := col I
  raise_sq := fun I => sq_power I
  row_sq _ _ _ := by rw [row, row, dist_perm, sq_power]
  col_sq _ _ _ _ := by rw [col, col, dist_perm, row, row, dist_perm, sq_power]
  row_raise := fun I J => row_power I J
  col_raise := fun I J => col_power I J

lemma compress : ∀ I, (family S α).Compress I := by
  rintro @⟨I, f, d, n⟩
  revert d n
  induction I, f using Dance.fintype_split with
  | empty => intro d n; exact isEmptyElim (Classical.choice n)
  | single I =>
    intro d n
    apply Family.compress_base
    change Function.Surjective (power (S := S) (α := α) I)
    intro z
    exact ⟨z.perm (uniqueProd ..), by rw [power, multi_one, perm_symm_perm]⟩
  | split I L R e hL hR =>
    intro d n
    classical
    apply Family.compress_split (l := ⟨L⟩) (r := ⟨R⟩) _ _ hL hR
    · intro z
      let a := z.perm (weave e α).symm
      exact ⟨a.head, a.tail, fun J y => split_grade e z y⟩
    · simp [family, ← Fintype.card_congr e]
end

/-! ## Allowed rotations -/

open _root_.Matrix Matrix

variable {S : World} {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
lemma power_bool (x : S.Pad .unit α) :
    (power Bool x).perm (boolProdEquivSum _) = x.ten x := by
  apply tag_ext
  rw [tag_perm, power, tag_multi, Fintype.prod_bool, tag_ten, mul_comm]
  rfl

lemma rot_bool (q : (α → ℝ) →ₗ[ℝ] ℂ) {a b : ℝ} (h : a^2 + b^2 = 1) :
    Allowed q (reindex (boolProdEquivSum _).symm (boolProdEquivSum _).symm
      (rotPair α a b)) := by
  let g : Matrix Bool Bool ℝ := Matrix.of fun i j => if i = j then a else if i then b else -b
  have hg : gᵀ * g = 1 := by
    ext (_|_) (_|_) <;> simp [g, Matrix.mul_apply, one_apply] <;> linarith
  convert Allowed.mix q hg using 1
  ext ⟨_|_, i⟩ ⟨_|_, j⟩ <;> simp [rotPair, reindex_apply, boolProdEquivSum, g]

def Fixed (q : (α → ℝ) →ₗ[ℝ] ℂ) (y : S.Pad .unit α) : Prop :=
  ∀ (I : Arity) {g}, Allowed q g → (power I y).act g = power I y

def orbit (q : (α → ℝ) →ₗ[ℝ] ℂ) (w : S.Pad .unit α) (I : Arity) :
    Set (S.Pad .unit (I × α)) :=
  {z | ∃ g, Allowed q g ∧ (power I w).act g = z}

/-- Normalized tails and length. -/
structure Controlled (K h r : ℝ) (I : Arity) (z : S.Pad .unit (I × α)) : Prop where
  cool : z.Cool K h
  warm : z.Warm K 0
  len_le : z.len ≤ r * Fintype.card I

/-- Property for which existence is proved via minimax. -/
structure Built (q : (α → ℝ) →ₗ[ℝ] ℂ) (w y : S.Pad .unit α) : Prop where
  fixed : Fixed q y
  approx {ε : ℝ} (hε : 0 < ε) : ∃ I z, Hull (orbit q w I) z ∧
    dist (power I y) z ≤ ε * scale I

variable {q : (α → ℝ) →ₗ[ℝ] ℂ} {w y : S.Pad .unit α}

lemma Fixed.round (h : Fixed q y) : y.Round := by
  intro a b hab
  rw [← power_bool, ← perm_inj (boolProdEquivSum _).symm, ← act_reindex, perm_symm_perm]
  exact h ⟨Bool⟩ (rot_bool q hab)

lemma Fixed.rot (h : Fixed q y) {g : Matrix α α ℝ} {ζ : ℂ}
    (hg : g ∈ orthogonalGroup α ℝ) (hz : ‖ζ‖ = 1) (hr : ∀ x, q (g *ᵥ x) = ζ * q x) :
    y.act g = y := by
  rw [mem_orthogonalGroup_iff'] at hg
  have hh : Allowed q (multiBlock (fun _ : Unit => g)) :=
    Allowed.phase (ζ := fun _ => ζ) (fun _ => hg) (fun _ => hz) (fun _ => hr)
  have hd : g.det ≠ 0 := by simpa using hh.det
  have h' : (power Unit y).act (multiBlock (fun _ => g)) = power Unit y :=
    h ⟨Unit⟩ hh
  rw [power, act_multi (fun _ => hd), multi_inj] at h'
  exact congrFun h' ()

variable {I : Arity} {z : S.Pad .unit (I × α)}

lemma orbit_act (hz : z ∈ orbit q w I) {g} (hg : Allowed q g) :
    z.act g ∈ orbit q w I := by
  obtain ⟨_, hg', rfl⟩ := hz
  exact ⟨_, hg.mul hg', act_mul hg.det hg'.det _⟩

lemma lift_row (J : Arity) {g : Matrix (I × α) (I × α) ℝ} (hg : Allowed q g) :
    ∃ r, Allowed q r ∧
      ∀ z : S.Pad .unit (I × α), row J (z.act g) = (row J z).act r := by
  refine ⟨_, Allowed.many (fun _ => hg), fun z => ?_⟩
  rw [row, row, act_reindex, power, power, act_multi (fun _ => hg.det)]

lemma orbit_row (J : Arity) (hz : z ∈ orbit q w I) : row J z ∈ orbit q w (pair I J) := by
  obtain ⟨_, hg, rfl⟩ := hz
  obtain ⟨r, hr, h⟩ := lift_row (S := S) J hg
  exact ⟨r, hr, by rw [h, row_power]⟩

lemma orbit_col (J : Arity) (hz : z ∈ orbit q w I) : col J z ∈ orbit q w (pair J I) := by
  obtain ⟨_, hg, rfl⟩ := hz
  obtain ⟨r, hr, h⟩ := lift_row (S := S) J hg
  refine ⟨_, hr.rewire (prodComm ..), ?_⟩
  show (power (I × J) w).act _ = _
  rw [← col_power, col, act_reindex, ← h]
  rfl

lemma of_minimax {R : ℝ} (h : (family S α).Minimax (orbit q w) y R) : Built q w y := by
  refine ⟨?_, fun hε => h.approx_convex compress (fun I J _ => orbit_row J)
    (fun I J _ => orbit_col I) hε⟩
  intro I g hg
  apply h.rigid (compress I)
  intro J z hz
  obtain ⟨r, hr, e⟩ := lift_row (S := S) J hg
  change dist (row J ((power I y).act g)) (col I z) ^ 2 / _ ≤ R
  rw [e, row_power, ← dist_act r⁻¹, act_inv_act]
  exact h.bound (pair I J) _ (orbit_act (orbit_col I hz) hr.inv)

/-! ## Thermal regime -/

def Ready (q : (α → ℝ) →ₗ[ℝ] ℂ) (w : S.Pad .unit α) (K h r : ℝ) :=
  ∀ I, ∀ z ∈ orbit q w I, Controlled K h r I z

variable {K h r : ℝ}

def overhead (α : Type) [Fintype α] (K : ℝ) :=
  6 * max 1 (decay.total K) * scale α

omit [DecidableEq α] in
lemma overhead_nonneg : 0 ≤ overhead α K :=
  mul_nonneg (by positivity) (scale_nonneg _)

omit [DecidableEq α] in
lemma dist_le (hw : y.Warm K 0) (hy : y.Local) (hl : y.len ≤ r) :
    dist y.val (S.step .unit α 0) ≤ √r + overhead α K := by
  have hw' : y.Warm K (↑(0:ℤ)) := by simpa
  have hh : dist y.val (S.step .unit α 0) ≤ overhead α K + √(y.len) := by
    simpa [Span.stepLen, overhead, scale, Nat.card_eq_fintype_card] using hw'.dist_step hy
  rw [add_comm]
  exact hh.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hl))

omit [DecidableEq α] in
lemma Controlled.loc (hz : Controlled K h r I z) : z.Local :=
  local_of_rates hz.cool hz.warm

omit [DecidableEq α] in
lemma Controlled.dist (hz : Controlled K h r I z) :
    dist z.val (S.step .unit _ 0) ≤ (√r + overhead α K) * scale I := by
  apply (dist_le hz.warm hz.loc hz.len_le).trans
  rw [Real.sqrt_mul' _ (by positivity), add_mul]
  simp only [overhead, scale_prod]
  change √r * scale I + _ ≤ _
  exact le_of_eq (by ring)

lemma orbit_power (q : (α → ℝ) →ₗ[ℝ] ℂ) (w : S.Pad .unit α) (I : Arity) :
    power I w ∈ orbit q w I := ⟨1, Allowed.one, act_one _⟩

lemma Ready.bound (hw : Ready q w K h r) :
    (family S α).Bound (orbit q w) w ((2 * (√r + overhead α K)) ^ 2) := by
  intro I z hz
  rw [Family.gap, div_le_iff₀ ((family S α).pos I)]
  change dist (power I w) z ^ 2 ≤ _ * Fintype.card I
  rw [← dist_val, ← scale_sq, ← mul_pow]
  apply pow_le_pow_left₀ dist_nonneg
  rw [two_mul, add_mul]
  exact (dist_triangle_right _ _ _).trans (add_le_add
    (hw I _ (orbit_power q w I)).dist (hw I z hz).dist)

theorem Ready.build (hw : Ready q w K h r) : ∃ y, Built q w y := by
  obtain ⟨y, _, hy⟩ := (family S α).exists_minimax ⟨⟨Unit⟩, _, orbit_power q w _⟩ ⟨_, _, hw.bound⟩
  exact ⟨y, of_minimax hy⟩

open CAT

lemma Ready.hull (hw : Ready q w K h r) (hz : Hull (orbit q w I) z) :
    Controlled K h r I z := by
  induction hz with
  | of hz => exact hw _ _ hz
  | blend t _ _ hx hy =>
    rw [← mix_clip t]
    generalize ht : CAT.clip t = t'
    have ht' : t' ∈ Set.Icc (0:ℝ) 1 := ht ▸ clip_mem t
    refine ⟨hx.cool.mix hy.cool ht', hx.warm.mix hy.warm ht', ?_⟩
    rw [len_mix hx.loc hy.loc ht']
    apply (add_le_add (mul_le_mul_of_nonneg_left hx.len_le (sub_nonneg.mpr ht'.2))
      (mul_le_mul_of_nonneg_left hy.len_le ht'.1)).trans
    exact le_of_eq (by ring)

/-- Inherit the finite-rate tails and length bound from the rotated powers of w. -/
lemma Built.transfer (hy : Built q w y) (hw : Ready q w K h r) :
    y.Cool K h ∧ y.Warm K 0 ∧ y.len ≤ r := by
  apply transfer_of_multi
  intro ε hε
  obtain ⟨I, z, hz, hd⟩ := hy.approx hε
  have b := hw.hull hz
  refine ⟨I, inferInstance, inferInstance, z, b.cool, b.warm, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; exact b.len_le
  · rw [Nat.card_eq_fintype_card]; exact hd

end Orbit
end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
