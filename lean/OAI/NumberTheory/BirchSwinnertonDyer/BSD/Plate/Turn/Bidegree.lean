module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn.Color

/-!
# Bidegrees and blade operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn

open Complex Module Blade
open scoped ComplexConjugate

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (J : Turn E) (K : Turn F) {l m : Cov E}
variable {p q : ℤ} {a : Blade E}

/-- Induction on a bihomogeneous element. -/
lemma both_induction (P : ℤ → ℤ → Blade E → Prop)
    (zero : ∀ p q, P p q 0)
    (scalar : ∀ z : ℂ, P 0 0 (z • 1))
    (add : ∀ p q a b, J.Both p q a → J.Both p q b → P p q a → P p q b → P p q (a+b))
    (blue : ∀ p q l a, J.Blue l → J.Both p q a → P p q a → P (1+p) q (of l * a))
    (red : ∀ p q l a, J.Red l → J.Both p q a → P p q a → P p (1+q) (of l * a))
    (ha : J.Both p q a) : P p q a := by
  suffices P p q (J.left p (J.right q a)) by rwa [ha.right.eq,ha.left.eq] at this
  clear ha
  induction a using J.color_induction generalizing p q with
  | scalar z =>
    rw [map_smul,J.rightTint.part_one]
    split
    · subst q; rw [map_smul,J.leftTint.part_one]
      split
      · subst p; exact scalar z
      · rw [smul_zero]; exact zero _ _
    · rw [smul_zero,map_zero]; exact zero _ _
  | add a b x y =>
    rw [map_add,map_add]
    exact add _ _ _ _ (J.bi.both_part ..) (J.bi.both_part ..) x y
  | blue l hl a ih =>
    rw [hl.right.part_mul,sub_zero,hl.left.part_mul]
    simpa using blue (p-1) q l _ hl (J.bi.both_part ..) ih
  | red l hl a ih =>
    rw [hl.right.part_mul,hl.left.part_mul,sub_zero]
    simpa using red p (q-1) l _ hl (J.bi.both_part ..) ih

/-! ### Maps and pullbacks -/

section Map
variable (f : Cov E →ₗ[ℂ] Cov F)
    (hb : ∀ l, J.Blue l → K.Blue (f l))
    (hr : ∀ l, J.Red l → K.Red (f l))
include hb hr

lemma map_both (ha : J.Both p q a) : K.Both p q (Blade.map f a) := by
  refine J.both_induction (fun p q a => K.Both p q (Blade.map f a)) ?_ ?_ ?_ ?_ ?_ ha
  · intros; rw [map_zero]; exact K.bi.both_zero ..
  · intro; rw [map_smul,map_one]; exact K.bi.both_one.smul _
  · intros; rw [map_add]; exact Tint.Bi.Both.add ‹_› ‹_›
  · intro p q l a hl _ ih
    rw [map_mul,map_of]; exact ((hb l hl).both.mul ih).congr rfl (zero_add q)
  · intro p q l a hl _ ih
    rw [map_mul,map_of]; exact ((hr l hl).both.mul ih).congr (zero_add p) rfl

lemma map_left (p a) : Blade.map f (J.left p a) = K.left p (Blade.map f a) :=
  J.bi.map_left _ _ (fun _ _ _ h => (J.map_both K f hb hr h).left) p a

lemma map_right (q a) : Blade.map f (J.right q a) = K.right q (Blade.map f a) :=
  J.bi.swap.map_left _ _ (fun _ _ _ h => (J.map_both K f hb hr h.swap).right) q a

end Map

lemma odd_left (p a) : odd (J.left p a) = J.left p (odd a) := by
  rw [odd_eq_map]
  exact J.map_left J (-LinearMap.id) (fun _ h => h.neg) (fun _ h => h.neg) ..

lemma odd_right (q a) : odd (J.right q a) = J.right q (odd a) := (-J).odd_left ..

namespace Respects
variable {J K} {f : F →ₗ[ℝ] E} (hf : K.Respects J f)
include hf

lemma pull_left (p a) : pull f (J.left p a) = K.left p (pull f a) := by
  rw [pull_eq_map]
  exact J.map_left K (pre f) (fun _ h => h.comp hf) (fun _ h => h.comp hf) ..

lemma pull_right (q a) : pull f (J.right q a) = K.right q (pull f a) :=
  hf.neg_both.pull_left ..

lemma left (ha : J.Left p a) : K.Left p (pull f a) := by
  rw [Left,Tint.deg_iff, ← hf.pull_left,ha.eq]

lemma right (ha : J.Right q a) : K.Right q (pull f a) := hf.neg_both.left ha

lemma both (ha : J.Both p q a) : K.Both p q (pull f a) := ⟨hf.left ha.left,hf.right ha.right⟩

lemma high (ha : J.High p a) : K.High p (pull f a) :=
  fun i hi => by rw [←hf.pull_left,ha i hi,map_zero]

end Respects

/-! ### Conjugation -/

lemma bar_both (ha : J.Both p q a) : J.Both q p (bar a) := by
  refine J.both_induction (fun p q a => J.Both q p (bar a)) ?_ ?_ ?_ ?_ ?_ ha
  · intros; rw [map_zero]; exact J.bi.both_zero ..
  · intro; rw [bar_smul,map_one]; exact J.bi.both_one.smul _
  · intros; rw [map_add]; exact Tint.Bi.Both.add ‹_› ‹_›
  · intro p q l a hl _ ih
    rw [map_mul,bar_of]; exact (hl.bar.both.mul ih).congr (zero_add q) rfl
  · intro p q l a hl _ ih
    rw [map_mul,bar_of]; exact (hl.bar.both.mul ih).congr rfl (zero_add p)

lemma bar_left (p a) : bar (J.left p a) = J.right p (bar a) :=
  J.bi.map_left _ _ (fun _ _ _ h => (J.bar_both h).right) ..

lemma bar_right (q a) : bar (J.right q a) = J.left q (bar a) := by simpa using (-J).bar_left q a

lemma right_bar (ha : J.Left p a) : J.Right p (bar a) := by
  rw [Right,Tint.deg_iff, ← bar_left,ha.eq]

lemma left_bar (ha : J.Right q a) : J.Left q (bar a) := by
  rw [Left,Tint.deg_iff, ← bar_right,ha.eq]

/-! ### Pullback by scalars -/

private lemma powstep (x : ℂ) (hp : 0 ≤ p) : x ^ (1+p) = x * x ^ p := by
  lift p to ℕ using hp
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast,zpow_natCast,pow_add,pow_one]

lemma map_scale {x y : ℂ}
    {f : Cov E →ₗ[ℂ] Cov E} (hb : ∀ l, J.Blue l → f l = x • l)
    (hr : ∀ l, J.Red l → f l = y • l) (ha : J.Both p q a) :
    Blade.map f a = (x ^ p * y ^ q) • a := by
  refine J.both_induction (fun p q a => Blade.map f a = (x ^ p * y ^ q) • a)
    (by simp) (by simp) ?_ ?_ ?_ ha
  · intros; simp [*,smul_add]
  · intro p q l a hl ha ih
    rcases lt_or_ge p 0 with h|h
    · rw [ha.left.eq_zero_of_neg h]; simp
    rw [map_mul,map_of,hb _ hl,map_smul,ih,smul_mul_assoc,mul_smul_comm,
      smul_smul,powstep _ h,mul_assoc]
  · intro p q l a hl ha ih
    rcases lt_or_ge q 0 with h|h
    · rw [ha.right.eq_zero_of_neg h]; simp
    rw [map_mul,map_of,hr _ hl,map_smul,ih,smul_mul_assoc,mul_smul_comm,
      smul_smul,powstep _ h,mul_left_comm y]

lemma pull_act (z : ℂ) (ha : J.Both p q a) :
    pull (J.act z) a = (z ^ p * conj z ^ q) • a := by
  rw [pull_eq_map]
  exact J.map_scale
    (fun _ hl => LinearMap.ext (hl.map_act z)) (fun _ hl => LinearMap.ext (hl.map_act z)) ha

lemma pull_i (ha : J.Both p q a) : pull J.i a = I ^ (p - q) • a := by
  rw [← J.act_I,J.pull_act I ha,conj_I, ← inv_I, zpow_sub₀ I_ne_zero, inv_zpow,div_eq_mul_inv]

/-! ### Contractions -/

section
variable {J} {u : CVec E}

lemma Plus.both (h : J.Plus u) (ha : J.Both p q a) : J.Both (p-1) q (contract u a) := by
  refine J.both_induction (fun p q a => J.Both (p-1) q (contract u a)) ?_ ?_ ?_ ?_ ?_ ha
  · intros; rw [map_zero]; exact J.bi.both_zero ..
  · intro; rw [map_smul,contract_one,smul_zero]; exact J.bi.both_zero ..
  · intros; rw [map_add]; exact Tint.Bi.Both.add ‹_› ‹_›
  · intro p q l a hl ha ih
    rw [contract_of_mul, show 1+p-1 = p by omega]
    exact (ha.smul _).sub ((hl.both.mul ih).congr (by omega) (zero_add q))
  · intro p q l a hl ha ih
    rw [contract_of_mul,h l hl,zero_smul,zero_sub]
    exact ((hl.both.mul ih).congr (zero_add _) rfl).neg

lemma Minus.both (h : J.Minus u) (ha : J.Both p q a) : J.Both p (q-1) (contract u a) :=
  J.neg_both.mp (((J.neg_plus u).mpr h).both (J.neg_both.mpr ha))

lemma Plus.contract_left (h : J.Plus u) (p a) :
    contract u (J.left p a) = J.left (p-1) (contract u a) :=
  J.bi.map_left_shift _ _ (-1) (fun _ _ _ ha => (h.both ha).left) p a

lemma Plus.contract_right (h : J.Plus u) (p a) :
    contract u (J.right p a) = J.right p (contract u a) :=
  J.bi.swap.map_left _ _ (fun _ _ _ ha => (h.both ha.swap).right) p a

lemma Minus.contract_left (h : J.Minus u) (p a) :
    contract u (J.left p a) = J.left p (contract u a) :=
  J.bi.map_left _ _ (fun _ _ _ ha => (h.both ha).left) p a

lemma Minus.contract_right (h : J.Minus u) (p a) :
    contract u (J.right p a) = J.right (p-1) (contract u a) :=
  J.bi.swap.map_left_shift _ _ (-1) (fun _ _ _ ha => (h.both ha.swap).right) p a

lemma Plus.left (h : J.Plus u) (ha : J.Left p a) :
    J.Left (p-1) (contract u a) := by rw [Left,Tint.deg_iff,← h.contract_left,ha.eq]

lemma Plus.right (h : J.Plus u) (ha : J.Right p a) :
    J.Right p (contract u a) := by rw [Right,Tint.deg_iff,← h.contract_right,ha.eq]

lemma Minus.left (h : J.Minus u) (ha : J.Left p a) :
    J.Left p (contract u a) := by rw [Left,Tint.deg_iff,← h.contract_left,ha.eq]

lemma Minus.right (h : J.Minus u) (ha : J.Right p a) :
    J.Right (p-1) (contract u a) := by rw [Right,Tint.deg_iff,← h.contract_right,ha.eq]

lemma Plus.contract_eq_zero (h : J.Plus u) (ha : J.Left 0 a) : contract u a = 0 :=
  (h.left ha).eq_zero_of_neg (by decide)

lemma Minus.contract_eq_zero (h : J.Minus u) (ha : J.Right 0 a) : contract u a = 0 :=
  (h.right ha).eq_zero_of_neg (by decide)

lemma Plus.high (h : J.Plus u) (ha : J.High p a) : J.High (p-1) (contract u a) := by
  intro i hi
  simpa [ha (i+1) (by omega)] using (h.contract_left (i+1) a).symm

lemma Minus.high (h : J.Minus u) (ha : J.High p a) : J.High p (contract u a) :=
  fun _ hi => by rw [← h.contract_left,ha _ hi,map_zero]

end

lemma high_contract (u : CVec E) (ha : J.High p a) : J.High (p-1) (contract u a) := by
  rw [← J.vec_split u,map_add,LinearMap.add_apply]
  exact ((J.plus_proj u).high ha).add (((J.minus_proj u).high ha).mono (by omega))

lemma right_contract (u : CVec E) (ha : J.Right 0 a) : J.Right 0 (contract u a) := by
  rw [← J.vec_split u,map_add,LinearMap.add_apply,(J.minus_proj u).contract_eq_zero ha,add_zero]
  exact (J.plus_proj u).right ha

lemma right_cut (v) (ha : J.Right 0 a) : J.Right 0 (cut v a) := by
  rw [cut_eq]; exact J.right_contract _ ha

lemma high_cut (v) (ha : J.High p a) : J.High (p-1) (cut v a) := by
  rw [cut_eq]; exact J.high_contract _ ha

lemma cut_split (v a) : cut v a = contract (J.plus v) a + contract (J.minus v) a := by
  rw [cut_eq,← J.plus_add_minus v,map_add,LinearMap.add_apply]

lemma contract_plus (v a) :
    contract (J.plus v) a = (2:ℂ)⁻¹ • (cut v a - I • cut (J.i v) a) := by
  simp [plus_eq,cut_eq]

lemma contract_minus (v a) :
    contract (J.minus v) a = (2:ℂ)⁻¹ • (cut v a + I • cut (J.i v) a) := by
  simp [minus_eq,cut_eq]

lemma bar_contract_plus (v a) :
    bar (contract (J.plus v) a) = contract (J.minus v) (bar a) := by
  rw [contract_plus,bar_smul,map_sub,bar_smul,conj_I,neg_smul,sub_neg_eq_add,contract_minus,
    cut_bar,cut_bar,map_inv₀,map_ofNat]

lemma bar_contract_minus (v a) :
    bar (contract (J.minus v) a) = contract (J.plus v) (bar a) := by
  simpa using (congrArg bar (J.bar_contract_plus v (bar a))).symm

lemma plus_of_right (v) (ha : J.Right 0 a) : contract (J.plus v) a = cut v a := by
  rw [J.cut_split,(J.minus_mem v).contract_eq_zero ha,add_zero]

lemma cut_act_of_right (z v) (ha : J.Right 0 a) : cut (J.act z v) a = z • cut v a := by
  rw [← J.plus_of_right _ ha,plus_act,map_smul,LinearMap.smul_apply,plus_of_right _ _ ha]

variable {J K} in
lemma Respects.plus_pull {f : F →ₗ[ℝ] E} (hf : K.Respects J f) (v a) :
    contract (K.plus v) (pull f a) = pull f (contract (J.plus (f v)) a) := by
  rw [pull_eq_map,contract_map,hf.plus_pre]

variable {J K} in
lemma Respects.minus_pull {f : F →ₗ[ℝ] E} (hf : K.Respects J f) (v a) :
    contract (K.minus v) (pull f a) = pull f (contract (J.minus (f v)) a) :=
  hf.neg_both.plus_pull ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn
