module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Operators. Constructions on scales

`Op` is a bounded-operator predicate on maps on ambient data; thus
statements about a single operator acting at many regularities don't
have to mention level-by-level compatibility or dense cores.

`IsProj` describes a simultaneous projector on a scale. Its range at
each level gives the new scale `retract` (e.g. domain spaces of [V]
A3.1). For other common constructions see `shift`, `prod`, `pi`, `pull`.

`WriteBd` tracks projection cost, bounded of course by `cost`, more
precisely by one in the solid case (`solid_writeBd` in
`Sob.Scale.Matrix`). Useful e.g. for interpolation on ranges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

open scoped FastAdditive
open scoped ComplexConjugate
set_option autoImplicit false

@[expose] public section
noncomputable section

variable {E F G : Type}
  [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]
  [AddCommGroup G] [Module ℂ G]

/-- Complex-linearity and operator norm ≤ `C` from level `s` to level `t`
(in particular `0 ≤ C`). Nothing is required outside the space at level `s`. -/
structure Op (S : HScale E) (s : ℝ) (T : HScale F) (t : ℝ) (f : E → F) (C : ℝ) : Prop where
  add {x y} : S.Has s x → S.Has s y → f (x+y) = f x + f y
  smul (z : ℂ) {x} : S.Has s x → f (z • x) = z • f x
  bd {x r} : S.Bd s x r → T.Bd t (f x) (C*r)

variable (S : HScale E) (T : HScale F)

/-- Simultaneous real projector. -/
structure IsProj (P : E → E) : Prop where
  bounded (s : ℝ) : ∃ C, S.Op s S s P C
  fixed {x} : S.Reg x → P (P x) = P x
  real {x} : S.Reg x → S.bar (P x) = P (S.bar x)

/-- Explicit projection norm bound, for estimates uniform in families. -/
def WriteBd (s C : ℝ) : Prop :=
  ∀ ⦃a r⦄, Sq S.w s a r → S.Bd s (S.write a) (C*r)

lemma writeBd_cost (s : ℝ) : S.WriteBd s (S.cost s) := fun _ _ => S.bd_write

lemma reg_write {a} (ha : Moderate S.w a) : S.Reg (S.write a) :=
  let ⟨_, _, h⟩ := ha; (S.has_write h).reg

variable {S T} {s t r C C' : ℝ} {x y : E}

lemma Reg.common (hx : S.Reg x) (hy : S.Reg y) : ∃ s, S.Has s x ∧ S.Has s y :=
  let ⟨s, hs⟩ := hx; let ⟨t, ht⟩ := hy
  ⟨_, hs.lower (min_le_left s t), ht.lower (min_le_right s t)⟩

lemma WriteBd.nonneg (h : S.WriteBd s C) : 0 ≤ C := by
  simpa only [mul_one] using (h (sq_zero.mono zero_le_one)).nonneg

lemma WriteBd.mono (h : S.WriteBd s C) (le : C ≤ C') : S.WriteBd s C' :=
  fun _ _ ha => (h ha).mono (mul_le_mul_of_nonneg_right le ha.nonneg)

namespace Op

variable {f : E → F}

lemma has (h : S.Op s T t f C) (hx : S.Has s x) : T.Has t (f x) :=
  (h.bd hx.bd).has

lemma norm_le (h : S.Op s T t f C) (hx : S.Has s x) :
    T.norm t (f x) ≤ C * S.norm s x := (h.bd hx.bd).norm_le

lemma nonneg (h : S.Op s T t f C) : 0 ≤ C := by
  simpa only [mul_one] using (h.bd ((S.bd_zero s).mono zero_le_one)).nonneg

lemma mono (h : S.Op s T t f C) (le : C ≤ C') : S.Op s T t f C' := { h with
  bd hx := (h.bd hx).mono (mul_le_mul_of_nonneg_right le hx.nonneg)
}

lemma zero (h : S.Op s T t f C) : f 0 = 0 := by
  simpa only [zero_smul] using h.smul 0 (S.has_zero s)

lemma neg (h : S.Op s T t f C) (hx : S.Has s x) : f (-x) = -f x := by
  simpa only [neg_one_smul] using h.smul (-1) hx

lemma sub (h : S.Op s T t f C) (hx : S.Has s x) (hy : S.Has s y) :
    f (x-y) = f x - f y := by
  rw [sub_eq_add_neg, h.add hx hy.neg, h.neg hy, sub_eq_add_neg]

lemma comp {U : HScale G} {u} {g : F → G}
    (hg : T.Op t U u g C') (hf : S.Op s T t f C) : S.Op s U u (g ∘ f) (C'*C) where
  add hx hy := by simp only [Function.comp_apply, hf.add hx hy, hg.add (hf.has hx) (hf.has hy)]
  smul z _ hx := by simp only [Function.comp_apply, hf.smul z hx, hg.smul z (hf.has hx)]
  bd hx := by rw [mul_assoc]; exact hg.bd (hf.bd hx)

end Op

variable (S)

lemma op_lower (le : t ≤ s) : S.Op s S t id 1 where
  add _ _ := rfl
  smul _ _ _ := rfl
  bd h := by rw [one_mul]; exact h.lower le

/-! ## Retractions -/

section Retract

/-- Subspace scale of fixed points of `P`: strengthen `ok`, update
synthesis by post-composing with `P`; the norm stays the same. -/
def retract (P : E → E) (h : S.IsProj P) : HScale E := { S with
  ok := fun x => S.ok x ∧ P x = x
  write := fun a => P (S.write a)
  write_add := by
    intro a b ha hb
    rw [S.write_add ha hb]
    obtain ⟨s, h₁, h₂⟩ := (S.reg_write ha).common (S.reg_write hb)
    exact (h.bounded s).choose_spec.add h₁ h₂
  write_smul := by
    intro z a ha
    rw [S.write_smul z ha]
    obtain ⟨s, hs⟩ := S.reg_write ha
    exact (h.bounded s).choose_spec.smul z hs
  ok_write := by
    intro a ha
    obtain ⟨s, hs⟩ := S.reg_write ha
    exact ⟨((h.bounded s).choose_spec.has hs).ok, h.fixed hs.reg⟩
  write_read := by
    intro x hx hm
    rw [S.write_read hx.1 hm]
    exact hx.2
  write_bdd := by
    intro s
    obtain ⟨C, hc⟩ := h.bounded s
    refine ⟨C * S.cost s, fun _ _ ha => ?_⟩
    rw [mul_assoc]
    exact (hc.bd (S.bd_write ha)).toSq
  bar_write := by
    intro a ha
    rw [h.real (S.reg_write ha), S.bar_write ha]
}

variable {S} {P : E → E} {h : S.IsProj P}

lemma retract_bd : (S.retract P h).Bd s x r ↔ S.Bd s x r ∧ P x = x :=
  ⟨fun hx => ⟨⟨hx.toSq, hx.ok.1⟩, hx.ok.2⟩,
   fun ⟨hx, e⟩ => ⟨hx.toSq, hx.ok, e⟩⟩

lemma retract_has : (S.retract P h).Has s x ↔ S.Has s x ∧ P x = x := by
  simp only [Has, retract_bd, exists_and_right]

lemma retract_norm : (S.retract P h).norm s x = S.norm s x := rfl

lemma Op.retract (hp : S.Op s S s P C) (h : S.IsProj P) : S.Op s (S.retract P h) s P C where
  add := hp.add
  smul := hp.smul
  bd hx := retract_bd.mpr ⟨hp.bd hx, h.fixed hx.has.reg⟩

lemma WriteBd.retract (hw : S.WriteBd s C) (hp : S.Op s S s P C') (h : S.IsProj P) :
    (S.retract P h).WriteBd s (C'*C) := by
  intro a r ha
  rw [mul_assoc]
  exact (hp.retract h).bd (hw ha)

lemma Proper.retract (hs : S.Proper) (h : S.IsProj P) : (S.retract P h).Proper := hs

end Retract

/-! ## Shift -/

section Shift

variable {I : Type} {w : I → ℝ} {a : I → ℂ} {c : ℝ}

lemma weight_term (hw : ∀ i, 1 ≤ w i) (i : I) :
    (w i ^ s * ‖weight w c a i‖)^2 = (w i ^ (s+c) * ‖a i‖)^2 := by
  rw [← norm_weight_sq, weight_add hw, norm_weight_sq]

lemma sq_weight (hw : ∀ i, 1 ≤ w i) :
    Sq w s (weight w c a) r ↔ Sq w (s+c) a r :=
  ⟨fun h => h.comp_inj Function.injective_id fun i => (weight_term hw i).ge,
   fun h => h.comp_inj Function.injective_id fun i => (weight_term hw i).le⟩

lemma Sq.unweight (hw : ∀ i, 1 ≤ w i) (c : ℝ) (h : Sq w s a r) :
    Sq w (s+c) (weight w (-c) a) r := by
  rwa [sq_weight hw, add_neg_cancel_right]

lemma Moderate.unweight (hw : ∀ i, 1 ≤ w i) (c : ℝ) (h : Moderate w a) :
    Moderate w (weight w (-c) a) :=
  let ⟨_, _, hs⟩ := h; (hs.unweight hw c).moderate

/-- Conjugate-reflect sequence. -/
def starSeq (a : S.Idx → ℂ) : S.Idx → ℂ := fun i => conj (a (S.flip i))

lemma weight_starSeq (c : ℝ) (a : S.Idx → ℂ) :
    weight S.w c (S.starSeq a) = S.starSeq (weight S.w c a) := by
  funext i
  simp only [starSeq, weight_apply, w_flip, Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- Shift by c: Bd at s ↔ Bd at s+c. -/
def shift (c : ℝ) : HScale E := { S with
  read := fun x => weight S.w c (S.read x)
  write := fun a => S.write (weight S.w (-c) a)
  read_injective := by
    intro x y e
    apply S.read_injective
    simpa only [weight_left S.one_le] using congrArg (weight S.w (-c)) e
  read_add := by intro x y; rw [S.read_add, map_add]
  read_smul := by intro z x; rw [S.read_smul, map_smul]
  read_bar := by intro x; rw [S.read_bar]; exact S.weight_starSeq _ _
  write_add := by
    intro a b ha hb
    rw [map_add]
    exact S.write_add (ha.unweight S.one_le c) (hb.unweight S.one_le c)
  write_smul := by
    intro z a ha
    rw [map_smul]
    exact S.write_smul z (ha.unweight S.one_le c)
  ok_write := fun ha => S.ok_write (ha.unweight S.one_le c)
  write_read := by
    intro x hx ha
    have hm := ha.unweight S.one_le c
    rw [weight_left S.one_le] at hm ⊢
    exact S.write_read hx hm
  write_bdd := fun s => ⟨S.cost (s+c), fun _ _ ha =>
    (sq_weight S.one_le).mpr (S.bd_write (ha.unweight S.one_le c)).toSq⟩
  bar_write := by
    intro a ha
    change _ = S.write (weight _ _ (S.starSeq a))
    rw [weight_starSeq]
    exact S.bar_write (ha.unweight S.one_le c)
}

variable {S}

lemma shift_bd : (S.shift c).Bd s x r ↔ S.Bd (s+c) x r :=
  ⟨fun h => ⟨(sq_weight S.one_le).mp h.toSq, h.ok⟩,
   fun h => ⟨(sq_weight S.one_le).mpr h.toSq, h.ok⟩⟩

lemma shift_has : (S.shift c).Has s x ↔ S.Has (s+c) x :=
  exists_congr fun _ => shift_bd

lemma shift_norm : (S.shift c).norm s x = S.norm (s+c) x :=
  congrArg Real.sqrt (tsum_congr fun _ => weight_term S.one_le _)

lemma Proper.shift (hs : S.Proper) (c : ℝ) : (S.shift c).Proper := hs

end Shift

/-! ## Products -/

section Products

variable {I J : Type} {w : I → ℝ} {v : J → ℝ} {p q : ℝ}

lemma Sq.tsum_le {a} (h : Sq w s a r) :
    (∑' i, (w i ^ s * ‖a i‖)^2) ≤ r^2 :=
  h.summable.tsum_le_of_sum_le h.sums

lemma sq_of_tsum_le {a} (h : Summable fun i => (w i ^ s * ‖a i‖)^2)
    (hr : 0 ≤ r) (le : (∑' i, (w i ^ s * ‖a i‖)^2) ≤ r^2) : Sq w s a r :=
  (sq_of_summable h).mono (Real.sqrt_le_iff.mpr ⟨hr, le⟩)

lemma Sq.elim {a b} (ha : Sq w s a p) (hb : Sq v s b q) :
    Sq (Sum.elim w v) s (Sum.elim a b) (p+q) := by
  let g (i) := ((Sum.elim w v i) ^ s * ‖Sum.elim a b i‖)^2
  have h := HasSum.sum (f := g) ha.summable.hasSum hb.summable.hasSum
  refine sq_of_tsum_le h.summable (add_nonneg ha.nonneg hb.nonneg) (h.tsum_eq.trans_le ?_)
  refine (add_le_add ha.tsum_le hb.tsum_le).trans ?_
  rw [add_sq]
  exact add_le_add (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg zero_le_two ha.nonneg) hb.nonneg)) le_rfl

variable {a : I ⊕ J → ℂ}

lemma Sq.inl (h : Sq (Sum.elim w v) s a r) : Sq w s (a ∘ Sum.inl) r :=
  h.comp_inj Sum.inl_injective fun _ => le_rfl

lemma Sq.inr (h : Sq (Sum.elim w v) s a r) : Sq v s (a ∘ Sum.inr) r :=
  h.comp_inj Sum.inr_injective fun _ => le_rfl

lemma Moderate.inl (h : Moderate (Sum.elim w v) a) : Moderate w (a ∘ Sum.inl) :=
  let ⟨_, _, hs⟩ := h; hs.inl.moderate

lemma Moderate.inr (h : Moderate (Sum.elim w v) a) : Moderate v (a ∘ Sum.inr) :=
  let ⟨_, _, hs⟩ := h; hs.inr.moderate

variable (T)

/-- Product (Hilbert norm). -/
def prod : HScale (E × F) where
  Idx := S.Idx ⊕ T.Idx
  countable := inferInstance
  w := Sum.elim S.w T.w
  read x := Sum.elim (S.read x.1) (T.read x.2)
  write a := (S.write (a ∘ Sum.inl), T.write (a ∘ Sum.inr))
  ok x := S.ok x.1 ∧ T.ok x.2
  bar x := (S.bar x.1, T.bar x.2)
  flip := Sum.map S.flip T.flip
  one_le := by
    rintro (i | i)
    · exact S.one_le i
    · exact T.one_le i
  flip_flip := by
    rintro (i | i)
    · exact congrArg Sum.inl (S.flip_flip i)
    · exact congrArg Sum.inr (T.flip_flip i)
  w_flip := by
    rintro (i | i)
    · exact S.w_flip i
    · exact T.w_flip i
  read_injective := by
    intro x y e
    exact Prod.ext
      (S.read_injective (funext fun i => congrFun e (.inl i)))
      (T.read_injective (funext fun i => congrFun e (.inr i)))
  read_add x y := by
    rw [Prod.fst_add, Prod.snd_add, S.read_add, T.read_add]
    funext i; cases i <;> rfl
  read_smul z x := by
    rw [Prod.smul_fst, Prod.smul_snd, S.read_smul, T.read_smul]
    funext i; cases i <;> rfl
  read_bar x := by
    change Sum.elim (S.read (S.bar _)) (T.read (T.bar _)) = _
    rw [S.read_bar, T.read_bar]
    funext i; cases i <;> rfl
  write_add ha hb := Prod.ext (S.write_add ha.inl hb.inl) (T.write_add ha.inr hb.inr)
  write_smul z _ ha := Prod.ext (S.write_smul z ha.inl) (T.write_smul z ha.inr)
  ok_write ha := ⟨S.ok_write ha.inl, T.ok_write ha.inr⟩
  write_read hx ha := Prod.ext (S.write_read hx.1 ha.inl) (T.write_read hx.2 ha.inr)
  write_bdd s := ⟨S.cost s + T.cost s, fun _ _ ha => by
    rw [add_mul]
    exact (S.bd_write ha.inl).toSq.elim (T.bd_write ha.inr).toSq⟩
  bar_write ha := Prod.ext (S.bar_write ha.inl) (T.bar_write ha.inr)

variable {S T} {u : E × F} {z : F}

lemma Bd.fst (h : (S.prod T).Bd s u r) : S.Bd s u.1 r :=
  ⟨h.toSq.inl, h.ok.1⟩

lemma Bd.snd (h : (S.prod T).Bd s u r) : T.Bd s u.2 r :=
  ⟨h.toSq.inr, h.ok.2⟩

lemma Bd.prod (hx : S.Bd s x p) (hz : T.Bd s z q) : (S.prod T).Bd s (x, z) (p+q) :=
  ⟨hx.toSq.elim hz.toSq, hx.ok, hz.ok⟩

lemma Has.fst (h : (S.prod T).Has s u) : S.Has s u.1 := h.bd.fst.has

lemma Has.snd (h : (S.prod T).Has s u) : T.Has s u.2 := h.bd.snd.has

lemma Has.prod (hx : S.Has s x) (hz : T.Has s z) : (S.prod T).Has s (x, z) :=
  (hx.bd.prod hz.bd).has

lemma prod_has : (S.prod T).Has s u ↔ S.Has s u.1 ∧ T.Has s u.2 :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prod h.2⟩

lemma Has.prod_norm_sq (h : (S.prod T).Has s u) :
    (S.prod T).norm s u ^ 2 = S.norm s u.1 ^ 2 + T.norm s u.2 ^ 2 := by
  rw [norm_sq, norm_sq, norm_sq]
  exact Summable.tsum_sum h.fst.summable h.snd.summable

lemma Proper.prod (hs : S.Proper) (ht : T.Proper) : (S.prod T).Proper := by
  intro R
  apply (((hs R).image Sum.inl).union ((ht R).image Sum.inr)).subset
  rintro (i | i) hi
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩

end Products

/-! ## Countable powers -/

section Rows

variable {ι I : Type} {w : I → ℝ} {a : ι × I → ℂ}

lemma Sq.row (h : Sq (fun p => w p.2) s a r) (i : ι) : Sq w s (a ∘ Prod.mk i) r :=
  h.comp_inj (Prod.mk_right_injective i) fun _ => le_rfl

lemma Moderate.row (h : Moderate (fun p => w p.2) a) (i : ι) : Moderate w (a ∘ Prod.mk i) :=
  let ⟨_, _, hs⟩ := h; (hs.row i).moderate

lemma sqNorm_sq {b : I → ℂ} :
    sqNorm w s b ^ 2 = ∑' i, (w i ^ s * ‖b i‖)^2 :=
  Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)

lemma Sq.rows_summable (h : Sq (fun p => w p.2) s a r) :
    Summable fun i => sqNorm w s (a ∘ Prod.mk i) ^ 2 := by
  simp_rw [sqNorm_sq]
  exact ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp h.summable).2

lemma Sq.rows_eq (h : Sq (fun p => w p.2) s a r) :
    sqNorm (fun p => w p.2) s a ^ 2 = ∑' i, sqNorm w s (a ∘ Prod.mk i) ^ 2 := by
  simp_rw [sqNorm_sq]
  exact h.summable.tsum_prod

lemma Sq.rows_le (h : Sq (fun p => w p.2) s a r) :
    (∑' i, sqNorm w s (a ∘ Prod.mk i) ^ 2) ≤ r^2 := by
  rw [← h.rows_eq, sqNorm_sq]
  exact h.tsum_le

lemma sq_rows {q : ι → ℝ} (ha : ∀ i, Sq w s (a ∘ Prod.mk i) (q i))
    (hq : Summable fun i => q i ^ 2) (hr : 0 ≤ r) (le : (∑' i, q i ^ 2) ≤ r^2) :
    Sq (fun p => w p.2) s a r := by
  let f (p : ι × I) := (w p.2 ^ s * ‖a p‖)^2
  have hf : 0 ≤ f := fun _ => sq_nonneg _
  have hrow : ∀ i, (∑' j, f (i, j)) ≤ q i ^ 2 := fun i => (ha i).tsum_le
  have ht := hq.of_nonneg_of_le (fun i => tsum_nonneg fun j => hf (i, j)) hrow
  have hs : Summable f :=
    (summable_prod_of_nonneg hf).mpr ⟨fun i => (ha i).summable, ht⟩
  exact sq_of_tsum_le hs hr (hs.tsum_prod.trans_le ((ht.tsum_le_tsum hrow hq).trans le))

lemma Sq.map_rows {J : Type} {v : J → ℝ} {b : ι × J → ℂ}
    (ha : Sq (fun p => w p.2) s a r) (hc : 0 ≤ C)
    (h : ∀ i q, Sq w s (a ∘ Prod.mk i) q → Sq v t (b ∘ Prod.mk i) (C*q)) :
    Sq (fun p => v p.2) t b (C*r) := by
  refine sq_rows (fun i => h i _ (sq_of_summable (ha.row i).summable)) ?_
    (mul_nonneg hc ha.nonneg) ?_
  · simp_rw [mul_pow]
    exact ha.rows_summable.mul_left _
  · simp_rw [mul_pow]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ha.rows_le (sq_nonneg _)

end Rows

/-- Countable power with Hilbert norm. -/
def pi (ι : Type) [Countable ι] : HScale (ι → E) where
  Idx := ι × S.Idx
  countable := inferInstance
  w i := S.w i.2
  read x i := S.read (x i.1) i.2
  write a i := S.write (a ∘ Prod.mk i)
  ok x := ∀ i, S.ok (x i)
  bar x i := S.bar (x i)
  flip i := (i.1, S.flip i.2)
  one_le i := S.one_le i.2
  flip_flip := fun i => Prod.ext rfl (S.flip_flip i.2)
  w_flip i := S.w_flip i.2
  read_injective := fun _ _ e =>
    funext fun i => S.read_injective (funext fun j => congrFun e (i, j))
  read_add x y := funext fun i => congrFun (S.read_add (x i.1) (y i.1)) i.2
  read_smul z x := funext fun i => congrFun (S.read_smul z (x i.1)) i.2
  read_bar x := funext fun i => congrFun (S.read_bar (x i.1)) i.2
  write_add ha hb := funext fun i => S.write_add (ha.row i) (hb.row i)
  write_smul z _ ha := funext fun i => S.write_smul z (ha.row i)
  ok_write ha i := S.ok_write (ha.row i)
  write_read hx ha := funext fun i => S.write_read (hx i) (ha.row i)
  write_bdd s := ⟨S.cost s, fun _ _ ha =>
    ha.map_rows (S.cost_nonneg s) fun _ _ h => (S.bd_write h).toSq⟩
  bar_write ha := funext fun i => S.bar_write (ha.row i)

section Pi

variable {S} {ι : Type} [Countable ι] {u : ι → E}

lemma Bd.eval (h : (S.pi ι).Bd s u r) (i : ι) : S.Bd s (u i) r :=
  ⟨h.toSq.row i, h.ok i⟩

lemma Has.eval (h : (S.pi ι).Has s u) (i : ι) : S.Has s (u i) :=
  (h.bd.eval i).has

lemma Has.pi_summable (h : (S.pi ι).Has s u) :
    Summable fun i => S.norm s (u i) ^ 2 := h.bd.toSq.rows_summable

lemma Has.pi_norm_sq (h : (S.pi ι).Has s u) :
    (S.pi ι).norm s u ^ 2 = ∑' i, S.norm s (u i) ^ 2 := h.bd.toSq.rows_eq

lemma bd_pi {q : ι → ℝ} (h : ∀ i, S.Bd s (u i) (q i))
    (hq : Summable fun i => q i ^ 2) :
    (S.pi ι).Bd s u (√(∑' i, q i ^ 2)) :=
  ⟨sq_rows (fun i => (h i).toSq) hq (Real.sqrt_nonneg _)
    (Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)).ge,
   fun i => (h i).ok⟩

lemma pi_has : (S.pi ι).Has s u ↔ (∀ i, S.Has s (u i)) ∧ Summable fun i => S.norm s (u i) ^ 2 :=
  ⟨fun h => ⟨h.eval, h.pi_summable⟩,
   fun h => (bd_pi (fun i => (h.1 i).bd) h.2).has⟩

lemma bd_pi_map {v : ι → F} (hu : (S.pi ι).Bd s u r) (hc : 0 ≤ C)
    (h : ∀ i q, S.Bd s (u i) q → T.Bd t (v i) (C*q)) :
    (T.pi ι).Bd t v (C*r) :=
  ⟨hu.toSq.map_rows hc (fun i q hq => (h i q ⟨hq, hu.ok i⟩).toSq),
   fun i => (h i r (hu.eval i)).ok⟩

lemma Op.pi {f : E → F} (h : S.Op s T t f C) (ι : Type) [Countable ι] :
    (S.pi ι).Op s (T.pi ι) t (fun u i => f (u i)) C where
  add hx hy := funext fun i => h.add (hx.eval i) (hy.eval i)
  smul z _ hx := funext fun i => h.smul z (hx.eval i)
  bd hx := bd_pi_map hx h.nonneg fun _ _ => h.bd

end Pi

section PiFinite

variable {S} {ι : Type} [Finite ι] {u : ι → E}

lemma pi_has_finite : (S.pi ι).Has s u ↔ ∀ i, S.Has s (u i) :=
  pi_has.trans ⟨And.left, fun h => ⟨h, .of_finite⟩⟩

lemma Proper.pi (h : S.Proper) (ι : Type) [Finite ι] :
    (S.pi ι).Proper :=
  fun R => ((Set.finite_univ (α := ι)).prod (h R)).subset fun _ hx => ⟨Set.mem_univ _, hx⟩

end PiFinite

lemma bd_pi_finite {S : HScale E} {ι : Type} [Fintype ι] {u : ι → E} {q : ι → ℝ}
    (h : ∀ i, S.Bd s (u i) (q i)) :
    (S.pi ι).Bd s u (√(∑ i, q i ^ 2)) := by
  simpa only [tsum_fintype] using bd_pi h .of_finite

/-! ## Transport -/

/-- Transport across isomorphism. -/
def pull (e : F ≃ₗ[ℂ] E) : HScale F where
  Idx := S.Idx
  countable := S.countable
  w := S.w
  one_le := S.one_le
  read := fun x => S.read (e x)
  write := fun a => e.symm (S.write a)
  ok := fun x => S.ok (e x)
  bar := fun x => e.symm (S.bar (e x))
  flip := S.flip
  flip_flip := S.flip_flip
  w_flip := S.w_flip
  read_injective := S.read_injective.comp e.injective
  read_add := by intro x y; rw [map_add, read_add]
  read_smul := by intro z x; rw [map_smul, read_smul]
  read_bar := by intro x; rw [e.apply_symm_apply, read_bar]
  write_add := by intro a b ha hb; rw [S.write_add ha hb, map_add]
  write_smul := by intro z a ha; rw [S.write_smul z ha, map_smul]
  ok_write := by intro a ha; rw [e.apply_symm_apply]; exact S.ok_write ha
  write_read := by intro x hx ha; rw [S.write_read hx ha, e.symm_apply_apply]
  write_bdd := fun s => ⟨S.cost s, by
    intro a r ha
    rw [e.apply_symm_apply]
    exact (S.bd_write ha).toSq⟩
  bar_write := by intro a ha; rw [e.apply_symm_apply, S.bar_write ha]

variable {S}

lemma pull_bd {e : F ≃ₗ[ℂ] E} {u} : (S.pull e).Bd s u r ↔ S.Bd s (e u) r :=
  ⟨fun h => ⟨h.toSq, h.ok⟩, fun h => ⟨h.toSq, h.ok⟩⟩

lemma pull_has {e : F ≃ₗ[ℂ] E} {u} : (S.pull e).Has s u ↔ S.Has s (e u) :=
  exists_congr fun _ => pull_bd

lemma pull_norm {e : F ≃ₗ[ℂ] E} {u} : (S.pull e).norm s u = S.norm s (e u) := rfl

lemma Proper.pull (h : S.Proper) (e : F ≃ₗ[ℂ] E) : (S.pull e).Proper := h

/-! ## Sequence scales and flat scales -/

section Seq

variable {ι : Type} [Countable ι] {w : ι → ℝ} {flip : ι → ι} {hw : ∀ i, 1 ≤ w i}
  {hf : Function.Involutive flip} {wf : ∀ i, w (flip i) = w i} {a : ι → ℂ}

lemma seq_bd : (seq w flip hw hf wf).Bd s a r ↔ Sq w s a r :=
  ⟨Bd.toSq, fun h => ⟨h, trivial⟩⟩

lemma seq_has :
    (seq w flip hw hf wf).Has s a ↔ Summable fun i => (w i ^ s * ‖a i‖)^2 :=
  has_iff.trans ⟨And.right, fun h => ⟨trivial, h⟩⟩

lemma seq_reg : (seq w flip hw hf wf).Reg a ↔ Moderate w a :=
  exists_congr fun _ => exists_congr fun _ => seq_bd

end Seq

lemma proper_of_finite (S : HScale E) [Finite S.Idx] : S.Proper :=
  fun _ => Set.toFinite _

/-- Flat scale on sequences (weights all 1). -/
def flat (ι : Type) [Countable ι] : HScale (ι → ℂ) :=
  seq (fun _ => 1) id (fun _ => le_rfl) (fun _ => rfl) (fun _ => rfl)

/-- Scalar. -/
def scalar : HScale ℂ :=
  (flat Unit).pull {
    toFun := fun z _ => z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun x => x ()
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

lemma flat_norm {ι : Type} [Countable ι] (a : ι → ℂ) :
    (flat ι).norm s a = √(∑' i, ‖a i‖^2) := by
  change √(∑' i, (1 ^ s * ‖a i‖)^2) = _
  simp only [Real.one_rpow, one_mul]

set_option backward.isDefEq.respectTransparency.types false in
lemma flat_has {ι : Type} [Countable ι] {a : ι → ℂ} :
    (flat ι).Has s a ↔ Summable fun i => ‖a i‖^2 := by
  simp only [flat, seq_has, Real.one_rpow, one_mul]

lemma scalar_has (s : ℝ) (z : ℂ) : scalar.Has s z :=
  pull_has.mpr (flat_has.mpr .of_finite)

lemma scalar_norm (s : ℝ) (z : ℂ) : scalar.norm s z = ‖z‖ := by
  change (flat Unit).norm s (fun _ => z) = _
  rw [flat_norm, tsum_fintype]
  simp

lemma scalar_bd {z : ℂ} : scalar.Bd s z r ↔ ‖z‖ ≤ r := by
  simp only [bd_iff, scalar_has, scalar_norm, true_and]

lemma scalar_proper : scalar.Proper :=
  letI : Finite scalar.Idx := inferInstanceAs (Finite Unit)
  proper_of_finite _

lemma scalar_bar (z : ℂ) : scalar.bar z = conj z := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
