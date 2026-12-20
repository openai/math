module

public import OAI.NumberTheory.BSD.C02.Mark.Basic
import OAI.NumberTheory.BSD.C02.Mark.Soft
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/- Grouping words by type follows `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Direct`. -/

noncomputable section

open Filter OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.BSD.C02.Direct

variable {I : Type*} {U : Ultrafilter I}

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Hist (n : ℕ) := Bool → Fin (n + 1)
abbrev Fiber {n : ℕ} (h : Hist n) := {f : Word n // wordType f = h}

section Soft

variable {w : I → ℝ} {J H : Type} [Fintype J] [Fintype H]

lemma soft_empty [IsEmpty J] (w : I → ℝ) (c : J → WithBot (Cost U)) :
    Cost.soft w c = ⊥ := by
  simp [Cost.soft, Cost.mkB_bot]

lemma soft_const [Nonempty J] (w : I → ℝ) (x : WithBot (Cost U)) :
    Cost.soft w (fun _ : J => x) =
      x + ↑(Cost.mk U (fun i => w i * Real.log (Fintype.card J))) := by
  simp only [Cost.soft, ExtendedRiemannHypothesis.soft_const, Cost.mkB_add, Cost.mkB_coe, Cost.mkB_reprB]

lemma soft_le_card [Nonempty J] (hw : ∀ᶠ i in U, 0 ≤ w i)
    {c : ℝ} (hb : ∀ᶠ i in U, w i ≤ c) {x : WithBot (Cost U)} {f : J → WithBot (Cost U)}
    (hf : ∀ j, f j ≤ x) :
    Cost.soft w f ≤ x + ↑(Cost.real U (c * Real.log (Fintype.card J))) := by
  refine (Cost.soft_mono hw hf).trans ?_
  rw [soft_const, ← Cost.mk_const]
  refine add_le_add le_rfl (WithBot.coe_le_coe.mpr (Cost.mk_mono ?_))
  have hlog : 0 ≤ Real.log (Fintype.card J) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  exact hb.mono fun _ h => mul_le_mul_of_nonneg_right h hlog

lemma soft_fiberwise [DecidableEq H] (hw : ∀ᶠ i in U, 0 ≤ w i)
    (f : J → H) (c : J → WithBot (Cost U)) :
    Cost.soft w c = Cost.soft w
      (fun h => Cost.soft w (fun j : {j // f j = h} => c j.val)) := by
  conv_lhs => unfold Cost.soft
  simp_rw [ExtendedRiemannHypothesis.soft_fiberwise _ f]
  exact Cost.mkB_soft hw (fun h i =>
    ExtendedRiemannHypothesis.soft (w i) (fun j : {j // f j = h} => Cost.reprB (c j.val) i))

lemma mkB_nsmul (f : I → WithBot ℝ) (n : ℕ) :
    Cost.mkB U (fun i => n • f i) = n • Cost.mkB U f := by
  simpa using Cost.mkB_sum U (Finset.range n) (fun _ => f)

lemma nsmul_soft (hw : ∀ᶠ i in U, 0 ≤ w i)
    (c : J → WithBot (Cost U)) (n : ℕ) :
    n • Cost.soft w c = Cost.soft w (fun f : Fin n → J => ∑ i, c (f i)) := by
  rw [Cost.soft, ← mkB_nsmul]
  simp_rw [ExtendedRiemannHypothesis.nsmul_soft]
  rw [Cost.mkB_soft hw (fun (f : Fin n → J) i => ∑ j, Cost.reprB (c (f j)) i)]
  refine congrArg (Cost.soft w) (funext fun f => ?_)
  rw [Cost.mkB_sum U _ (fun j => Cost.reprB (c (f j)))]
  simp only [Cost.mkB_reprB]

def pot (w : I → ℝ) (c : Bool → WithBot (Cost U)) {n : ℕ} (h : Hist n) :=
  Cost.soft w (fun f : Fiber h => ∑ j, c (f.val j))

lemma pot_eq (w : I → ℝ) (c : Bool → WithBot (Cost U)) {n : ℕ}
    {h : Hist n} (f : Fiber h) :
    pot w c h = (∑ j, c (f.val j)) +
      ↑(Cost.mk U (fun i => w i * Real.log (Fintype.card (Fiber h)))) := by
  have : Nonempty (Fiber h) := ⟨f⟩
  rw [pot, ← soft_const]
  refine congrArg (Cost.soft w) (funext fun g => ?_)
  obtain ⟨e, he⟩ := perm_of_wordType_eq (g.property.trans f.property.symm)
  exact Fintype.sum_equiv e _ _ fun j => congrArg c (he j).symm

lemma soft_expand (hw : ∀ᶠ i in U, 0 ≤ w i) (c : Bool → WithBot (Cost U)) (n : ℕ) :
    n • Cost.soft w c = Cost.soft w (fun h : Hist n => pot w c h) := by
  rw [nsmul_soft hw]
  exact soft_fiberwise hw wordType _

lemma soft_fold {M : Type*} [AddCommMonoid M] (hw : ∀ᶠ i in U, 0 ≤ w i)
    {v : M → WithBot (Cost U)} (z : v 0 = ⊥)
    (add : ∀ x y, v (x + y) ≤ Cost.soft2 w (v x) (v y)) (f : J → M) :
    v (∑ j, f j) ≤ Cost.soft w (fun j => v (f j)) := by
  classical
  revert f
  refine Fintype.induction_subsingleton_or_nontrivial (P := fun J _ => ∀ f : J → M,
    v (∑ j, f j) ≤ Cost.soft w (fun j => v (f j))) J ?_ ?_
  · intro J _ _ f
    cases isEmpty_or_nonempty J
    · rw [Fintype.sum_empty, z]
      exact bot_le
    · rw [Fintype.sum_subsingleton f Classical.ofNonempty]
      exact Cost.le_soft hw (fun j => v (f j)) _
  · intro J _ _ ih f
    obtain ⟨x, y, h⟩ := exists_pair_ne J
    let g (j : J) := decide (x = j)
    have card (b : Bool) : Fintype.card {j // g j = b} < Fintype.card J := by
      cases b
      · exact Fintype.card_subtype_lt (x := x) (by simp [g])
      · exact Fintype.card_subtype_lt (x := y) (by simp [g, h])
    rw [← Fintype.sum_fiberwise g, Fintype.sum_bool, add_comm, soft_fiberwise hw g]
    refine (add _ _).trans ?_
    unfold Cost.soft2
    refine Cost.soft_mono hw fun b => ?_
    have hf := ih _ (card b) (fun j => f j.val)
    cases b <;> exact hf

end Soft

lemma eventual_tax {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * Real.log (Fintype.card (Hist n)) ≤ n • ε := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_bits_types Bool (div_pos (div_pos he hc) hl)] with n hn
  change Real.log (Nat.card (Hist n)) / Real.log 2 ≤ _ at hn
  rw [Nat.card_eq_fintype_card, div_le_iff₀ hl, mul_right_comm, div_mul_cancel₀ _ hl.ne'] at hn
  rw [mul_comm, ← le_div_iff₀ hc, nsmul_eq_mul, mul_comm, mul_div_right_comm]
  exact hn

lemma le_of_tax {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 0 < k)
    {x y : WithBot (Cost U)}
    (h : ∀ m : ℕ, (k * m) • x ≤ (k * m) • y +
      ↑(Cost.real U (c * Real.log (Fintype.card (Hist (k * m)))))) :
    x ≤ y := by
  cases x
  · exact bot_le
  rename_i x
  cases y
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have h₁ := h 1
    rw [Nat.mul_one, ← WithBot.coe_nsmul, succ_nsmul, succ_nsmul,
      WithBot.add_bot, WithBot.bot_add] at h₁
    exact False.elim (WithBot.coe_ne_bot (le_bot_iff.mp h₁))
  rename_i y
  refine WithBot.coe_le_coe.mpr (Cost.le_of_forall_pos fun ε he => ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventual_tax hc he)
  let m := N + 1
  have e : N ≤ k * m := Nat.le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left m hk)
  apply (nsmul_le_nsmul_iff_right (Nat.mul_pos hk (Nat.succ_pos N)).ne').mp
  rw [smul_add, ← map_nsmul]
  refine le_trans ?_ (add_le_add le_rfl (Cost.real_le_real.mpr (hN _ e)))
  rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_nsmul, WithBot.coe_nsmul]
  exact h m

lemma le_of_coe_lt {x y : WithBot (Cost U)}
    (h : ∀ c : Cost U, ↑c < x → ↑c ≤ y) : x ≤ y := by
  cases x
  · exact bot_le
  rename_i x
  have a (ε : ℝ) (he : 0 < ε) := h (x - Cost.real U ε)
    (WithBot.coe_lt_coe.mpr (sub_lt_self x (Cost.real_pos.mpr he)))
  clear h
  cases y
  · exact False.elim (WithBot.coe_ne_bot (le_bot_iff.mp (a 1 one_pos)))
  exact WithBot.coe_le_coe.mpr (Cost.le_of_forall_pos fun ε he =>
    sub_le_iff_le_add.mp (WithBot.coe_le_coe.mp (a ε he)))

/-! ## Tagged tables and sorting

Represent a binary direct sum using an explicit two-letter tag on the site
set; this captures every input to `Ink.Sharp.direct` by support matching.
Then in powers both marks see the whole word, so masking to a single type
is a face. Also, sorting each word by a word-dependent permutation (control
on rack legs, embedding on ordinary format) identifies this piece with the
product of one word tile and a diagonal.
-/

open scoped Classical

structure Sites (U : Ultrafilter I) where
  s : I → Finset Arena2
  zero : ∀ i, 0 ∈ s i
  bounded : ∃ B : ℝ, ∀ᶠ i in U, ∀ v ∈ s i, ‖v‖ ≤ B

lemma Sites.nonempty (S : Sites U) (i : I) : (S.s i).Nonempty :=
  ⟨0, S.zero i⟩

abbrev Sites.tag (S : Sites U) (A : Slot) (i : I) : Format Arena2 :=
  Format.shared (S.s i) (S.nonempty i) A

abbrev Sites.w (S : Sites U) (i : I) : ℝ := HeckeWeil.T.width (S.s i)

variable {K : Type} [Field K] {D : Catalog Arena2} {R : Rack D}
variable {C : Canvas I K} {a : ℝ}

structure Table (C : Canvas I K) (a : ℝ) (R : Rack D) where
  S : Sites C.U
  F : I → Format Arena2
  ok : ∀ᶠ i in C.U, wall a ∈ S.s i ∧ (F i).supp ⊆ ↑(S.s i)
  t : Bool → ∀ i, F i → R → K

abbrev cube (R : Rack D) (n : ℕ) := Rack.pi (fun _ : Fin n => R)

namespace Table

variable (T : Table C a R)

@[implicit_reducible] def letter (b : Bool) : Tile I K R := ⟨T.F, T.t b⟩

@[implicit_reducible] def total : Tile I K R where
  fmt i := T.S.tag (Slot.of Bool) i * T.F i
  data i x := T.t x.1 i x.2

lemma total_supp : ∀ᶠ i in C.U, (T.total.fmt i).supp ⊆ ↑(T.S.s i) := by
  filter_upwards [T.ok] with i hi
  simp only [total, Format.supp_mul]
  exact Set.union_subset (Format.supp_shared ..) hi.2

lemma total_near : T.total.Near C.U := by
  obtain ⟨B, h⟩ := T.S.bounded
  refine ⟨B, ?_⟩
  filter_upwards [h, T.total_supp] with i hi hs v hv
  exact hi v (hs hv)

/-- A genuinely separate pair is already equivalent to the tagged total. -/
lemma total_match (i : I)
    (h : ∀ v ∈ T.S.s i, ∀ x y, T.t false i x ≠ 0 → T.t true i y ≠ 0 →
      ¬(T.F i).rel v x y) :
    (T.F i).Match (T.total.fmt i) (T.t false i + T.t true i) (T.total.data i) := by
  let A := {p : Bool × T.F i // T.t p.1 i p.2 ≠ 0}
  refine ⟨A, fun p => p.val.2, fun p => p.val, ?_, ?_, ?_, ?_, ?_⟩
  · rintro v ⟨⟨b, x⟩, hx⟩ ⟨⟨d, y⟩, hy⟩
    refine ⟨fun r => ⟨fun hv => ?_, r⟩, And.right⟩
    cases b <;> cases d
    · rfl
    · exact (h v hv x y hx hy r).elim
    · exact (h v hv y x hy hx ((T.F i).view.symm r)).elim
    · rfl
  · intro x hx
    by_cases e : T.t false i x = 0
    · rw [Pi.add_apply, e, zero_add] at hx
      exact ⟨⟨(true, x), hx⟩, rfl⟩
    · exact ⟨⟨(false, x), e⟩, rfl⟩
  · exact fun x hx => ⟨⟨x, hx⟩, rfl⟩
  · exact fun p => (zero_add _).symm
  · rintro ⟨⟨b, x⟩, hx⟩
    change T.t false i x + T.t true i x = T.t b i x
    have no := fun r s => h 0 (T.S.zero i) x x r s ((T.F i).view.refl ..)
    cases b
    · have e : T.t true i x = 0 := by_contra (no hx)
      exact (congrArg (_ + ·) e).trans (add_zero _)
    · have e : T.t false i x = 0 := by_contra fun he => no he hx
      exact (congrArg (· + _) e).trans (zero_add _)

abbrev power (n : ℕ) : Tile I K (cube R n) :=
  Tile.pi (fun _ => T.total)

variable {n : ℕ}

abbrev word (f : Word n) : Tile I K (cube R n) :=
  Tile.pi (fun j => T.letter (f j))

abbrev read (i : I) (x : (T.power n).fmt i) : Word n :=
  fun j => (x j).1

lemma read_eq {i : I} {v : Arena2} {x y : (T.power n).fmt i}
    (hv : v ∈ T.S.s i) (r : ((T.power n).fmt i).rel v x y) :
    T.read i x = T.read i y :=
  funext fun j => (r j).1 hv

@[implicit_reducible] def piece (h : Hist n) : Tile I K (cube R n) where
  fmt := (T.power n).fmt
  data i x := if wordType (T.read i x) = h then (T.power n).data i x else 0

lemma sum_piece (n : ℕ) : ∑ h : Hist n, (T.piece h).data = (T.power n).data := by
  funext i x
  simp [piece, Finset.sum_apply]

lemma piece_empty (h : Hist n) [IsEmpty (Fiber h)] (i : I) : (T.piece h).data i = 0 := by
  funext x
  exact ite_eq_right (fun e => isEmptyElim (α := Fiber h) ⟨_, e⟩)

lemma piece_face (h : Hist n) (i : I) :
    ∃ w, ((T.power n).fmt i).view.Score w ∧
      (∀ x, (T.power n).data i x ≠ 0 → 0 ≤ w x) ∧
      ∀ x, (T.piece h).data i x = if w x = 0 then (T.power n).data i x else 0 := by
  let χ (f : Word n) : ℝ := if wordType f = h then 0 else 1
  refine ⟨fun x => χ (T.read i x), .site 0 ?_, ?_, ?_⟩
  · exact fun _ _ r => congrArg χ (T.read_eq (T.S.zero i) r)
  · intro x _
    unfold χ
    exact ite_nonneg le_rfl zero_le_one
  · intro x
    simp [piece, χ]

def cubePerm (R : Rack D) (e : Equiv.Perm (Fin n)) : (cube R n).Aut where
  pos := {
    toFun := fun i => ⟨e i.1, i.2⟩
    invFun := fun i => ⟨e.symm i.1, i.2⟩
    left_inv := by rintro ⟨j, b⟩; change (⟨e.symm (e j), b⟩ : Σ _ : Fin n, R.Pos) = _; simp
    right_inv := by rintro ⟨j, b⟩; change (⟨e (e.symm j), b⟩ : Σ _ : Fin n, R.Pos) = _; simp
  }
  kind_eq _ := rfl
  perm := {
    toFun := fun r j => r (e.symm j)
    invFun := fun r j => r (e j)
    left_inv := fun r => funext fun j => congrArg r (e.symm_apply_apply j)
    right_inv := fun r => funext fun j => congrArg r (e.apply_symm_apply j)
  }
  comm r i := by
    change R.get (r (e.symm (e i.1))) i.2 = R.get (r i.1) i.2
    rw [e.symm_apply_apply]

def σ (f g : Word n) : Equiv.Perm (Fin n) :=
  if e : wordType g = wordType f then (perm_of_wordType_eq e).choose else .refl _

variable {h : Hist n}

lemma letter_σ (f g : Fiber h) (j : Fin n) :
    f.val (σ f.val g.val j) = g.val j := by
  have e := g.property.trans f.property.symm
  rw [σ, dite_eq_left e]
  exact (perm_of_wordType_eq e).choose_spec j

def sorter (f : Fiber h) (i : I) (x : (T.piece h).fmt i) : (cube R n).Aut :=
  cubePerm R (σ f.val (T.read i x))

lemma sorter_control (f : Fiber h) :
    ∀ᶠ i in C.U, ∀ x y : (T.piece h).fmt i,
      ((T.piece h).fmt i).rel 0 x y ∨ ((T.piece h).fmt i).rel (wall a) x y →
      T.sorter f i x = T.sorter f i y := by
  filter_upwards [T.ok] with i hi x y r
  have e : T.read i x = T.read i y := r.elim
    (fun r => T.read_eq (T.S.zero i) r)
    (fun r => T.read_eq hi.1 r)
  rw [sorter, sorter, e]

variable [Nonempty (Fiber h)]

@[implicit_reducible] def diag (h : Hist n) [Nonempty (Fiber h)] :
    Tile I K (1 : Rack D) :=
  Tile.ordinary D (T.S.tag (Slot.of (Fiber h))) (fun _ _ => 1)

abbrev sorted (f : Fiber h) : Tile I K (cube R n) :=
  ((T.word f.val).prod (T.diag h)).via (Rack.Iso.rightUnit _)

abbrev letters (n : ℕ) (i : I) :=
  Format.pi (fun _ : Fin n => T.F i)

def pack (f : Fiber h) (i : I)
    (x : (T.sorted f).fmt i) : (T.power n).fmt i :=
  fun j =>
    let g : Fiber h := x.2
    (g.val j, x.1 (σ f.val g.val j))

lemma pack_score (f : Fiber h) (i : I)
    (x : (T.sorted f).fmt i) :
    ((T.power n).fmt i).score (T.pack f i x) = ((T.sorted f).fmt i).score x := by
  let e := σ f.val (x.2 : Fiber h).val
  change ∑ j, (0 + (T.F i).score (x.1 (e j))) = (∑ j, (T.F i).score (x.1 j)) + 0
  rw [add_zero]
  exact Fintype.sum_equiv e _ _ fun _ => zero_add _

lemma pack_rel (f : Fiber h) (i : I) (hF : (T.F i).supp ⊆ ↑(T.S.s i))
    (v : Arena2) (u z : (T.sorted f).fmt i) :
    ((T.power n).fmt i).rel v (T.pack f i u) (T.pack f i z) ↔
    ((T.sorted f).fmt i).rel v u z := by
  change ↥(T.letters n i) × Fiber h at u z
  obtain ⟨x, g⟩ := u
  obtain ⟨y, l⟩ := z
  let e (g : Fiber h) := σ f.val g.val
  change (∀ j, (v ∈ T.S.s i → g.val j = l.val j) ∧
    (T.F i).rel v (x (e g j)) (y (e l j))) ↔
      (∀ j, (T.F i).rel v (x j) (y j)) ∧ (v ∈ T.S.s i → g = l)
  by_cases hv : v ∈ T.S.s i
  · constructor
    · intro r
      have eq : g = l := Subtype.ext (funext fun j => (r j).1 hv)
      subst l
      exact ⟨(e g).surjective.forall.mpr (fun j => (r j).2), fun _ => rfl⟩
    · intro r
      have eq := r.2 hv
      subst l
      exact fun _ => ⟨fun _ => rfl, r.1 _⟩
  · have r (x y) : (T.F i).rel v x y :=
      (T.F i).view.rel_of_notMem (fun hv' => hv (hF hv')) x y
    exact iff_of_true
      (fun _ => ⟨fun hv' => (hv hv').elim, r _ _⟩)
      ⟨fun _ => r _ _, fun hv' => (hv hv').elim⟩

lemma pack_data (f : Fiber h) (i : I)
    (u : (T.sorted f).fmt i) :
    ((T.piece h).scramble (T.sorter f)).data i (T.pack f i u) =
      (T.sorted f).data i u := by
  change ↥(T.letters n i) × Fiber h at u
  obtain ⟨x, g⟩ := u
  let e := σ f.val g.val
  funext r
  change (if wordType g.val = h then _ else (0 : cube R n → K)) (fun j => r (e j)) = _
  rw [ite_eq_left g.property]
  change ∏ j, T.t (g.val j) i (x (e j)) (r (e j)) =
      (∏ j, T.t (f.val j) i (x j) (r j)) * 1
  rw [mul_one]
  exact Fintype.prod_equiv e _ _ fun j =>
    congrArg (fun b => T.t b i (x (e j)) (r (e j))) (letter_σ f g j).symm

lemma pack_cover (f : Fiber h) (i : I) (z : (T.power n).fmt i)
    (hz : ((T.piece h).scramble (T.sorter f)).data i z ≠ 0) :
    z ∈ Set.range (T.pack f i) := by
  have eq : wordType (T.read i z) = h := by
    by_contra he
    have hp : (T.piece h).data i z = 0 := ite_eq_right he
    exact hz (funext fun _ => congrFun hp _)
  let g : Fiber h := ⟨_, eq⟩
  let e := σ f.val g.val
  let x : T.letters n i := fun j => (z (e.symm j)).2
  refine ⟨(x, g), ?_⟩
  exact funext fun j => Prod.ext rfl
    (congrArg (fun j => (z j).2) (e.symm_apply_apply j))

lemma sorter_match (f : Fiber h) :
    ∀ᶠ i in C.U, ((T.sorted f).fmt i).Match
      (((T.piece h).scramble (T.sorter f)).fmt i)
      ((T.sorted f).data i)
      (((T.piece h).scramble (T.sorter f)).data i) := by
  filter_upwards [T.ok] with i hi
  exact Format.Emb.match_of (e := T.pack f i) ⟨T.pack_rel f i hi.2, T.pack_score f i⟩
    (T.pack_data f i) (T.pack_cover f i)

end Table

end OAI.NumberTheory.BSD.C02.Direct

end

/-! ## Price argument -/

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.T

namespace OAI.NumberTheory.BSD.C02.Direct

variable {I : Type*} {K : Type} [Field K] {D : Catalog Arena2} {R : Rack D}
variable {C : Canvas I K} {p q : Ink C D} {a b : ℝ}

section Erase

open Format

/-! Summation over a score-zero ordinary factor is free. -/

public lemma erase_cost [Price.ScoreRules] {c : Tariff K} (P : Price Arena2 c) (hna : ¬c.arch)
    {A F : Format Arena2} (hz : ∀ a, A.score a = 0) (t : ↥(A * F) → K)
    (u : F → K) (hu : ∀ x, u x = ∑ a, t (a, x)) :
    F.cost P u ≤ (A * F).cost P t := by
  have := c.full_of_nonarch hna
  let v (x : ↥(1 * F)) := u x.2
  have h : (1 * F).Match F v u :=
    (emb_oneMul F).match_equiv (fun _ => rfl)
  let B := A.expand.rescore 0 .zero
  have box : B.IsBox := A.isBox_expand
  let e (a : A) : B := A.embed a
  have he : A.Emb B e := ⟨A.rel_embed, fun a => (hz a).symm⟩
  have ef := he.prod (Emb.refl F)
  rw [← h.cost_eq P, (ef.match_extend t).cost_eq P]
  refine le_trans (cost_op P box isBox_one hna
    (M := Matrix.of (fun _ _ => (1 : K))) (b := 0)
    (ExtendedRiemannHypothesis.View.pure_const ..) ?_ ?_) (add_zero _).le
  · intro x y
    change c.scalar 1 ≤ ↑((0 : ℝ) + 0 - 0)
    simp
  · intro y x
    simp only [Matrix.of_apply, one_mul]
    refine (hu x).trans (Fintype.sum_of_injective e he.injective _ _ ?_
      (fun a => (ef.injective.extend_apply t 0 (a, x)).symm))
    intro d hd
    exact Function.extend_apply' _ _ _
      (fun ⟨z, eq⟩ => hd ⟨z.1, congrArg Prod.fst eq⟩)

end Erase

open scoped Classical

variable {L : Rack D}

/-! Bounded enclosures of placements, including racks. -/

namespace Sites

variable {U : Ultrafilter I}

def Sees (S : Sites U) (R : Rack D) (F : I → Format Arena2) :=
  ∀ᶠ i in U, (F i).supp ⊆ ↑(S.s i) ∧ ∀ j, D.site (R.kind j) ∈ S.s i

omit [Field K] in
lemma exists_sees {X : Tile I K R} {Y : Tile I K L}
    (hx : X.Near U) (hy : Y.Near U) (a b : ℝ) :
    ∃ S : Sites U, (∀ i, wall a ∈ S.s i) ∧ (∀ i, wall b ∈ S.s i) ∧
      S.Sees R X.fmt ∧ S.Sees L Y.fmt := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨e, he⟩ := hy
  let t := insert (0 : Arena2) (insert (wall a) (insert (wall b)
    (Set.range (fun j => D.site (R.kind j)) ∪ Set.range (fun j => D.site (L.kind j)))))
  have ht : t.Finite :=
    ((((Set.finite_range _).union (Set.finite_range _)).insert _).insert _).insert _
  let u i := t ∪ ((X.fmt i).supp ∪ (Y.fmt i).supp)
  have hu (i) : (u i).Finite :=
    ht.union ((X.fmt i).view.fin.union (Y.fmt i).view.fin)
  let s i := (hu i).toFinset
  have mem {i x} : x ∈ s i ↔ x ∈ u i := (hu i).mem_toFinset
  have bound : ∃ B : ℝ, ∀ᶠ i in U, ∀ v ∈ s i, ‖v‖ ≤ B := by
    obtain ⟨c, hc⟩ := (ht.image norm).bddAbove
    refine ⟨max c (max d e), ?_⟩
    filter_upwards [hd, he] with i hd he v hv
    rcases mem.mp hv with p | p
    · exact le_max_of_le_left (hc ⟨v, p, rfl⟩)
    refine le_max_of_le_right ?_
    exact p.elim (fun h => le_max_of_le_left (hd v h)) (fun h => le_max_of_le_right (he v h))
  have lift {i x} (hx : x ∈ t) : x ∈ s i := mem.mpr (.inl hx)
  refine ⟨⟨s, fun _ => lift (.inl rfl), bound⟩,
    fun _ => lift (.inr (.inl rfl)),
    fun _ => lift (.inr (.inr (.inl rfl))),
    .of_forall fun _ => ⟨fun _ h => mem.mpr (.inr (.inl h)),
      fun j => lift (.inr (.inr (.inr (.inl ⟨j, rfl⟩))))⟩,
    .of_forall fun _ => ⟨fun _ h => mem.mpr (.inr (.inr h)),
      fun j => lift (.inr (.inr (.inr (.inr ⟨j, rfl⟩))))⟩⟩

variable {S : Sites U} {F G : I → Format Arena2}

lemma Sees.cube (h : S.Sees R F) (n : ℕ) :
    S.Sees (cube R n) (fun i => Format.pi (fun _ : Fin n => F i)) := by
  filter_upwards [h] with i hi
  rw [Format.supp_pi]
  exact ⟨Set.iUnion_subset (fun _ => hi.1), fun j => hi.2 j.2⟩

lemma Sees.prod (h : S.Sees R F) (k : S.Sees L G) :
    S.Sees (R * L) (fun i => F i * G i) := by
  filter_upwards [h, k] with i hi ki
  rw [Format.supp_mul]
  refine ⟨Set.union_subset hi.1 ki.1, ?_⟩
  rintro (j|j)
  · exact hi.2 j
  · exact ki.2 j

lemma Sees.mark (h : S.Sees R F) (ha : ∀ i, wall a ∈ S.s i) :
    S.Sees R (fun i => Tile.tag a (Slot.of R.Aut) * F i) := by
  filter_upwards [h] with i hi
  rw [Format.supp_mul]
  refine ⟨Set.union_subset ((Format.supp_shared ..).trans ?_) hi.1, hi.2⟩
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact Set.insert_subset_iff.mpr ⟨S.zero i, Set.singleton_subset_iff.mpr (ha i)⟩

end Sites

lemma Sites.nn [WidthRules] {U : Ultrafilter I} (S : Sites U) :
    ∀ᶠ i in U, 0 ≤ S.w i :=
  .of_forall fun _ => width_nonneg _

/-! Soft folding property; holds on sets containing certain marks if
either original price (via ordinary rules), or previously sharp (tag
at all sites to soft-price, then erase tag using score-zero summation). -/

def Fold (p : Ink C D) (S : Sites C.U) :=
  ∀ {R : Rack D} {F}, S.Sees R F →
    ∀ {J : Type} [Fintype J] (x : J → ∀ i, F i → R → K),
    p.val (R := R) ⟨F, ∑ j, x j⟩ ≤ Cost.soft S.w (fun j => p.val (R := R) ⟨F, x j⟩)

/-- Pass folding through marking and tensoring with an auxiliary context.
This applies to the *older* price. -/
lemma Fold.with_context [WidthRules] {S : Sites C.U} (h : Fold p S)
    (ha : ∀ i, wall a ∈ S.s i)
    {X : Tile I K R} {Y : Tile I K L} (hx : S.Sees R X.fmt) (hy : S.Sees L Y.fmt)
    {J : Type} [Fintype J] (x : J → ∀ i, X.fmt i → R → K)
    (hs : ∑ j, x j = X.data) :
    p.d a (X.prod Y) ≤ Cost.soft S.w
      (fun j => p.d a ((⟨X.fmt, x j⟩ : Tile I K R).prod Y)) := by
  unfold Ink.d
  rw [Cost.soft_add_const S.nn]
  refine add_le_add ?_ le_rfl
  let Z := (X.prod Y).mark a
  let z (j : J) : ∀ i, Z.fmt i → ↥(R * L) → K :=
    (((⟨X.fmt, x j⟩ : Tile I K R).prod Y).mark a).data
  have hz : ∑ j, z j = Z.data := by
    funext i t r
    let r' := (t.1 : (R * L).Aut).perm.symm r
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    change ∑ j, x j i t.2.1 r'.1 * Y.data i t.2.2 r'.2 =
      X.data i t.2.1 r'.1 * Y.data i t.2.2 r'.2
    rw [← Finset.sum_mul, ← hs, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  have hZ : S.Sees (R * L) Z.fmt := (hx.prod hy).mark ha
  have hf := h hZ z
  rw [hz] at hf
  exact hf

lemma Sites.bound [WidthAPI] {U : Ultrafilter I} (S : Sites U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in U, S.w i ≤ c := by
  obtain ⟨B, h⟩ := S.bounded
  have hm : (0 : ℝ) < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  exact ⟨10 * max 1 B, mul_pos (by norm_num) hm,
    h.mono fun _ hi => arena2_width_ball hm.le (fun v hv => (hi v hv).trans (le_max_right ..))⟩

section Old

variable [Price.ScoreRules]

public lemma erase (hp : p.Sound) {A F : I → Format Arena2}
    (hz : ∀ i a, (A i).score a = 0)
    (t : ∀ i, ↥(A i * F i) → R → K) (u : ∀ i, F i → R → K)
    (hu : ∀ i x, u i x = ∑ a, t i (a, x)) :
    p.val (R := R) ⟨F, u⟩ ≤ p.val (R := R) ⟨fun i => A i * F i, t⟩ := by
  refine hp.test_mono (.of_forall fun i G l => ?_)
  have := C.full i
  simp only [Canvas.probe_cost, Format.cost_assoc]
  refine erase_cost (C.price i) (C.na i) (hz i) _ _ fun x => ?_
  rw [hu, map_sum]

lemma Table.add_le (T : Table C a R) (hp : p.Sharp a) :
    p.val (R := R) ⟨T.F, T.t false + T.t true⟩ ≤
      Cost.soft2 T.S.w (p.val (T.letter false)) (p.val (T.letter true)) := by
  have hle : p.val (R := R) ⟨T.F, T.t false + T.t true⟩ ≤ p.val T.total := by
    refine erase hp.toSound (A := T.S.tag (Slot.of Bool)) (fun _ _ => rfl)
      T.total.data _ (fun i x => ?_)
    change T.t false i x + T.t true i x = ∑ b : Bool, T.t b i x
    rw [Fintype.sum_bool, add_comm]
  let x (b : Bool) (i) (y : T.total.fmt i) :=
    if @Eq Bool y.1 b then T.t b i y.2 else 0
  have hx {b i y} (h : x b i y ≠ 0) : @Eq Bool y.1 b :=
    by_contra fun he => h (ite_eq_right he)
  have match_letter (b) : p.val (T.letter b) = p.val (R := R) ⟨T.total.fmt, x b⟩ := by
    refine hp.toSound.match_eq (.of_forall fun i => ?_)
    refine Format.Emb.match_of (e := fun y => (b, y)) ⟨?_, ?_⟩
      (fun _ => ite_eq_left rfl)
      (fun y hy => ⟨y.2, Prod.ext (hx hy).symm rfl⟩)
    · exact fun _ _ _ => ⟨fun h => h.2, fun h => ⟨fun _ => rfl, h⟩⟩
    · exact fun _ => zero_add _
  have sum : x false + x true = T.total.data := by
    funext i y
    change Bool × T.F i at y
    rcases y with ⟨b, y⟩
    change (if b = false then T.t false i y else 0) +
      (if b = true then T.t true i y else 0) = T.t b i y
    cases b <;> simp
  refine hle.trans (le_of_eq ?_)
  rw [match_letter, match_letter]
  have eq := hp.direct T.S.s T.S.bounded T.total.fmt (x false) (x true) (by
    filter_upwards [T.ok, T.total_supp] with i hi hs
    refine ⟨T.S.zero i, hi.1, hs, fun v hv y z hy hz r => ?_⟩
    exact Bool.noConfusion ((hx hy).symm.trans ((r.1 hv).trans (hx hz))))
  rw [sum] at eq
  exact eq

variable [WidthRules]

lemma fold_sharp (hp : p.Sharp a) (S : Sites C.U)
    (ha : ∀ i, wall a ∈ S.s i) : Fold p S := by
  intro R F h J _ x
  refine soft_fold S.nn (v := fun y => p.val (R := R) ⟨F, y⟩) ?_ ?_ x
  · exact (hp.eq_bot _).mpr (.of_forall fun _ => rfl)
  · intro y z
    let T : Table C a R :=
      ⟨S, F, h.mono (fun i hi => ⟨ha i, hi.1⟩), fun b => if b then z else y⟩
    exact T.add_le hp

lemma fold_orig (S : Sites C.U) : Fold (C.orig D) S := by
  intro R F h J _ x
  unfold Canvas.orig
  change Cost.mkB C.U (C.cashAt (R := R) ⟨F, ∑ j, x j⟩) ≤
    Cost.soft S.w (fun j => Cost.mkB C.U (C.cashAt (R := R) ⟨F, x j⟩))
  rw [← Cost.mkB_soft S.nn]
  apply Cost.mkB_mono
  filter_upwards [h] with i hi
  let G := F i * R.format
  have hs : G.supp ⊆ ↑(S.s i) := by
    rw [show G = F i * R.format from rfl, Format.supp_mul]
    refine Set.union_subset hi.1 (R.format_supp.trans ?_)
    rintro _ ⟨j, rfl⟩
    exact hi.2 j
  let f (j) (t : G) := x j i t.1 t.2
  refine le_trans ?_ (Format.cost_sum_le_soft (C.price i) (C.na i) G (S.nonempty i) hs f)
  apply le_of_eq
  change G.cost (C.price i) (fun t => (∑ j, x j) i t.1 t.2) = _
  refine congrArg (G.cost (C.price i)) (funext fun t => ?_)
  simp only [Finset.sum_apply, f]

lemma fold_start (st : p.Start a) :
    ∃ b : ℝ, ∀ S : Sites C.U, (∀ i, wall b ∈ S.s i) → Fold p S := by
  rcases st with rfl | ⟨b, _, hp⟩
  · exact ⟨a, fun S _ => fold_orig S⟩
  · exact ⟨b, fold_sharp hp⟩

end Old

/-! ## The new price on binary tagged sums -/

namespace Table

variable (T : Table C a R) {n : ℕ}

abbrev total_soft (q : Ink C D) := Cost.soft T.S.w (fun b => q.val (T.letter b))

variable [Price.ScoreRules]

lemma val_diag (hq : q.Sound) (h : Hist n) [Nonempty (Fiber h)] :
    q.val (T.diag h) =
      ↑(Cost.mk C.U (fun i => T.S.w i * Real.log (Fintype.card (Fiber h)))) := by
  rw [diag, hq.ordinary, ← Cost.mkB_coe]
  refine Cost.mkB_congr (.of_forall fun i => ?_)
  exact Format.cost_shared_ones (C.price i) (C.na i) (T.S.nonempty i)
    (Slot.of (Fiber h))

lemma val_piece (hq : q.Ready a) (h : Hist n) :
    q.val (T.piece h) = pot T.S.w (fun b => q.val (T.letter b)) h := by
  cases isEmpty_or_nonempty (Fiber h)
  · rw [pot, soft_empty]
    exact (hq.eq_bot _).mpr (.of_forall (T.piece_empty h))
  let f : Fiber h := Classical.ofNonempty
  have ctrl := hq.control (T.piece h) (T.sorter f)
    ((T.sorter_control f).mono fun _ hi x y _ _ => hi x y)
  have hm : q.val (T.sorted f) = q.val ((T.piece h).scramble (T.sorter f)) :=
    hq.toSound.match_eq (T.sorter_match f)
  rw [← ctrl, ← hm, sorted, hq.via, hq.prod, word, hq.toSound.pi,
    T.val_diag hq.toSound, pot_eq _ _ f]

variable [WidthAPI]

lemma budget (hq : q.Ready a) (n : ℕ) :
    n • T.total_soft q =
      Cost.soft T.S.w (fun h : Hist n => q.val (T.piece h)) := by
  rw [total_soft, soft_expand T.S.nn]
  exact congrArg _ (funext fun h => (T.val_piece hq h).symm)

lemma lower (hq : q.Ready a) :
    T.total_soft q ≤ q.val T.total := by
  obtain ⟨c, hc, hb⟩ := T.S.bound
  refine le_of_tax hc Nat.one_pos fun n => ?_
  rw [Nat.one_mul, T.budget hq, ← hq.toSound.pow]
  exact soft_le_card T.S.nn hb (fun h =>
    hq.toSound.face (T.power n).fmt (T.power n).data (T.piece h).data
      (.of_forall (T.piece_face h)))

lemma upper (st : p.Start a) (hq : q.Ready a) (cover : q.Cover p a) (wit : q.Witness p a) :
    q.val T.total ≤ T.total_soft q := by
  refine le_of_coe_lt fun d hd => ?_
  obtain ⟨k, hk, L, Y, hY, ne, hw⟩ := wit T.total T.total_near d hd
  -- Enclose the witness and all its repetitions in uniformly bounded sites.
  obtain ⟨b, hb⟩ := fold_start st
  obtain ⟨S, ha, hb', hx, hy⟩ := Sites.exists_sees T.total_near hY a b
  obtain ⟨c, hc, hc'⟩ := S.bound
  refine le_of_tax hc hk fun m => ?_
  have hm : m • q.val Y ≠ ⊥ := by
    obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.mp ne
    rw [← hy, ← WithBot.coe_nsmul]
    exact WithBot.coe_ne_bot
  refine (WithBot.add_le_add_iff_right hm).mp ((hw m).trans ?_)

  -- Older price can fold over pieces, even with this context.
  let n := k * m
  have fold :
      p.d a ((T.total.pow n).prod (Y.pow m)) ≤
        Cost.soft S.w (fun h : Hist n => p.d a ((T.piece h).prod (Y.pow m))) :=
    Fold.with_context (hb S hb') ha (X := T.total.pow n) (Y := Y.pow m)
      (hx.cube n) (hy.cube m) (fun h => (T.piece h).data) (T.sum_piece n)
  refine fold.trans ?_
  rw [add_right_comm]
  refine soft_le_card S.nn hc' fun h => ?_

  -- Cover stops the comparison; each piece fits the total soft budget.
  refine (cover _).trans ?_
  rw [hq.prod, hq.toSound.pow, T.budget hq]
  exact add_le_add (Cost.le_soft T.S.nn (fun h => q.val (T.piece h)) h) le_rfl

end Table

lemma direct [Price.ScoreRules] [WidthAPI]
    (st : p.Start a) (hq : q.Ready a) (cover : q.Cover p a) (wit : q.Witness p a) :
    q.Sharp a where
  toSound := hq.toSound
  pos := hq.pos
  control := hq.control
  direct {R} s hb F x y h := by
    let s' i := insert 0 (s i)
    have hs' : ∀ᶠ i in C.U, s' i = s i :=
      h.mono fun _ hi => Finset.insert_eq_of_mem hi.1
    let S : Sites C.U := ⟨s', fun _ => Finset.mem_insert_self .., by
      obtain ⟨B, hB⟩ := hb
      refine ⟨B, ?_⟩
      filter_upwards [hB, hs'] with i hi e
      rwa [e]⟩
    have hs : ∀ᶠ i in C.U, S.s i = s i := hs'
    have ok : ∀ᶠ i in C.U, wall a ∈ S.s i ∧ (F i).supp ⊆ ↑(S.s i) := by
      filter_upwards [h, hs] with i hi e
      rw [e]
      exact ⟨hi.2.1, hi.2.2.1⟩
    let T : Table C a R := ⟨S, F, ok, fun b => if b then y else x⟩
    have hm : q.val (R := R) ⟨F, x + y⟩ = q.val T.total := by
      apply hq.toSound.match_eq
      filter_upwards [h, hs] with i hi e
      apply T.total_match
      intro v hv
      exact hi.2.2.2 v (e ▸ hv)
    have tagged : q.val T.total = T.total_soft q :=
      le_antisymm (T.upper st hq cover wit) (T.lower hq)
    rw [hm, tagged]
    have hw : Cost.mk C.U S.w = Cost.mk C.U (fun i => width (s i)) :=
      Cost.mk_congr (hs.mono fun _ hi => congrArg width hi)
    rw [← Cost.soft2_congr_width S.nn (.of_forall fun _ => width_nonneg _) hw,
      Table.total_soft, Cost.soft2]
    exact congrArg (Cost.soft S.w) (funext fun b => by cases b <;> rfl)

public theorem witnessAPI : Ink.WitnessAPI := ⟨direct⟩

end OAI.NumberTheory.BSD.C02.Direct
