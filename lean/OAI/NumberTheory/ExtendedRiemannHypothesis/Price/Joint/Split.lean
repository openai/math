module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Coupling
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut

/-!
# Splitting priced landscapes, and joint placement convexity

Main result: `Price.real_between`. We establish `Splits` (see `Joint.Coupling`)
for *billable* landscapes: normalized prices attained by tensors with
fixed sites (`S`) and moving sites (`M`).

* `splits`: amplify via tensor powers, split off leg `i`, and apply
  `split_step`. Amplification absorbs the folding cost (`W s * log 2`).
* `split_step`: boundary slopes follow by the movement bound (`pull_self`);
  otherwise apply the exterior decomposition `cut`. Since folding has
  small cost on the chosen scale, one summand retains high price at the
  target placement, so furnishes the new landscape.
* `HasCut.expensive`, `HasCut.pull`: the cut bounds precisely supply both
  branches of the pull inequality on that summand. If it uses the shift
  with the given sign, we get the option of pulling the moving leg to the
  endpoint `b`; with the opposite sign we can pull to `a`. Either outcome
  suffices for coupling.
* Thus joint convexity of price follows from `Splits.joint`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical

variable {S K A B R Y : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price W v)
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
  {T : A × Y → K} {U : (A × Y) × (R × R) → K}

lemma diagram (L : Layout S Y) (x z : S) {f g : A → R → B → K}
    (hf : ∀ i s k, v (f i s k) ≤ 1) (hg : ∀ j t k, v (g j t k) ≤ 1)
    (h : ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)) :
    p.val (((atom x A).prod L).prod (Layout.wire x z R)) U ≤
      p.val ((atom z A).prod L) T + p.val (Layout.wire x z B) (wire B K) := by
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract ((atom z A).prod (Layout.wire x z B))
    (fun q => ((q.2.1,q.1.1.2),q.2.2))
    (fun q => f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (fun _ _ _ h => ⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) ?_) (Layout.At.pure (s := z) ?_)) ?_ ?_
  · intro q q' e; dsimp only
    rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  · intro q q' e; dsimp only
    rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  · intro q
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..)
  · rintro ⟨⟨i,y⟩,s,t⟩
    simp [h, Fintype.sum_prod_type, wire, Finset.mul_sum]

variable {X : Type} [Finite X]

lemma val_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.val (L.prod (Layout.wire a b R)) (flipWire V) =
      p.val (L.prod (Layout.wire b a R)) V :=
  p.val_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
    (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩) (fun _ => rfl)

lemma real_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.real (L.prod (Layout.wire a b R)) (flipWire V) =
      p.real (L.prod (Layout.wire b a R)) V := by
  simp only [FlexPrice.real, val_flipWire]

variable [DecidableEq S]

include p in
private lemma self (a : S) : W {a,a} = 0 := by simpa using p.width_singleton a

lemma move_wire (L : Layout S X) (V : X × R × R → K) (a b x z : S) :
    p.real (L.prod (Layout.wire a b R)) V ≤
      p.real (L.prod (Layout.wire x z R)) V + (W {a,x} + W {z,b}) * log (Nat.card R) := by
  have h (x z b : S) (V : X × R × R → K) :
      p.real (L.prod (Layout.wire x b R)) V - p.real (L.prod (Layout.wire x z R)) V
      ≤ W {b,z} * log (Nat.card R) := by
    have ha c : L.prod (Layout.wire x c R) =
        ((L.prod (atom x R)).prod (atom c R)).comap (Equiv.prodAssoc ..).symm := by
      ext; exact and_assoc.symm
    rw [ha, ha, p.real_on_comap, p.real_on_comap]
    exact (le_abs_self _).trans (p.move_leg ..)
  have h' := h b x a (flipWire V)
  rw [real_flipWire, real_flipWire] at h'
  rw [Finset.pair_comm z b]
  linarith only [h', h x z b V]

variable {a b : S} {c : ℝ}

lemma HasCut.pull (L : Layout S Y) (hT : T ≠ 0) (hU : U ≠ 0)
    (hc : HasCut v T U (W {a,b}) c) {x : S} {t : ℝ} (ht : t ≤ 1)
    (hx : Between (fun a b => W {a,b}) a b x t) :
    let bill := p.real (((atom x A).prod L).prod (Layout.wire a b R)) U
      - W {a,b} * log (Nat.card R)
    bill ≤ p.real ((atom x A).prod L) T ∧
      bill ≤ p.real ((atom b A).prod L) T + (1-t) * c := by
  obtain ⟨B,_,_,f,g,hf,hg,hB,h⟩ := hc
  have key (z : S) :
      p.real (((atom x A).prod L).prod (Layout.wire a b R)) U ≤
        p.real ((atom z A).prod L) T + W {x,z} * log (Nat.card B)
          + (W {a,x} + W {z,b}) * log (Nat.card R) := by
    refine (move_wire p _ U a b x z).trans (add_le_add ?_ le_rfl)
    rw [← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hU,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact diagram p _ _ _ hf hg h
  dsimp only
  dsimp [Between] at hx
  constructor
  · have := key x
    rw [self p, hx.1, hx.2] at this
    linarith only [this]
  · have := key b
    rw [hx.1, hx.2, self p] at this
    linarith only [this, mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht)]

variable {M : Type}
open Function

noncomputable def placed (L : Layout (S ⊕ M) X) (z : M → S) :=
  L.map (Sum.elim id z)

/-- A landscape realizable up to shift and scale; these are closed under splitting. -/
def Billable (f : (M → S) → ℝ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (L : Layout (S ⊕ M) X) (T : X → K) (k r : ℝ),
    0 < k ∧ ∀ z, p.val (placed L z) T = ↑(k * f z + r)

variable {f : (M → S) → ℝ} {i : M} {L : Layout (S ⊕ M) Y}
  {k r ε : ℝ} {z₀ : M → S}

omit [DecidableEq S] [Finite Y] in
lemma placed_update (hi : Sum.inr i ∉ L.supp) (z : M → S) (b : S) :
    placed L (update z i b) = placed L z := by
  refine L.map_congr ?_
  rintro (x|j) hj
  · rfl
  · exact update_of_ne (fun (h : j = i) => hi (h ▸ hj)) ..

/-- If a branch of a cut is expensive at the target, realize the pull branch
as a billable landscape. -/
lemma HasCut.expensive (hk : 0 < k) (hT : T ≠ 0) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : HasCut v T U (W {a,b}) (k*c))
    (he : ↑(k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) ≤
      p.val (((atom (z₀ i) A).prod (placed L z₀)).prod (Layout.wire a b R)) U) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧ Pull (fun x y => W {x,y}) i a b c f g := by
  have hU : U ≠ 0 := fun h => (WithBot.bot_lt_coe _).not_ge
    (he.trans_eq (p.val_eq_bot.mpr h))
  let L' (z : M → S) := ((atom (z i) A).prod (placed L z)).prod (Layout.wire a b R)
  let r' := r + W {a,b} * log (Nat.card R)
  let g z := (p.real (L' z) U - r') / k
  have hg z : p.real (L' z) U = k * g z + r' :=
    (sub_eq_iff_eq_add).mp (mul_div_cancel₀ _ hk.ne').symm
  refine ⟨g, ?_, ?_, ?_⟩
  · refine ⟨_, inferInstance,
      ((atom (.inr i) A).prod L).prod (Layout.wire (.inl a) (.inl b) R),
      U, k, r', hk, fun z => ?_⟩
    simp only [placed, Layout.wire, Layout.map_prod, Layout.map_atom]
    change p.val (L' z) U = _
    rw [p.val_eq_real _ hU, hg]
  · rw [p.val_eq_real _ hU, WithBot.coe_le_coe] at he
    apply (mul_le_mul_iff_right₀ hk).mp
    have := hg z₀
    unfold L' r' at this
    linarith only [he, this]
  · intro z t ht hbt
    have h₁ := hc.pull p (placed L z) hT hU ht.2 hbt
    have h₂ := hf (update z i b)
    rw [placed_update hi, update_self] at h₂
    dsimp only at h₁
    rw [hf, h₂] at h₁
    have := hg z
    unfold L' r' at this
    constructor <;> apply (mul_le_mul_iff_right₀ hk).mp <;> linarith only [h₁.1,h₁.2,this]

lemma pull_self (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : W {a,b} * log (Nat.card A) ≤ k*c) :
    Pull (fun x y => W {x,y}) i a b c f f := by
  intro z t ht hx
  dsimp [Between] at hx
  refine ⟨le_rfl, (mul_le_mul_iff_right₀ hk).mp ?_⟩
  have h₁ := (abs_sub_le_iff.mp (p.move_leg_left (placed L z) T (z i) b)).1
  have h₂ := hf (update z i b)
  rw [placed_update hi, update_self] at h₂
  rw [hf, h₂, hx.2] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2)]

lemma split_step [Nonempty A]
    (hb : Billable p f) (hε : 0 < ε)
    (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.val ((atom (z i) A).prod (placed L z)) T = ↑(k * f z + r))
    (s : Finset S) (ha : a ∈ s) (hb' : b ∈ s)
    (hs : ((atom (z₀ i) A).prod (placed L z₀)).supp ⊆ s)
    (hl : W s * log 2 ≤ k * ε) (c : ℝ) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧
      (Pull (fun x y => W {x,y}) i a b c f g ∨ Pull (fun x y => W {x,y}) i b a (-c) f g) := by
  have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
  have hr z : p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r := by
    rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT, hf]
  rcases le_or_gt (W {a,b} * log (Nat.card A)) (k*c) with hc | hc
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inl (pull_self p hk hi hr hc)⟩
  rcases le_or_gt (W {b,a} * log (Nat.card A)) (k*(-c)) with hc' | hc'
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inr (pull_self p hk hi hr hc')⟩
  rw [Finset.pair_comm, mul_neg, neg_lt] at hc'
  obtain ⟨R,_,_,U,V,he,hU,hV⟩ := cut v T (abs_lt.mpr ⟨hc',hc⟩)
  have hw : (Layout.wire a b R).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb')))
  have h₁ := p.val_add_le ⟨a,ha⟩ ((Layout.supp_prod ..).trans (Set.union_subset hs hw))
      U (flipWire V)
  rw [he, p.val_tmul, hf, p.val_wire, ← WithBot.coe_add, val_flipWire] at h₁
  have h₂ := WithBot.coe_le_coe.mpr (show
      (k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) + W s * log 2 ≤
      k * f z₀ + r + W {a,b} * log (Nat.card R) from by linarith only [hl])
  rw [WithBot.coe_add] at h₂
  rcases le_max_iff.mp (WithBot.le_of_add_le_add_right WithBot.coe_ne_bot (h₂.trans h₁))
    with h₃ | h₃
  · obtain ⟨g,hg,he,hp⟩ := hU.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inl hp⟩
  · rw [Finset.pair_comm a b] at h₃ hV
    rw [← mul_neg] at hV
    obtain ⟨g,hg,he,hp⟩ := hV.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inr hp⟩

theorem splits : Splits (fun a b => W {a,b}) (Billable (M := M) p) := by
  intro f hb i a b z₀ c ε hε
  obtain ⟨X,_,L,T,k,r,hk,hf⟩ := id hb
  have : Nonempty X := by
    have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
    exact ⟨(Function.ne_iff.mp hT).choose⟩
  let s := insert a (insert b (placed L z₀).finite_supp.toFinset)
  have ha : a ∈ s := by simp [s]
  have hs := p.width_nonneg s ⟨a,ha⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (W s * log 2 / (k * ε))
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hl : W s * log 2 ≤ (n * k) * ε := by
    rw [mul_assoc]
    exact ((div_lt_iff₀ (by positivity)).mp hn).le
  obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩ := (L.pow n).exists_split (.inr i)
  have he z : (placed L z).pow n =
      ((atom (z i) A).prod (placed L' z)).comap e := by
    calc
      _ = placed (L.pow n) z := (Layout.map_pi ..).symm
      _ = _ := by rw [hL]; simp [placed]
  cases nonempty_fintype A
  apply split_step p (T := tpow T n ∘ e.symm) (r := n*r) hb hε (mul_pos hn₀ hk) hi
    _ s ha (by simp [s]) _ hl
  · intro z
    rw [← p.val_comap _ _ e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add, ← mul_assoc]
  · rw [← Layout.supp_comap _ e, ← he]
    intro x hx
    have := (placed L z₀).supp_pow n hx
    simp [s, this]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Joint

variable {S M K X : Type} [DecidableEq S] [Field K] [Finite X] {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price W v)

/-- Joint convexity along simultaneous motions with the same fraction of each distance. -/
public theorem real_between (L : Layout M X) (T : X → K) (a b z : M → S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i ∈ L.supp, W {a i,z i} = t * W {a i,b i} ∧ W {z i,b i} = (1-t) * W {a i,b i}) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map a) T + t * p.real (L.map b) T := by
  classical
  by_cases hT : T = 0
  · simp [hT]
  have hb : Billable p (fun x => p.real (L.map x) T) := by
    refine ⟨X, inferInstance, L.map Sum.inr, T, 1, 0, one_pos, fun x => ?_⟩
    rw [one_mul, add_zero, placed, ← Layout.map_comp]
    exact p.val_eq_real _ hT
  let modify (x : M → S) (i : M) := if i ∈ L.supp then x i else z i
  have he x : L.map (modify x) = L.map x := L.map_congr (fun i hi => ite_eq_left hi)
  rw [← he a, ← he b]
  refine (splits p).joint (self p) (fun _ _ => congrArg W (Finset.pair_comm ..))
    L.finite_supp.toFinset ht ?_ ?_ hb
  · intro i
    by_cases hi : i ∈ L.supp
    · simpa [Between, modify, hi] using h i hi
    · simp [Between, modify, hi, p.width_singleton]
  · intro i hi
    simp only [Set.Finite.mem_toFinset] at hi
    simp [modify, hi]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
