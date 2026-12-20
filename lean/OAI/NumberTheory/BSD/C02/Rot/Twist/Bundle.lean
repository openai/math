module

public import OAI.NumberTheory.BSD.C02.Rot.Twist.Value

/-!
## Bundle marks

Expanding sums with a small number of terms per bundle. Group by term
("mark") patterns at the inputs and the outputs. Each group can be realized
on a refined Deck: restrict tags producing those output marks, permute
the outputs by the inverse of a valid permutation, and the resulting
permutations all preserve marks. Thus the marks can be made part of colors.

`sum_marks`: use the crude folding inequality to bound the overall value in
terms of bounds on those refinements. Cost proportional to total bits of marks.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Twist.Deck
open HeckeWeil.T Transcendence.Tensor
open scoped Classical

variable (D : Deck)
variable {E S K : Type} [Field K]
variable (page : E → Page) (o : S) (f : D.Col → E → S)
variable {A : D.Col → Type}
variable [∀ c, Finite (A c)]
variable {d : S → S → ℝ} {C : Tariff K} {p : Book S K}
variable (h : General d C p)

variable {I : D.Col → Type} [∀ c, Fintype (I c)]

open ExtendedRiemannHypothesis (View)

/-- Refinement retains the total numbers of slots of each parent color,
and does not increase tag entropy. -/
structure Refines (D' : Deck) (g : D'.Col → D.Col) : Prop where
  logTag_le : D'.logTag ≤ D.logTag
  total (r : D.Col → ℝ) : D'.total (fun c => r (g c)) = D.total r

lemma Refines.copies {D D' : Deck} {g} (hg : D.Refines D' g) (l : D.Col → ℕ) :
    D'.copies (l ∘ g) = D.copies l := by
  rw [copies_eq, copies_eq]; exact hg.total (fun c => l c)

lemma Refines.overhead {D D' : Deck} {g} (hg : D.Refines D' g) (l : D.Col → ℕ) :
    D'.overhead (l ∘ g) = D.overhead l := by
  rw [overhead_eq, overhead_eq]; exact hg.total (fun c => Real.log (1 + l c))

private def outputs (k : D.Pattern I) (t : D.Tag) (a : Page) : D.Pattern I :=
  fun c b => D.read (t,k) a c b

variable (L : ∀ c, Layout E (A c)) (T : ∀ c, I c → A c → K)

private def chunk (k : D.Pattern I) (l : Page → D.Pattern I) (x : D.Index A) : K :=
  if D.outputs k x.1 = l then ∏ c, ∏ b, T c (k c b) (x.2 c b) else 0

omit [∀ c, Finite (A c)] in
private lemma split_chunk :
    D.tensor (fun c => ∑ i, T c i) =
      ∑ z : D.Pattern I × (Page → D.Pattern I), D.chunk T z.1 z.2 := by
  ext; rw [expand, Finset.sum_apply, Fintype.sum_prod_type]; simp [chunk]

include h

/-- Value of a chunk is a twist value on a refinement, provided tags exist. -/
private lemma realize (k : D.Pattern I) (t₀ : D.Tag) :
    ∃ (D' : Deck) (g : D'.Col → D.Col) (_ : D.Refines D' g) (i : ∀ c, I (g c)),
      p.val (D.layout page o f L) (D.chunk T k (D.outputs k t₀)) =
        D'.value page o (f ∘ g) p (fun c => L (g c)) (fun c => T (g c) (i c)) := by
  let J := {t : D.Tag // D.outputs k t = D.outputs k t₀}
  let e (t : J) (a : Page) c := (D.perm t.val a c).trans (D.perm t₀ a c).symm
  have he t a c b : k c b = k c (e t a c b) := by
    have eq := congrArg (fun z : Page → D.Pattern I => z a c (D.perm t.val a c b)) t.property
    simpa only [outputs, read, Equiv.symm_apply_apply, e, Equiv.trans_apply] using eq
  let D' : Deck := {
    Tag := J
    Col := Sigma I
    Box r := {b // k r.1 b = r.2}
    ntag := ⟨⟨t₀,rfl⟩⟩
    perm t a r := (e t a r.1).subtypeEquiv fun b =>
      show k r.1 b = _ ↔ k r.1 (e t a r.1 b) = _ by rw [← he]
  }
  let g : D'.Col → D.Col := Sigma.fst
  have hg : D.Refines D' g := by
    constructor
    · apply Real.log_le_log
      · have : Nonempty D'.Tag := D'.ntag
        exact_mod_cast (Fintype.card_pos (α := D'.Tag))
      · exact_mod_cast (Fintype.card_le_of_injective (Subtype.val : J → D.Tag)
          Subtype.val_injective)
    · intro r
      change (∑ z : Sigma I, ∑ _ : {b // k z.1 b = z.2}, r z.1) = _
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun c _ => Fintype.sum_fiberwise (k c) (fun _ => r c)
  refine ⟨D',g,hg,Sigma.snd,?_⟩
  let X := D'.Index (fun r => A (g r))
  let j (x : X) : D.Index A :=
    (x.1.val, fun c b => x.2 ⟨c, k c b⟩ ⟨b,rfl⟩)
  have hj (x : X) (r : D'.Col) (b : D'.Box r) : (j x).2 r.1 b.val = x.2 r b := by
    rcases r with ⟨c,i⟩
    rcases b with ⟨b,hb⟩
    change D.Box c at b
    change k c b = i at hb
    subst i; rfl
  have read_eq (x : X) a (r : D'.Col) (b : D'.Box r) :
      D.read (j x) a r.1 (D.perm t₀ a r.1 b.val) = D'.read x a r b :=
    hj x r ((D'.perm x.1 a r).symm b)
  rw [value, ← h.vval_view, ← h.vval_view]
  symm
  apply h.vval_embed j
  · intro x y eq
    refine Prod.ext (Subtype.ext (congrArg (fun z : D.Index A => z.1) eq))
      (funext fun r => funext fun b => ?_)
    rw [← hj x r b, ← hj y r b, eq]
  · intro x _ y _ s
    constructor
    · intro h
      refine ⟨fun e => congrArg Subtype.val (h.1 e), fun c u eu b => ?_⟩
      obtain ⟨b,rfl⟩ := (D.perm t₀ (page u) c).surjective b
      have h' := h.2 ⟨c,k c b⟩ u eu ⟨b,rfl⟩
      rw [← read_eq, ← read_eq] at h'
      exact h'
    · intro h
      refine ⟨fun e => Subtype.ext (h.1 e),fun r u eu b => ?_⟩
      rw [← read_eq, ← read_eq]
      exact h.2 r.1 u eu _
  · intro x
    rw [chunk, ite_eq_left (show D.outputs k (j x).1 = _ from x.1.property)]
    change (∏ r : Sigma I, ∏ b : {b // k r.1 b = r.2}, T r.1 r.2 (x.2 r b)) = _
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← Fintype.prod_fiberwise (k c) (fun b => T c (k c b) ((j x).2 c b))]
    refine Fintype.prod_congr _ _ fun i => Fintype.prod_congr _ _ ?_
    intro b
    exact congrArg₂ (T c) b.property.symm (hj x ⟨c,i⟩ b).symm
  · intro y hy
    have eq : D.outputs k y.1 = D.outputs k t₀ := by
      by_contra ne; exact hy (ite_eq_right ne)
    exact ⟨(⟨y.1,eq⟩,fun r b => y.2 r.1 b.val),rfl⟩

/-- Sum over marks. Cost at most 4 times the input mark budget times crude width. -/
lemma sum_marks [∀ c, Nonempty (I c)] {s : Finset S}
    (hs : (D.layout page o f L).supp ⊆ s) {w : ℝ} (hc : Crude p s w)
    {r : WithBot ℝ}
    (hr : ∀ (D' : Deck) (g : D'.Col → D.Col), D.Refines D' g → ∀ (i : ∀ c, I (g c)),
      D'.value page o (f ∘ g) p (fun c => L (g c)) (fun c => T (g c) (i c)) ≤ r) :
    D.value page o f p L (fun c => ∑ i, T c i) ≤ r + ↑(w * (4 * D.bits I)) := by
  have eq : Real.log (Nat.card (D.Pattern I × (Page → D.Pattern I))) = 4 * D.bits I := by
    rw [log_prod, log_pi (fun _ : Page => D.Pattern I), logPattern]
    simp [Page]
    ring
  rw [value, split_chunk, ← eq]
  apply hc.bound hs
  rintro ⟨k,l⟩
  by_cases ex : ∃ t, D.outputs k t = l
  · obtain ⟨t,rfl⟩ := ex
    obtain ⟨D',g,hg,i,e⟩ := D.realize page o f h L T k t
    exact e.trans_le (hr D' g hg i)
  · have e : D.chunk T k l = 0 := funext fun x => ite_eq_right (fun eq => ex ⟨x.1,eq⟩)
    simp [e, h.val_zero]

end OAI.NumberTheory.BSD.C02.Rot.Twist.Deck

/-! Powered bundles: the same input at each color, with a multiplicity per bundle. -/

namespace OAI.NumberTheory.BSD.C02.Rot.Twist.Deck
open HeckeWeil.T Transcendence.Tensor
open scoped Classical

variable (D : Deck)
variable {E S K : Type} [Field K]
variable (page : E → Page) (o : S) (f : D.Col → E → S)
variable {X Y : Type} [Finite X] [Finite Y]
variable {d : S → S → ℝ} {C : Tariff K} {p : Book S K}
variable (h : General d C p)
variable (l : D.Col → ℕ)

abbrev Stack (l : D.Col → ℕ) (X : Type) (c : D.Col) := Fin (l c) → X

/-- Value with bundles of length l. -/
def load (p : Book S K) (l : D.Col → ℕ) (L : Layout E X) (T : X → K) : WithBot ℝ :=
  D.value page o f p (fun c => L.pow (l c)) (fun c => tpow T (l c))

omit [Finite X] in
lemma load_ne {T : X → K} (ht : T ≠ 0) : D.tensor (fun c => tpow T (l c)) ≠ 0 :=
  D.tensor_ne fun _ => ExtendedRiemannHypothesis.tpow_ne_zero ht _

lemma load_mass (C : Tariff K) {T : X → K} {m : ℝ} (hm : C.mass T ≤ ↑m) :
    C.mass (D.tensor (fun c => tpow T (l c))) ≤ ↑(D.copies l * m + C.c * D.logTag) := by
  rw [WithBot.coe_add, ← total_copies]
  refine (D.mass_bound ..).trans (add_le_add (D.total_le fun c => ?_) le_rfl)
  rw [C.mass_pow]; exact nsmul_le_nsmul_right hm _

omit [Finite X] in
lemma bits_stack (X : Type) :
    D.bits (D.Stack l X) = D.copies l * Real.log (Nat.card X) := by
  simp only [bits, Stack, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow,
    copies_eq, total_mul_const]

include h

lemma load_upper [Nonempty X] {L : Layout E X} {r : ℝ} (ho : d o o ≤ r)
    (hr : ∀ c, ∀ u ∈ L.supp, d o (f c u) ≤ r) {T} {m : ℝ} (hm : C.mass T ≤ ↑m) :
    D.load page o f p l L T ≤
      ↑(D.copies l * (m + r * Real.log (Nat.card X)) + (C.c + r) * D.logTag) := by
  have eq : D.copies l * (m + r * Real.log (Nat.card X)) + (C.c + r) * D.logTag =
      D.copies l * m + C.c * D.logTag + r * (D.logTag + D.bits (D.Stack l X)) := by
    rw [bits_stack]; ring
  rw [eq, WithBot.coe_add, WithBot.coe_add, ← total_copies]
  unfold load
  refine (D.upper page o f h ho ?_ _).trans (add_le_add
    (add_le_add (D.total_le ?_) le_rfl) le_rfl)
  · exact fun c u hu => hr c u (L.supp_pow _ hu)
  · intro c; rw [C.mass_pow]; exact nsmul_le_nsmul_right hm _

lemma load_mv {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} (ha : IsLocal L M A)
    {r : ℝ} (hr : C.feeOp A ≤ ↑r) (T) :
    D.load page o f p l M (mv A T) ≤ D.load page o f p l L T + ↑(D.copies l * r) := by
  let P (c : D.Col) := tpiMat (fun _ : Fin (l c) => A)
  have hp c : IsLocal (L.pow (l c)) (M.pow (l c)) (P c) := IsLocal.pi (fun _ => ha)
  have e : (fun c => tpow (mv A T) (l c)) = fun c => mv (P c) (tpow T (l c)) :=
    funext fun _ => (mv_pi _ _).symm
  rw [load, e, ← total_copies]
  refine (D.mv_le page o f h hp _).trans (add_le_add le_rfl (D.total_le fun c => ?_))
  dsimp only [P]; rw [fee_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact nsmul_le_nsmul_right hr _

private lemma unpair (L : Layout E X) (M : Layout E Y) (T U) :
    D.load page o f p l (L.prod M) (tmul T U) =
      D.value page o f p (fun c => (L.pow (l c)).prod (M.pow (l c)))
        (fun c => tmul (tpow T (l c)) (tpow U (l c))) := by
  apply D.iso page o f h (fun c => Equiv.arrowProdEquivProdArrow _ _ _)
  · exact fun c _ _ _ z => ⟨fun i => (z i).1,fun i => (z i).2⟩
  · intro c x
    exact Finset.prod_mul_distrib

lemma load_tmul (L : Layout E X) (M : Layout E Y) (T U) :
    D.load page o f p l (L.prod M) (tmul T U) ≤
      D.load page o f p l L T + D.load page o f p l M U := by
  rw [D.unpair page o f h]
  exact D.tmul_le page o f h ..

lemma load_factor (L : Layout E X) (M : Layout E Y) (T U)
    (a : Page) (ha : ∀ u ∈ L.supp, page u = a) {r : ℝ}
    (hr : ∀ c, p.val (L.map (f c)) T = ↑r) :
    D.load page o f p l (L.prod M) (tmul T U) =
      ↑(D.copies l * r) + D.load page o f p l M U := by
  have sup c : ∀ u ∈ (L.pow (l c)).supp, page u = a :=
    fun u hu => ha u (L.supp_pow _ hu)
  rw [D.unpair page o f h, D.tmul_page page o f h _ _ _ a sup]
  have eq c : (L.pow (l c)).map (f c) = (L.map (f c)).pow (l c) := by
    ext
    exact ⟨fun z i u e => z u e i,fun z u e i => z i u e⟩
  simp only [eq, h.val_tpow, hr, total_copies, load]

section movement

variable (L : Layout E Y) (T : X × Y → K)

private abbrev stackLeg (n : ℕ) (T : X × Y → K) :=
  tpow T n ∘ (Equiv.arrowProdEquivProdArrow _ _ _).symm

private lemma unleg (u : E) :
    D.load page o f p l ((Layout.atom u X).prod L) T =
      D.value page o f p (fun c => (Layout.atom u (D.Stack l X c)).prod (L.pow (l c)))
        (fun c => stackLeg (l c) T) := by
  apply D.iso page o f h (fun c => Equiv.arrowProdEquivProdArrow _ _ _)
  · exact fun _ _ _ _ z => ⟨fun e => funext fun i => (z i).1 e,fun i => (z i).2⟩
  · exact fun _ _ => rfl

lemma load_move {u v} (e : page u = page v) {r : ℝ}
    (hr : ∀ c, d (f c u) (f c v) ≤ r) :
    D.load page o f p l ((Layout.atom v X).prod L) T ≤
      D.load page o f p l ((Layout.atom u X).prod L) T +
        ↑(D.copies l * (r * Real.log (Nat.card X))) := by
  rw [D.unleg page o f h, D.unleg page o f h, mul_left_comm, ← bits_stack]
  exact D.move_page page o f h _ _ e hr

lemma load_wall {u v} (w : S) (hu : ∀ c, f c u = w) (hv : ∀ c, f c v = w) :
    D.load page o f p l ((Layout.atom v X).prod L) T ≤
      D.load page o f p l ((Layout.atom u X).prod L) T + ↑((d o w + C.c) * D.logTag) := by
  rw [D.unleg page o f h, D.unleg page o f h]
  exact D.move_wall page o f h _ _ w hu hv

end movement

lemma load_split (L : Layout E X) (T) (k : D.Col → ℕ) :
    D.load page o f p (l+k) L T ≤ D.load page o f p l L T + D.load page o f p k L T := by
  let e (c : D.Col) : (Fin ((l+k) c) → X) ≃ (Fin (l c) → X) × (Fin (k c) → X) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl X)).trans
      (Equiv.sumArrowEquivProdArrow ..)
  unfold load
  refine le_trans (le_of_eq ?_) (D.tmul_le page o f h ..)
  apply D.iso page o f h e
  · exact fun _ _ _ _ z => ⟨fun _ => z _, fun _ => z _⟩
  · intro c x
    change (∏ i : Fin (l c + k c), T (x i)) = _
    rw [← Equiv.prod_comp (finSumFinEquiv (m := l c) (n := k c)), Fintype.prod_sum_type]
    rfl

lemma load_pow (L : Layout E X) (T) (n : ℕ) :
    D.load page o f p (fun c => l c * n) L T =
      D.load page o f p l (L.pow n) (tpow T n) := by
  let e (c : D.Col) : (Fin (l c*n) → X) ≃ (Fin (l c) → Fin n → X) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl X)).trans (Equiv.curry ..)
  apply D.iso page o f h e
  · exact fun _ _ _ _ z _ _ => z _
  · intro c x
    change (∏ i, T (x i)) = _
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    rfl

end OAI.NumberTheory.BSD.C02.Rot.Twist.Deck

/-!
## The twist binary sum inequality

* Bundle marks are counts of T-positions as opposed to U.
* Bundle choices within a mark are the sets of T-positions.
* Rearranging the bundle locally, each summand is the product
  of a powered (T ⊗ A) and powered (U ⊗ A).
  Importantly, the spectator A positions can be rearranged independently
  of the summand. Thus no charge for informing spectator sites of the choice,
  no matter what sites were involved, and in particular even for a huge spectator.
-/

namespace OAI.NumberTheory.BSD.C02.Rot.Twist.Deck
open HeckeWeil.T Transcendence.Tensor
open scoped Classical

variable (D : Deck)
variable {E S K : Type} [Field K]
variable (page : E → Page) (o : S) (f : D.Col → E → S)
variable {X Y : Type}
variable {d : S → S → ℝ} {C : Tariff K} {p : Book S K}
variable (h : General d C p)
variable (l : D.Col → ℕ)

namespace Binary

variable {n : ℕ}

def mark (b : Fin n → Bool) : Fin (n+1) :=
  ⟨Fintype.card {i // b i = true}, Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

/-- Sets of T-positions of cardinality k. -/
abbrev Choices (k : Fin (n+1)) := {b // mark b = k}

lemma nonempty_choices (k : Fin (n+1)) : Nonempty (Choices k) := by
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  obtain ⟨t,_,ht⟩ := Finset.exists_subset_card_eq
    (show k.val ≤ (Finset.univ : Finset (Fin n)).card by simpa)
  refine ⟨⟨fun i => decide (i ∈ t), Fin.ext ?_⟩⟩
  simpa [mark]

lemma log_choices (k : Fin (n+1)) :
    Real.log (Nat.card (Choices k)) ≤ n * Real.log 2 := by
  have := nonempty_choices k
  rw [← Real.log_pow, Nat.card_eq_fintype_card]
  refine Real.log_le_log (by exact_mod_cast (Fintype.card_pos (α := Choices k))) ?_
  exact_mod_cast (Fintype.card_subtype_le (fun b => mark b = k)).trans_eq
    (show Fintype.card (Fin n → Bool) = 2^n by simp)

abbrev Parts (k : Fin (n+1)) := Fin k.val ⊕ Fin (n-k.val)

variable {k : Fin (n+1)}

lemma partition (b : Choices k) : ∃ g : Parts k ≃ Fin n,
    (∀ i, b.val (g (.inl i)) = true) ∧ ∀ i, b.val (g (.inr i)) ≠ true := by
  have e : Fintype.card {i // b.val i = true} = k.val := congrArg Fin.val b.property
  let a := (Fintype.equivFinOfCardEq e).symm
  let c : Fin (n-k.val) ≃ {i // ¬b.val i = true} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, e, Fintype.card_fin])).symm
  exact ⟨(Equiv.sumCongr a c).trans (Equiv.sumCompl _),
    fun i => (a i).property, fun i => (c i).property⟩

def pick (b : Choices k) := (partition b).choose

def joint (k : Fin (n+1)) := pick (nonempty_choices k).some

variable (T U : X → K) (A : Y → K)

def term (b : Fin n → Bool) (x : Fin n → X × Y) :=
  (∏ i, if b i then T (x i).1 else U (x i).1) * ∏ i, A (x i).2

def piece (k : Fin (n+1)) := ∑ b : Choices k, term T U A b.val

lemma sum_piece (n : ℕ) :
    (∑ k : Fin (n+1), piece T U A k) = tpow (tmul (T+U) A) n := by
  unfold piece
  rw [Fintype.sum_fiberwise]
  ext
  simp only [term, Finset.sum_apply, tmul, tpow, tpi, ← Finset.sum_mul, Finset.prod_mul_distrib]
  rename_i x
  rw [← Fintype.prod_sum (fun i (w : Bool) => if w then T (x i).1 else U (x i).1)]
  simp

/-- Rearrange the two legs independently. -/
def paired (b : Choices k) :
    (Fin n → X × Y) ≃ (Parts k → X × Y) where
  toFun x i := ((x (pick b i)).1, (x (joint k i)).2)
  invFun z j := ((z ((pick b).symm j)).1, (z ((joint k).symm j)).2)
  left_inv _ := by simp
  right_inv _ := by simp

def split (b : Choices k) :
    (Fin n → X × Y) ≃ (Fin k.val → X × Y) × (Fin (n-k.val) → X × Y) :=
  (paired b).trans (Equiv.sumArrowEquivProdArrow ..)

lemma term_eq (b : Choices k) (x : Fin n → X × Y) :
    term T U A b.val x =
      tmul (tpow (tmul T A) k.val) (tpow (tmul U A) (n-k.val)) (split b x) := by
  have hl : ∀ i, b.val (pick b (.inl i)) = true := (partition b).choose_spec.1
  have hr : ∀ i, b.val (pick b (.inr i)) ≠ true := (partition b).choose_spec.2
  rw [term, ← Equiv.prod_comp (pick b), ← Equiv.prod_comp (joint k),
    ← Finset.prod_mul_distrib, Fintype.prod_sum_type]
  simp only [hl, hr, ite_true]
  rfl

lemma rel_split (L : Layout E X) (M : Layout E Y) (u : E) (b c : Choices k)
    (x y : Fin n → X × Y) (e : u ∈ L.supp → b = c) :
    ((L.prod M).pow n).rel u x y ↔
      (((L.prod M).pow k.val).prod ((L.prod M).pow (n-k.val))).rel u (split b x) (split c y) := by
  have mix (i : Parts k) :
      L.rel u (x (pick b i)).1 (y (pick b i)).1 ↔ L.rel u (x (pick b i)).1 (y (pick c i)).1 := by
    by_cases hu : u ∈ L.supp
    · rw [e hu]
    · exact iff_of_true (of_not_not fun z => hu ⟨_,_,z⟩) (of_not_not fun z => hu ⟨_,_,z⟩)
  have iff :
      (∀ i, (L.prod M).rel u (paired b x i) (paired c y i)) ↔
      (((L.prod M).pow k.val).prod ((L.prod M).pow (n-k.val))).rel u (split b x) (split c y) :=
    ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩,
      fun h => by rintro (i|i); exact h.1 i; exact h.2 i⟩
  rw [← iff]
  constructor
  · exact fun h i => ⟨(mix i).mp (h _).1,(h (joint k i)).2⟩
  · intro h i
    constructor
    · obtain ⟨i,rfl⟩ := (pick b).surjective i
      exact (mix i).mpr (h i).1
    · obtain ⟨i,rfl⟩ := (joint k).surjective i
      exact (h i).2

end Binary

open Binary

def binaryCost (C : Tariff K) (s : Finset E) (r : ℝ) :=
  (C.c + s.card * (r + C.c)) * Real.log 2

lemma binaryCost_nonneg (C : Tariff K) (s : Finset E) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ binaryCost C s r := by
  have := C.c_nonneg
  unfold binaryCost; positivity

variable [Finite X] [Finite Y]
variable (L : Layout E X) (M : Layout E Y) (T U : X → K) (A : Y → K)

include h

private lemma piece_value {s : Finset E} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {r : ℝ} (hr : 0 ≤ r) (hf : ∀ c, ∀ u ∈ s, d o (f c u) ≤ r)
    (k : ∀ c, Fin (l c + 1)) :
    D.value page o f p (fun c => (L.prod M).pow (l c)) (fun c => piece T U A (k c)) ≤
      D.load page o f p (fun c => (k c).val) (L.prod M) (tmul T A) +
      D.load page o f p (fun c => l c - (k c).val) (L.prod M) (tmul U A) +
      ↑(D.copies l * binaryCost C s r) := by
  have ne (c) : Nonempty (Choices (k c)) := nonempty_choices _
  let W c := tmul (tpow (tmul T A) (k c).val) (tpow (tmul U A) (l c - (k c).val))
  have bound := D.sum_choices page o f h hs hf
    (fun c (b : Choices (k c)) => term T U A b.val) W (fun _ => split)
    (fun _ u b b' x y e => rel_split L M u b b' x y (fun hu => e (hL hu)))
    (fun _ => term_eq T U A)
  refine bound.trans (add_le_add (D.tmul_le page o f h ..) (WithBot.coe_le_coe.mpr ?_))
  have := C.c_nonneg
  rw [binaryCost, mul_left_comm (D.copies l)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [copies_eq, ← total_mul_const]
  exact D.total_le fun c => log_choices (k c)

/-- Binary sum bound. To use it:
* cover affected sites by s (before folding), all sites by t (after folding);
* verify b bounds total loading cost on refinements for the two summands,
  with lengths split arbitrarily by color.

Then pay an additional binary cost per copy depending only on s (and its
radius bound r), and an overhead cost also depending on crude price width
over t. -/
lemma binary {s : Finset E} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {r : ℝ} (hr : 0 ≤ r) (hf : ∀ c, ∀ u ∈ s, d o (f c u) ≤ r)
    {t : Finset S} (ho : o ∈ t) (ht : ∀ c, ∀ u ∈ (L.prod M).supp, f c u ∈ t)
    {w : ℝ} (hc : Crude p t w)
    {b : WithBot ℝ}
    (hb : ∀ (D' : Deck) (g : D'.Col → D.Col), D.Refines D' g →
      ∀ (k k' : D'.Col → ℕ), k + k' = l ∘ g →
        D'.load page o (f ∘ g) p k (L.prod M) (tmul T A) +
        D'.load page o (f ∘ g) p k' (L.prod M) (tmul U A) ≤ b) :
    D.load page o f p l (L.prod M) (tmul (T+U) A) ≤
      b + ↑(D.copies l * binaryCost C s r) + ↑(w * (4 * D.overhead l)) := by
  have bits : D.bits (fun c => Fin (l c + 1)) = D.overhead l := by
    simp only [Deck.bits, overhead_eq, Nat.card_fin, Nat.cast_add, Nat.cast_one, add_comm _ (1:ℝ)]
  rw [← bits, load, ← funext (fun c => sum_piece T U A (l c))]
  refine D.sum_marks page o f h _ _ ?_ hc ?_
  · intro z hz
    rcases D.of_supp_layout page o f hz with rfl|⟨c,u,hu,rfl⟩
    · exact ho
    · exact ht c u ((L.prod M).supp_pow _ hu)
  · intro D' g hg k
    have bound := D'.piece_value page o (f ∘ g) h (l ∘ g) L M T U A hs hL hr
      (fun c => hf (g c)) k
    rw [hg.copies] at bound
    exact bound.trans (add_le_add (hb D' g hg _ _ (funext fun c =>
      Nat.add_sub_of_le (Nat.le_of_lt_succ (k c).isLt))) le_rfl)

end OAI.NumberTheory.BSD.C02.Rot.Twist.Deck
