module
public import OAI.NumberTheory.BSD.C02.Rot.Twist.Triangle
public import OAI.NumberTheory.BSD.C02.Rot.Capacity.Interface
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rot.Twist.TFill
open Transcendence.Tensor
open scoped Classical

/-! ## Shuffling -/

abbrev Mask (C : Type) := C → Page
abbrev Slot (C : Type) (j : ℕ) := Mask C × Fin j
abbrev Row (C : Type) := Page × Mask C
abbrev Tag (C : Type) (j : ℕ) := Row C → (Fin j → C)

variable {C : Type} {j : ℕ}

/-- Type (symbol frequencies). -/
def freq (u : Fin j → C) (c : C) : Fin (j+1) :=
  ⟨Fintype.card {i // u i = c}, Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin j))⟩

def align (u v : Fin j → C) : Equiv.Perm (Fin j) :=
  if h : freq v = freq u then
    Equiv.ofFiberEquiv (f := u) (g := v) fun c => Fintype.equivOfCardEq
      (congrArg Fin.val (congrFun h.symm c))
  else 1

lemma align_apply {u v : Fin j → C} (h : freq v = freq u) (i : Fin j) :
    v (align u v i) = u i := by
  rw [align, dite_eq_left h]
  exact Equiv.ofFiberEquiv_map _ _

/-- Modify the mask only at c. -/
def jump (a : Page) (c : C) : Equiv.Perm (Mask C) :=
  Equiv.addRight (fun d => if d = c then a else 0)

/-- Shuffle from input to output slots, using base word u. -/
def shuffle (u : Fin j → C) (t : Tag C j) (a : Page) : Equiv.Perm (Slot C j) :=
  (Equiv.prodCongrLeft fun i => jump a (u i)).trans
    (Equiv.prodCongrRight fun m => align u (t (a,m)))

def Legal (u : Fin j → C) (t : Tag C j) : Prop :=
  ∀ r, freq (t r) = freq u

lemma Legal.get {u : Fin j → C} {t : Tag C j} (ht : Legal u t) (a : Page) (s : Slot C j) :
    t (a,(shuffle u t a s).1) (shuffle u t a s).2 = u s.2 :=
  align_apply (ht _) _

/-! ## Masked matrices -/

variable {K D : Type} [Field K]

def scalar (K : Type) [Field K] (a : Page) (c : C) (m : Mask C) : K :=
  ((jump a c m c).val - ((jump (a+1) c m c).val : K))⁻¹

def overlay [Fintype C] (m : Mask C) (f : C → K) : K :=
  ∑ c, (m c).val * f c

lemma overlay_diff [Fintype C] [CharZero K] (a : Page) (c : C) (m : Mask C) (f : C → K) :
    scalar K a c m * (overlay (jump a c m) f - overlay (jump (a+1) c m) f) = f c := by
  rw [overlay, overlay, ← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · rw [← sub_mul, scalar, inv_mul_cancel_left₀]
    rw [sub_ne_zero, Ne, Nat.cast_inj, Fin.val_inj]
    simp [jump]
  · intro d _ h
    simp [jump, h]
  · simp

abbrev Strand (l : ℕ) := Fin l → Bool

section
variable {l : ℕ} (e : Strand l ≃ D ⊕ D) [Fintype C] (L R : C → D → K)

def lm (m : Mask C) (x : D) (d : Strand l) : K :=
  Sum.elim (fun y => overlay m fun c => L c x * R c y) (fun x' => if x = x' then 1 else 0) (e d)

def rm (m : Mask C) (y : D) (d : Strand l) : K :=
  Sum.elim (fun y' => if y = y' then 1 else 0) (fun x => -overlay m fun c => L c x * R c y) (e d)

lemma matrices [CharZero K] [Fintype D] (a : Page) (c : C) (m : Mask C) (x y : D) :
    scalar K a c m * (∑ d, lm e L R (jump a c m) x d *
      rm e L R (jump (a+1) c m) y d) = L c x * R c y := by
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  simpa [lm, rm, ← sub_eq_add_neg] using overlay_diff a c m (fun p => L p x * R p y)

end

/-! ## Triangular contraction -/

abbrev Pack (l : ℕ) := Fin l → Square

variable {l : ℕ}

def regroup : Pack l ≃ (Page → Strand l × Strand l) where
  toFun z a := (fun i => (z i a).1, fun i => (z i a).2)
  invFun z i a := ((z a).1 i, (z a).2 i)
  left_inv _ := rfl
  right_inv _ := rfl

lemma tpow_triangle (z : Pack l) :
    tpow (triangle K) l z = ∏ a, wire (Strand l) K (regroup z a) := by
  change (∏ i, ∏ a, wire Bool K (z i a)) = _
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [wire, funext_iff, regroup]
  split
  next h => simp [h]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma pack_sum (k : Page → K) (f g : Page → Strand l → K) :
    (∑ z : Pack l, tpow (triangle K) l z *
      ∏ a, k a * (f a (regroup z a).1 * g a (regroup z a).2)) =
    ∏ a, k a * ∑ d, f a d * g a d := by
  let F (a : Page) (d : Strand l × Strand l) :=
    wire (Strand l) K d * (k a * (f a d.1 * g a d.2))
  have h (a : Page) : k a * ∑ d, f a d * g a d = ∑ d, F a d := by
    simp [Fintype.sum_prod_type, F, wire, Finset.mul_sum]
  simp_rw [h]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv regroup _ _ fun z => ?_
  rw [tpow_triangle, ← Finset.prod_mul_distrib]

variable {B : Type} [Fintype B]

/-- Product reindex: output slots to input slots. -/
lemma slot_prod (σ : Page → Equiv.Perm B) (f : Page → B → K) :
    (∏ b, ∏ a, f a (σ a b)) = ∏ b, ∏ a, f a b := by
  rw [Finset.prod_comm]
  conv => rhs; rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun a _ => Equiv.prod_comp _ _

def weave (σ : Page → Equiv.Perm B) (k : Page → B → K)
    (f g : Page → B → Strand l → K) (z : B → Pack l) : K :=
  ∏ b, ∏ a, k a b *
    (f a b (regroup (z ((σ a).symm b)) a).1 *
      g (a+1) b (regroup (z ((σ (a+1)).symm b)) a).2)

lemma weave_sum [DecidableEq B] (σ : Page → Equiv.Perm B) (k : Page → B → K)
    (f g : Page → B → Strand l → K) :
    (∑ z : B → Pack l, (∏ b, tpow (triangle K) l (z b)) * weave σ k f g z) =
    ∏ b, ∏ a, k a b * ∑ d, f a (σ a b) d * g (a+1) (σ (a+1) b) d := by
  conv =>
    rhs; arg 2; ext b
    rw [← pack_sum (fun a => k a b) (fun a => f a (σ a b)) (fun a => g (a+1) (σ (a+1) b))]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [weave, Finset.prod_mul_distrib]
  rw [← slot_prod σ (fun a b => f a b (regroup (z ((σ a).symm b)) a).1),
    ← slot_prod (fun a => σ (a+1))
      (fun a b => g (a+1) b (regroup (z ((σ (a+1)).symm b)) a).2)]
  simp only [Equiv.symm_apply_apply]

variable [Fintype C] [DecidableEq C]

/-- Color factor of the kernel: use shuffles as Deck permutations.
The matrix on a leg doesn't use the tag; it sees the leg where
it sits *after* permutation. -/
def factor (e : Strand l ≃ D ⊕ D) (u : Fin j → C) (L R : C → D → K) (t : Tag C j)
    (x y : Page → Slot C j → D) (z : Slot C j → Pack l) : K :=
  weave (shuffle u t)
    (fun a s => scalar K a (u s.2) s.1)
    (fun a s => lm e L R s.1 (x a s))
    (fun a s => rm e L R s.1 (y a s)) z

lemma factor_sum [CharZero K] [Fintype D] (e : Strand l ≃ D ⊕ D) (u : Fin j → C)
    (L R : C → D → K) {t : Tag C j} (ht : Legal u t) (x y : Page → Slot C j → D) :
    (∑ z, (∏ s, tpow (triangle K) l (z s)) * factor e u L R t x y z) =
    ∏ r : Row C, ∏ i, L (t r i) (x r.1 (r.2,i)) * R (t r i) (y r.1 (r.2,i)) := by
  unfold factor
  rw [weave_sum]
  let σ := shuffle u t
  let f (a : Page) (s : Slot C j) := L (t (a,s.1) s.2) (x a s)
  let g (a : Page) (s : Slot C j) := R (t (a,s.1) s.2) (y a s)
  calc
    _ = ∏ s, ∏ a, f a (σ a s) * g (a+1) (σ (a+1) s) := by
      refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun a _ => ?_
      simp only [f, g, σ, ht.get]
      exact matrices e L R a (u s.2) s.1 _ _
    _ = ∏ s, ∏ a, f a s * g a s := by
      simp only [Finset.prod_mul_distrib]
      rw [slot_prod σ f, slot_prod (fun a => σ (a+1)) (fun a => g (a+1))]
      exact congrArg _ (Finset.prod_congr rfl fun s _ =>
        Equiv.prod_comp (Equiv.addRight (1 : Page)) (fun a => g a s))
    _ = _ := by
      rw [Finset.prod_comm]
      conv => rhs; rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Fintype.prod_prod_type]

end OAI.NumberTheory.BSD.C02.Rot.Twist.TFill

/-! ## Deck restriction -/

namespace OAI.NumberTheory.BSD.C02.Rot.Twist.TFill
open Transcendence.Tensor
open scoped Classical

open Capacity ExtendedRiemannHypothesis

abbrev LetterPair (A I D : Type) :=
  (A × (I → D)) × (A × (I → D))

abbrev Target (A I D : Type) (j : ℕ) :=
  Row (A × A) → Fin j → LetterPair A I D

abbrev Source (A I : Type) (l j : ℕ) :=
  Tag (A × A) j × (I → Slot (A × A) j → Pack l)

variable {A I D K S : Type} {l j : ℕ} [Field K]
local notation "Rows" => Row (A × A)
local notation "tgt" => Target A I D j
local notation "src" => Source A I l j

def labels (y : Fin j → LetterPair A I D) (i : Fin j) : A × A :=
  ((y i).1.1, (y i).2.1)

def request (y : tgt) : Tag (A × A) j :=
  fun r => labels (y r)

def xL (y : tgt) (i : I) (a : Page) (s : Slot (A × A) j) : D :=
  (y (a,s.1) s.2).1.2 i

def xR (y : tgt) (i : I) (a : Page) (s : Slot (A × A) j) : D :=
  (y (a,s.1) s.2).2.2 i

variable [Fintype I]

abbrev rowLayout (o : S) (x : I → S) :
    Layout S (Fin j → LetterPair A I D) :=
  ((layout o x A D).prod (layout o x A D)).pow j

variable [Fintype A] [DecidableEq A]

def cut (v : I → A → D → K) (w : A × A → Fin (j+1)) (y : Fin j → LetterPair A I D) : K :=
  if freq (labels y) = w then tpow (tmul (table v) (table v)) j y else 0

variable [Nonempty A]
variable (u : Fin j → A × A) (e : Strand l ≃ D ⊕ D) (v : I → A → D → K)

/-- One fixed base word determines the deck. -/
abbrev deck (I : Type) [Fintype I] (u : Fin j → A × A) : Deck where
  Tag := Tag (A × A) j
  Col := I
  Box _ := Slot (A × A) j
  perm t a _ := shuffle u t a

def kernel (p : src × tgt) : K :=
  (if Legal u (request p.2) ∧ p.1.1 = request p.2 then 1 else 0) *
    ∏ i, factor e u (fun c => v i c.1) (fun c => v i c.2) p.1.1
      (xL p.2 i) (xR p.2 i) (p.1.2 i)

lemma kernel_pure (o : S) (x : I → S) :
    (((deck I u).layout id o (fun i _ => x i) (fun _ => triangleLayout.pow l)).prod
      (Layout.pi fun _ : Rows => rowLayout o x)).Pure (kernel u e v) := by
  refine Layout.Pure.mul (Layout.At.pure (s := o) ?_) (Layout.pure_prod fun i _ =>
    Layout.At.pure (s := x i) ?_)
  · intro p q h
    have hy : request p.2 = request q.2 := funext fun r => funext fun k =>
      Prod.ext ((h.2 r k).1.1 rfl) ((h.2 r k).2.1 rfl)
    dsimp only
    rw [hy, h.1.1 rfl]
  · intro p q h
    have hL : xL p.2 i = xL q.2 i := funext fun a => funext fun s =>
      (h.2 (a,s.1) s.2).1.2 i rfl
    have hR : xR p.2 i = xR q.2 i := funext fun a => funext fun s =>
      (h.2 (a,s.1) s.2).2.2 i rfl
    dsimp only
    rw [hL, hR]
    unfold factor weave
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun a _ => ?_
    refine congrArg _ (congrArg₂ (· * ·) (congrArg _ ?_) (congrArg _ ?_))
    · exact funext fun k => (h.1.2 i a rfl s k a).1 rfl
    · exact funext fun k => (h.1.2 i (a+1) rfl s k a).2 rfl

set_option synthInstance.maxSize 300

variable [CharZero K] [Fintype D]

lemma kernel_contract (y : tgt) :
    tpi (fun _ : Rows => cut v (freq u)) y =
      ∑ z : src, (deck I u).tensor (fun _ => tpow (triangle K) l) z * kernel u e v (z,y) := by
  let T := tpow (triangle K) l
  let B := Slot (A × A) j
  let t := request y
  let F t' i := factor e u (fun c => v i c.1) (fun c => v i c.2) t' (xL y i) (xR y i)
  rw [Fintype.sum_prod_type]
  change (∏ r, if freq (labels (y r)) = freq u then _ else 0) =
    ∑ t', ∑ z : I → B → Pack l,
      (∏ i, ∏ s, T (z i s)) * ((if Legal u t ∧ t' = t then 1 else 0) * ∏ i, F t' i (z i))
  rw [Finset.sum_eq_single t]
  · by_cases h : Legal u t
    · simp only [h, and_self, ↓reduceIte, one_mul]
      calc
        _ = ∏ r, ∏ k, ∏ i, (v i (t r k).1 ((y r k).1.2 i) *
            v i (t r k).2 ((y r k).2.2 i)) := by
              refine Finset.prod_congr rfl fun r _ => ?_
              rw [ite_eq_left (show freq (labels (y r)) = _ from h r)]
              simp only [Finset.prod_mul_distrib]
              simp only [tpow, tpi, tmul, Finset.prod_mul_distrib]
              rfl
        _ = ∏ i, ∑ z : B → Pack l, (∏ s, T (z s)) * F t i z := by
              conv => lhs; arg 2; ext r; rw [Finset.prod_comm]
              rw [Finset.prod_comm]
              exact Finset.prod_congr rfl fun i _ => (factor_sum e u
                (fun c => v i c.1) (fun c => v i c.2) h (xL y i) (xR y i)).symm
        _ = _ := by rw [Fintype.prod_sum]; simp only [Finset.prod_mul_distrib]
    · simp only [h, false_and, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
      obtain ⟨r,hr⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
  · intro _ _ h; simp [h]
  · simp

include e in
lemma route {W : Finset S → ℝ} (p : Price W (trivAV K)) (o : S) (x : I → S) :
    (∑ _r : Rows, p.val (rowLayout o x) (cut v (freq u))) ≤
      p.val ((deck I u).layout id o (fun i _ => x i) (fun _ => triangleLayout.pow l))
        ((deck I u).tensor (fun _ => tpow (triangle K) l)) := by
  rw [← p.val_tpi (fun _ : Rows => rowLayout o x) (fun _ => cut v (freq u))]
  exact p.mono_kernel (X := src) (kernel_pure u e v o x) (fun _ => trivAV_le_one _)
    (kernel_contract u e v)

/-! ## Selecting a fixed type -/

open Filter

lemma log_eventual (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ j : ℕ in atTop, a * Real.log (j+1) ≤ b * j := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul a).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 1, h.eventually (ge_mem_nhds (show 0 < b/2 by positivity))]
    with j hj h
  change a * (_ / ((j:ℝ)+1)) ≤ _ at h
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  nlinarith

omit [CharZero K] [Nonempty A] in
lemma cut_high {W : Finset S → ℝ} (p : Price W (trivAV K)) (o : S) (x : I → S)
    {r m : ℝ} (hr : ↑r ≤ p.val (layout o x A D) (table v)) (hm : m < r+r) :
    ∃ j : ℕ, 0 < j ∧ ∃ u : Fin j → A × A,
      ↑(m * j) ≤ p.val (rowLayout o x) (cut v (freq u)) := by
  let L := layout o x A D
  obtain ⟨s,hs,hs'⟩ : ∃ s : Finset S, s.Nonempty ∧ (L.prod L).supp ⊆ s := by
    refine ⟨insert o (L.prod L).finite_supp.toFinset, ⟨o, Finset.mem_insert_self ..⟩, ?_⟩
    simp
  obtain ⟨j,hj,hlog⟩ := ((eventually_gt_atTop 0).and
    (log_eventual (W s * Fintype.card (A × A)) (sub_pos.mpr hm))).exists
  obtain ⟨w,hw⟩ := p.exists_term hs (((L.prod L).supp_pow j).trans hs') (cut v)
  have recover : (∑ w, cut v w) = tpow (tmul (table v) (table v)) j := by
    funext y
    simp [cut]
  rw [recover, p.val_tpow, p.val_tmul] at hw
  have bound : ↑(m * j) ≤ p.val (rowLayout o x) (cut v w) := by
    refine (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (le_trans ?_ hw)
    refine le_trans ?_ (nsmul_le_nsmul_right (add_le_add hr hr) j)
    rw [← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_nsmul, WithBot.coe_le_coe, nsmul_eq_mul]
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
    linarith
  have : ∃ u, freq u = w := by
    by_contra! h
    have he : cut v w = 0 := by
      funext y
      exact ite_eq_right (h _)
    rw [he, p.val_zero] at bound
    exact WithBot.coe_ne_bot (le_bot_iff.mp bound)
  obtain ⟨u,rfl⟩ := this
  exact ⟨j,hj,u,bound⟩

/-! ## Total accounting -/

include e in
lemma bundle {W : Finset S → ℝ} (p : Price W (trivAV K)) (o : S) (x : I → S)
    [Nonempty I] {ε r P : ℝ}
    (hr : ↑r ≤ p.val (layout o x A D) (table v))
    (hl : 0 < l) (hP : P * Fintype.card I * l / 3 < r+r)
    (he : 6 * Real.log (Fintype.card A) +
      (1 + Fintype.card I) * Fintype.card I * Real.log (1+l) ≤ ε * Fintype.card I * l) :
    ∃ (d : Deck) (b : d.Col → I), 0 < d.copies (fun _ => l) ∧
      d.logTag + (1 + Fintype.card d.Col) * d.overhead (fun _ => l) ≤
        ε * d.copies (fun _ => l) ∧
      ↑(P * d.copies (fun _ => l)) ≤
        p.val (d.layout id o (fun i _ => x (b i)) (fun _ => triangleLayout.pow l))
          (d.tensor (fun _ => tpow (triangle K) l)) := by
  obtain ⟨j,hj,u,hu⟩ := cut_high v p o x hr hP
  let d := deck I u
  let len : d.Col → ℕ := fun _ => l
  let M : ℝ := Fintype.card (Mask (A × A))

  have rows : (Fintype.card Rows : ℝ) = 3 * M := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  have box (i : d.Col) : (Fintype.card (d.Box i) : ℝ) = M * j := by
    change (Fintype.card (Slot (A × A) j) : ℝ) = _
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have col : Fintype.card d.Col = Fintype.card I := rfl
  have copies : d.copies len = Fintype.card I * (M * j * l) := by
    simp [Deck.copies, box, len, col]
  refine ⟨d, id, by rw [copies]; positivity, ?_, ?_⟩
  · have tag : d.logTag = 3 * M * (j * (Real.log (Fintype.card A) +
        Real.log (Fintype.card A))) := by
      change Real.log (Fintype.card (Tag (A × A) j)) = _
      rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow, rows, Fintype.card_fun, Nat.cast_pow,
        Real.log_pow, Fintype.card_fin, Fintype.card_prod, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
    simp only [copies, len, Deck.overhead, box, Finset.sum_const, Finset.card_univ, col,
      nsmul_eq_mul, tag]
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ M * j by positivity)]
  · refine le_trans ?_ (route u e v p o x)
    rw [Finset.sum_const, Finset.card_univ]
    refine le_trans ?_ (nsmul_le_nsmul_right hu _)
    rw [copies, ← WithBot.coe_nsmul, WithBot.coe_le_coe, nsmul_eq_mul, rows]
    exact le_of_eq (by ring)

public theorem triangleFull [Saturates] : TriangleFull where
  high ε he := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let δ := ε / (12 * Real.log 2)
    have hδ : δ * (12 * Real.log 2) = ε := div_mul_cancel₀ _ (by positivity)
    obtain ⟨n,x,hx,sat⟩ := (Saturates.saturation (ε := δ) (by positivity)).exists
    use n
    intro K S _ _ W p f flat
    let N : ℝ := Fintype.card (Bits n)
    have hN : 0 < N := by positivity
    obtain ⟨L,hL⟩ := eventually_atTop.1 (log_eventual (1 + N) (show 0 < ε/2 by positivity))
    obtain ⟨M,hM⟩ := exists_nat_gt (12 * Real.log 2 / ε)
    obtain ⟨a,b,ha,hb,v,hr⟩ := sat p f flat (max M L)
    have eqv : Strand (b+1) ≃ Bits b ⊕ Bits b :=
      Fintype.equivOfCardEq (by simp [Strand, Bits, pow_succ, mul_two])
    have small : 12 * Real.log 2 < b * ε :=
      (div_lt_iff₀ he).mp (lt_of_lt_of_le hM
        (Nat.cast_le.mpr ((le_max_left _ _).trans hb)))
    refine Exists.elim (bundle (ε := ε) (P := 6*Real.log 2 - ε)
      eqv v p (f 0) (f ∘ x) hr (Nat.succ_pos b) ?_ ?_) fun d ⟨i,hd,hov,hprice⟩ =>
      ⟨d, fun _ => b+1, x ∘ i, fun _ => hx _,hd,hov,hprice⟩
    · cash only [mul_lt_mul_of_pos_left small hN, mul_pos he hN,
        congrArg (fun t => t*N*b) hδ] unfold [N]
    · rw [show Fintype.card (Bits a) = 2 ^ a from by simp [Bits], Nat.cast_pow,
        Real.log_pow, Nat.cast_ofNat, add_comm (1:ℝ) (↑(b+1 : ℕ))]
      have hl := hL (b+1) (Nat.le_succ_of_le ((le_max_right _ _).trans hb))
      cash only [mul_le_mul_of_nonneg_right ha hlog.le, mul_le_mul_of_nonneg_right hl hN.le,
        congrArg (fun t => t*N*b) hδ, mul_pos he hN] unfold [N]

end OAI.NumberTheory.BSD.C02.Rot.Twist.TFill
