module
public import OAI.NumberTheory.BSD.RADCOM.C02.Width.Recognition
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Transmitter
import OAI.NumberTheory.HeckeWeil.AR.Cut

/-!
# Width adjustment and global packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent G C02 OAI.NumberTheory.RankCircuits
open Witt hiding shift

namespace Width

variable {F : NF} {M : WeightPlan} {C : ℝ}

variable [Inputs] {S : System F M} {R : Request F M}
variable {N P Q : Modulus} {q : Nat.Primes} {v : FinPlace F} {s : ℝ}

section

def step (A : Op R.K R.d R.K R.d) (N : Modulus) (x : Ticket S R P) :
    Ticket S R N := pullObj (A.eval N P) x

abbrev scaleOp (R : Request F M) (q : Nat.Primes) (s : ℝ) :=
  Op.scalar R.K R.d (radix q s).val

abbrev back (N : Modulus) (x : Ticket S R P) := step (Op.id _ _) N x
abbrev scaleBack (q : Nat.Primes) (s : ℝ) (N : Modulus) (x : Ticket S R P) :=
  step (scaleOp R q s) N x

lemma scaleBack_zero (q : Nat.Primes) (N : Modulus) (x : Ticket S R P) :
    scaleBack q 0 N x = back N x := by
  have h : scaleOp R q 0 = Op.id R.K R.d := by
    funext i; rw [scaleOp, Op.scalar, radix_zero, one_smul]
  rw [scaleBack, h]

variable [S.FullEA]

lemma step_step {A : Op R.K R.d R.K R.d} (h : A.Bound s)
    (hw : N.width + s ≤ P.width) (B : Op R.K R.d R.K R.d) (x : Ticket S R Q) :
    step A N (step B P x) = step (B.comp A) N x := by
  apply ind_inj.mp
  unfold step
  rw [(A.quasi ..).ind_pullObj, (B.quasi ..).ind_pullObj,
    ((B.comp A).quasi ..).ind_pullObj, h.pull_eval hw]

lemma back_step (hw : N.width ≤ P.width) (B : Op R.K R.d R.K R.d) (x : Ticket S R Q) :
    back N (step B P x) = step B N x :=
  step_step Op.id_bound ((add_zero _).le.trans hw) B x

lemma step_short (A : Op R.K R.d R.K R.d) (N : Modulus)
    {x : Ticket S R P} (h : Paid C x) :
    AR.len (step A N x) ≤ R.mass ∧ (S.arith _).ht (step A N x) ≠ ⊤ := by
  refine ⟨((A.quasi ..).len_pullObj x).trans_eq h.1, ?_⟩
  have k : (S.arith _).ht (step A N x) ≤ (S.arith _).ht x := by
    simpa [step] using S.determinant (A.quasi N P) x ∅ 0 (by simp)
  exact (k.trans_lt (lt_top_iff_ne_top.mpr h.finite)).ne

variable {x : Ticket S R P} {m : Model v.1 (S.L v)}

lemma scale_exact (hx : Paid C x) (he : ExactAt x m) (hne : v.1 ≠ q)
    (hs : 0 ≤ s) (hw : N.width + s ≤ P.width) (hu : Usable R N v.1) :
    ExactAt (scaleBack q s N x) m := by
  let := R.ok.gal
  intro t ht
  symm
  apply eq_of_len
  · rw [β, ← m.pull_other_beta _ _ hne hs hw _ ht, ← β, ← he t ht]
    exact S.include_spec (Op.quasi ..) _ _ ht
  · rw [spec_len _ _ _ ht, length m hu ht]
    exact mul_le_mul_of_nonneg_left (step_short _ _ hx).1 ht

lemma ExactAt.rank {x : Ticket S R N} (h : ExactAt x m) (hu : Usable R N v.1) :
    AR.len x = R.mass := by
  have e := spec_len (S.arith _) v x zero_le_one
  rw [h 1 zero_le_one, length m hu zero_le_one, one_mul, one_mul] at e
  exact e.symm

def tax (x : Ticket S R P) (N : Modulus) (q : Nat.Primes) (s : ℝ)
    (v : FinPlace F) (t : ℝ) : ℝ :=
  weight F v * (t * R.mass - AR.len
    (pull 0 ((scaleOp R q s).eval N P) ((S.arith _).spec v x t)))

/-- Width adjustment. The place losses away from q are written as
determinant losses; they will be exact β deficits in the final application. -/
lemma adjust (hx : Paid C x) (hs : 0 ≤ s) (hw : N.width + s = P.width)
    (hq : ∀ v : FinPlace F, v.1 = q → ∃ m : Model v.1 (S.L v), ExactAt x m)
    (hr : AR.len (scaleBack q s N x) = R.mass)
    (V : Finset (FinPlace F)) (hv : ∀ v ∈ V, v.1 ≠ q)
    (t : FinPlace F → ℝ) (ht : ∀ v ∈ V, 0 ≤ t v) :
    (S.arith _).ht (scaleBack q s N x) + (∑ v ∈ V, tax x N q s v (t v) : ℝ)
      ≤ (R.budget C N.width : WithTop ℝ) := by
  classical
  let := R.ok.gal
  obtain ⟨T,hT⟩ := exists_gt (max 0 ((s + R.B.h * lg q) * R.B.nuHi))
  rw [max_lt_iff] at hT
  let W := over F q
  have dis : Disjoint V W := Finset.disjoint_left.mpr fun v h h' =>
    hv v h ((mem_over F v).mp h')
  let u (v : FinPlace F) := if v ∈ V then t v else T
  have hu : ∀ v ∈ V ∪ W, 0 ≤ u v := by
    intro v _
    unfold u
    split
    · exact ht _ ‹_›
    · exact hT.1.le
  have cost := S.determinant ((scaleOp R q s).quasi N P) x _ u hu
  unfold scaleBack step at hr
  rw [hr] at cost
  change (S.arith _).ht (scaleBack q s N x) +
    (∑ v ∈ V ∪ W, tax x N q s v (u v) : ℝ) ≤ _ at cost
  apply (WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := s * R.slope))).mp
  have budget : R.budget C N.width + s * R.slope = R.budget C P.width := by
    rw [← hw]
    unfold Request.budget
    ring
  rw [← WithTop.coe_add, budget, add_assoc, ← WithTop.coe_add]
  refine le_trans ?_ (cost.trans hx.2)
  refine add_le_add le_rfl (WithTop.coe_le_coe.mpr ?_)
  rw [Finset.sum_union dis]
  apply add_le_add
  · exact (Finset.sum_congr rfl (fun v h => by simp [u,h])).le
  calc
    _ = ∑ v ∈ W, weight F v * (s * R.slope) := by
      rw [← Finset.sum_mul, weight_over, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun v h => by
      have k := (mem_over F v).mp h
      have ueq : u v = T := ite_eq_right (fun g => hv v g k)
      obtain ⟨m,he⟩ := hq v k
      subst q
      rw [ueq, tax, he T hT.1.le]
      apply mul_le_mul_of_nonneg_left _ (weight_pos F v).le
      rw [le_sub_comm]
      exact m.len_pull_radix_beta _ _ hs hw.le hT.1.le hT.2

lemma adjust_paid (hx : Paid C x) (hs : 0 ≤ s) (hw : N.width + s = P.width)
    (hq : ∀ v : FinPlace F, v.1 = q → ∃ m : Model v.1 (S.L v), ExactAt x m)
    (he : ExactAt x m) (hne : v.1 ≠ q) (hu : Usable R N v.1) :
    Paid C (scaleBack q s N x) := by
  have hr := (scale_exact hx he hne hs hw.le hu).rank hu
  exact ⟨hr, by simpa using adjust hx hs hw hq hr ∅ (by simp) 0 (by simp)⟩

end

def two : Nat.Primes := ⟨2, Nat.prime_two⟩
def three : Nat.Primes := ⟨3, Nat.prime_three⟩

def Wide (R : Request F M) (N : Modulus) : Prop :=
  Usable R N two ∧ Usable R N three

section
omit [Inputs]

lemma Usable.mono {p} (h : Usable R N p) (e : N.width ≤ P.width) : Usable R P p :=
  le_trans h e

lemma place_over (F : NF) (p) : ∃ v : FinPlace F, v.1 = p := by
  obtain ⟨v,h⟩ := nonempty_over F p
  exact ⟨_, (mem_over F v).mp h⟩

lemma Wide.place (h : Wide R N) (q : Nat.Primes) :
    ∃ v : FinPlace F, Usable R N v.1 ∧ v.1 ≠ q := by
  by_cases e : two = q
  · obtain ⟨v,hv⟩ := place_over F three
    refine ⟨v, ?_⟩
    rw [hv, ← e]
    exact ⟨h.2, fun h => absurd (congrArg Subtype.val h) (by decide)⟩
  · obtain ⟨v,hv⟩ := place_over F two
    refine ⟨v, ?_⟩
    rw [hv]; exact ⟨h.1,e⟩

lemma width_for (R : Request F M) (w : ℝ) (A : Finset Nat.Primes) :
    ∃ N : Modulus, Wide R N ∧ w ≤ N.width ∧ ∀ p ∈ A, Usable R N p := by
  let W := insert two (insert three A)
  obtain ⟨b,hb⟩ := (W.image (fun p => R.B.h * lg p)).bddAbove
  let z := max (max 0 w) b
  have ez := width_radix two (show 0 ≤ z from le_max_of_le_left (le_max_left ..))
  have good (p) (hp : p ∈ W) : Usable R (radix two z) p := by
    rw [Usable, ez]
    exact le_max_of_le_right (hb (Finset.mem_image_of_mem _ hp))
  exact ⟨_, ⟨good _ (by simp [W]), good _ (by simp [W])⟩,
    ez.symm ▸ (le_max_of_le_left (le_max_right ..) : w ≤ z),
    fun p hp => good p (by simp [W,hp])⟩

end

structure Station (C : ℝ) (S : System F M) where
  model (v : FinPlace F) : Model v.1 (S.L v)
  wide (R : Request F M) (N : Modulus) (h : Wide R N) : Ticket S R N
  paid (R N h) : Paid C (wide R N h)
  exactAt (R N h v) (hu : Usable R N v.1) : ExactAt (wide R N h) (model v)

namespace Station

variable [S.FullEA] (s₀ : Station C S)

lemma scale_wide (h : Wide R N) (k : Wide R P)
    (q : Nat.Primes) (hs : 0 ≤ s) (hw : N.width + s ≤ P.width) :
    scaleBack q s N (s₀.wide R P k) = s₀.wide R N h := by
  obtain ⟨v,hu,hne⟩ := h.place q
  apply cut_sep (weight_pos F v) (step_short _ _ (s₀.paid ..)).2 (s₀.paid ..).finite
  intro t ht
  exact (scale_exact (s₀.paid ..) (s₀.exactAt _ _ _ v (hu.mono (by linarith)))
    hne hs hw hu t ht.le).trans (s₀.exactAt _ _ _ _ hu t ht.le).symm

lemma back_wide (h : Wide R N) (k : Wide R P) (hw : N.width ≤ P.width) :
    back N (s₀.wide R P k) = s₀.wide R N h := by
  rw [← scaleBack_zero two]
  exact s₀.scale_wide _ _ _ le_rfl ((add_zero _).le.trans hw)

lemma canonical (R : Request F M) (N : Modulus) :
    ∃ x : Ticket S R N, ∀ (P : Modulus) (h : Wide R P), N.width ≤ P.width →
      x = back N (s₀.wide R P h) := by
  obtain ⟨Q,k,hq,_⟩ := width_for R N.width ∅
  refine ⟨back N (s₀.wide R Q k), ?_⟩
  intro P h hp
  rcases le_total Q.width P.width with hw|hw
  · rw [← s₀.back_wide k h hw]
    exact back_step hq _ _
  · rw [← s₀.back_wide h k hw]
    exact (back_step hp _ _).symm

def clip (R : Request F M) (N : Modulus) : Ticket S R N := (s₀.canonical R N).choose

lemma clip_eq (h : Wide R P) (hw : N.width ≤ P.width) :
    s₀.clip R N = back N (s₀.wide R P h) :=
  (s₀.canonical ..).choose_spec P h hw

lemma short (R : Request F M) (N : Modulus) :
    AR.len (s₀.clip R N) ≤ R.mass ∧ (S.arith _).ht (s₀.clip R N) ≠ ⊤ := by
  obtain ⟨P,h,hw,_⟩ := width_for R N.width ∅
  rw [s₀.clip_eq h hw]
  exact step_short _ _ (s₀.paid ..)

lemma scale_clip (q : Nat.Primes) (hs : 0 ≤ s) (hw : N.width + s ≤ P.width) :
    scaleBack q s N (s₀.clip R P) = s₀.clip R N := by
  obtain ⟨Q,h,hq,_⟩ := width_for R N.width ∅
  obtain ⟨W,k,hk,_⟩ := width_for R (max (Q.width + s) P.width) ∅
  rw [max_le_iff] at hk
  rw [s₀.clip_eq k hk.2, s₀.clip_eq h hq, ← s₀.scale_wide h k q hs hk.1]
  exact (step_step (Op.radix_bound q hs) hw (Op.id _ _) _).trans
    (back_step hq (scaleOp R q s) _).symm

def transmitter : Transmitter F M C S where
  model := s₀.model
  cut := s₀.clip
  len_cut R N := (s₀.short R N).1
  ht_ne_top R N := (s₀.short R N).2
  pull_id R N P h := by
    change back N _ = _
    rw [← scaleBack_zero two]
    exact s₀.scale_clip _ le_rfl ((add_zero _).le.trans h)
  pull_radix _ q _ hs _ _ h := s₀.scale_clip q hs h
  spec R N v t ht := by
    obtain ⟨P,h,hw,hp⟩ := width_for R N.width {v.1}
    rw [s₀.clip_eq h hw, ← (s₀.model v).pull_id_beta _ _ hw, ← β,
      ← s₀.exactAt R P h v (hp _ (by simp)) t ht]
    exact S.include_spec (Op.quasi ..) _ _ ht
  ht_loss R N hr V t ht := by
    classical
    let := R.ok.gal
    let A := V.image (fun v => v.1)
    obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset A
    have away (v) (hv : v ∈ V) : v.1 ≠ q := by
      rintro rfl
      exact hq (Finset.mem_image_of_mem _ hv)
    obtain ⟨P,h,hw,hp⟩ := width_for R N.width (insert q A)
    let s := P.width - N.width
    have hs : 0 ≤ s := sub_nonneg.mpr hw
    have he : N.width + s = P.width := add_sub_cancel ..
    have wc : s₀.clip R P = s₀.wide R P h :=
      (s₀.clip_eq h le_rfl).trans (s₀.back_wide h h le_rfl)
    have back_eq := s₀.scale_clip (R := R) q hs he.le
    rw [wc] at back_eq
    rw [← back_eq] at hr ⊢
    refine le_trans ?_ (adjust (s₀.paid R P h) hs he
      (fun v hv => ⟨_, s₀.exactAt _ _ _ v (hp _ (by simp [hv]))⟩)
      hr V away t ht)
    apply add_le_add le_rfl
    apply WithTop.coe_le_coe.mpr
    refine Finset.sum_le_sum fun v hv => ?_
    have ha : v.1 ∈ A := Finset.mem_image_of_mem _ hv
    rw [tax, s₀.exactAt _ _ _ v (hp _ (by simp [ha])) _ (ht v hv), β, scaleOp,
      (s₀.model v).pull_other_beta _ _ (away v hv) hs he.le _ (ht v hv)]

end Station

end Width
end OAI.NumberTheory.BSD.RADCOM.Tape
