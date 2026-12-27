module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Test

/-!
# Marginal-frequency sectors for finite arrays

Refine rectangle test by all separable totals. The sector partition has
only polynomially many pieces at each power, by counting full histograms.
Thus it's enough to check caps against the sector values, by the unscored
sum rule and `ep_eval_cap`.

This main device gives many of the finite calculus rules. The kernel
bound in particular splits by sectors on the source side to use
unscored kernel bounds, then sums with logarithmic loss. For pullbacks
where points may merge, refine to sectors of the original, finer
placement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF

open BSD.H

variable {P Q K I J : Type} [Field K]
variable (p : TF P K)
variable {n : ℕ}

def SameTotal (F : Format P I) (x y : Fin n → I) : Prop :=
  ∀ {G : Type} [AddCommMonoid G] [IsCancelAdd G] {v : I → G},
    F.ASep v → ∑ i, v (x i) = ∑ i, v (y i)

def stampRel (F : Format P I) (n : ℕ) : Setoid (Fin n → I) where
  r := SameTotal F
  iseqv := {
    refl := by intro x G _ _ v _; rfl
    symm := by intro _ _ h G _ _ v hv; exact (h hv).symm
    trans := by intro _ _ _ h g G _ _ v hv; exact (h hv).trans (g hv)
  }

abbrev Stamps (F : Format P I) (n : ℕ) := Quotient (stampRel F n)

/-- Marginal-frequency stamp via all additive totals. -/
def ep_fiber (F : Format P I) (c : Stamps F n) : Set (Fin n → I) :=
  {x | Quotient.mk _ x = c}

lemma ep_same_fiber {F : Format P I} {c : Stamps F n} {x y}
    (hx : x ∈ ep_fiber F c) (hy : y ∈ ep_fiber F c) :
    SameTotal F x y :=
  Quotient.exact (s := stampRel F n) (Eq.trans hx (Eq.symm hy))

lemma ep_mix_morph (F : Format P I) (s) (b) :
    F.Morph F (fun i => F.mix s i b) := by
  intro p i j h
  by_cases hp : p ∈ s
  · exact F.trans (F.mix_in hp) (F.trans h (F.symm (F.mix_in hp)))
  · exact F.trans (F.mix_out hp) (F.symm (F.mix_out hp))

lemma ep_fiber_rect (F : Format P I) (c : Stamps F n) :
    (Format.pi fun _ => F).Rect (ep_fiber F c) := by
  intro s x y hx hy
  refine Eq.trans (Quotient.sound ?_) hy
  intro G _ _ v hv
  cases isEmpty_or_nonempty I with
  | inl _ =>
    exact Finset.sum_congr rfl fun i _ => isEmptyElim (x i)
  | inr hb =>
    obtain ⟨b⟩ := hb
    have he := ep_same_fiber hx hy (hv.comp _ (ep_mix_morph F s b))
    refine add_right_cancel (b := ∑ i, v (F.mix s (y i) b)) ?_
    conv => rhs; rw [← he]
    simp_rw [← Finset.sum_add_distrib,Format.pi_mix]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hv s,add_comm]
    congr 2
    · refine F.sep fun p => ?_
      by_cases hp : p ∈ s
      · exact F.trans (F.mix_in hp) (F.mix_in hp)
      · exact F.trans (F.mix_out hp) (F.mix_out hp)
    · refine F.eq_mix (fun p hp => F.trans (F.mix_in hp) (F.mix_in hp))
        (fun p hp => F.trans (F.mix_out hp) (F.mix_out hp))

lemma card_stamps [Finite I] (F : Format P I) :
    Nat.card (Stamps F n) ≤ (n+1) ^ Nat.card I := by
  let e (c : Stamps F n) := hist c.out
  rw [← Nat.card_fin (n+1), ← Nat.card_fun]
  apply Nat.card_le_card_of_injective e
  intro c d h
  apply Eq.trans (Quotient.out_eq c).symm
  apply Eq.trans _ (Quotient.out_eq d)
  apply Quotient.sound
  intro G _ _ v _
  let := Fintype.ofFinite I
  rw [← (histSort c.out (e d) h).sum_comp (fun i => v (c.out i)),
      ← (histSort d.out (e d) rfl).sum_comp (fun i => v (d.out i))]
  apply Finset.sum_congr rfl
  rintro ⟨i,k⟩ -
  rw [histSort_ok c.out,histSort_ok d.out]

lemma ep_fiber_sum (F : Format P I) [Fintype (Stamps F n)]
    (a : (Fin n → I) → K) (x) :
    a x = ∑ c : Stamps F n, (ep_fiber F c).indicator a x := by
  classical
  rw [Finset.sum_eq_single (Quotient.mk _ x)]
  · exact (Set.indicator_of_mem (show x ∈ ep_fiber F (Quotient.mk _ x) from rfl) _).symm
  · exact fun _ _ h => Set.indicator_of_notMem (show x ∉ ep_fiber F _ from Ne.symm h) _
  · simp

lemma lse_stamps_le [Finite I] (F : Format P I) {w : ℝ} (hw : 0 ≤ w)
    (f : Stamps F n → WithBot ℝ) {z} (h : ∀ c, f c ≤ z) :
    lse w f ≤ z + ↑(w * Nat.card I * Real.log (n+1)) := by
  cases isEmpty_or_nonempty (Stamps F n) with
  | inl _ => simp
  | inr _ =>
    refine (lse_le hw h).trans (add_le_add_right (WithBot.coe_le_coe.mpr ?_) _)
    rw [mul_assoc, ← Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (by exact_mod_cast card_stamps F)) hw

lemma ep_on_sum_le [Finite I] (F : Format P I) {t : Finset P} (ht : F.On t)
    (a : I → K) {T : Type} [Fintype T] (b : T → I → K)
    (h : ∀ i, a i = ∑ c, b c i) :
    p.on F a ≤ lse (p.width t) (fun c => p.on F (b c)) := by
  have : a = ∑ᶠ c, b c := by ext i; simp [h,finsum_eq_sum_of_fintype]
  rw [this]
  exact p.finsum_le_lse (b := Box.of F) ht _

variable [Finite I]

lemma ep_on_mask [Finite J] (G : Format P J) (a b : J → K)
    {s} (hs : G.Rect s) (h : a = s.indicator b) :
    p.on G a ≤ p.on G b := by
  rw [h, ← p.ep_on_sub _ _ hs]
  exact p.ep_on_read _ _ _ _ _ (Format.morph_sub hs) (fun _ => rfl)

variable (L : Layout P I) (a : I → K)

/-- Cap lemma refining by marginal stamps of an auxiliary format.
No compatibility needed here: one can strip off the original rectangle
mask `s` at the unscored level, even if the stamp is not a rectangle.
The applications use rectangular stamp sectors with constant total scores.
-/
lemma eval_refined (F : Format Q I) {z : WithBot ℝ}
    (h : ∀ (n : ℕ) [NeZero n] (c : Stamps F n) (i : ep_fiber F c),
      (∏ k, a (i.val k)) ≠ 0 →
      p.on (Format.pi fun _ => L.fmt) ((ep_fiber F c).indicator fun j => ∏ k, a (j k)) +
        ↑(∑ k, L.score (i.val k)) ≤ n • z) :
    p.eval L a ≤ z := by
  let t := (Box.of L.fmt).support
  have ht : L.fmt.On t := (Box.of L.fmt).on_support
  refine p.ep_eval_cap L a (p.width t * Nat.card I) ?_
  intro n hn s d hs hd
  let G := Format.pi (fun _ : Fin n => L.fmt)
  let b := s.indicator (fun i => ∏ k, a (i k))
  let := Fintype.ofFinite (Stamps F n)
  refine (add_le_add_left (p.ep_on_sum_le G (Format.pi_on fun _ => ht) b _
    (ep_fiber_sum F b)) _).trans ?_
  rw [← lse_add]
  apply lse_stamps_le _ (p.width_nonneg t)
  intro c
  by_cases hzero : (ep_fiber F c).indicator b = 0
  · rw [(p.ep_on_bot _ _).mpr hzero,WithBot.bot_add]
    exact bot_le
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hzero
  have hic : i ∈ ep_fiber F c := of_not_not fun g => hi (Set.indicator_of_notMem g _)
  rw [Set.indicator_of_mem hic] at hi
  have his : i ∈ s := of_not_not fun g => hi (Set.indicator_of_notMem g _)
  dsimp [b] at hi
  rw [Set.indicator_of_mem his] at hi
  refine le_trans ?_ (h n c ⟨i,hic⟩ hi)
  refine add_le_add (p.ep_on_mask _ _ _ hs ?_) (WithBot.coe_le_coe.mpr (hd i his))
  ext j; by_cases hj : j ∈ ep_fiber F c <;> by_cases hj' : j ∈ s <;> simp [b,hj,hj']

/-- Cap via selectors homogeneous in all separable totals. -/
lemma eval_homog {z : WithBot ℝ}
    (h : ∀ (n : ℕ) [NeZero n] (J : Type) [Finite J] (G : Format P J) (f : J → Fin n → I)
      (i : J), G.Morph (Format.pi fun _ => L.fmt) f →
      (∀ j, SameTotal L.fmt (f j) (f i)) →
      (∀ k, a (f i k) ≠ 0) →
      p.on G (fun j => ∏ k, a (f j k)) + ↑(∑ k, L.score (f i k)) ≤ n • z) :
    p.eval L a ≤ z := by
  apply p.eval_refined L a L.fmt
  intro n _ c i hi
  rw [← p.ep_on_sub _ _ (ep_fiber_rect _ c)]
  exact h n _ _ _ i (Format.morph_sub _) (fun j => ep_same_fiber j.2 i.2)
    fun k => Finset.prod_ne_zero_iff.mp hi k (Finset.mem_univ k)

lemma trial_fin [NeZero n] [Finite J] {G : Format P J} (f : J → Fin n → I)
    (hf : G.Morph (Format.pi fun _ => L.fmt) f)
    {c : ℝ} (hc : ∀ j, c ≤ ∑ k, L.score (f j k)) :
    p.on G (fun j => ∏ k, a (f j k)) + c ≤ n • p.eval L a := by
  simpa only [Fintype.card_fin] using p.ep_trial_gain L a _ f hf hc

theorem eval_prod_impl [Finite J] (M : Layout P J) (b : J → K) :
    p.eval (L.prod M) (fun x => a x.1 * b x.2) = p.eval L a + p.eval M b := by
  refine le_antisymm ?_ (ep_eval_prod_lower ..)
  apply p.eval_homog
  intro n _ V _ G f i hf h _
  simp only [Layout.prod_score,Finset.sum_add_distrib,Finset.prod_mul_distrib,
    WithBot.coe_add,smul_add]
  have ha := p.trial_fin L a (G := G) (fun j k => (f j k).1)
    (fun _ _ _ e k => (hf e k).1) (fun j => (h j L.sep.fst).ge)
  have hb := p.trial_fin M b (G := G) (fun j k => (f j k).2)
    (fun _ _ _ e k => (hf e k).2) (fun j => (h j M.sep.snd).ge)
  refine le_trans ?_ (add_le_add ha hb)
  rw [add_add_add_comm (p.on G _) ↑_ _ ↑_, ← p.ep_on_prod]
  apply add_le_add_left
  exact p.ep_on_read _ _ _ _ (fun j => (j,j))
    (fun _ _ _ e => ⟨e,e⟩) (fun _ => rfl)

theorem eval_select_impl [Finite J] {L : Layout P I} {M : Layout P J}
    {a : I → K} {b : J → K}
    (g : J → I) (hg : M.fmt.Morph L.fmt g)
    (hb : ∀ j, b j = a (g j))
    (hc : ∀ j, b j ≠ 0 → M.score j ≤ L.score (g j)) :
    p.eval M b ≤ p.eval L a := by
  apply p.eval_homog
  intro n _ V _ G f i hf h hi
  simp only [hb]
  refine p.trial_fin L a (fun j k => g (f j k)) (fun _ _ _ e k => hg (hf e k)) fun j => ?_
  rw [h j (L.sep.comp _ hg)]
  exact Finset.sum_le_sum fun _ _ => hc _ (hi _)

theorem eval_mono_impl {L L' : Layout P I} {a : I → K}
    (he : L.fmt = L'.fmt)
    (h : ∀ i, a i ≠ 0 → L.score i ≤ L'.score i) :
    p.eval L a ≤ p.eval L' a :=
  p.eval_select_impl id (by rw [he]; exact L'.fmt.morph_id) (fun _ => rfl) h

lemma ep_eval_on {c : ℝ} (hc : ∀ i, a i ≠ 0 → L.score i = c) :
    p.eval L a = p.on L.fmt a + c := by
  rw [← p.eval_const_impl]
  exact le_antisymm (p.eval_mono_impl rfl fun _ h => (hc _ h).le)
    (p.eval_mono_impl rfl fun _ h => (hc _ h).ge)

theorem ep_eval_face {R : Type} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R]
    (d : I → R) (c : R) (hd : L.fmt.ASep d) (hs : ∀ i, a i ≠ 0 → d i ≤ c) :
    p.eval L ({i | d i = c}.indicator a) ≤ p.eval L a := by
  apply p.eval_homog
  intro n _ V _ G f i hf h hi
  have hmem : ∀ k, d (f i k) = c :=
    fun k => of_not_not fun g => hi k (Set.indicator_of_notMem
      (show f i k ∉ {i | d i = c} from g) _)
  have he (j : V) :
      ∏ k, {i | d i = c}.indicator a (f j k) = ∏ k, a (f j k) := by
    by_cases hne : ∀ k, a (f j k) ≠ 0
    · refine Finset.prod_congr rfl fun k hk => Set.indicator_of_mem ?_ _
      by_contra hbad
      have hlt : ∑ l, d (f j l) < ∑ l, d (f i l) := Finset.sum_lt_sum
        (fun l _ => (hs _ (hne l)).trans (hmem l).ge)
        ⟨k,hk,(lt_of_le_of_ne (hs _ (hne k)) hbad).trans_le (hmem k).ge⟩
      exact hlt.ne (h j hd)
    push Not at hne
    obtain ⟨k,hk⟩ := hne
    rw [Finset.prod_eq_zero (Finset.mem_univ k), Finset.prod_eq_zero (Finset.mem_univ k) hk]
    simp [Set.indicator,hk]
  simp_rw [he]
  exact p.trial_fin L a f hf fun j => (h j L.sep).ge

lemma ep_eval_pull (L : Layout Q I) (g : Q → P) :
    (p.pull g).eval L a = p.eval (L.map g) a := by
  apply le_antisymm
  · apply (p.pull g).eval_homog
    intro n _ V _ G f i hf h _
    refine p.trial_fin (L.map g) a (G := G.map g) f ?_ fun j => (h j L.sep).ge
    simpa using hf.map g
  · apply p.eval_refined (L.map g) a L.fmt
    intro n _ c i _
    simp only [Layout.map_fmt,Layout.map_score, ← Format.map_pi]
    have := (p.pull g).ep_rect_gain L a (ep_fiber_rect _ c)
      (fun _ hj => (ep_same_fiber hj i.2 L.sep).ge)
    rw [Fintype.card_fin] at this
    exact this

lemma ep_on_kernel [Finite J] (F : Format P I) (G : Format P J) (b : J → K)
    {δ : WithBot ℝ} (k : I → J → K)
    (hs : (F.prod G).Sep (fun x => k x.1 x.2))
    (hc : ∀ i j, p.logVal (k i j) ≤ δ)
    (hb : ∀ j, b j = ∑ᶠ i, a i * k i j) :
    p.on G b ≤ p.on F a + δ := by
  rw [funext hb]
  exact p.act_bound (b := Box.of F) (c := Box.of G) ⟨k,hs⟩ _ hc

lemma ep_lv_prod {α : Type} (v : LogVal K) (s : Finset α) (f : α → K) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => simp [h,ih]

omit [Finite I] in
lemma stamp_split (F : Format P I) [Fintype I] [Fintype (Stamps F n)]
    (a : (Fin n → I) → K) :
    ∑ i, a i = ∑ c : Stamps F n, ∑ᶠ i : ep_fiber F c, a i := by
  classical
  change _ = ∑ c : Stamps F n,
    ∑ᶠ i : {x : Fin n → I // Quotient.mk (stampRel F n) x = c}, a i
  simp only [finsum_eq_sum_of_fintype]
  exact (Fintype.sum_fiberwise _ _).symm

theorem eval_kernel_impl [Finite J] (M : Layout P J) (b : J → K) {δ : ℝ} (k : I → J → K)
    (hs : (L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
    (hc : ∀ i j, p.logVal (k i j) ≤ ↑(δ + L.score i - M.score j))
    (hb : ∀ j, b j = ∑ᶠ i, a i * k i j) :
    p.eval M b ≤ p.eval L a + δ := by
  let t := (Box.of M.fmt).support
  have ht : M.fmt.On t := (Box.of M.fmt).on_support
  refine p.ep_eval_cap M b (p.width t * Nat.card I) ?_
  intro n hn s d hrect hd
  rw [← p.ep_on_sub _ _ hrect]
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (Stamps L.fmt n)
  let v (c : Stamps L.fmt n) (j : s) :=
    ∑ᶠ i : ep_fiber L.fmt c, (∏ l, a (i.val l)) * ∏ l, k (i.val l) (j.val l)
  have hv (j : s) : ∏ l, b (j.val l) = ∑ c, v c j := by
    simp only [hb,finsum_eq_sum_of_fintype,Fintype.prod_sum,Finset.prod_mul_distrib]
    exact stamp_split L.fmt _
  refine (add_le_add_left (p.ep_on_sum_le ((Format.pi fun _ => M.fmt).sub hrect) (t := t)
    (fun _ h _ _ _ => ht _ h _ _) _ v hv) _).trans ?_
  rw [← lse_add]
  apply lse_stamps_le _ (p.width_nonneg t)
  intro c
  let G := (Format.pi fun _ => L.fmt).sub (ep_fiber_rect _ c)
  let w := ∑ l, L.score (c.out l)
  have he (i : ep_fiber L.fmt c) : ∑ l, L.score (i.val l) = w :=
    ep_same_fiber i.2 (show c.out ∈ ep_fiber L.fmt c from c.out_eq) L.sep
  refine (add_le_add_left (p.ep_on_kernel _ G _ (v c) (δ := ↑(w + n • δ - d))
    (fun i j => ∏ l, k (i.val l) (j.val l)) ?_ ?_ (fun _ => rfl)) _).trans ?_
  · apply Format.Sep.prod
    intro l _
    exact hs.comp (F := G.prod ((Format.pi fun _ => M.fmt).sub hrect))
       (fun x => (x.1.val l,x.2.val l)) (fun _ _ _ e => ⟨e.1 l,e.2 l⟩)
  · intro i j
    rw [ep_lv_prod]
    refine (Finset.sum_le_sum fun _ _ => hc _ _).trans ?_
    rw [← WithBot.coe_sum,WithBot.coe_le_coe,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,add_comm _ w]
    exact sub_le_sub_left (hd _ j.2) _
  · rw [add_assoc,← WithBot.coe_add,sub_add_cancel,WithBot.coe_add,← add_assoc,
      WithBot.coe_nsmul,smul_add]
    apply add_le_add_left
    exact p.trial_fin L a _ (Format.morph_sub _) (fun i => (he i).ge)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
