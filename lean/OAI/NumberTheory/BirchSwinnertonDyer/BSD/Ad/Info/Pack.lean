module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Block
public import Mathlib.Logic.Equiv.Fintype

/-! # Finite balanced coding -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Info
open Real

section Pack
variable {X H R : Type} {A : Type*} (f : X → A)

private def Pure (e : H × R ≃ X) (h : H) : Prop :=
  ∀ s t, f (e (h,s)) = f (e (h,t))

private def Bad (e : H × R ≃ X) (x : X) : Prop :=
  ¬Pure f e (e.symm x).1

private theorem goodLabel (e : H × R ≃ X) :
    Except (Bad f e) (fun x => (e.symm x).1) f := by
  rintro x y
  obtain ⟨⟨h,s⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨k,t⟩,rfl⟩ := e.surjective y
  simp only [Bad, Equiv.symm_apply_apply, not_not]
  rintro p _ rfl
  exact p s t

variable [Finite X] [Finite H] [Finite R]

private theorem exists_sorted (e₀ : H × R ≃ X) :
    ∃ e : H × R ≃ X,
      ∀ x, Bad f e x →
      Nat.card { y // both f (Bad f e) y = both f (Bad f e) x } < Nat.card R := by
  classical
  obtain ⟨e, _, best⟩ := Set.Finite.exists_maximalFor
    (fun e : H × R ≃ X => { h | Pure f e h }) Set.univ (Set.toFinite _) ⟨e₀, Set.mem_univ _⟩
  refine ⟨e, fun x hx => ?_⟩
  let h := (e.symm x).1
  change ¬ Pure f e h at hx
  let B := { y // both f (Bad f e) y = both f (Bad f e) x }
  change Nat.card B < Nat.card R
  by_contra! ha
  obtain ⟨a⟩ : Nonempty (R ↪ B) := by
    cases nonempty_fintype R
    cases nonempty_fintype B
    exact Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using ha)
  let D := { z // Bad f e z }
  let u (s : R) : D := ⟨e (h,s), by simp [Bad,hx]⟩
  let v (s : R) : D := ⟨(a s).val, (show Bad f e (a s).val = Bad f e x from
    congrArg Prod.snd (a s).prop) ▸ (show Bad f e x from hx)⟩
  have iu : Function.Injective u :=
    fun _ _ eq => congrArg Prod.snd (e.injective (congrArg Subtype.val eq))
  have iv : Function.Injective v :=
    fun _ _ eq => a.injective (Subtype.ext (congrArg (fun z : D => z.val) eq))
  obtain ⟨τ,t⟩ := Equiv.Perm.exists_extending_pair u v iu iv

  let e' : H × R ≃ X := e.trans (τ.extendDomain (Equiv.refl D))
  have mono (k) (p : Pure f e k) : Pure f e' k := by
    have hp (s) : e' (k,s) = e (k,s) :=
      τ.extendDomain_apply_not_subtype _ (by simp [Bad,p])
    intro s r
    rw [hp,hp]
    exact p s r
  have win (s) : f (e' (h,s)) = f x := by
    have step : e' (h,s) = (τ (u s)).val :=
      τ.extendDomain_apply_image (Equiv.refl D) (u s)
    rw [step, t]
    exact congrArg Prod.fst (a s).prop
  have add : Pure f e' h := fun s r => (win s).trans (win r).symm
  exact hx (best (Set.mem_univ e') (fun k => mono k) add)

variable [Nonempty X] [Nonempty H] [Nonempty R]

omit [Nonempty X] in
private theorem surprise_lower (e : H × R ≃ X) (x : X)
    (h : Nat.card { y // f y = f x } < Nat.card R) : bits H ≤ surprise f x := by
  have hm : mass f (f x) ≤ (Nat.card H : ℝ)⁻¹ := by
    rw [mass, prob_eq_card, ← Nat.card_congr e, Nat.card_prod, Nat.cast_mul,
      div_le_iff₀ (mul_pos (card_pos H) (card_pos R)),
      ← mul_assoc, inv_mul_cancel₀ (card_pos H).ne', one_mul]
    exact_mod_cast h.le
  have hh := log_le_log (mass_pos _ _) hm
  rw [log_inv] at hh
  exact le_neg.mpr hh

/-- Quantitative finite coding: pack into a hot label of log size at
least center+margin. The miss probability times margin is at most 1
plus mean absolute deviation of surprise from center. -/
theorem exists_pack (e₀ : X ≃ H × R) :
    ∃ e : X ≃ H × R, ∀ r : ℝ,
      miss f (fun x => (e x).1) * (bits H - r) ≤ deviation f r + 1 := by
  obtain ⟨e,he⟩ := exists_sorted f e₀.symm
  let p := Bad f e
  refine ⟨e.symm, fun r => ?_⟩
  rcases le_total (bits H - r) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (miss_nonneg ..) h).trans
      (add_nonneg (deviation_nonneg _ _) zero_le_one)
  calc
    _ ≤ prob p * (bits H - r) :=
      mul_le_mul_of_nonneg_right (goodLabel f e).miss_le h

    _ ≤ deviation (both f p) r := by
      rw [← avg_tick_const]
      refine avg_mono fun x => ?_
      by_cases hx : p x
      · rw [show tick (p x) = 1 by simp [hx], one_mul]
        exact (sub_le_sub (surprise_lower _ e x (he x hx)) le_rfl).trans (le_abs_self _)
      · simp [hx]
    _ ≤ deviation f r + given p f := deviation_both _ _ _
    _ ≤ _ := by
      refine add_le_add le_rfl ((given_le _ _).trans ?_)
      rw [shannon_pred]
      exact binEntropy_le_log_two.trans log_two_le

end Pack

/-- A domain rich in factors: can take a balanced label with
information in any interval of width d within [0,bits X]. -/
def Rich (X : Type) (d : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ bits X → ∃ p : Cell X, t ≤ bits p.Hot ∧ bits p.Hot ≤ t + d

section Rich

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {d : ℝ}

omit [Finite X] [Nonempty X] in
theorem Rich.mono (h : Rich X d) {d' : ℝ} (hd : d ≤ d') : Rich X d' := by
  intro t ht hx
  obtain ⟨p,hp,hp'⟩ := h t ht hx
  exact ⟨p,hp,hp'.trans (add_le_add le_rfl hd)⟩

theorem Rich.nonneg (h : Rich X d) : 0 ≤ d := by
  obtain ⟨p,hp,hp'⟩ := h 0 le_rfl (bits_nonneg X)
  simpa using hp.trans hp'

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem Rich.pre (h : Rich Y d) (e : X ≃ Y) : Rich X d := by
  intro t ht hx
  obtain ⟨p,hp⟩ := h t ht (hx.trans_eq (bits_congr e))
  exact ⟨p.pre e,hp⟩

theorem rich (X : Type) : Rich X (bits X) :=
  fun _ ht hx => ⟨.full X, hx, le_add_of_nonneg_left ht⟩

theorem Rich.prod (h : Rich X d) (h' : Rich Y d) : Rich (X × Y) d := by
  intro t ht hx
  rw [bits_prod] at hx
  rcases le_total t (bits X) with hl|hl
  · obtain ⟨p,hp⟩ := h t ht hl
    refine ⟨p.prod (Cell.full Y).flip, ?_⟩
    change t ≤ bits (p.Hot × Unit) ∧ bits (p.Hot × Unit) ≤ t + d
    rw [bits_prod,bits_zero Unit,add_zero]
    exact hp
  · obtain ⟨q,hq,hq'⟩ := h' (t - bits X) (by linarith) (by linarith)
    refine ⟨(Cell.full X).prod q, ?_⟩
    change t ≤ bits (X × q.Hot) ∧ bits (X × q.Hot) ≤ t + d
    rw [bits_prod]
    constructor <;> linarith

private theorem rich_fin (h : Rich X d) (n : ℕ) : Rich (Fin n → X) d := by
  induction n with
  | zero => exact (rich _).mono (by simpa [bits_zero] using h.nonneg)
  | succ n ih => exact (h.prod ih).pre (Fin.consEquiv _).symm

theorem Rich.pow (h : Rich X d) (I : Type) [Finite I] : Rich (I → X) d := by
  cases nonempty_fintype I
  exact (rich_fin h _).pre ((Fintype.equivFin I).arrowCongr (Equiv.refl X))

theorem Rich.pack (h : Rich X d) {A : Type*} (f : X → A) (r : ℝ)
    (hr : 0 ≤ r) (hu : r ≤ bits X) (n : ℝ) (hn : 0 < n) :
    ∃ p : Cell X, r ≤ bits p.Hot ∧
      bits p.Hot / n ≤ r/n + √((deviation f r + 1)/n) + d/n ∧
      miss f p.label ≤ √((deviation f r + 1)/n) := by
  let s := √((deviation f r + 1)/n)
  have hd : 0 < deviation f r + 1 := add_pos_of_nonneg_of_pos (deviation_nonneg _ _) zero_lt_one
  have hs : 0 < s := sqrt_pos.mpr (div_pos hd hn)
  have hs2 : s * (s*n) = deviation f r + 1 := by
    rw [← mul_assoc, ← sq, sq_sqrt (div_pos hd hn).le, div_mul_cancel₀ _ hn.ne']
  have rewrite : r/n + s + d/n = (r + s*n + d)/n := by
    rw [add_div (r + s*n), add_div r, mul_div_cancel_right₀ _ hn.ne']
  change ∃ p : Cell X, r ≤ bits p.Hot ∧ bits p.Hot / n ≤ r/n + s + d/n ∧ miss f p.label ≤ s
  simp only [rewrite, div_le_div_iff_of_pos_right hn]
  rcases le_total (bits X) (r + s*n) with he|he
  · refine ⟨.full X, hu, he.trans (le_add_of_nonneg_right h.nonneg), ?_⟩
    exact (Determines.comp id f).miss_zero.trans_le hs.le

  · obtain ⟨p,hp,hp'⟩ := h (r + s*n) (by positivity) he
    obtain ⟨e,he⟩ := exists_pack f p.eqv
    refine ⟨⟨_,_,e⟩, (le_add_of_nonneg_right (mul_pos hs hn).le).trans hp, hp', ?_⟩
    apply le_of_mul_le_mul_right _ (mul_pos hs hn)
    rw [hs2]
    refine le_trans ?_ (he r)
    exact mul_le_mul_of_nonneg_left (by linarith) (miss_nonneg ..)

end Rich

open Filter Topology

/-- Sequence index is i : ℕ. Scale n i > 0, tends to ∞. -/
structure Scale where
  n : ℕ → ℝ
  pos (i) : 0 < n i
  u : Filter ℕ
  grows : Tendsto n u atTop

/-- Asymptotic per-symbol limit. -/
def Rate (n : Scale) (x : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun i => x i / n.n i) n.u (𝓝 a)

namespace Rate

variable {n : Scale} {x y : ℕ → ℝ} {a b : ℝ}

theorem lim (h : Rate n x a) : Tendsto (fun i => x i / n.n i) n.u (𝓝 a) := h

theorem congr (h : Rate n x a) (e : ∀ i, x i = y i) : Rate n y a := funext e ▸ h

theorem const (n : Scale) (c : ℝ) : Rate n (fun _ => c) 0 := tendsto_const_nhds.div_atTop n.grows

theorem mul (hx : Rate n x a) (hy : Tendsto y n.u (𝓝 b)) :
    Rate n (fun i => y i * x i) (b*a) := by
  simpa [Rate, mul_div_assoc] using hy.mul hx.lim

theorem scaled (n : Scale) (c : ℝ) : Rate n (fun i => n.n i * c) c := by
  unfold Rate
  simp [mul_div_cancel_left₀ _ (n.pos _).ne',tendsto_const_nhds]

theorem add (hx : Rate n x a) (hy : Rate n y b) :
    Rate n (fun i => x i + y i) (a+b) := by
  simp only [Rate, add_div]
  exact hx.lim.add hy.lim

theorem sub (hx : Rate n x a) (hy : Rate n y b) :
    Rate n (fun i => x i - y i) (a-b) := by
  simp only [Rate, sub_div]
  exact hx.lim.sub hy.lim

theorem squeeze {z : ℕ → ℝ} (hx : Rate n x a) (hy : Rate n y a)
    (lb : ∀ i, x i ≤ z i) (ub : ∀ i, z i ≤ y i) :
    Rate n z a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hx.lim hy.lim
    (fun i => (div_le_div_iff_of_pos_right (n.pos i)).mpr (lb i))
    (fun i => (div_le_div_iff_of_pos_right (n.pos i)).mpr (ub i))

theorem mono (hy : Rate n y 0) (lb : ∀ i, 0 ≤ x i) (ub : ∀ i, x i ≤ y i) : Rate n x 0 :=
  squeeze (const n 0) hy lb ub

theorem sqrt_n (n : Scale) : Rate n (fun i => √(n.n i)) 0 := by
  unfold Rate
  have l := tendsto_const_nhds.div_atTop (a := (1 : ℝ)) (tendsto_sqrt_atTop.comp n.grows)
  refine l.congr (fun i => ?_)
  change 1 / √(n.n i) = _
  rw [div_eq_div_iff (sqrt_pos.mpr (n.pos i)).ne' (n.pos i).ne', ←sq, sq_sqrt (n.pos i).le, one_mul]

end Rate

section LimitPack

variable {X : ℕ → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  {A : ℕ → Type*}

/-- A sequence of balanced labels efficiently encodes f at rate a. -/
structure Encodes (n : Scale) (f : ∀ i, X i → A i) (p : ∀ i, Cell (X i)) (a : ℝ) : Prop where
  hot : Rate n (fun i => bits (p i).Hot) a
  entropy : Rate n (fun i => shannon (f i)) a
  errors : Tendsto (fun i => miss (f i) (p i).label) n.u (𝓝 0)

/-- AEP-type assertion. If domains X are rich in factors to fixed precision and
surprise has sublinear mean deviation from centers of asymptotic rate a,
there are efficient balanced encodings. -/
theorem exists_encodes (n : Scale) {d : ℝ} (hx : ∀ i, Rich (X i) d)
    (f : ∀ i, X i → A i) {r : ℕ → ℝ} {a : ℝ}
    (hr : Rate n r a) (hl : ∀ i, 0 ≤ r i) (hu : ∀ i, r i ≤ bits (X i))
    (hd : Rate n (fun i => deviation (f i) (r i)) 0) :
    ∃ p, Encodes n f p a := by
  choose p hp hq he using
    (fun i => (hx i).pack (f i) (r i) (hl i) (hu i) (n.n i) (n.pos i))
  have hs : Tendsto (fun i => √((deviation (f i) (r i) + 1) / n.n i)) n.u (𝓝 0) := by
    simpa using (hd.add (Rate.const n 1)).lim.sqrt
  refine ⟨p, ?_, ?_, ?_⟩

  · have hb := (hr.lim.add hs).add (Rate.const n d).lim
    rw [add_zero, add_zero] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hr.lim hb
      (fun i => (div_le_div_iff_of_pos_right (n.pos i)).mpr (hp i)) hq
  · have h₁ := hr.sub hd
    have h₂ := hr.add hd
    rw [sub_zero] at h₁
    rw [add_zero] at h₂
    have h i := abs_le.mp (shannon_sub_le (f i) (r i))
    exact h₁.squeeze h₂ (fun i => by linarith [(h i).1]) (fun i => by linarith [(h i).2])
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => miss_nonneg ..) he

end LimitPack

section BlockPack

variable (n : Scale) (I : ℕ → Type) [∀ i, Finite (I i)]
  (h : ∀ i, (Nat.card (I i) : ℝ) = n.n i) {U : Type} [Finite U] [Nonempty U] {L : Type*}

include h

theorem rate_bits_pow (U : Type) : Rate n (fun i => bits (I i → U)) (bits U) := by
  simpa only [bits_pow,h] using Rate.scaled n (bits U)

theorem rate_shannon_pow (f : U → L) :
    Rate n (fun i => shannon (block (I i) f)) (shannon f) := by
  simpa only [shannon_block,h] using Rate.scaled n (shannon f)

theorem block_pack (f : U → L) :
    ∃ p, Encodes n (fun i => block (I i) f) p (shannon f) := by
  apply exists_encodes n (fun i => (rich U).pow (I i)) _ (Rate.scaled n (shannon f))
  · exact fun i => mul_nonneg (n.pos i).le (shannon_nonneg f)
  · intro i
    rw [bits_pow, h i]
    exact mul_le_mul_of_nonneg_left (shannon_le _) (n.pos i).le
  · have k := (Rate.sqrt_n n).mul (tendsto_const_nhds (x := √(variance (surprise f))))
    rw [mul_zero] at k
    refine k.mono (fun _ => deviation_nonneg ..) fun i => ?_
    rw [← h i, mul_comm (√(variance (surprise f)))]
    exact deviation_block _ _

end BlockPack

section Encodes

variable {n : Scale} {X Y : ℕ → Type}
  [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
  {A B : ℕ → Type*} {d a b : ℝ}
  {p q : ∀ i, Cell (X i)} {f : ∀ i, X i → A i} {g : ∀ i, X i → B i}

theorem Rate.cold (hx : Rate n (fun i => bits (X i)) d)
    (h : Rate n (fun i => bits (p i).Hot) a) :
    Rate n (fun i => bits (p i).Cold) (d-a) :=
  (hx.sub h).congr fun i => by rw [(p i).sizes]; ring

theorem Encodes.label (hp : Rate n (fun i => bits (p i).Hot) a) :
    Encodes n (fun i => (p i).label) p a where
  hot := hp
  entropy := hp.congr fun _ => (Cell.shannon_label _).symm
  errors := by simp [tendsto_const_nhds]

theorem Encodes.pre (h : Encodes n f p a) (e : ∀ i, Y i ≃ X i) :
    Encodes n (fun i y => f i (e i y)) (fun i => (p i).pre (e i)) a where
  hot := h.hot
  entropy := h.entropy.congr fun _ => (shannon_relabel _ _).symm
  errors := h.errors.congr fun i => (miss_relabel (e i) (f i) (p i).label).symm

theorem Encodes.congr (h : Encodes n f p a)
    (h₁ : ∀ i, Determines (f i) (g i)) (h₂ : ∀ i, Determines (g i) (f i)) :
    Encodes n g p a where
  hot := h.hot
  entropy := h.entropy.congr fun i => (h₁ i).eq (h₂ i)
  errors := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.errors
    (fun _ => miss_nonneg ..) (fun i => (h₁ i).miss_le _)

theorem Encodes.prod {s : ∀ i, Cell (Y i)} {g : ∀ i, Y i → B i}
    (h : Encodes n f p a) (k : Encodes n g s b) :
    Encodes n (fun i => Prod.map (f i) (g i)) (fun i => (p i).prod (s i)) (a+b) where
  hot := (h.hot.add k.hot).congr fun _ => (bits_prod _ _).symm
  entropy := (h.entropy.add k.entropy).congr fun _ => (shannon_prod _ _).symm
  errors := by
    have t := h.errors.add k.errors
    rw [add_zero] at t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => miss_nonneg ..)
      (fun i => miss_prod (f i) (p i).label (g i) (s i).label)

theorem Encodes.slack (h : Encodes n f p a) (hx : Rate n (fun i => bits (X i)) d) :
    Rate n (fun i => given (f i) (p i).label) 0 := by
  have r := (Rate.const n 1).add (hx.mul h.errors)
  rw [zero_mul,add_zero] at r
  exact r.mono (fun _ => given_nonneg ..) (fun _ => given_le_miss ..)

theorem Encodes.overhead (h : Encodes n f p a) (hx : Rate n (fun i => bits (X i)) d) :
    Rate n (fun i => given (p i).label (f i)) 0 := by
  have r := ((h.slack hx).add h.hot).sub h.entropy
  rw [zero_add,sub_self] at r
  refine r.congr fun i => ?_
  rw [← (p i).shannon_label, ← chain, shannon_swap, chain, add_sub_cancel_right]

/-- If f determines g, and p,q efficiently encode f,g, the two encodings jointly
may be encoded at the rate for f. -/
theorem Encodes.join (h : Encodes n f p a) (k : Encodes n g q b)
    (det : ∀ i, Determines (f i) (g i))
    (hx : Rate n (fun i => bits (X i)) d) {c : ℝ} (rich : ∀ i, Rich (X i) c) :
    ∃ s : ∀ i, Cell (X i), Rate n (fun i => bits (s i).Hot) a ∧
      Tendsto (fun i => miss (p i).label (s i).label) n.u (𝓝 0) ∧
      Tendsto (fun i => miss (q i).label (s i).label) n.u (𝓝 0) := by
  let joint i := both (p i).label (q i).label
  have e : ∃ s, Encodes n joint s a := by
    apply exists_encodes n rich _ h.hot

    · exact fun _ => bits_nonneg _
    · intro i
      rw [(p i).sizes]
      exact le_add_of_nonneg_right (bits_nonneg _)
    · have r := (k.overhead hx).add (h.slack hx)
      rw [add_zero] at r
      refine r.mono (fun _ => deviation_nonneg ..) fun i => ?_
      refine (deviation_both ..).trans ?_
      rw [(p i).deviation_label, sub_self, abs_zero, zero_add]
      exact (given_tri _ (g i) _).trans (add_le_add le_rfl ((det i).given_le _))
  obtain ⟨s,hs⟩ := e
  refine ⟨s, hs.hot, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs.errors
      (fun _ => miss_nonneg ..) (fun _ => Determines.left.miss_le _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs.errors
      (fun _ => miss_nonneg ..) (fun _ => Determines.right.miss_le _)

end Encodes
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info
