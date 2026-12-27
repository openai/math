module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint.Copy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.EntropyLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Trace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Tilt

open Protocol Joint Joint.Copy Score SharedCat Filter Topology MeasureTheory Classical

variable {L : Type*} [CompleteLattice L]
  [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {α : Type*}
variable (v : α → Score L)

section
variable {S T K : Type*}

def combine (op : T → T → T) (f : S → T) (z : T) (A : Finset S) : T :=
  A.toList.foldr (fun s x => op (f s) x) (if h : A.Nonempty then f h.choose else z)

lemma combine_inf [SemilatticeInf K] [OrderTop K]
    (op : T → T → T) (f : S → T) (z : T) (A : Finset S) (h : A.Nonempty)
    (g : T → K) (hg : ∀ a b, g (op a b) = g a ⊓ g b) :
    g (combine op f z A) = A.inf (fun s => g (f s)) := by
  have aux (l : List S) (x : K) :
      x ≤ g (l.foldr (fun s x => op (f s) x) (f h.choose)) ↔
      (∀ s ∈ l, x ≤ g (f s)) ∧ x ≤ g (f h.choose) := by
    induction l <;> simp [*, and_assoc]
  rw [combine, _root_.dite_eq_left h]
  refine eq_of_forall_le_iff (fun x => ?_)
  simp only [aux, Finset.mem_toList, Finset.le_inf_iff]
  exact and_iff_left_of_imp (fun h' => h' _ h.choose_spec)
end

def meet : Finset (Term α) → Term α :=
  combine Term.inf id (.const 0)

def w (A : Finset (Term α)) := ((meet A).eval v).trace

def levelW (A : Finset (Term α)) (t) :=
  size (A.inf fun a => (a.eval v).level t)

lemma level_meet (A : Finset (Term α)) (h : A.Nonempty) (t) :
    ((meet A).eval v).level t = A.inf fun a => (a.eval v).level t :=
  combine_inf Term.inf id (.const 0) _ h (fun a => (a.eval v).level t) (by simp)

lemma levelW_anti (A) : Antitone (levelW v A) := by
  intro t u h
  exact size_strictMono.monotone (Finset.inf_mono_fun (fun a _ => (a.eval v).antitone h))

lemma levelW_left (A) (t) :
    Tendsto (levelW v A) (𝓝[<] t) (𝓝 (levelW v A t)) :=
  continuous_size.continuousAt.tendsto.comp
    (Tendsto.finset_inf_nhds_apply (fun a _ => (a.eval v).tendsto_level_left t))

lemma w_insert {A : Finset (Term α)} (h : A.Nonempty) {b : Term α}
    (hle : ∀ t, A.inf (fun a => (a.eval v).level t) ≤ (b.eval v).level t) :
    w v (insert b A) = w v A := by
  unfold w
  refine congrArg trace (Score.ext fun t => ?_)
  rw [level_meet _ _ (Finset.insert_nonempty ..), level_meet _ _ h, Finset.inf_insert]
  exact inf_eq_right.mpr (hle t)

lemma w_cost (hv : ∀ i, (v i).Bounded) (A) {c d : ℝ} (hle : d ≤ c) :
    w v (insert (.const c) A) - w v (insert (.const d) A) =
      ∫ t in d..c, levelW v A t := by
  rw [w, w, trace_sub (Term.bounded_eval _ hv).l1 (Term.bounded_eval _ hv).l1,
    intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
  congr 1
  ext t
  simp only [level_meet _ _ (Finset.insert_nonempty ..), Finset.inf_insert,
    Term.eval, level_const, Set.indicator, Set.mem_Ioc]
  rcases le_or_gt t d with h|h
  · simp [h, h.trans hle, h.not_gt]
  · by_cases e : t ≤ c <;> simp [h, h.not_ge, e, levelW]

namespace Recover

def shrink (r c : ℝ) (a : Term α) : Term α := ((a.shift (-c)).scale r).shift c

lemma shrink_level {r : ℝ} (hr : 0 < r) (c t : ℝ) (a : Term α) :
    ((shrink r c a).eval v).level t = (a.eval v).level ((t - c) / r + c) := by
  simp [shrink, level_scale _ hr]

variable {v}
variable {I : Type} {A : I → Finset (Term α)}
variable {X : I → Type} [∀ i, Fintype (X i)] {P : ∀ i, Protocol.Dist (X i)}
variable {m : Setoid (∀ i, X i)} [Fintype I] [DecidableEq I]

lemma free (p : Plan (w v) A P) {a b : Term α}
    (h : p.Knows a m) (le : a.eval v ≤ b.eval v) : p.Knows b m := by
  refine p.free (Finset.singleton_nonempty a) (by simpa using h) _ (w_insert _ (by simp) ?_)
  intro t; simpa using le t

lemma knows_shrink (p : Plan (w v) A P) {a : Term α} {r c : ℝ}
    (h : p.Knows a m) (k : p.Knows (.const c) m)
    (hr : 0 < r) (hle : r ≤ 1) : p.Knows (shrink r c a) m := by
  apply p.free (Finset.insert_nonempty a {Term.const c})
  · simpa using And.intro h k
  apply w_insert _ (by simp)
  intro t
  simp [shrink_level _ hr]
  split_ifs with ht
  · rw [inf_top_eq]
    apply antitone
    rw [← le_sub_iff_add_le, div_le_iff₀ hr]
    simpa using mul_le_mul_of_nonpos_left hle (sub_nonpos_of_le ht)
  · simp

lemma shrink_lower {a : Term α} {r c M b : ℝ}
    (h : const (-M) ≤ a.eval v) (hr : 0 < r) (hc : c ≤ 0) (hb : M * r ≤ b) :
    const (c - b) ≤ (shrink r c a).eval v := by
  rw [const_le_iff, shrink_level _ hr]
  refine level_top_of_le h ?_
  rw [← le_sub_iff_add_le, div_le_iff₀ hr]
  linarith [mul_nonpos_of_nonpos_of_nonneg hc hr.le]

/-- Transmit read from the sector at c-b and shrunken predictors,
to the corresponding sector at c-d-b. -/
lemma shrink_cost (hv : ∀ i, (v i).Bounded)
    (B : Finset (Term α)) {r c d b δ : ℝ}
    (hr : 0 < r) (hc : -δ ≤ c) (hd : 0 ≤ d) (hb : d + b ≤ δ * r) :
    let T := insert (.const (c-b)) (B.image (shrink r c))
    w v T - w v (insert (.const (c-d-b)) T) ≤ d * levelW v B (-2*δ) := by
  dsimp
  have h : c-d-b ≤ c-b := by linarith
  rw [Finset.insert_comm, w_insert _ (Finset.insert_nonempty ..), w_cost _ hv _ h]
  · have h' : (∫ _ in c-d-b..c-b, levelW v B (-2*δ)) = d * levelW v B (-2*δ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← h']
    apply intervalIntegral.integral_mono_on h (levelW_anti _ _).intervalIntegrable
      intervalIntegrable_const
    intro t ht
    have ht' : -δ ≤ (t-c)/r := by rw [le_div_iff₀ hr]; linarith [ht.1]
    have : -2*δ ≤ (t-c)/r + c := by linarith
    simpa [levelW, Function.comp_def, Finset.inf_image, shrink_level _ hr] using levelW_anti v B this
  · intro t
    rw [Finset.inf_insert]
    exact inf_le_left.trans (const_mono h t)

lemma input_gain (hv : ∀ i, (v i).Bounded)
    (B : Finset (Term α)) {δ : ℝ} (pos : 0 < δ) (hle : δ ≤ 1) :
    δ * ((1-δ) * levelW v B 0) ≤
      w v (insert (.const (-(δ^2))) B) - w v (insert (.const (-δ)) B) := by
  have h : -δ ≤ -(δ^2) := by nlinarith
  rw [w_cost _ hv _ h]
  calc
    _ = ∫ _ in -δ..-(δ^2), levelW v B 0 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ _ := intervalIntegral.integral_mono_on h intervalIntegrable_const
      (levelW_anti _ _).intervalIntegrable (fun t ht => levelW_anti v B
        (ht.2.trans (neg_nonpos.mpr (sq_nonneg δ))))

variable {O : Type} [LinearOrder O] [Fintype O]

structure Data (v : α → Score L) (B : O → Finset (Term α)) (δ : ℝ) where
  bounded : ∀ i, (v i).Bounded
  M : ℝ
  big : δ ≤ M
  lower : ∀ j a, a ∈ B j → const (-M) ≤ a.eval v
  N : ℕ
  d : ℝ
  d0 : 0 ≤ d
  total : N * d = δ
  r : O → ℝ
  b : O → ℝ
  r0 : ∀ j, 0 < r j
  r1 : ∀ j, r j ≤ 1
  b0 : ∀ j, 0 ≤ b j
  b1 : ∀ j, b j ≤ δ^2
  gap : ∀ j, d + b j ≤ δ * r j
  early : ∀ {k j}, k < j → M * r j ≤ b k

variable {B : O → Finset (Term α)} {δ : ℝ}

lemma data (hv : ∀ i, (v i).Bounded)
    (pos : 0 < δ) (le : δ ≤ 1) : Nonempty (Data v B δ) := by
  have low : ∀ᶠ M in atTop, ∀ j, ∀ a : B j, const (-M) ≤ a.val.eval v := by
    refine eventually_all.mpr (fun j => eventually_all.mpr fun a => ?_)
    obtain ⟨c, -, hc, -⟩ := a.val.bounded_eval hv
    exact (eventually_ge_atTop (-c)).mono fun M h => (const_mono (by linarith)).trans hc
  obtain ⟨M, hM, lo⟩ := ((eventually_ge_atTop 1).and low).exists
  have hM' : 0 < M := by linarith
  let q := δ / 2 / M
  have q0 : 0 < q := by unfold q; positivity
  have q1 : q ≤ 1 := by unfold q; rw [div_le_iff₀ hM']; linarith
  let e := (Fintype.orderIsoFinOfCardEq O rfl).symm
  let r (j) := δ * q^(e j).val
  have r0 (j) : 0 < r j := by unfold r; positivity
  have rle (j) : r j ≤ δ := mul_le_of_le_one_right pos.le (pow_le_one₀ q0.le q1)
  let b (j) := δ * r j / 2
  have b0 (j) : 0 < b j := half_pos (mul_pos pos (r0 j))
  have get : ∀ᶠ N : ℕ in atTop, ∀ j, δ / N ≤ b j :=
    eventually_all.mpr fun j =>
      (tendsto_const_div_atTop_nhds_zero_nat δ).eventually (ge_mem_nhds (b0 j))
  obtain ⟨N, hN, hn⟩ := ((eventually_gt_atTop 0).and get).exists
  refine ⟨⟨hv,M,le.trans hM,fun j a ha => lo j ⟨a,ha⟩,
    N, δ/N, by positivity, by field_simp,
    r, b, r0, fun j => (rle j).trans le, fun j => (b0 j).le, ?_, ?_, ?_⟩⟩
  · intro j
    dsimp only [b]
    linarith [mul_le_mul_of_nonneg_left (rle j) pos.le, sq_nonneg δ]
  · intro j
    have := hn j
    dsimp only [b] at this ⊢
    linarith
  · intro k j h
    have re : r j ≤ r k * q := by
      dsimp only [r]
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one q0.le q1 (e.strictMono h)) pos.le
    refine (mul_le_mul_of_nonneg_left re hM'.le).trans (le_of_eq ?_)
    dsimp only [b, q]
    field_simp

namespace Data

def input (A : I → Finset (Term α)) (c : ℝ) := fun i => insert (.const c) (A i)

variable (d : Data v B δ) (f : Round A B X)

def Ready (p : Plan (w v) (input A (-(δ^2))) f.P) (c : ℝ) : Prop :=
  ∀ j, p.Knows (.const (c - d.b j)) (f.y j)

variable {p : Plan (w v) (input A (-(δ^2))) f.P} {c : ℝ}

lemma all (h : d.Ready f p c) (m : Setoid (∀ i, X i)) : p.Knows (.const c) m :=
  p.deduce f.y (fun j => free p (h j) (const_mono (sub_le_self _ (d.b0 j))))
    (fun _ _ e => f.inj e ▸ m.refl' _)

lemma newPredict (h : d.Ready f p c) (hc : c ≤ 0) {j a} (ha : a ∈ B j) :
    p.Knows (shrink (d.r j) c a) (f.y j) := by
  let ms : {i // a ∈ A i} ⊕ {k // k < j} → Setoid (∀ i, X i) :=
    Sum.elim (fun i => source i.val) (fun k => f.y k.val)
  apply p.deduce ms
  · rintro (⟨i, hi⟩|⟨k, hk⟩)
    · exact knows_shrink p (p.initial (Finset.mem_insert_of_mem hi))
        (d.all f h _) (d.r0 j) (d.r1 j)
    · exact free p (h k)
        (shrink_lower (d.lower _ _ ha) (d.r0 j) hc (d.early hk))
  · intro x x' e
    exact f.predict j a ha (fun i hi => e (.inl ⟨i,hi⟩)) (fun k hk => e (.inr ⟨k,hk⟩))

omit [Fintype O] in
lemma start (p : Plan (w v) (input A (-(δ^2))) f.P) : d.Ready f p 0 := by
  intro j
  apply p.deduce source
  · intro i
    exact free p (p.initial (i := i) (Finset.mem_insert_self ..)) (const_mono (by linarith [d.b1 j]))
  · exact fun x z e => (show x = z from funext e) ▸ (f.y j).refl' x

lemma advance (h : d.Ready f p c) (hc : c ≤ 0) (hδ : -δ ≤ c) :
    ∃ q, d.Ready f q (c-d.d) ∧
      q.cost ≤ p.cost + d.d * ∑ j, levelW v (B j) (-2*δ) * f.debit j := by
  let T j := insert (.const (c - d.b j)) ((B j).image (shrink (d.r j) c))
  have know (j) : ∀ a ∈ T j, p.Knows a (f.y j) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact h j
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact d.newPredict f h hc hb
  let target (j) : Term α := .const (c - d.d - d.b j)
  -- All senders and recipients know the previous reads.
  have common (j) : ∀ a ∈ insert (target j) (T j), p.Knows a (preRead f.y j) := by
    intro a ha
    apply p.deduce (fun k : {k // k < j} => f.y k)
    · rintro ⟨k,hk⟩
      have e := d.early hk
      have l : d.d + d.b j ≤ d.b k :=
        (d.gap j).trans ((mul_le_mul_of_nonneg_right d.big (d.r0 j).le).trans e)
      apply free p (h k)
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact const_mono (by linarith)
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact const_mono (by linarith [d.d0])
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact shrink_lower (d.lower _ _ hb) (d.r0 j) hc e
    · exact fun _ _ g => preRead_iff.mpr fun k hk => g ⟨k,hk⟩
  obtain ⟨q, -, e, hq⟩ := p.pay_many (fun j => Finset.insert_nonempty ..) know target _ common
  refine ⟨q,hq,?_⟩
  rw [e, Finset.mul_sum]
  refine add_le_add (le_refl _) (Finset.sum_le_sum (fun j _ => ?_))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (shrink_cost d.bounded _ (d.r0 j) hδ d.d0 (d.gap j)) (f.debit_nonneg _)

lemma steps (n : ℕ) (hn : n ≤ d.N) :
    ∃ p, d.Ready f p (-(n*d.d)) ∧
      p.cost ≤ n*d.d * ∑ j, levelW v (B j) (-2*δ) * f.debit j := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_mul, neg_zero]
    exact ⟨.start .., d.start f _, by simp⟩
  | succ n ih =>
    have hn' := (Nat.le_succ n).trans hn
    obtain ⟨p,hp,c⟩ := ih hn'
    have hδ : -δ ≤ -(n*d.d) :=
      neg_le_neg ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn') d.d0).trans d.total.le)
    obtain ⟨q,hq,e⟩ := d.advance f hp
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) d.d0)) hδ
    rw [Nat.cast_succ, add_mul, one_mul, neg_add', add_mul]
    exact ⟨q,hq,e.trans (add_le_add c le_rfl)⟩
end Data

lemma approx (hw : Balanced (w v))
    (hv : ∀ i, (v i).Bounded) (f : Round A B X) (pos : 0 < δ) (le : δ ≤ 1) :
    (1-δ) * ∑ i, levelW v (A i) 0 * f.credit i ≤ ∑ j, levelW v (B j) (-2*δ) * f.debit j := by
  obtain ⟨d⟩ := data (B := B) hv pos le
  have e := d.steps f d.N le_rfl
  rw [d.total] at e
  obtain ⟨p,hp,c⟩ := e
  have hfin : ∀ i, ∀ a ∈ Data.input A (-δ) i, p.Knows a (source i) := by
    intro i a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact d.all f hp _
    · exact p.initial (Finset.mem_insert_of_mem ha)
  rw [← mul_le_mul_iff_right₀ pos]
  apply le_trans _ ((p.bound hw _ (fun _ => Finset.mem_insert_self ..) _
    (fun _ => Finset.insert_nonempty ..) hfin).trans c)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc (1-δ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (input_gain hv _ pos le) (f.credit_nonneg _)

end Recover

theorem recover (hw : Balanced (w v)) (hv : ∀ i, (v i).Bounded) : EntropyLaw v := by
  apply EntropyLaw.of_terms
  rw [rounds]
  intro I O _ _ _ _ A B X _ f
  change ∑ i, levelW v (A i) 0 * f.credit i ≤ ∑ j, levelW v (B j) 0 * f.debit j
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun δ => 1 - δ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using hid.const_sub 1
  have h₂ : Tendsto (fun δ => -2*δ) (𝓝[>] (0:ℝ)) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using hid.const_mul (-2)
    · exact mem_of_superset self_mem_nhdsWithin fun _ h =>
        mul_neg_of_neg_of_pos (by norm_num : (-2:ℝ) < 0) h
  rw [← one_mul (∑ i, levelW v (A i) 0 * f.credit i)]
  refine le_of_tendsto_of_tendsto (h₁.mul_const _)
    (tendsto_finsetSum _ (fun j _ => ((levelW_left v _ _).comp h₂).mul_const _)) ?_
  exact mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun _ h => Recover.approx hw hv f h.1 h.2

end BSD.P2.Tilt

namespace BSD.P2.Joint.Balanced

open Protocol Filter Topology MeasureTheory

variable {S : Type*} {w : Finset S → ℝ}

lemma change (h : Balanced w) (c : ℝ) {v : Finset S → ℝ}
    (hv : ∀ A, A.Nonempty → v A = w A - c) : Balanced v := by
  intro I O _ _ _ _ A B X _ r n p
  unfold Round.Valid
  simp only [hv _ (n _), hv _ (p _), sub_eq_add_neg]
  exact (r.valid_shift w (-c)).mpr (h _ _ A B X r n p)

lemma mul (h : Balanced w) {c : ℝ} (hc : 0 ≤ c) : Balanced fun A => c * w A := by
  intro I O _ _ _ _ A B X _ r n p
  unfold Round.Valid
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h _ _ A B X r n p) hc

lemma limit {ι : Type*} {F : Filter ι} [F.NeBot] {f : ι → Finset S → ℝ}
    (h : ∀ i, Balanced (f i)) (ht : ∀ A, A.Nonempty →
      Tendsto (fun i => f i A) F (𝓝 (w A))) : Balanced w := by
  intro I O _ _ _ _ A B X _ r n p
  unfold Round.Valid
  exact le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ => (ht _ (n i)).mul_const _)
    (tendsto_finsetSum _ fun i _ => (ht _ (p i)).mul_const _)
    (.of_forall fun i => h i _ _ A B X r n p)

lemma integral {f : ℝ → Finset S → ℝ} (h : ∀ t, Balanced (f t)) {μ : Measure ℝ}
    (hint : ∀ A, A.Nonempty → Integrable (fun t => f t A) μ) :
    Balanced fun A => ∫ t, f t A ∂μ := by
  intro I O _ _ _ _ A B X _ r n p
  unfold Round.Valid
  have ha : ∀ i ∈ Finset.univ, Integrable (fun t => f t (A i) * r.credit i) μ :=
    fun i _ => (hint _ (n i)).mul_const _
  have hb : ∀ i ∈ Finset.univ, Integrable (fun t => f t (B i) * r.debit i) μ :=
    fun i _ => (hint _ (p i)).mul_const _
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ ha, ← integral_finsetSum _ hb]
  exact integral_mono (integrable_finsetSum _ ha) (integrable_finsetSum _ hb)
    (fun t => h t _ _ A B X r n p)

lemma of_entropy (h : EntropyIneq w) : Balanced w := by
  intro I O _ _ _ _ A B X _ r _ _
  exact (rounds w).mp h I O A B X r

end BSD.P2.Joint.Balanced

namespace BSD.P2.Tilt

open Joint Score SharedCat MeasureTheory

variable {L : Type*} [CompleteLattice L]
  [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {α S : Type*}
variable (v : α → Score L)

/-- Score inequalities on both sides will come from integrating over the
corresponding half-lines. We can use an arbitrary reference flag. -/
def integral (s : Set ℝ) (F U : Score L) : ℝ :=
  ∫ t in s, size (F.level t) - size (U.level t)

lemma balanced_integral (h : EntropyLaw v)
    (x : S → Score L) (hx : ∀ a t, IsSensor v ((x a).level t))
    (y : Finset S → Score L) (hy : ∀ A, (y A).Bounded)
    (hy' : ∀ A, A.Nonempty → ∀ t, (y A).level t = A.inf fun a => (x a).level t)
    (s : Set ℝ) {U : Score L} (hu : U.Bounded) :
    Balanced fun A => integral s (y A) U := by
  refine Balanced.integral
    (f := fun t A => size ((y A).level t) - size (U.level t)) ?_ ?_
  · intro t
    refine Balanced.change (Balanced.of_entropy (h.sectors _ (fun a => hx a t)))
      (size (U.level t)) ?_
    intro A hA
    rw [hy' A hA]
  · exact fun A _ => (integrable_level_sub (hy A).l1 hu.l1).restrict

theorem balanced (h : EntropyLaw v) (hv : ∀ i, (v i).Bounded) : Balanced (w v) := by
  refine Balanced.change
    (balanced_integral v h (fun a : Term α => a.eval v) (IsSensor.level v)
      (fun A => (meet A).eval v) (fun A => (meet A).bounded_eval hv)
      (level_meet v) Set.univ Bounded.zero) 0 ?_
  intro A _
  rw [w, integral, setIntegral_univ,
    ← trace_sub ((meet A).bounded_eval hv).l1 Bounded.zero.l1]
  simp

end BSD.P2.Tilt

end OAI.NumberTheory.BirchSwinnertonDyer
