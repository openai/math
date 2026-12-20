module

public import OAI.NumberTheory.BSD.C02.Chime.Counter
public import OAI.NumberTheory.BSD.C02.Chime.Convex
public import OAI.NumberTheory.BSD.C02.Chime.Market

/-!
# Hot pricing

`Judged` encapsulates that an outer real number is supported by an actual
family of prices, eventually real in mean (every sample price real; the
domain in which positivity of the mean applies). Often we have even a
uniform bound over temperatures.

Here we apply it to interpret the market cost of any Safe bell by any
`Mints` witness. We then prove properties at this level for market costs.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Aero OAI.NumberTheory.ExtendedRiemannHypothesis Filter
open scoped Classical Topology

namespace OAI.NumberTheory.BSD.C02.Chime
section

variable {I : ℕ+ → Type*}

structure Judged (m : ∀ t, Mean (I t)) (f : ∀ t, I t → EReal) (c : ℝ) : Prop where
  good : ∀ᶠ t in divF, (∀ i, ((f t i).toReal : EReal) = f t i) ∧
    Mean.Bounded (fun i => (f t i).toReal)
  lim : Tendsto (fun t => (m t).avg fun i => (f t i).toReal) divF (𝓝 c)

namespace Judged

variable {m : ∀ t, Mean (I t)} {f g : ∀ t, I t → EReal} {a b : ℝ}

lemma mono (h : Judged m f a) (k : Judged m g b)
    (l : ∀ᶠ t in divF, ∀ i, f t i ≤ g t i) : a ≤ b := by
  apply le_of_tendsto_of_tendsto h.lim k.lim
  filter_upwards [h.good,k.good,l] with t hf hg hl
  refine (m t).mono hf.2 hg.2 fun i => ?_
  rw [← EReal.coe_le_coe_iff,hf.1,hg.1]
  exact hl i

lemma eq (h : Judged m f a) (k : Judged m g b)
    (l : ∀ᶠ t in divF, ∀ i, f t i = g t i) : a = b :=
  le_antisymm (h.mono k (l.mono fun _ hl i => (hl i).le))
    (k.mono h (l.mono fun _ hl i => (hl i).ge))

lemma change (h : Judged m f a) (l : ∀ᶠ t in divF, ∀ i, f t i = g t i) :
    Judged m g a := by
  constructor
  · filter_upwards [l,h.good] with t hl ht
    rwa [← funext hl]
  · apply h.lim.congr'
    exact l.mono fun t hl => by dsimp only; rw [← funext hl]

lemma of {u : ∀ t, I t → ℝ}
    (hu : ∀ᶠ t in divF, (∀ i, ↑(u t i) = f t i) ∧ Mean.Bounded (u t))
    (hl : Tendsto (fun t => (m t).avg (u t)) divF (𝓝 a)) :
    Judged m f a := by
  have h : Judged m (fun t i => ↑(u t i)) a :=
    ⟨hu.mono fun _ ht => by simpa using ht.2, by simpa⟩
  exact h.change (hu.mono fun _ ht => ht.1)

lemma const (a : ℝ) : Judged m (fun _ _ => ↑a) a :=
  of (.of_forall fun _ => ⟨fun _ => rfl,.const a⟩) (by simp)

lemma add (h : Judged m f a) (k : Judged m g b) :
    Judged m (fun t i => f t i + g t i) (a+b) := by
  apply of (u := fun t i => (f t i).toReal + (g t i).toReal)
  · filter_upwards [h.good, k.good] with t hf hg
    exact ⟨fun i => by rw [EReal.coe_add,hf.1,hg.1], hf.2.add hg.2⟩
  · simpa only [Mean.add] using h.lim.add k.lim

lemma mul (c : ℝ) (h : Judged m f a) :
    Judged m (fun t i => c * f t i) (c*a) := by
  apply of (u := fun t i => c * (f t i).toReal)
  · filter_upwards [h.good] with t hf
    exact ⟨fun i => by rw [EReal.coe_mul,hf.1], hf.2.const_mul c⟩
  · simpa only [Mean.const_mul] using h.lim.const_mul c

lemma sum {J : Type*} {s : Finset J} {f : J → ∀ t, I t → EReal} {a : J → ℝ}
    (h : ∀ j ∈ s, Judged m (f j) (a j)) :
    Judged m (fun t i => ∑ j ∈ s, f j t i) (∑ j ∈ s, a j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (m:=m) 0)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)


lemma mono_approx (h : Judged m f a) (k : Judged m g b)
    (l : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in divF, ∀ i, f t i ≤ g t i + ε) : a ≤ b :=
  le_of_forall_pos_le_add fun ε he => h.mono (k.add (const ε)) (l ε he)

private lemma realBound {f : EReal} {c : ℝ} (lo : -(c : EReal) ≤ f) (hi : f ≤ c) :
    (f.toReal : EReal) = f ∧ |f.toReal| ≤ c := by
  have h := EReal.coe_toReal (hi.trans_lt (EReal.coe_lt_top _)).ne
    (((by rw [← EReal.coe_neg]; exact EReal.bot_lt_coe _ : (⊥ : EReal) < -c).trans_le lo).ne')
  refine ⟨h, ?_⟩
  rw [abs_le, ← EReal.coe_le_coe_iff, h, EReal.coe_neg, ← EReal.coe_le_coe_iff, h]
  exact ⟨lo,hi⟩

lemma of_bound {c : ℝ}
    (h : ∀ᶠ t in divF, ∀ i, -(c : EReal) ≤ f t i ∧ f t i ≤ c) :
    Judged m f (limUnder divF (fun t => (m t).avg fun i => (f t i).toReal)) := by
  constructor
  · filter_upwards [h] with t ht
    exact ⟨fun i => (realBound (ht i).1 (ht i).2).1, c, fun i => (realBound (ht i).1 (ht i).2).2⟩
  · apply tendsto_nhds_limUnder
    let u (t) := (m t).avg (fun i => (f t i).toReal)
    have hh : ∀ᶠ t in divF, u t ∈ Set.Icc (-c) c := by

      filter_upwards [h] with t ht
      have e (i) := (realBound (ht i).1 (ht i).2).2
      exact ⟨(m t).ge_const ⟨_,e⟩ (fun i => (abs_le.mp (e i)).1),
        (m t).le_const ⟨_,e⟩ (fun i => (abs_le.mp (e i)).2)⟩
    obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (divUF.map u)
      (le_principal_iff.mpr hh)
    exact ⟨x,hx⟩

end Judged

end

namespace Inquire

open Bell
variable {p : Nat.Primes} {α β : Type}

/-! ### Market limits -/

lemma cost_dev [Finite α] {t} (P : Rate p t) (d : Dev (α → Cp p)) :
    cost (P.counter.make d.toDevice) = P.ask d :=
  cost_mint ..

lemma ask_bill [Finite α] {t} (P : Rate p t) (d : Dev (α → Cp p)) :
    P.ask d = P.bill (Dev.pure (readAll α)) d :=
  (cost_dev ..).symm.trans (P.counter.run_make _ _)

variable (M : Bell.Market p) [Finite α] {x y : Bell p (α → Cp p)} {f g : Members p (α → Cp p)}

/-- A witness for the market price at a realization by assets. -/
abbrev Judgment (M : Bell.Market p) (f : Members p (α → Cp p)) (c : ℝ) :=
  Judged M.mean (fun t P => cost (f t P.rate)) c

lemma compare {a b : ℝ} (ja : Judgment M f a) (jb : Judgment M g b)
    (mx : Mints x f) (my : Mints y g) (h : x ≤ y) : a ≤ b :=
  ja.mono_approx jb fun _ he =>
    (mx.eventually my h he).mono fun _ k P => (cost_mono (k P.rate)).trans_eq (cost_coin ..)

variable [Nonempty α]

lemma bound (mx : Mints x f) (hx : x.Safe) :
    ∃ C : ℝ, ∀ᶠ t in divF, ∀ P, -(C : EReal) ≤ cost (f t P) ∧ cost (f t P) ≤ C := by
  obtain ⟨a,ha⟩ := hx.lower
  obtain ⟨b,hb⟩ := hx.upper
  obtain ⟨C,l⟩ := exists_gt (max a b)
  let mr := Mints.record p (@id α) 0
  refine ⟨C,?_⟩
  filter_upwards [mr.eventually_fee mx ha (lt_of_le_of_lt (le_max_left ..) l),
    mx.eventually_fee mr hb (lt_of_le_of_lt (le_max_right ..) l)] with t ht kt P
  have h := cost_mono (ht P)
  have k := cost_mono (kt P)
  rw [cost_coin, P.counter.cost_single] at h k
  refine ⟨?_, k.trans (zero_add _).le⟩
  rw [← EReal.coe_neg]
  simpa only [zero_add,add_assoc, ← EReal.coe_add, add_neg_cancel,EReal.coe_zero,add_zero] using add_le_add_left h ((-C : ℝ) : EReal)

lemma bounded {d : ℕ+ → Dev (α → Cp p)} (hx : (mk p d).Safe) :
    ∃ C : ℝ, ∀ᶠ t in divF, ∀ P : Rate p t, -(C : EReal) ≤ P.ask (d t) ∧ P.ask (d t) ≤ C := by
  simp_rw [← cost_dev]
  exact bound (Mints.dev p d) hx

lemma judgment_any (hx : x.Safe) : Judgment M (fromDev p x.repr) (M.cost x) := by
  unfold Bell.Market.cost
  simp_rw [← cost_dev]
  obtain ⟨_,h⟩ := bound (Mints.any x) hx
  exact Judged.of_bound (h.mono fun _ k P => k P.rate)

lemma judgment (mx : Mints x f) (hx : x.Safe) : Judgment M f (M.cost x) := by
  obtain ⟨a,ja⟩ : ∃ a, Judgment M f a :=
    let ⟨_,h⟩ := bound mx hx
    ⟨_, Judged.of_bound (h.mono fun _ k P => k P.rate)⟩
  have jb := judgment_any M hx
  have e := le_antisymm (compare M ja jb mx (.any _) le_rfl)
    (compare M jb ja (.any _) mx le_rfl)
  exact e ▸ ja

lemma judged_dev {d : ℕ+ → Dev (α → Cp p)} (hx : (mk p d).Safe) :
    Judged M.mean (fun t P => P.rate.ask (d t)) (M.cost (mk p d)) := by
  simp_rw [← cost_dev]
  exact judgment M (.dev ..) hx

lemma cost_bound (hx : x.Safe) (hy : y.Safe) {C} (h : x ≤ y * cash C) :
    M.cost x ≤ M.cost y + C := by
  refine compare M (judgment_any M hx) ?_ (.any _) ((Mints.any y).mul (.cash _)) h
  exact ((judgment_any M hy).add (.const C)).change (.of_forall fun _ _ => (cost_coin ..).symm)


/-! ### Operations -/

lemma cost_pull (hx : x.Safe) (e : β ≃ α) : M.cost (pull p e x) = M.cost x := by
  let := Finite.of_equiv α e.symm
  let : Nonempty β := Nonempty.map e.symm inferInstance
  exact (judgment M ((Mints.any _).pull e) (hx.pull e.injective)).eq (judgment_any M hx)
    (.of_forall fun _ _ => cost_equiv ..)

lemma cost_times (hx : x.Safe) [Finite β] [Nonempty β]
    {y : Bell p (β → Cp p)} (hy : y.Safe) :
    M.cost (pull p (@Prod.fst α β) x * pull p Prod.snd y) = M.cost x + M.cost y :=
  (judgment M (((Mints.any _).pull _).mul ((Mints.any _).pull _)) (hx.times hy)).eq
    ((judgment_any M hx).add (judgment_any M hy))
    (.of_forall fun _ _ => cost_prod ..)

lemma cost_pi {ι : Type} [Fintype ι] {α : ι → Type}
    [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    (f : (i : ι) → Bell p (α i → Cp p)) (hf : ∀ i, (f i).Safe) :
    M.cost (∏ i, pull p (fun a : ∀ i, α i => a i) (f i)) = ∑ i, M.cost (f i) := by
  have mx := Mints.prod (s := Finset.univ)
    (fun i _ => (Mints.any (f i)).pull (fun a : ∀ i, α i => a i))
  exact (judgment M mx (Safe.pi hf)).eq
    (Judged.sum (s := Finset.univ) fun i _ => judgment_any M (hf i))
    (.of_forall fun _ P => P.rate.counter.cost_pi _)

omit [Nonempty α] in
lemma cancel_pi {ι : Type} [Fintype ι] [Nonempty ι]
    (h : (∏ i, pull p (fun a : ι → α => a i) x) ≤
         (∏ i, pull p (fun a : ι → α => a i) y)) :
    x ≤ y := by
  refine ((Mints.any x).le_iff (.any _)).mpr fun ε he => ?_
  exact (((Mints.any x).repeatBy ι).eventually ((Mints.any y).repeatBy ι) h he).mono
    fun _ k P => P.counter.cancel_fee he.le (k P)

lemma convex {z : Bell p (α → Cp p)}
    (hx : x.Safe) (hy : y.Safe) (hz : z.Safe)
    {t} (ht : t ∈ Set.Icc 0 1) (h : Mix t x y z) :
    M.cost z ≤ (1-t)*M.cost x + t*M.cost y := by
  induction x using Bell.induction
  induction y using Bell.induction
  induction z using Bell.induction
  apply (judged_dev M hz).mono_approx
    (((judged_dev M hx).mul (1-t)).add ((judged_dev M hy).mul t))
  intro ε he
  filter_upwards [h.bill ht he] with s k P
  rw [ask_bill,ask_bill,ask_bill]
  exact k _ _

omit [Nonempty α] in
lemma record_move (p) (f : α → β) (x y) :
    record p f y ≤ record p f x * cash (rho x y * Real.log (Nat.card (Set.range f))) :=
  (Mints.record p f y).le ((Mints.record p f x).mul (.cash _))
    (.of_forall fun _ P => P.counter.move_stamp ..)

omit [Nonempty α] in
lemma safe_record (p) (x) : (record p (@id α) x).Safe :=
  ⟨⟨_, record_move p id x 0⟩, ⟨_, record_move p id 0 x⟩⟩

lemma cost_pair (x y) :
    M.cost (record p (@id α) x * record p id y) = rho x y * Real.log (Nat.card α) :=
  (judgment M ((Mints.record p id _).mul (.record ..))
    ((safe_record p x).mul (safe_record p y))).eq
    (.const _) (.of_forall fun _ P => P.rate.counter.cost_stamps_pair ..)

lemma cost_slide (d : Base) (hx : x.Safe) :
    M.cost (slide d x) = M.cost x := by
  have hy : (slide d x).Safe := by
    apply (safe_record p (shift d 0)).of_pays
    · rw [← slide_record]; exact Pays.move hx.lower _ _
    · rw [← slide_record]; exact Pays.move hx.upper _ _
  induction x using Bell.induction with | _ x =>
  unfold slide at hy ⊢
  rw [move_mk] at hy ⊢
  refine (judged_dev M hy).eq (judged_dev M hx) (.of_forall fun t P => ?_)
  have h : P.price.Extends (shift d) P.price := P.val_shift d
  exact h.sector (x t).few (x t).isScore _

end Inquire
end OAI.NumberTheory.BSD.C02.Chime
