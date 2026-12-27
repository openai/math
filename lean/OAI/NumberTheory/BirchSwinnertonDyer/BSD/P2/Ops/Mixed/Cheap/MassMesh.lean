module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Test


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

open Real

namespace Cheap

variable {K : Type} {P : K → Pencil}

def point : Test P → Pt P
 | .divisor s => s.x
 | .disk d => d.x

variable {u v : K → ℝ} {s t : Sec P} {T : Test P}

/-- Claims for the separate jets. -/
def Claims (T : Test P) (s : Sec P) (u : K → ℝ) :=
  ∀ i, (⌈u i⌉₊ : ℕ∞) ≤ s.order i (point T i)

lemma Claims.weaken (h : Claims T s u) (le : v ≤ u) : Claims T s v :=
  fun i => (Nat.cast_le.mpr (Nat.ceil_mono (le i))).trans (h i)

lemma Claims.sum {ι : Type*} {f : ι → Sec P} {a : Finset ι}
    (h : ∀ i ∈ a, Claims T (f i) u) : Claims T (∑ i ∈ a, f i) u :=
  Finset.sum_induction f (Claims T · u)
    (fun _ _ hx hy i => (le_min (hx i) (hy i)).trans (Sec.min_order_le_order_add ..))
    (fun i => by simp) h

lemma Claims.triv : Claims T s 0 := fun _ => by simp

variable [Fintype K]

lemma Claims.mul (h : Claims T s u) (k : Claims T t v) :
    Claims T (s*t) (u+v) := by
  intro i; rw [Sec.order_mul]
  apply le_trans _ (add_le_add (h i) (k i))
  rw [←Nat.cast_add, Nat.cast_le, Nat.ceil_le, Nat.cast_add]
  exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _)

lemma Claims.prod {ι : Type*} {f : ι → Sec P} {u : ι → K → ℝ} {a : Finset ι}
    (h : ∀ i ∈ a, Claims T (f i) (u i)) : Claims T (∏ i ∈ a, f i) (∑ i ∈ a, u i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp; exact Claims.triv
  | insert i a hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun _ h' => h _ (Finset.mem_insert_of_mem h'))

variable {ι : Type} [Fintype ι]

/-- Total discounted norm at most one. -/
structure Total (w : AbsPlace) (f : ι → Sec P) (p : ι → ℝ) : Prop where
  arch : w.IsArch → ∑ i, exp (-p i) * norm w (f i) ≤ 1
  fin : ¬ w.IsArch → ∀ i, exp (-p i) * norm w (f i) ≤ 1

variable [DecidableEq K]

def val : Test P → (K → ℝ) →ₗ[ℝ] ℝ
  | .divisor s =>
    { toFun := fun u => ∑ i, s.wt i * u i
      map_add' := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by simp [Finset.mul_sum, mul_left_comm] }
  | .disk d =>
    { toFun := fun u => d.rate * ∑ i, u i
      map_add' := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by simp [←Finset.mul_sum, mul_left_comm] }

lemma val_nonneg (T : Test P) (h : 0 ≤ u) : 0 ≤ val T u := by
  cases T with
  | divisor s => exact Finset.sum_nonneg fun i _ => mul_nonneg (s.wt_pos i).le (h i)
  | disk d => exact mul_nonneg d.pos.le (Finset.sum_nonneg fun i _ => h i)

def Local : Test P → (ι → Sec P) → (ι → ℝ) → Prop
 | .divisor _, _, p => ∀ i, 0 ≤ p i
 | .disk d, f, p => ∀ w, d.here w → Total w f p

/-- Decomposition for the expanded token; not used for intact disk tokens. -/
structure Split (T : Test P) (σ : TSec P) (f : ι → Sec P) (u : ι → K → ℝ) : Prop where
  sum : ∑ i, f i = σ.s
  pure : ∀ i, (f i).Pure σ.weight
  nn : ∀ i, 0 ≤ u i
  claims : ∀ i, Claims T (f i) (u i)
  world : ∀ w, Total w f (fun _ => coarse σ * Pole.H (.inl w))
  special : Local T f (fun i => val T (u i) - T.mark σ)

section Telescope

variable (σ : TSec P) (x : Pt P)

def last (A : Finset K) := fill σ.s σ.weight A x

def piece (A : Finset K) (f : A → Sec P) : Option A → Sec P
 | none => last σ x A
 | some i => f i

def jet (A : Finset K) (u : K → ℝ) : Option A → K → ℝ
 | none => u
 | some i => Pi.single i.1 1

structure Stair (A : Finset K) (f : A → Sec P) : Prop where
  sum : ∑ i, piece σ x A f i = σ.s
  pure : ∀ i, (piece σ x A f i).Pure σ.weight
  order : ∀ i, 1 ≤ (f i).order i.1 (x i.1)
  fin : ∀ w : AbsPlace, ¬ w.IsArch → ∀ i, norm w (piece σ x A f i) ≤ 1
  arch : ∀ w : AbsPlace, w.IsArch →
    ∑ i, norm w (piece σ x A f i) ≤ exp (coarse σ)

/-- Telescope by changing one coordinate at a time. -/
lemma telescope (A : Finset K) :
    ∃ f : K → Sec P,
      last σ x A + ∑ i ∈ A, f i = σ.s ∧
      ∀ i ∈ A, ∃ B ⊆ A, i ∉ B ∧ f i = last σ x B - last σ x (insert i B) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp [last]⟩
  | insert i A hi ih =>
    obtain ⟨f, h, hf⟩ := ih
    let g := Function.update f i (last σ x A - last σ x (insert i A))
    have e j (hj : j ∈ A) : g j = f j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
    refine ⟨g, ?_, fun j hj => ?_⟩
    · rw [Finset.sum_insert hi, Finset.sum_congr rfl e]
      unfold g; rw [Function.update_self, ←add_assoc, add_sub_cancel, h]
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨_, Finset.subset_insert .., hi, Function.update_self ..⟩
      · obtain ⟨B, hs, nj, h⟩ := hf j hj
        exact ⟨B, hs.trans (Finset.subset_insert ..), nj, (e j hj).trans h⟩

lemma stair (A : Finset K) (hx : ∀ i ∈ A, x i ∈ Low (P i)) :
    ∃ f, Stair σ x A f := by
  obtain ⟨f, h, hf⟩ := telescope σ x A
  have pure B : (last σ x B).Pure σ.weight := fill_pure σ.pure _ _
  refine ⟨fun i => f i.1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Fintype.sum_option, piece, A.sum_attach f] using h
  · rintro (_|⟨i, hi⟩)
    · exact pure _
    · change (f i).Pure _
      obtain ⟨B, -, -, e⟩ := hf i hi
      rw [e]; exact (pure _).sub (pure _)
  · rintro ⟨i, hi⟩
    obtain ⟨B, -, hn, e⟩ := hf i hi
    dsimp; rw [e]
    exact fill_order_insert _ _ hn (hx i hi).1
  · intro w hw
    have d {B} (hs : B ⊆ A) : norm w (last σ x B) ≤ 1 :=
      norm_fill_finite σ hw (fun _ h => hx _ (hs h)) _
    rintro (_|⟨i, hi⟩)
    · exact d le_rfl
    · change norm w (f i) ≤ _
      obtain ⟨B, s, -, e⟩ := hf i hi
      rw [e]
      exact (norm_sub_max hw ..).trans (max_le (d s) (d (Finset.insert_subset hi s)))
  · intro w hw
    have d {B} (hs : B ⊆ A) : norm w (last σ x B) ≤ (pieces K)⁻¹ / 2 * exp (coarse σ) :=
      norm_fill_arch σ hw (fun _ h => hx _ (hs h)) _
    have p := pieces_pos K
    calc
      _ ≤ ∑ _i : Option A, (pieces K)⁻¹ * exp (coarse σ) := by
        apply Finset.sum_le_sum
        rintro (_|⟨i, hi⟩) _
        · exact (d le_rfl).trans (mul_le_mul_of_nonneg_right
            (half_le_self (by positivity)) (by positivity))
        · change norm w (f i) ≤ _
          obtain ⟨B, s, -, e⟩ := hf i hi
          rw [e]
          apply (norm_sub ..).trans
          apply (add_le_add (d s) (d (Finset.insert_subset hi s))).trans
          exact le_of_eq (by ring)
      _ ≤ pieces K * ((pieces K)⁻¹ * exp (coarse σ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr; simp [pieces, A.card_le_univ]
      _ = _ := mul_inv_cancel_left₀ p.ne' _

variable {σ x} {A : Finset K} {f : A → Sec P}

lemma Stair.split (h : Stair σ (point T) A f) (hu : 0 ≤ u)
    (hl : Claims T (last σ (point T) A) u)
    (hc : Local T (piece σ (point T) A f) (fun i => val T (jet A u i) - T.mark σ)) :
    Split T σ (piece σ (point T) A f) (jet A u) where
  sum := h.sum
  pure := h.pure
  special := hc
  nn := by
    rintro (_|i)
    · exact hu
    · intro j; simp [jet, Pi.single_apply]; split <;> norm_num
  claims := by
    rintro (_|i)
    · exact hl
    · intro j
      by_cases e : j = i.1
      · subst j; simpa [jet, piece] using (h.order i)
      · simp [jet, e]
  world w := by
    constructor
    · intro hw
      rw [←Finset.mul_sum]
      simpa [Pole.H_inl, hw, exp_neg, inv_mul_le_iff₀ (exp_pos _)] using h.arch w hw
    · intro hw
      simpa [Pole.H_inl, hw] using h.fin w hw

end Telescope

lemma slice (S : Slice P) (σ : TSec P) :
    ∃ f : Option S.others → Sec P, ∃ u, Split (.divisor S) σ f u := by
  obtain ⟨f, h⟩ := stair σ S.x S.others fun i hi => S.low i (Finset.mem_erase.mp hi).1
  let u : K → ℝ := Pi.single S.i (S.quota σ)
  have hu : 0 ≤ u := by intro j; simp [u, Pi.single_apply]; split <;> simp [S.quota_nonneg]
  refine ⟨_, _, Stair.split (T:=.divisor S) h hu ?_ ?_⟩
  · intro j
    by_cases e : j = S.i
    swap; · simp [u, e]
    subst j
    unfold u
    rw [Pi.single_eq_same, last, fill, Sec.order_mul]
    apply le_add_right
    change _ ≤ S.ord σ
    rw [Slice.quota]; split
    · rename_i h; simp [h]
    · rename_i h
      nth_rw 2 [←_root_.ENat.natCast_toNat h]
      exact Nat.cast_le.mpr (Nat.ceil_le.mpr (min_le_right ..))
  · rintro (_|⟨i, hi⟩)
    · have e : S.wt S.i = 1 := _root_.ite_eq_left rfl
      simp [val, u, jet, Test.mark, Pi.single_apply, e]
    · have e : S.wt i = S.b := _root_.ite_eq_right (Finset.mem_erase.mp hi).1
      have l : S.quota σ ≤ S.b := by rw [Slice.quota]; split <;> simp
      simpa [val, Test.mark, jet, Pi.single_apply, e] using l

lemma disk (D : Disk P) (σ : TSec P) (hg : D.g σ = D.floorG σ) :
    ∃ f : Option (↥(Finset.univ (α:=K))) → Sec P, ∃ u, Split (.disk D) σ f u := by
  let A := Finset.univ (α:=K)
  obtain ⟨f, h⟩ := stair σ D.x A fun i _ => D.low i
  refine ⟨_, _, Stair.split (T:=.disk D) h le_rfl Claims.triv ?_⟩
  intro w hw
  let peak := D.peak (ptEval D.x σ.s)
  have hlast : norm w (piece σ D.x A f none) ≤ peak :=
    (norm_fill_all ..).trans (D.le_peak _ hw)
  have hp : 0 ≤ peak := (norm_nonneg ..).trans hlast
  have e : exp (D.g σ) = peak + exp (-D.rate) * exp (coarse σ) := by
    rw [hg, Disk.floorG, exp_log (add_pos_of_nonneg_of_pos hp (exp_pos _)), ←exp_add,
      add_comm (-D.rate)]
    rfl
  let p := fun i => val (.disk D) (jet A 0 i) - (Test.disk D).mark σ
  have p₀ : p none = D.g σ := by simp [p, jet, Test.mark]
  have p₁ (i) : p (some i) = D.g σ + D.rate := by
    simp [p, jet, Test.mark, val, Pi.single_apply, add_comm]
  change Total w (piece σ D.x A f) p
  constructor
  · intro ha
    have arch := h.arch w ha
    rw [Fintype.sum_option] at arch ⊢
    simp_rw [p₀, p₁, neg_add, exp_add, mul_assoc, ←Finset.mul_sum]
    rw [←mul_add, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one, e]
    exact add_le_add hlast (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (norm_nonneg ..)).trans arch) (exp_nonneg _))
  · rintro ha (_|i)
    · rw [p₀, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one, e]
      exact hlast.trans (le_add_of_nonneg_right (by positivity))
    · rw [p₁, neg_add, exp_add, mul_assoc, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one, e]
      apply le_add_of_nonneg_of_le hp
      exact mul_le_mul_of_nonneg_left ((h.fin w ha _).trans (one_le_exp (coarse_nonneg _)))
        (exp_nonneg _)

end Cheap

/-! ## Mesh frequency bins -/

namespace Cheap

open Real Classical

variable {ι : Type} [Fintype ι]

/-- Possible counts divided by the factorial scale; sum is the
weight of the token. Round down on a mesh. -/
def Simplex (r : ℝ) (x : ι → ℝ) : Prop := 0 ≤ x ∧ ∑ i, x i = r

variable {r δ : ℝ} {x : ι → ℝ} {j : ι → ℕ}

def snap (δ : ℝ) (x : ι → ℝ) (i) := ⌊x i / δ⌋₊

/-- Possible bins. -/
def bins (ι : Type) [Fintype ι] (r δ : ℝ) : Set (ι → ℕ) :=
  snap δ '' {x | Simplex r x}

lemma bins_finite (ι : Type) [Fintype ι] (r) (hd : 0 < δ) :
    (bins ι r δ).Finite := by
  apply (Set.Finite.pi' (fun _ : ι => Set.finite_Iic ⌊r / δ⌋₊)).subset
  rintro _ ⟨x, ⟨h, hx⟩, rfl⟩ i
  have : x i ≤ r := hx ▸ Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)
  exact Nat.floor_mono (by gcongr)

omit [Fintype ι] in
lemma snap_low (hd : 0 < δ) (hx : 0 ≤ x) (hj : snap δ x = j) (i) :
    j i * δ ≤ x i := by
  subst j
  exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hx i) hd.le))

omit [Fintype ι] in
lemma snap_high (hd : 0 < δ) (hj : snap δ x = j) (i) :
    x i ≤ j i * δ + δ := by
  subst j
  rw [←add_one_mul]
  exact ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)).le

variable {n m : ℕ}

def freq (n : ℕ) (g : Fin m → ι) (i : ι) : ℝ :=
  (∑ k, if i = g k then (1:ℝ) else 0) / n.factorial

lemma freq_sum {M : Type*} [AddCommMonoid M] [Module ℝ M] (n : ℕ)
    (g : Fin m → ι) (p : ι → M) :
    (n.factorial : ℝ) • ∑ i, freq n g i • p i = ∑ k, p (g k) := by
  simp_rw [Finset.smul_sum, smul_smul, freq, mul_div_cancel₀ _ (fac_pos n).ne',
    Finset.sum_smul]
  rw [Finset.sum_comm]
  simp

lemma simplex_freq (hm : (m:ℝ) = n.factorial * r) (g : Fin m → ι) :
    Simplex r (freq n g) := by
  refine ⟨fun i => div_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> norm_num))
      (fac_pos _).le, mul_left_cancel₀ (fac_pos n).ne' ?_⟩
  simpa [hm] using freq_sum n g (fun _ => (1:ℝ))

variable {K : Type} [Fintype K] {P : K → Pencil}
    {f : ι → Sec P} {w : AbsPlace} {p : ι → ℝ}

omit [Fintype ι] in
lemma norm_prod (w : AbsPlace) (f : ι → Sec P) (s : Finset ι) :
    norm w (∏ i ∈ s, f i) ≤ ∏ i ∈ s, norm w (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using norm_one (P:=P) w
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (norm_mul ..).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg ..))

lemma Total.pow (h : Total w f p) (m : ℕ) :
    Total w (fun g : Fin m → ι => ∏ k, f (g k)) (fun g => ∑ k, p (g k)) := by
  let c i := exp (-p i) * norm w (f i)
  have nn (i) : 0 ≤ c i := mul_nonneg (exp_nonneg _) (norm_nonneg ..)
  have h₁ (g : Fin m → ι) :
      exp (-(∑ k, p (g k))) * norm w (∏ k, f (g k)) ≤ ∏ k, c (g k) := by
    unfold c
    rw [Finset.prod_mul_distrib, ←exp_sum, Finset.sum_neg_distrib]
    exact mul_le_mul_of_nonneg_left (norm_prod ..) (exp_nonneg _)
  constructor
  · intro hw
    apply (Finset.sum_le_sum (fun _ _ => h₁ _)).trans
    rw [←Fintype.prod_sum (fun _ : Fin m => c)]
    exact Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => nn _)) (fun _ _ => h.arch hw)
  · exact fun hw g => (h₁ g).trans (Finset.prod_le_one₀ (fun _ _ => nn _) (fun _ _ => h.fin hw _))

lemma Total.gather (h : Total w f p) {s : Finset ι} {c : ℝ}
    (hp : ∀ i ∈ s, p i ≤ c) :
    norm w (∑ i ∈ s, f i) ≤ exp c := by
  by_cases hw : w.IsArch
  · rw [←one_mul (exp c), ←div_le_iff₀ (exp_pos c), div_eq_inv_mul, ←exp_neg]
    apply (mul_le_mul_of_nonneg_left (norm_sum ..) (exp_nonneg _)).trans
    rw [Finset.mul_sum]
    apply le_trans (b:=∑ i ∈ s, exp (-p i) * norm w (f i))
    · apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (hp i hi))) (norm_nonneg ..)
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) ?_).trans (h.arch hw)
      intro; intros
      exact mul_nonneg (exp_nonneg _) (norm_nonneg ..)
  · rw [←Finset.sum_attach]
    refine norm_sum_finite hw _ _ (exp_nonneg _) (fun i => ?_)
    have k := h.fin hw i
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one] at k
    exact k.trans (exp_le_exp.mpr (hp i i.2))

/-- Grouped sum for a fixed mesh bin. -/
def pile (f : ι → Sec P) (δ : ℝ) (j : ι → ℕ) (n m : ℕ) :=
  ∑ g : Fin m → ι with snap δ (freq n g) = j, ∏ k, f (g k)

lemma sum_pile (f : ι → Sec P) (hd : 0 < δ) (hm : (m:ℝ) = n.factorial * r) :
    ∑ j ∈ (bins_finite ι r hd).toFinset, pile f δ j n m = (∑ i, f i)^m := by
  unfold pile
  rw [Finset.sum_fiberwise_of_maps_to, ←Fintype.prod_sum (fun _ : Fin m => f)]
  · simp
  · intro g _
    rw [Set.Finite.mem_toFinset]
    exact ⟨freq n g, simplex_freq hm g, rfl⟩

lemma pile_lvl {F : Level} (hP : ∀ i, (P i).AtLevel F)
    (hf : ∀ i, (f i).AtLevel F) :
    (pile f δ j n m).AtLevel F :=
  .sum fun _ _ => .prod hP (fun _ _ => hf _)

lemma pile_pure {d} (hf : ∀ i, (f i).Pure d) :
    (pile f δ j n m).Pure (m • d) := by
  apply Sec.pure_sum
  intro g _
  simpa using Sec.pure_prod (T:=Finset.univ) (fun k _ => hf (g k))

lemma pile_norm (hm : (m:ℝ) = n.factorial * r) (h : Total w f p) {c : ℝ}
    (hc : ∀ x, Simplex r x → snap δ x = j → ∑ i, x i * p i ≤ c) :
    norm w (pile f δ j n m) ≤ exp (n.factorial * c) := by
  apply (h.pow m).gather
  intro g hg
  rw [←freq_sum n]
  exact mul_le_mul_of_nonneg_left (hc _ (simplex_freq hm g) (Finset.mem_filter.mp hg).2) (fac_pos _).le

def lip (u : ι → K → ℝ) (δ : ℝ) (j : ι → ℕ) : K → ℝ :=
  ∑ i, (j i * δ) • u i

variable [DecidableEq K] {T : Test P} {σ : TSec P} {u : ι → K → ℝ}
variable (h : Split T σ f u)
include h

lemma pile_claims (hd : 0 < δ) (hm : (m:ℝ) = n.factorial * r) :
    Claims T (pile f δ j n m) ((n.factorial:ℝ) • lip u δ j) := by
  apply Claims.sum
  intro g hg
  apply (Claims.prod (fun k _ => h.claims (g k))).weaken
  rw [←freq_sum n]
  apply smul_le_smul_of_nonneg_left _ (fac_pos _).le
  apply Finset.sum_le_sum
  intro i _
  exact smul_le_smul_of_nonneg_right
    (snap_low hd (simplex_freq hm g).1 (Finset.mem_filter.mp hg).2 i) (h.nn i)

lemma pile_world (hm : (m:ℝ) = n.factorial * r) (w : AbsPlace) :
    norm w (pile f δ j n m) ≤ exp (n.factorial * (r * coarse σ * Pole.H (.inl w))) := by
  apply pile_norm hm (h.world w)
  intro x hx _
  rw [←Finset.sum_mul, hx.2, mul_assoc]

/-- Restore discounts at the top of the mesh. -/
def restore (T : Test P) (σ : TSec P) (u : ι → K → ℝ) (r δ : ℝ) (j : ι → ℕ) :=
  val T (lip u δ j) + δ * (∑ i, val T (u i)) - r * T.mark σ

lemma restore_ge (hd : 0 < δ) (hx : Simplex r x) (he : snap δ x = j) :
    (∑ i, x i * (val T (u i) - T.mark σ)) ≤ restore T σ u r δ j := by
  simp only [restore, lip, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
    ←Finset.sum_add_distrib, ←add_mul, mul_sub, Finset.sum_sub_distrib]
  rw [←Finset.sum_mul _ x (T.mark σ), hx.2]
  exact sub_le_sub_right (Finset.sum_le_sum
    (fun i _ => mul_le_mul_of_nonneg_right (snap_high hd he i) (val_nonneg _ (h.nn i)))) _

omit h

lemma restore_slice {S : Slice P} (h : Split (.divisor S) σ f u)
    (hd : 0 < δ) (hj : j ∈ bins ι r δ) :
    0 ≤ restore (.divisor S) σ u r δ j := by
  obtain ⟨x, hx, he⟩ := hj
  exact le_trans (Finset.sum_nonneg (fun i _ => mul_nonneg (hx.1 i) (h.special i)))
    (restore_ge h hd hx he)

lemma restore_disk {D : Disk P} (h : Split (.disk D) σ f u)
    (hd : 0 < δ) (hm : (m:ℝ) = n.factorial * r) (hw : D.here w) :
    norm w (pile f δ j n m) ≤ exp (n.factorial * restore (.disk D) σ u r δ j) :=
  pile_norm hm (h.special w hw) (fun _ => restore_ge h hd)

end Cheap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
