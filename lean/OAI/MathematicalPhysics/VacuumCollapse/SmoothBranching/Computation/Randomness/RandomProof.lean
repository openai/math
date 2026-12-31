module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness.RandomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness.Oracle

/-!
# Prefix-free machines and their halting probabilities

Results for the two random exponents (Im2), relativized to any oracle:

* Existence of universal machines.
* Halting probability of a prefix-free machine is in [0, 1] (Kraft).
* For an optimal machine, `Charges` for its halting probability, thus
  also for any increasing computable affine image. This says roughly:
  at any stage of approximation there is a number that's hard to produce,
  in the sense that if we manage to produce it in some machine we can
  charge the program mass (up to a machine-dependent factor) against
  the remaining gap of the approximation.
* `Charges` implies Turing completeness as well as a form of Martin-Löf
  randomness (Chaitin's theorem).
* The van Lambalgen implication we need, and the Solovay test implication.
* This gives the joint randomness. And following Im2.1 we prove the tail
  estimates for any random left-c.e. real.
* Provides the contract `RandomTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

section
open scoped Orac

variable {o : Oracle}

/-! ## Dyadic intervals -/

namespace Tape

abbrev Word := List Bool

def wt (w : Word) : ℚ := (2^w.length)⁻¹

theorem wt_pos (w : Word) : 0 < wt w := by
  unfold wt; positivity

theorem wt_append (u v : Word) : wt (u ++ v) = wt u * wt v := by
  simp only [wt, List.length_append, pow_add, mul_inv]

def half (b : Bool) (x : ℚ) : ℚ := (x + (bif b then 1 else 0))/2

def zoom (w : Word) (x : ℚ) : ℚ := w.foldr half x

theorem zoom_cons (b : Bool) (w : Word) (x : ℚ) :
    zoom (b :: w) x = half b (zoom w x) := rfl

theorem half_lt (b : Bool) (x y : ℚ) :
    half b x < half b y ↔ x < y := by
  unfold half
  rw [div_lt_div_iff_of_pos_right (by norm_num), add_lt_add_iff_right]

theorem half_mono (b : Bool) : Monotone (half b) :=
  (show StrictMono (half b) from fun _ _ => (half_lt b _ _).mpr).monotone

theorem zoom_mem (w : Word) {x : ℚ} (h : x ∈ Icc 0 1) : zoom w x ∈ Icc 0 1 := by
  induction w with
  | nil => exact h
  | cons b w ih =>
    exact ⟨(show 0 ≤ half b 0 by cases b <;> norm_num [half]).trans (half_mono b ih.1),
      (half_mono b ih.2).trans (by cases b <;> norm_num [half])⟩

theorem zoom_zero (w : Word) : 0 ≤ zoom w 0 :=
  (zoom_mem w (left_mem_Icc.mpr zero_le_one)).1

theorem zoom_one (w : Word) : zoom w 1 ≤ 1 :=
  (zoom_mem w (right_mem_Icc.mpr zero_le_one)).2

theorem width (w : Word) : zoom w 1 - zoom w 0 = wt w := by
  induction w with
  | nil => simp [zoom, wt]
  | cons b w ih =>
    have e : wt (b :: w) = 2⁻¹ * wt w := by
      rw [show (2 : ℚ)⁻¹ = wt [b] by simp [wt], ← wt_append]; rfl
    rw [zoom_cons, zoom_cons, e, ← ih]; unfold half; ring

theorem width_pos (w : Word) : zoom w 0 < zoom w 1 :=
  sub_pos.mp (by rw [width]; exact wt_pos w)

theorem nested {u v : Word} (h : u <+: v) :
    zoom u 0 ≤ zoom v 0 ∧ zoom v 1 ≤ zoom u 1 := by
  obtain ⟨t, rfl⟩ := h
  induction u with
  | nil => exact ⟨zoom_zero t, zoom_one t⟩
  | cons b u ih => exact ⟨half_mono b ih.1, half_mono b ih.2⟩

private theorem seam (u v : Word) :
    half false (zoom u 1) ≤ half true (zoom v 0) :=
  (half_mono false (zoom_one u)).trans (by simpa [half] using half_mono true (zoom_zero v))

theorem comparable {u v : Word} (hu : zoom u 0 < zoom v 1) (hv : zoom v 0 < zoom u 1) :
    u <+: v ∨ v <+: u := by
  induction u generalizing v with
  | nil => exact .inl List.nil_prefix
  | cons a u ih =>
    cases v with
    | nil => exact .inr List.nil_prefix
    | cons b v =>
      simp only [zoom_cons] at hu hv
      have e : a = b := by
        cases a <;> cases b
        · rfl
        · exact (hv.not_ge (seam u v)).elim
        · exact (hu.not_ge (seam v u)).elim
        · rfl
      subst b
      rw [half_lt] at hu hv
      simpa [List.cons_prefix_cons] using ih hu hv

private theorem split_point {x : ℚ} (h : x ∈ Icc 0 1) :
    ∃ b, ∃ y ∈ Icc 0 1, half b y = x := by
  rw [mem_Icc] at h
  rcases le_total (2*x) 1 with hx | hx
  · exact ⟨false, 2*x, ⟨by linarith, hx⟩, by change (_ + 0)/2 = x; ring⟩
  · exact ⟨true, 2*x-1, ⟨by linarith, by linarith⟩, by change (_ + 1)/2 = x; ring⟩

theorem tile {x : ℚ} (h : x ∈ Icc 0 1) (n : ℕ) :
    ∃ w : Word, w.length = n ∧ x ∈ Icc (zoom w 0) (zoom w 1) := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, h⟩
  | succ n ih =>
    obtain ⟨b, y, hy, rfl⟩ := split_point h
    obtain ⟨w, hw, h₀, h₁⟩ := ih hy
    exact ⟨b :: w, by simp [hw], half_mono b h₀, half_mono b h₁⟩

def Fits (w : Word) (a b : ℚ) : Prop :=
  a ≤ zoom w 0 ∧ zoom w 1 ≤ b ∧ b - a ≤ 4 * wt w

theorem fits_some {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ w, Fits w a b := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one (x := (b-a)/2) (y := 2⁻¹)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨w, hw, hl, hr⟩ := tile (x := (a+b)/2) ⟨by linarith, by linarith⟩ (n+1)
  have hw' : wt w = (2⁻¹)^(n+1) := by rw [wt, hw, inv_pow]
  have sm : zoom w 1 - zoom w 0 ≤ (b-a)/2 := by rw [width, hw']; exact hlo.le
  exact ⟨w, by linarith only [sm, hr], by linarith only [sm, hl],
    by rw [hw', pow_succ]; linarith only [hhi]⟩

theorem fitter (o : Oracle) :
    ∃ f : Box → Word, Comp o f ∧
      ∀ i : Box, (0 ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ 1) → Fits (f i) i.1 i.2 := by
  refine CE.choose (p := fun (i : Box) w => (0 ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ 1) → Fits w i.1 i.2) ?_ ?_
  · unfold Fits zoom half wt
    orac
  · intro i
    by_cases h : 0 ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ 1
    · obtain ⟨w, hw⟩ := fits_some h.1 h.2.1 h.2.2
      exact ⟨w, fun _ => hw⟩
    · exact ⟨[], fun hx => (h hx).elim⟩

def tag : ℕ → Word
  | 0 => [true]
  | n+1 => false :: tag n

theorem tag_comp (o : Oracle) : Comp o tag :=
  Comp.rec₁ (g := fun _ w => false :: w) (by orac) (by simp [tag])

theorem tag_length (n) : (tag n).length = n+1 := by
  induction n <;> simp [tag, *]

theorem tag_prefix {i j} {u v : Word} (h : tag i ++ u <+: tag j ++ v) :
    i = j ∧ u <+: v := by
  induction i generalizing j <;> cases j <;>
    simp [tag, List.cons_prefix_cons] at h
  · exact ⟨rfl, h⟩
  · rename_i ih _
    exact ⟨congrArg Nat.succ (ih h).1, (ih h).2⟩

theorem tag_free {i j} (h : tag i <+: tag j) : i = j :=
  (tag_prefix (u := []) (v := []) (by simpa)).1

end Tape

open Tape

namespace PrefixMachine

abbrev Run := Word × ℕ

abbrev Runs (M : PrefixMachine o) := {x // M.graph x}

theorem kraft (M : PrefixMachine o) :
    HasSum (fun x : Runs M => (wt x.val.1 : ℝ)) M.omega ∧ M.omega ∈ Icc (0 : ℝ) 1 := by
  let D (x : Runs M) := Ioo (zoom x.val.1 0 : ℝ) (zoom x.val.1 1 : ℝ)
  have disj : Pairwise (Function.onFun Disjoint D) := by
    intro x y hne
    rw [Function.onFun, disjoint_left]
    intro z hx hy
    apply hne
    rcases comparable (Rat.cast_lt.mp (hx.1.trans hy.2)) (Rat.cast_lt.mp (hy.1.trans hx.2))
      with h | h
    · exact Subtype.ext (M.prefix_free x.property y.property h)
    · exact Subtype.ext (M.prefix_free y.property x.property h).symm
  have sub : ⋃ x, D x ⊆ Ioo (0 : ℝ) 1 :=
    iUnion_subset fun _ => Ioo_subset_Ioo
      (by exact_mod_cast zoom_zero _) (by exact_mod_cast zoom_one _)
  let f (x : Runs M) : ℝ := wt x.val.1
  have hf x : 0 ≤ f x := Rat.cast_nonneg.mpr (wt_pos _).le
  have w x : ENNReal.ofReal (f x) = volume (D x) := by
    rw [Real.volume_Ioo, ← Rat.cast_sub, width]
  have bound : ∑' x, ENNReal.ofReal (f x) ≤ 1 := by
    simp_rw [w]
    rw [← measure_iUnion disj (fun _ => measurableSet_Ioo)]
    exact (measure_mono sub).trans (by simp)
  have summ : Summable f := by
    simpa only [ENNReal.toReal_ofReal (hf _)] using
      ENNReal.summable_toReal (bound.trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.ofReal_tsum_of_nonneg hf summ, ENNReal.ofReal_le_one] at bound
  rw [show M.omega = ∑' x, f x by simp [omega, f, wt]]
  exact ⟨summ.hasSum, tsum_nonneg hf, bound⟩

/-! ## Universal machine -/

def Free (p : Run → Prop) : Prop :=
  ∀ ⦃x y⦄, p x → p y → x.1 <+: y.1 → x = y

/-- Dispatch on a unary header. -/
theorem dispatch {p : ℕ → Run → Prop} (hp : CE o (Function.uncurry p))
    (hf : ∀ i, Free (p i)) :
    ∃ M : PrefixMachine o, ∀ i w n, M.graph (tag i ++ w, n) ↔ p i (w, n) := by
  let g (x : Run) := ∃ i y, p i y ∧ (tag i ++ y.1, y.2) = x
  have hg : Free g := by
    rintro _ _ ⟨i, y, hy, rfl⟩ ⟨j, z, hz, rfl⟩ h
    obtain ⟨rfl, hpref⟩ := tag_prefix h
    rw [hf _ hy hz hpref]
  refine ⟨⟨g, by unfold g; orac [hp, tag_comp o], fun h => hg h⟩, fun i w n => ⟨?_,
    fun h => ⟨i, (w, n), h, rfl⟩⟩⟩
  rintro ⟨j, ⟨u, m⟩, h, heq⟩
  obtain ⟨he, rfl⟩ : tag j ++ u = tag i ++ w ∧ m = n := Prod.mk.inj heq
  obtain ⟨rfl, _⟩ := tag_prefix (show tag j ++ u <+: tag i ++ w by rw [he])
  rwa [← List.append_cancel_left he]

theorem universal_machine (o : Oracle) : ∃ M : PrefixMachine o, M.Universal := by
  obtain ⟨e, he, emits⟩ := CE.enum_iff.mp (ce_W (α := Run) o)
  -- Trim incompatible pairs, automatically a no-op on prefix-free machines.
  let p (i : ℕ) (x : Run) := ∃ s, e s = some (i, x) ∧
    ∀ t ≤ s, ∀ y ∈ (e t).toList, y.1 = i →
      x.1 <+: y.2.1 ∨ y.2.1 <+: x.1 → x = y.2
  have hp : CE o (Function.uncurry p) := by
    simp only [p, List.prefix_iff_eq_take]; orac [he]
  have hf i : Free (p i) := by
    rintro x y ⟨s, hs, h⟩ ⟨t, ht, k⟩ hxy
    rcases le_total t s with hts | hst
    · exact h t hts (i, y) (by simp [ht]) rfl (.inl hxy)
    · exact (k s hst (i, x) (by simp [hs]) rfl (.inr hxy)).symm
  obtain ⟨M, hM⟩ := dispatch hp hf
  refine ⟨M, fun N => ?_⟩
  obtain ⟨i, hi⟩ := N.ce.index
  have E x : N.graph x ↔ ∃ s, e s = some (i, x) := (hi x).symm.trans (emits (i, x))
  refine ⟨tag i, fun w n => (hM i w n).trans ⟨fun ⟨s, h, _⟩ => (E _).mpr ⟨s, h⟩, fun h => ?_⟩⟩
  obtain ⟨s, hs⟩ := (E _).mp h
  refine ⟨s, hs, ?_⟩
  rintro t _ ⟨j, y⟩ ht (heq : j = i)
  subst j
  have hy := (E y).mpr ⟨t, Option.mem_toList.mp ht⟩
  exact fun hxy => hxy.elim (N.prefix_free h hy) (fun a => (N.prefix_free hy h a).symm)

end PrefixMachine

/-! ## Stages and charges -/

theorem CE.enum_once {α : Type} [Primcodable α] {p : α → Prop} (hp : CE o p) :
    ∃ f : ℕ → Option α, Comp o f ∧ (∀ a, p a ↔ ∃ s, f s = some a) ∧
      ∀ a s t, f s = some a → f t = some a → s = t := by
  classical
  obtain ⟨e, he, h⟩ := enum_iff.mp hp
  let f s := if ∃ t < s, e t = e s then none else e s
  have E s a : f s = some a ↔ e s = some a ∧ ∀ t < s, e t ≠ some a := by
    unfold f; split
    · rename_i h'
      obtain ⟨t, ht, hts⟩ := h'
      exact iff_of_false (by simp) fun ⟨hs, k⟩ => k t ht (hts.trans hs)
    · rename_i h'
      exact ⟨fun hs => ⟨hs, fun t ht ht' => h' ⟨t, ht, ht'.trans hs.symm⟩⟩, And.left⟩
  refine ⟨f, by unfold f; orac [he], ?_, ?_⟩
  · intro a; simp only [h, E]
    exact ⟨fun ha => ⟨_, Nat.find_spec ha, fun _ => Nat.find_min ha⟩,
      fun ⟨s, hs, _⟩ => ⟨s, hs⟩⟩
  · simp only [E]
    rintro a s t ⟨hs, k⟩ ⟨ht, l⟩
    exact le_antisymm (not_lt.mp (fun h => k _ h ht)) (not_lt.mp (fun h => l _ h hs))

structure Charges (o : Oracle) (z : ℝ) where
  seq : ℕ → ℚ
  comp : Comp o seq
  mono : Monotone seq
  lim : Tendsto (fun s => (seq s : ℝ)) atTop (𝓝 z)
  goal : ℕ → ℕ
  cgoal : Comp o goal
  charge (N : PrefixMachine o) : ∃ K : ℚ, 0 < K ∧
    ∀ s w, N.graph (w, goal s) → (wt w : ℝ) ≤ K * (z - seq s)

variable {z : ℝ}

theorem Charges.le (C : Charges o z) (s : ℕ) : (C.seq s : ℝ) ≤ z :=
  Monotone.ge_of_tendsto (fun _ _ h => Rat.cast_le.mpr (C.mono h)) C.lim s

namespace PrefixMachine

private theorem enum_sum {α : Type} {p : α → Prop} (e : ℕ → Option α)
    (em : ∀ a, p a ↔ ∃ s, e s = some a)
    (once : ∀ a s t, e s = some a → e t = some a → s = t) (f : α → ℚ)
    (h : HasSum (fun a : {a // p a} => (f a : ℝ)) z) :
    HasSum (fun s => ((e s).elim 0 f : ℚ) |>.cast) z := by
  let m (a : {a // p a}) := ((em a).mp a.property).choose
  have hm a : e (m a) = some a.val := ((em a).mp a.property).choose_spec
  have hi : Function.Injective m := by
    intro a b hab
    exact Subtype.ext (Option.some.inj ((hm a).symm.trans ((congrArg e hab).trans (hm b))))
  rw [← hi.hasSum_iff]
  · simpa only [Function.comp_def, hm]
  · intro s hs
    cases he : e s with
    | none => simp
    | some a =>
      let x : {a // p a} := ⟨a, (em a).mpr ⟨s, he⟩⟩
      exact (hs ⟨x, once a _ _ (hm x) he⟩).elim

private theorem new_goal {e : ℕ → Option Run} (he : Comp o e) :
    ∃ g : ℕ → ℕ, Comp o g ∧ ∀ s t x, e t = some x → x.2 = g s → s ≤ t := by
  let a t := (e t).elim 0 (fun x => x.2 + 1)
  let g s := ∑ t ∈ Finset.range s, a t
  have hg : Comp o g :=
    Comp.rec₁ (g := fun s v => v + a s) (by unfold a; orac [he])
      (fun s => Finset.sum_range_succ _ _)
  refine ⟨g, hg, fun s t x hx h => not_lt.mp fun ht => ?_⟩
  have big : a t ≤ g s := Finset.single_le_sum (f := a)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
  simp [a, hx, h] at big

private theorem heavier {u v : Word} {c : ℕ} (h : v.length ≤ u.length + c) :
    wt u ≤ 2^c * wt v := by
  rw [wt, wt, ← div_eq_mul_inv, ← one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

theorem Optimal.charges {M : PrefixMachine o} (hM : M.Optimal) :
    Nonempty (Charges o M.omega) := by
  obtain ⟨e, he, em, once⟩ := M.ce.enum_once
  let a s := (e s).elim 0 (fun x => wt x.1)
  let p s := ∑ t ∈ Finset.range s, a t
  have sum := enum_sum e em once (fun x => wt x.1) M.kraft.1
  have pl : Tendsto (fun s => (p s : ℝ)) atTop (𝓝 M.omega) := by
    simp only [p, Rat.cast_sum]; exact sum.tendsto_sum_nat
  have ps s : p (s+1) = p s + a s := Finset.sum_range_succ _ _
  have pc : Comp o p := Comp.rec₁ (g := fun s r => r + a s) (by unfold a wt; orac [he]) ps
  have pm : Monotone p := monotone_nat_of_le_succ fun s => by
    rw [ps]
    refine le_add_of_nonneg_right ?_
    unfold a; cases e s with
    | none => exact le_rfl
    | some x => exact (wt_pos x.1).le
  have pm' : Monotone fun s => (p s : ℝ) := fun _ _ h => Rat.cast_le.mpr (pm h)
  obtain ⟨g, gc, new⟩ := new_goal he
  refine ⟨⟨p, pc, pm, pl, g, gc, fun N => ?_⟩⟩
  obtain ⟨c, h⟩ := hM N
  refine ⟨2^c, by positivity, fun s w hw => ?_⟩
  obtain ⟨v, hv, hvw⟩ := h w (g s) hw
  obtain ⟨t, ht⟩ := (em _).mp hv
  have hst := new s _ _ ht rfl
  have bound : (p t : ℝ) + wt v ≤ M.omega := by
    simpa [ps, a, ht] using pm'.ge_of_tendsto pl (t+1)
  have pay := Rat.cast_le (K := ℝ) |>.mpr (heavier hvw)
  rw [Rat.cast_mul] at pay
  refine pay.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [le_sub_iff_add_le']
  exact (add_le_add (pm' hst) le_rfl).trans bound

end PrefixMachine

theorem Rescale.seq {c a : ℝ} (h : Rescale o c a) {p : ℕ → ℚ}
    (cp : Comp o p) : RealComp o (fun n => c + a * p n) := by
  orac [cp, h.intercept, h.slope]

theorem Rescale.seq_mono {c a : ℝ} (h : Rescale o c a) {p : ℕ → ℚ}
    (m : Monotone p) : Monotone (fun n => c + a * p n) :=
  fun _ _ k => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (m k)) h.pos.le)

namespace Charges

variable (C : Charges o z)

private theorem rationalize {x : ℝ} {p : ℕ → ℝ} (c : RealComp o p)
    (m : Monotone p) (t : Tendsto p atTop (𝓝 x)) :
    ∃ q : ℕ → ℚ, Comp o q ∧ Monotone q ∧ Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) ∧
      ∀ n, (q n : ℝ) ≤ p n := by
  let e (n : ℕ) := (1/2 : ℝ)^n
  have ce : RealComp o e := by unfold e; orac
  have te : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he (n) : 0 < e n := by unfold e; positivity
  -- Place the rational between e and 2e below p.
  obtain ⟨q, cq, h⟩ := (c.sub ce).approx ce.leo he
  have upper n : (q n : ℝ) ≤ p n := (h n).2.le.trans (sub_le_self _ (he n).le)
  refine ⟨q, cq, monotone_nat_of_le_succ fun n => ?_, ?_, upper⟩
  · have step : e (n+1) = e n * (1/2) := pow_succ _ _
    exact Rat.cast_le (K := ℝ) |>.mp <|
      by linarith only [(h n).2, (h (n+1)).1, m (Nat.le_succ n), step]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ t (fun n => (h n).1.le) upper
    simpa only [sub_zero] using (t.sub te).sub te

include C

theorem affine {c a : ℝ} (h : Rescale o c a) : Nonempty (Charges o (c + a * z)) := by
  obtain ⟨q, comp, mono, lim, below⟩ := rationalize (h.seq C.comp) (h.seq_mono C.mono)
    ((C.lim.const_mul a).const_add c)
  refine ⟨⟨q, comp, mono, lim, C.goal, C.cgoal, fun N => ?_⟩⟩
  obtain ⟨K, hK, pay⟩ := C.charge N
  obtain ⟨k, hk⟩ := exists_rat_gt ((K : ℝ)/a)
  have pos : (0 : ℝ) < k := (div_pos (Rat.cast_pos.mpr hK) h.pos).trans hk
  refine ⟨k, Rat.cast_pos.mp pos, fun s w hw => (pay s w hw).trans ?_⟩
  have le := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ h.pos).mp hk.le) (sub_nonneg.mpr (C.le s))
  rw [mul_assoc, mul_sub a] at le
  refine le.trans (mul_le_mul_of_nonneg_left ?_ pos.le)
  rw [← add_sub_add_left_eq_sub _ _ c]
  exact sub_le_sub_left (below s) _

theorem cut_upper : Comp (jump o) (Cut z) := by
  have l : Leo o (fun _ : Unit => z) :=
    .of_limit (u := fun _ s => (C.seq s : ℝ)) (by orac [C.comp]) (fun _ => C.le) (fun _ => C.lim)
  exact RealComp.cut_iff.mpr l.jump

/-- Deciding every c.e. predicate: delaying output at a fixed program is
impossible past a certain gap threshold. -/
theorem cut_lower {o' : Oracle} (h : Comp o' o) (hz : Comp o' (Cut z)) :
    Comp o' (jump o) := by
  refine jump_comp fun p hp => ⟨hp.mono h, ?_⟩
  obtain ⟨e, he, em, once⟩ := hp.enum_once
  let N : PrefixMachine o :=
    { graph := fun x => ∃ s n, e s = some n ∧ x = (tag n, C.goal s)
      ce := by orac [he, tag_comp o, C.cgoal]
      prefix_free := by
        rintro _ _ ⟨s, n, hs, rfl⟩ ⟨t, m, ht, rfl⟩ hnm
        obtain rfl := tag_free hnm
        rw [once _ _ _ hs ht] }
  obtain ⟨K, hK, pay⟩ := C.charge N
  let fine (n s : ℕ) := K * (z - C.seq s) < (wt (tag n) : ℝ)
  have hc : CE o' (Function.uncurry fine) := by
    unfold fine wt; orac [C.comp.mono h, RealComp.cut_iff.mp hz, tag_comp o']
  refine CE.of_eq (p := fun n => ∃ s, fine n s ∧ ∀ t < s, e t ≠ some n)
    (by orac [hc, he.mono h]) (fun n => ?_)
  rw [em, not_exists]
  constructor
  · rintro ⟨s, hs, early⟩ t ht
    rcases lt_or_ge t s with hts | hst
    · exact early _ hts ht
    exact hs.not_ge ((pay t (tag n) ⟨t, n, ht, rfl⟩).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (Rat.cast_le.mpr (C.mono hst)) z)
        (Rat.cast_nonneg.mpr hK.le)))
  · intro never
    have ht : Tendsto (fun s => K * (z - C.seq s)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := z)).sub C.lim).const_mul (K : ℝ)
    obtain ⟨s, hs⟩ := (ht.eventually (gt_mem_nhds (Rat.cast_pos.mpr (wt_pos (tag n))))).exists
    exact ⟨s, hs, fun t _ => never t⟩

theorem not_comp : ¬RealComp o (fun _ : Unit => z) :=
  fun h => jump_strict o (C.cut_lower (.refl o) (RealComp.cut_iff.mpr h))

theorem lt (s : ℕ) : (C.seq s : ℝ) < z := by
  refine (C.le s).lt_of_ne fun he => C.not_comp ?_
  rw [← he]; orac

end Charges

/-! ## Using the charges: small jumps -/

namespace Charges

/-- Two fitting words with one a prefix of the other must come
from overlapping intervals. -/
private theorem overlap {u v : Word} {a b c d : ℚ}
    (hu : Fits u a b) (hv : Fits v c d) (h : u <+: v) :
    a < d ∧ c < b := by
  obtain ⟨l, r⟩ := nested h
  exact ⟨(hu.1.trans l).trans_lt ((width_pos v).trans_le hv.2.1),
    hv.1.trans_lt ((width_pos v).trans_le (r.trans hu.2.1))⟩

/-- Given an array of increasing sequences in [0, 1], for any positive
jump we can build a program at the corresponding machine (row), with
weight at least 1/4 of the jump, mapping to `y` of the corresponding stage.
Here this is bundled into one machine via `tag`. -/
private theorem jump_programs {y : ℕ → ℕ} (hy : Comp o y)
    {r : ℕ → ℕ → ℚ} (rc : Comp o (Function.uncurry r))
    (rm : ∀ n, Monotone (r n)) (hb : ∀ n s, r n s ∈ Icc 0 1) :
    ∃ N : PrefixMachine o, ∀ n s, r n s < r n (s+1) →
      ∃ w, N.graph (tag n ++ w, y s) ∧ r n (s+1) - r n s ≤ 4 * wt w := by
  obtain ⟨f, fc, fit⟩ := fitter o
  let w n s := f (r n s, r n (s+1))
  have fw n s (h : r n s < r n (s+1)) : Fits (w n s) (r n s) (r n (s+1)) :=
    fit _ ⟨(hb n s).1, h, (hb _ _).2⟩
  let p n (x : PrefixMachine.Run) := ∃ s, r n s < r n (s+1) ∧ x = (w n s, y s)
  have hf n : PrefixMachine.Free (p n) := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ h
    obtain ⟨h₁, h₂⟩ := overlap (fw _ _ hs) (fw _ _ ht) h
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact (h₂.not_ge (rm n hst)).elim
    · rfl
    · exact (h₁.not_ge (rm n hts)).elim
  obtain ⟨N, hN⟩ := PrefixMachine.dispatch (o := o) (p := p)
    (by unfold p w; orac [rc, fc, hy]) hf
  exact ⟨N, fun n s h => ⟨w n s, (hN ..).mpr ⟨s, h, rfl⟩, (fw _ _ h).2.2⟩⟩

theorem small_jumps (C : Charges o z)
    {r : ℕ → ℕ → ℚ} (rc : Comp o (Function.uncurry r))
    (rm : ∀ n, Monotone (r n)) (hb : ∀ n s, r n s ∈ Icc 0 (2^n)⁻¹) :
    ∃ n, ∀ s, (r n (s+1) : ℝ) - r n s < z - C.seq s := by
  let k (n : ℕ) := n+1+n+2
  let R n s := 2^(k n) * r (k n) s
  have hR n s : R n s ∈ Icc 0 1 := by
    refine ⟨mul_nonneg (by positivity) (hb _ _).1, ?_⟩
    exact (mul_le_mul_of_nonneg_left (hb _ _).2 (by positivity)).trans
      (mul_inv_cancel₀ (by positivity)).le
  obtain ⟨N, hN⟩ := jump_programs C.cgoal (r := R) (by unfold R k; orac [rc])
    (fun n _ _ h => mul_le_mul_of_nonneg_left (rm _ h) (by positivity)) hR
  obtain ⟨K, _, pay⟩ := C.charge N
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K : ℝ) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨k n, fun s => ?_⟩
  have gap := sub_pos.mpr (C.lt s)
  rcases lt_or_ge (r (k n) s) (r (k n) (s+1)) with inc | dec
  · obtain ⟨w, hw, h⟩ := hN n s (mul_lt_mul_of_pos_left inc (by positivity))
    have gain : 2^n * (r (k n) (s+1) - r (k n) s) ≤ wt (tag n ++ w) := by
      unfold R at h
      rw [← mul_sub, show k n = n+1+n+2 from rfl, pow_add, pow_add _ (n+1)] at h
      rw [wt_append, wt, tag_length, le_inv_mul_iff₀ (by positivity)]
      rw [← mul_assoc]
      apply le_of_mul_le_mul_left ?_ (show (0 : ℚ) < 4 by norm_num)
      rw [show (2 : ℚ)^2 = 4 by norm_num] at h
      rw [← mul_assoc, mul_comm (4 : ℚ)]
      exact h
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2 : ℝ)^n by positivity)
    exact lt_of_le_of_lt ((show _ ≤ (wt _ : ℝ) by exact_mod_cast gain).trans (pay _ _ hw))
      (mul_lt_mul_of_pos_right hn gap)
  · exact (sub_nonpos.mpr (Rat.cast_le.mpr dec)).trans_lt gap

end Charges

/-! ## A certificate form of test expense

We measure expense of an open set given via interval generators, by buying
successive stretches inside the generators, strictly advancing to the
right. This is obviously bounded by volume. For vertical fibers it conveniently
has a c.e. witness; we don't need to compute volume.
-/

namespace Expense

abbrev State := ℚ × ℚ

/-- Cursor, total expense state; buy from `a` through `b`. -/
def buy (x : State) (a b : ℚ) : State :=
  (b, x.2 + (b - a))

def Step (p : Box → Prop) (x y : State) : Prop :=
  ∃ i a, p i ∧ i.1 ≤ a ∧ x.1 ≤ a ∧ a < i.2 ∧ y = buy x a i.2

def Tab (p : Box → Prop) : ℕ → State → Prop
  | 0, y => y.2 = 0
  | n+1, y => ∃ x, Tab p n x ∧ Step p x y

def Spent (p : Box → Prop) (x : State) : Prop :=
  ∃ n, Tab p n x

def Cap (p : Box → Prop) (r : ℚ) : Prop :=
  ∀ x : State, Spent p x → x.2 ≤ r

variable {p q : Box → Prop} {x y : State}

theorem Spent.nil (a : ℚ) : Spent p (a, 0) :=
  ⟨0, by rw [Tab]⟩

theorem Spent.step (h : Spent p x) (k : Step p x y) : Spent p y := by
  obtain ⟨n, h⟩ := h
  exact ⟨n+1, by rw [Tab]; exact ⟨x, h, k⟩⟩

@[elab_as_elim]
theorem Spent.ind {motive : State → Prop} (nil : ∀ a, motive (a, 0))
    (step : ∀ x i a, p i → i.1 ≤ a → x.1 ≤ a → a < i.2 → motive x →
      motive (buy x a i.2))
    {t} (h : Spent p t) : motive t := by
  obtain ⟨n, h⟩ := h
  induction n generalizing t with
  | zero =>
    rw [Tab] at h
    simpa [← h] using nil t.1
  | succ n ih =>
    rw [Tab] at h
    obtain ⟨x, hx, i, a, hi, h₁, h₂, h₃, rfl⟩ := h
    exact step x i a hi h₁ h₂ h₃ (ih hx)

theorem Spent.mono (h : Spent p x) (hpq : ∀ i, p i → q i) : Spent q x :=
  Spent.ind Spent.nil (fun _ i a hi h₁ h₂ h₃ ih => ih.step ⟨i, a, hpq i hi, h₁, h₂, h₃, rfl⟩) h

theorem spent_ce {α : Type} [Primcodable α] {r : α → Box → Prop}
    (h : CE o (Function.uncurry r)) :
    CE o (fun t : α × State => Spent (r t.1) t.2) := by
  have ht := CE.iteration (o := o) (R := fun a => Tab (r a))
    (init := fun _ y => y.2 = 0) (step := fun a _ => Step (r a))
    (by orac) (by unfold Step buy; orac [h]) (by simp [Tab]) (by simp [Tab])
  unfold Spent; orac [id ht]

private theorem paid (h : Spent p x) :
    ENNReal.ofReal (x.2 : ℝ) ≤ volume (cover p ∩ Iio (x.1 : ℝ)) := by
  refine Spent.ind (by simp) ?_ h
  intro x i a hi hia hxa hab ih
  let S := cover p ∩ Iio (x.1 : ℝ)
  let T := Ioo (a : ℝ) (i.2 : ℝ)
  have d : Disjoint S T := disjoint_left.mpr
    (fun z hz ht => ht.1.not_ge ((show z < (x.1 : ℝ) from hz.2).le.trans (Rat.cast_le.mpr hxa)))
  have sub : S ∪ T ⊆ cover p ∩ Iio (i.2 : ℝ) :=
    union_subset (inter_subset_inter_right _
      (Iio_subset_Iio (Rat.cast_le.mpr (hxa.trans hab.le))))
      (fun z ht => ⟨⟨i, hi, (Rat.cast_le.mpr hia).trans_lt ht.1, ht.2⟩, ht.2⟩)
  refine le_trans ?_ (measure_mono sub)
  rw [measure_union d measurableSet_Ioo, Real.volume_Ioo]
  simp only [buy, Rat.cast_add, Rat.cast_sub]
  exact ENNReal.ofReal_add_le.trans (add_le_add ih le_rfl)

theorem Spent.volume (h : Spent p x) :
    ENNReal.ofReal (x.2 : ℝ) ≤ volume (cover p) :=
  (paid h).trans (measure_mono inter_subset_left)

theorem inv_vol (n : ℕ) :
    ENNReal.ofReal (((2 ^ n : ℚ)⁻¹ : ℚ) : ℝ) = (2^n)⁻¹ := by
  push_cast
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
  simp

/-- Passes all c.e. tests with the certificate budget. -/
def Pass (o : Oracle) (z : ℝ) : Prop :=
  ∀ p : ℕ → Box → Prop, CE o (Function.uncurry p) →
    (∀ n, Cap (p n) (2^n)⁻¹) → ∃ n, z ∉ cover (p n)

theorem Pass.random (h : Pass o z) : MLRandom o z := by
  intro p hp test
  refine h p hp fun n x hx => ?_
  rw [← Rat.cast_le (K := ℝ), ← ENNReal.ofReal_le_ofReal_iff (by positivity), inv_vol]
  exact hx.volume.trans (test n)

end Expense

open Expense

/-! ## Running a test

At stage `s` we use the approximation as left endpoint. If ahead of our
cursor (or equal) and in an already enumerated interval, we advance at
least to its right endpoint, and count the length bought. (We may also
advance using an interval obtained by looking further ahead.) We do
this independently at each level.
-/

namespace Charges

variable (C : Charges o z)

private theorem offers {p : ℕ → Box → Prop} (hp : CE o (Function.uncurry p)) :
    ∃ b : ℕ → ℕ → ℚ, Comp o (Function.uncurry b) ∧
      (∀ n s, C.seq s < b n s → ∃ i, p n i ∧ i.1 ≤ C.seq s ∧ b n s = i.2) ∧
      (∀ n, z ∈ cover (p n) → ∀ᶠ s in atTop, z < b n s) := by
  obtain ⟨e, he, em⟩ := CE.enum_iff.mp hp
  let v n s t := (e t).elim (C.seq s) fun i =>
    if i.1 = n ∧ i.2.1 ≤ C.seq s then i.2.2 else C.seq s
  have hv : Comp o (fun x : ℕ × ℕ × ℕ => v x.1 x.2.1 x.2.2) := by
    unfold v; orac [he, C.comp]
  have ex (x : ℕ × ℕ) : ∃ t, ∀ j ≤ x.2, v x.1 x.2 j ≤ v x.1 x.2 t := by
    obtain ⟨t, _, h⟩ := Finset.exists_max_image (Finset.range (x.2+1))
      (v x.1 x.2) ⟨0, by simp⟩
    exact ⟨t, fun j hj => h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  obtain ⟨k, hk, hm⟩ := CE.choose (o := o) (by orac [hv]) ex
  refine ⟨fun n s => v n s (k (n, s)), by orac [hv, hk], ?_, ?_⟩
  · intro n s
    dsimp only [v]
    cases h : e (k (n, s)) with
    | none => simp
    | some j =>
      obtain ⟨m, i⟩ := j
      simp only [Option.elim_some]
      split
      · rename_i good
        obtain ⟨rfl, hi⟩ := good
        exact fun _ => ⟨i, (em _).mpr ⟨_, h⟩, hi, rfl⟩
      · simp
  · rintro n ⟨i, hi, l, r⟩
    obtain ⟨t, ht⟩ := (em (n, i)).mp hi
    filter_upwards [eventually_ge_atTop t, C.lim.eventually (lt_mem_nhds l)] with s hs h
    have hv' : v n s t = i.2 := by simp [v, ht, (Rat.cast_lt.mp h).le]
    refine r.trans_le (Rat.cast_le.mpr ?_)
    rw [← hv']
    exact hm (n, s) t hs

include C

theorem pass : Pass o z := by
  intro p hp cap
  obtain ⟨b, hb, legit, final⟩ := C.offers hp
  let f n s (x : State) :=
    if x.1 ≤ C.seq s ∧ C.seq s < b n s then buy x (C.seq s) (b n s) else x
  let run n := Nat.rec (motive := fun _ => State) (C.seq 0, 0) (f n)
  have hc : Comp o (Function.uncurry run) := by
    unfold run f buy
    orac [C.comp, hb]
  have step n s : run n (s+1) = f n s (run n s) := rfl
  have cost n s : Spent (p n) (run n s) := by
    induction s with
    | zero => exact .nil _
    | succ s ih =>
      rw [step]
      unfold f
      split
      · rename_i fire
        obtain ⟨i, hi, l, r⟩ := legit n s fire.2
        rw [r]
        exact ih.step ⟨i, _, hi, l, fire.1, fire.2.trans_eq r, rfl⟩
      · exact ih
  have mono n : Monotone fun s => (run n s).2 :=
    monotone_nat_of_le_succ fun s => by
      rw [step]
      unfold f
      split
      · rename_i fire
        exact le_add_of_nonneg_right (sub_nonneg.mpr fire.2.le)
      · exact le_rfl
  obtain ⟨n, small⟩ := C.small_jumps (r := fun n s => (run n s).2)
    (by orac [hc]) mono (fun n s => ⟨mono n (Nat.zero_le s), cap n _ (cost n s)⟩)
  -- Each advance has right endpoint below z.
  have below s : ((run n s).1 : ℝ) < z := by
    induction s with
    | zero => exact C.lt 0
    | succ s ih =>
      have h := small s
      rw [step] at h ⊢
      unfold f at h ⊢
      split
      · rename_i fire
        simpa [fire, buy] using h
      · exact ih
  refine ⟨n, fun hit => ?_⟩
  obtain ⟨m, hm⟩ := eventually_atTop.1 (final n hit)
  -- So the cursor would freeze, eventually forcing an advance.
  have stuck s (hs : m ≤ s) : ¬(run n s).1 ≤ C.seq s := by
    intro h
    have hl := below (s+1)
    rw [step] at hl
    unfold f at hl
    rw [ite_eq_left ⟨h, Rat.cast_lt.mp ((C.lt s).trans (hm s hs))⟩] at hl
    exact (hm s hs).not_ge hl.le
  have frozen s (hs : m ≤ s) : run n s = run n m := by
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih =>
      rw [step]
      unfold f
      rwa [ite_eq_right (fun h => stuck s hs h.1)]
  obtain ⟨s, hs, h⟩ := ((eventually_ge_atTop m).and
    (C.lim.eventually (lt_mem_nhds (below m)))).exists
  apply stuck s hs
  rw [frozen s hs]
  exact (Rat.cast_lt.mp h).le

end Charges

/-! ## The fiber argument -/

namespace Vertical

abbrev RectPred := Box × Box → Prop

def fiber (p : RectPred) (x : ℝ) (j : Box) : Prop :=
  ∃ i, p (i, j) ∧ x ∈ interval i

variable {p : RectPred} {x : ℝ}

theorem fiber_set (p : RectPred) (x : ℝ) :
    cover (fiber p x) = Prod.mk x ⁻¹' pairCover p := by
  ext y
  exact ⟨fun ⟨j, ⟨i, hp, hx⟩, hy⟩ => ⟨i, j, hp, hx, hy⟩,
    fun ⟨i, j, hp, hx, hy⟩ => ⟨j, ⟨i, hp, hx⟩, hy⟩⟩

theorem pair_meas (p : RectPred) : MeasurableSet (pairCover p) := by
  rw [show pairCover p = ⋃ i, ⋃ j, ⋃ (_ : p (i, j)), interval i ×ˢ interval j by
    ext; simp only [pairCover, mem_ofPred_eq, mem_iUnion, mem_prod, exists_prop]]
  exact .iUnion fun _ => .iUnion fun _ => .iUnion fun _ =>
    measurableSet_Ioo.prod measurableSet_Ioo

theorem fiber_ce {q : ℕ → RectPred} (h : CE o (Function.uncurry q))
    (hx : RealComp o (fun _ : Unit => x)) :
    CE o (fun t : ℕ × Box => fiber (q t.1) x t.2) := by
  simp only [fiber, interval, mem_Ioo]
  orac [h, hx]

/-- The uniform version on a horizontal window. -/
def stripe (p : RectPred) (w j : Box) : Prop :=
  ∃ i, p (i, j) ∧ i.1 ≤ w.1 ∧ w.2 ≤ i.2

theorem spent_stripe {t : State} :
    Spent (fiber p x) t ↔ ∃ w, x ∈ interval w ∧ Spent (stripe p w) t := by
  constructor
  · intro h
    refine Spent.ind (fun a => ?_) ?_ h
    · obtain ⟨l, hl⟩ := exists_rat_lt x
      obtain ⟨r, hr⟩ := exists_rat_gt x
      exact ⟨(l, r), ⟨hl, hr⟩, .nil _⟩
    · rintro s j a ⟨i, hp, hx⟩ h₁ h₂ h₃ ⟨w, hw, k⟩
      let u : Box := (max w.1 i.1, min w.2 i.2)
      have mem : x ∈ interval u := by
        simp [u, interval, hw.1, hw.2, hx.1, hx.2]
      have k' : Spent (stripe p u) s :=
        k.mono fun m ⟨l, hp, hl, hr⟩ =>
          ⟨l, hp, hl.trans (le_max_left ..), (min_le_left ..).trans hr⟩
      exact ⟨u, mem, k'.step ⟨j, a, ⟨i, hp, le_max_right .., min_le_right ..⟩, h₁, h₂, h₃, rfl⟩⟩
  · rintro ⟨w, hx, k⟩
    exact k.mono fun _ ⟨i, hp, hl, hr⟩ => ⟨i, hp,
      (Rat.cast_le.mpr hl).trans_lt hx.1, hx.2.trans_le (Rat.cast_le.mpr hr)⟩

/-- Over-budget set, presented by generators. -/
def over (p : RectPred) (r : ℚ) (w : Box) : Prop :=
  ∃ t, Spent (stripe p w) t ∧ r < t.2

theorem over_iff {r} : x ∈ cover (over p r) ↔ ¬Cap (fiber p x) r := by
  simp only [Cap, not_forall, not_le, exists_prop, spent_stripe]
  exact ⟨fun ⟨w, ⟨t, k, h⟩, hx⟩ => ⟨t, ⟨w, hx, k⟩, h⟩,
    fun ⟨t, ⟨w, hx, k⟩, h⟩ => ⟨w, ⟨t, k, h⟩, hx⟩⟩

theorem over_ce {q : ℕ → RectPred} (h : CE o (Function.uncurry q))
    {r : ℕ → ℚ} (hr : Comp o r) :
    CE o (fun t : ℕ × Box => over (q t.1) (r t.1) t.2) := by
  have hs := spent_ce (o := o) (r := fun x : ℕ × Box => stripe (q x.1) x.2)
    (by unfold stripe; orac [h])
  unfold over
  orac [id hs, hr]

/-- Markov bound from vertical integration. -/
theorem over_volume (p : RectPred) {r : ℚ} (hr : 0 < r) (K : ENNReal)
    (h : volume (pairCover p) ≤ ENNReal.ofReal r * K) :
    volume (cover (over p r)) ≤ K := by
  have sub : cover (over p r) ⊆
      {x | ENNReal.ofReal (r : ℝ) ≤ volume (Prod.mk x ⁻¹' pairCover p)} := by
    intro x hx
    rw [mem_ofPred_eq, ← fiber_set]
    rw [over_iff, Cap] at hx
    push Not at hx
    obtain ⟨t, k, ht⟩ := hx
    exact (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ht.le)).trans k.volume
  change (volume.prod volume) _ ≤ _ at h
  rw [Measure.prod_apply (pair_meas p)] at h
  refine (measure_mono sub).trans ?_
  apply (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (r : ℝ)) (by positivity)
    ENNReal.ofReal_ne_top).mp
  exact (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left (pair_meas p)) _).trans h

theorem finite_cap (hx : MLRandom o x) (hp : CE o p)
    (hv : volume (pairCover p) ≠ ⊤) : ∃ r, Cap (fiber p x) r := by
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hv
  have pos : 0 < N := by exact_mod_cast lt_of_le_of_lt zero_le hN
  let r (n : ℕ) : ℚ := N * 2^n
  have test n : volume (cover (over p (r n))) ≤ (2^n)⁻¹ := by
    refine over_volume p (by unfold r; positivity) _ (hN.le.trans ?_)
    unfold r
    push_cast
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_assoc,
      ENNReal.mul_inv_cancel (by positivity) (by finiteness), mul_one]
  obtain ⟨n, hn⟩ := hx (fun n => over p (r n))
    (over_ce (q := fun _ => p) (r := r) (by orac [hp]) (by unfold r; orac)) test
  rw [over_iff, not_not] at hn
  exact ⟨_, hn⟩

end Vertical

open Vertical

variable {x : ℝ}

/-- The Solovay test criterion (direction needed here). Spend one per hit
in a vertical fiber. -/
theorem MLRandom.solovay (hx : MLRandom o x)
    {p : ℕ → Box → Prop} (hp : CE o (Function.uncurry p))
    (ht : (∑' n, volume (cover (p n))) ≠ ⊤) :
    ∀ᶠ n in atTop, x ∉ cover (p n) := by
  let I (n : ℕ) : Box := (n, n+1)
  let q : RectPred := fun ij => ∃ n, p n ij.1 ∧ I n = ij.2
  have hq : CE o q := by unfold q I; orac [hp]
  let S n := cover (p n) ×ˢ interval (I n)
  have sub : pairCover q ⊆ ⋃ n, S n := by
    rintro z ⟨i, j, ⟨n, h, he⟩, hx', hy⟩
    exact mem_iUnion.mpr ⟨n, ⟨i, h, hx'⟩, by rw [he]; exact hy⟩
  have vol n : volume (S n) = volume (cover (p n)) := by
    change (volume.prod volume) _ = _
    rw [Measure.prod_prod]
    simp [interval, I]
  have hv := (measure_mono (μ := volume) sub).trans (measure_iUnion_le _)
  simp_rw [vol] at hv
  obtain ⟨r, hcap⟩ := finite_cap hx hq (hv.trans_lt (lt_top_iff_ne_top.mpr ht)).ne
  by_contra! freq
  have hits (k : ℕ) : ∃ a, Spent (fiber q x) (a, k) := by
    induction k with
    | zero => exact ⟨0, by rw [Nat.cast_zero]; exact .nil _⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨m, hm⟩ := exists_nat_gt a
      obtain ⟨n, hn, i, hi, hxi⟩ := frequently_atTop.mp freq m
      have h : fiber q x (I n) := ⟨i, ⟨n, hi, rfl⟩, hxi⟩
      exact ⟨(n : ℚ)+1, ha.step ⟨_, (n : ℚ), h, le_rfl, hm.le.trans (Nat.cast_le.mpr hn),
        lt_add_one _, by simp [buy, I]⟩⟩
  obtain ⟨k, hk⟩ := exists_nat_gt r
  obtain ⟨a, ha⟩ := hits k
  exact hk.not_ge (hcap _ ha)

/-- Joint randomness from (suitably strong) relative randomness,
the implication of van Lambalgen's theorem that we need. -/
theorem joint_random (hx : MLRandom o x)
    {o' : Oracle} {y : ℝ} (hy : Pass o' y)
    (ho : Comp o' o) (hc : Comp o' (Cut x)) :
    PairMLRandom o x y := by
  intro p hp test
  let q n := p (n+n)
  let r n := over (q n) (2^n)⁻¹
  have hq : CE o (Function.uncurry q) := by unfold q; orac [hp]
  have hr : CE o (Function.uncurry r) := over_ce hq (r := fun n => (2^n)⁻¹) (by orac)
  have hv n : volume (cover (r n)) ≤ (2^n)⁻¹ := by
    refine over_volume _ (by positivity) _ ((test _).trans ?_)
    rw [inv_vol, ENNReal.inv_pow, ENNReal.inv_pow, pow_add]
  have small : (∑' n, volume (cover (r n))) ≠ ⊤ := by
    refine ((ENNReal.tsum_le_tsum hv).trans_lt ?_).ne
    simp_rw [ENNReal.inv_pow, ENNReal.tsum_geometric]
    rw [ENNReal.inv_lt_top, tsub_pos_iff_lt, ENNReal.inv_lt_one]
    norm_num
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.solovay hr small)
  have capped n : Cap (fiber (q (N+n)) x) (2^n)⁻¹ := by
    intro t ht
    have h := hN (N+n) (Nat.le_add_right ..)
    rw [over_iff, not_not] at h
    exact (h t ht).trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..)))
  obtain ⟨n, hn⟩ := hy (fun n => fiber (q (N+n)) x)
    (fiber_ce (q := fun n => q (N+n)) (by orac [hq.mono ho]) (RealComp.cut_iff.mp hc)) capped
  rw [fiber_set] at hn
  exact ⟨_, hn⟩

theorem two_charged {x y : ℝ} (C : Charges 0 x) (D : Charges (jump 0) y) :
    TwoRandom x y where
  first := C.pass.random
  second := D.pass.random
  joint := joint_random C.pass.random D.pass .zero C.cut_upper
  first_degree := ⟨C.cut_lower .zero (.refl _), C.cut_upper⟩
  pair_degree := ⟨D.cut_lower (C.cut_lower .zero (join_left ..)) (join_right ..),
    (C.cut_upper.mono (comp_jump _)).join D.cut_upper⟩

/-! ## Tail comparisons via Solovay tests (Im2.1) -/

namespace MLRandom

variable {p q : ℕ → ℝ}

/-- Avoiding effectively given intervals with summable lengths. -/
theorem avoids (h : MLRandom o z) (hp : RealComp o p) (hq : RealComp o q)
    (hne : ∀ n, p n ≤ q n) (hs : Summable fun n => q n - p n) :
    ∀ᶠ n in atTop, z ∉ Ioo (p n) (q n) := by
  let r n (i : Box) := p n < i.1 ∧ (i.2 : ℝ) < q n
  have hc : CE o (Function.uncurry r) := by unfold r; orac [hp, hq]
  have he n : cover (r n) = Ioo (p n) (q n) := by
    ext a
    constructor
    · exact fun ⟨_, ⟨hl, hr⟩, h₁, h₂⟩ => ⟨hl.trans h₁, h₂.trans hr⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨l, hl, k⟩ := exists_rat_btwn h₁
      obtain ⟨u, k', hu⟩ := exists_rat_btwn h₂
      exact ⟨(l, u), ⟨hl, hu⟩, k, k'⟩
  simp_rw [← he]
  apply h.solovay hc
  simp_rw [he, Real.volume_Ioo]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sub_nonneg.mpr (hne n)) hs]
  exact ENNReal.ofReal_ne_top

theorem impossible (h : MLRandom o z) (hp : RealComp o p)
    (h₀ : ∀ n, p n ≤ z) (h₁ : ∀ n, z - p n ≤ (2^n)⁻¹) : False := by
  let w (n : ℕ) := (2⁻¹ : ℝ)^n
  let l n := p n - w n
  let u n := p n + 2*w n
  have hit n : z ∈ Ioo (l n) (u n) := by
    have h' : z - p n ≤ w n := by rw [show w n = _ from inv_pow (2 : ℝ) n]; exact h₁ n
    have pos : 0 < w n := by unfold w; positivity
    exact ⟨(sub_lt_self _ pos).trans_le (h₀ n), by unfold u; linarith only [pos, h']⟩
  have sum : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, no⟩ := (h.avoids (p := l) (q := u) (by unfold l w; orac [hp])
    (by unfold u w; orac [hp]) (fun n => le_of_lt ((hit n).1.trans (hit n).2))
    ((sum.mul_left 3).congr (fun _ => by unfold u l; ring))).exists
  exact no (hit n)

theorem not_computable (h : MLRandom o z) (hc : RealComp o (fun _ : Unit => z)) : False :=
  h.impossible (p := fun _ => z) (by orac [hc]) (fun _ => le_rfl)
    (fun n => by rw [sub_self]; positivity)

theorem strict (h : MLRandom o z) (hp : RealComp o p) (n : ℕ) (hle : p n ≤ z) :
    p n < z := by
  refine hle.lt_of_ne fun he => h.not_computable ?_
  rw [← he]
  orac [hp]

end MLRandom

/-- A Martin-Löf random and a computable monotone approximation. -/
structure Approx (o : Oracle) (z : ℝ) (p : ℕ → ℝ) : Prop where
  random : MLRandom o z
  comp : RealComp o p
  mono : Monotone p
  lim : Tendsto p atTop (𝓝 z)

open Asymptotics

namespace Approx

variable {p q : ℕ → ℝ}

theorem lt (a : Approx o z p) (n : ℕ) : p n < z :=
  a.random.strict a.comp n (a.mono.ge_of_tendsto a.lim n)

private theorem leap (a : Approx o z p) (hq : RealComp o q) (h : ∀ n, q n < z) :
    ∃ f : ℕ → ℕ, Comp o f ∧ StrictMono f ∧ ∀ k n, n ≤ f k → q n < p (f (k+1)) := by
  have ex m : ∃ i, m < i ∧ ∀ n ≤ m, q n < p i := by
    have k : ∀ᶠ i in atTop, ∀ n ∈ Iic m, q n < p i :=
      (eventually_all_finite (finite_Iic m)).mpr fun n _ =>
        a.lim.eventually (lt_mem_nhds (h n))
    exact ((eventually_gt_atTop m).and k).exists
  obtain ⟨g, hg, key⟩ := CE.choose (o := o) (by orac [hq, a.comp]) ex
  let f := Nat.rec (motive := fun _ => ℕ) 0 (fun _ i => g i)
  exact ⟨f, by unfold f; orac [hg], strictMono_nat_of_lt_succ (fun k => (key (f k)).1),
    fun k => (key (f k)).2⟩

private theorem blocks {P : ℕ → Prop} {f : ℕ → ℕ} (inc : StrictMono f)
    (h : ∀ᶠ k in atTop, ∀ n, f k ≤ n → n ≤ f (k+1) → P n) : ∀ᶠ n in atTop, P n := by
  have hf := inc.monotone
  obtain ⟨m, key⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (f m)] with n hn
  obtain ⟨k, hk⟩ := (inc.tendsto_atTop.eventually (eventually_gt_atTop n)).exists
  have mk : m < k := not_le.mp (fun e => hk.not_ge ((hf e).trans hn))
  -- Span through k
  have claim i (hi : m ≤ i) : n ≤ f i → P n := by
    induction i, hi using Nat.le_induction with
    | base => exact fun h => key _ le_rfl _ hn (h.trans (hf (Nat.le_succ _)))
    | succ i hi ih =>
      intro he
      exact (le_total n (f i)).elim ih (fun h => key i hi n h he)
  exact claim k mk.le hk.le

private theorem telescope {u : ℕ → ℝ} (m : Monotone u) (l : Tendsto u atTop (𝓝 z)) :
    Summable (fun n => u (n+2) - u n) := by
  have step : Summable (fun n => u (n+1) - u n) := by
    refine ((hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr (m (Nat.le_succ n)))
      (z-u 0)).mpr ?_).summable
    simp_rw [Finset.sum_range_sub]
    exact l.sub tendsto_const_nhds
  exact (((summable_nat_add_iff 1).mpr step).add step).congr (fun _ => sub_add_sub_cancel ..)

private theorem gap_two (a : Approx o z p) {r : ℚ} (hr : 0 < (r : ℝ)) :
    ∀ᶠ k in atTop, p (k+2) - p k ≤ r * (z - p (k+2)) := by
  let w k := (p (k+2) - p k) / r
  have h k : 0 ≤ w k := div_nonneg
    (sub_nonneg.mpr (a.mono (Nat.le_add_right ..))) hr.le
  have avoid := a.random.avoids (p := fun k => p (k+2)) (q := fun k => p (k+2) + w k)
    (by orac [a.comp]) (by unfold w; orac [a.comp])
    (fun k => le_add_of_nonneg_right (h k))
    (by simpa [w] using (telescope a.mono a.lim).div_const (r : ℝ))
  filter_upwards [avoid] with k no
  rw [mul_comm, ← div_le_iff₀ hr, le_sub_iff_add_le']
  exact not_lt.mp (fun h => no ⟨a.lt _, h⟩)

theorem dominate (a : Approx o z p) (hq : RealComp o q)
    (hpq : ∀ n, p n ≤ q n) (hz : ∀ n, q n ≤ z) :
    (fun n => z - q n) ~[atTop] (fun n => z - p n) := by
  obtain ⟨f, hf, inc, past⟩ := a.leap hq (fun n => a.random.strict hq n (hz n))
  have b : Approx o z (fun k => p (f k)) :=
    ⟨a.random, a.comp.comp hf, a.mono.comp inc.monotone, a.lim.comp inc.tendsto_atTop⟩
  rw [IsEquivalent, isLittleO_iff]
  intro c hc
  obtain ⟨r, hr, hrc⟩ := exists_rat_btwn hc
  apply blocks inc
  filter_upwards [b.gap_two hr] with k hk n lo hi
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [sub_sub_sub_cancel_left, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hpq _)),
    abs_of_pos (sub_pos.mpr (a.lt _))]
  have late : q n ≤ p (f (k+2)) := (past (k+1) n hi).le
  calc
    _ ≤ p (f (k+2)) - p (f k) := sub_le_sub late (a.mono lo)
    _ ≤ r * (z - p (f (k+2))) := hk
    _ ≤ _ := mul_le_mul hrc.le (sub_le_sub_left ((hpq n).trans late) z)
      (sub_pos.mpr (a.lt _)).le hc.le

theorem shift (a : Approx o z p) {F : ℕ → ℕ} (hf : Comp o F) (h : ∀ n, n ≤ F n) :
    (fun n => z - p (F n)) ~[atTop] (fun n => z - p n) :=
  a.dominate (a.comp.comp hf) (fun n => a.mono (h n)) (fun _ => (a.lt _).le)

theorem ratio (a : Approx o z p) (b : Approx o z q) :
    (fun n => z - p n) ~[atTop] (fun n => z - q n) := by
  have h n : max (p n) (q n) ≤ z := max_le (a.lt n).le (b.lt n).le
  have c := a.comp.max b.comp
  exact (a.dominate c (fun _ => le_max_left ..) h).symm.trans
    (b.dominate c (fun _ => le_max_right ..) h)

theorem slower (a : Approx o z p) {e : ℕ → ℝ} (he : RealComp o e)
    (m : Antitone e) (l : Tendsto e atTop (𝓝 0)) :
    e =o[atTop] (fun n => z - p n) := by
  have b : Approx o z (fun n => p n - e n) :=
    ⟨a.random, a.comp.sub he, fun _ _ h => sub_le_sub (a.mono h) (m h),
      by simpa using a.lim.sub l⟩
  exact (b.ratio a).isLittleO.congr (fun _ => by simp) (fun _ => rfl)

theorem sqrt_lag (a : Approx o z p) :
    (fun n : ℕ => (√(n : ℝ))⁻¹) =o[atTop] (fun n => z - p n) := by
  let u (n : ℕ) := max 1 (n : ℝ)
  have pos n : 0 < √(u n) := Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_left ..))
  have mono : Antitone fun n => (√(u n))⁻¹ := fun i _ h =>
    inv_anti₀ (pos i) (Real.sqrt_le_sqrt (max_le_max le_rfl (Nat.cast_le.mpr h)))
  have hl : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right ..) tendsto_natCast_atTop_atTop
  have hu : RealComp o (fun n => √(u n)) := by unfold u; orac
  refine (a.slower (hu.inv (fun n => (pos n).ne')) mono
    (Real.tendsto_sqrt_atTop.comp hl).inv_tendsto_atTop).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [show u n = n from max_eq_right (by exact_mod_cast hn)]

end Approx

/-! ## The package -/

namespace ΩSetting

variable (s : ΩSetting o)

theorem charges : Nonempty (Charges o s.omega) := s.optimal.charges

theorem affine {c a : ℝ} (h : Rescale o c a) : Nonempty (Charges o (c + a * s.omega)) := by
  obtain ⟨C⟩ := s.charges
  exact C.affine h

theorem good : Approx o s.omega (fun n => (s.seq n : ℝ)) := by
  obtain ⟨C⟩ := s.charges
  exact ⟨C.pass.random, .ratCast s.comp, fun _ _ h => Rat.cast_le.mpr (s.mono h), s.lim⟩

theorem comparison {c a : ℝ} (ha : Rescale o c a) (p : ℕ → ℝ)
    (hp : RealComp o p) (hm : Monotone p)
    (hl : Tendsto p atTop (𝓝 (c + a * s.omega))) :
    (fun n => c + a * s.omega - p n) ~[atTop] (fun n => a * s.err n) := by
  obtain ⟨C⟩ := s.affine ha
  have hp' : Approx o (c + a * s.omega) p := ⟨C.pass.random, hp, hm, hl⟩
  have hq : Approx o (c + a * s.omega) (fun n => c + a * s.seq n) :=
    ⟨hp'.random, ha.seq s.comp, ha.seq_mono s.mono,
      tendsto_const_nhds.add (tendsto_const_nhds.mul s.good.lim)⟩
  simpa only [err, mul_sub, add_sub_add_left_eq_sub] using hp'.ratio hq

end ΩSetting

theorem randomTheory : RandomTheory where
  universal := PrefixMachine.universal_machine
  setting M h := by
    obtain ⟨C⟩ := h.charges
    exact ⟨⟨M, h, C.seq, C.comp, C.mono, C.lim⟩, rfl⟩
  omega_mem s := s.machine.kraft.2
  err_pos s n := sub_pos.mpr (s.good.lt n)
  no_rate s F h := s.good.random.impossible (s.good.comp.comp h) (fun _ => (s.good.lt _).le)
  err_slow s := s.good.sqrt_lag
  err_shift s _ hf := s.good.shift hf
  err_compare s := s.comparison
  left_limit hp hm hl := by
    obtain ⟨q, c, m, t, _⟩ := Charges.rationalize hp hm hl
    exact ⟨q, c, m, t⟩
  affine_left s _ _ h := by
    obtain ⟨C⟩ := s.affine h
    exact ⟨C.seq, C.comp, C.mono, C.lim⟩
  two_random s t _ _ _ _ ha hb := by
    obtain ⟨C⟩ := s.affine ha
    obtain ⟨D⟩ := t.affine hb
    exact two_charged C D

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Computation.Randomness.randomTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness
