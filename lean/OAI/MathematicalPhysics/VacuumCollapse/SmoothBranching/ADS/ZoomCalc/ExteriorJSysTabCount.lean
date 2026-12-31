module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysZed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Counting on tables

The `Tabular` types may be huge and externally infinite, but behave like
finite sets when using **liftable** functions and quantifying over **all**
the points. In particular:

* the integral with respect to `tabZ` is hyperfinite summation;
* enumeration and reindexing;
* kernels between tables behave like matrices;
* a leverage and rounding principle for systems with repeated detection.

Used for example for catalogs in the reflecting junction construction.

The elementary API uses the generic integration contracts. Further
results collected in a single contract `TableTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

section

open Ultra Function
open scoped FastAdd Tablet

/-! ## Matrices on tables

Convention: `A → B → K`, row index `A`, column index `B`. Always use
joint liftability: `Lifts (uncurry M)`.
-/

namespace TabOp

section
variable [Zoom] {A B C R S : Type}

@[expose] def tm (M : A → B → K) : B → A → K := fun j i => M i j

open Classical in
@[expose] def eye (A : Type) : A → A → K :=
  fun i j => if i = j then 1 else 0

/-- Dot product. -/
@[expose] def dot [Reps B S] [Tabular B] (x y : B → K) : K :=
  ∫ᶻ i, x i * y i ∂tabZ B

@[expose] def mv [Reps B S] [Tabular B] (M : A → B → K) (x : B → K) : A → K :=
  fun i => dot (M i) x

@[expose] def mm [Reps B S] [Tabular B] (M : A → B → K) (N : B → C → K) :
    A → C → K :=
  fun i k => dot (M i) (tm N k)

@[expose] def trace [Reps B S] [Tabular B] (M : B → B → K) : K :=
  ∫ᶻ i, M i i ∂tabZ B

@[expose] def Blocks {I : Type} (a : A → I) (b : B → I) (M : A → B → K) : Prop :=
  ∀ i j, a i ≠ b j → M i j = 0

/-- A block-diagonal family of tests `V`, measured by probing with vectors
`u` from `unit`. Rows can be redundant: they live on a prescribed
orthogonal projection `G` (use `eye A` for full detection). Block structure
can also be trivial.

For every **nonzero** liftable `u` with `Gu=u` supported in a single block,
some nonzero scaling is in `unit`. Detection and bounds are tested just on
the `unit` vectors. No liftability of the `unit` predicate or choice
of scaling needed.
-/
structure Detects [Reps A R] [Tabular A] [Reps B S] [Tabular B] {I : Type}
    (a : A → I) (b : B → I) (G : A → A → K) (V : A → B → K)
    (unit : (A → K) → Prop) (r : ℝ) : Prop where
  cuts (i : I) : Lifts (fun x => a x = i)
  lifts_G : Lifts (uncurry G)
  symm : tm G = G
  idem : mm G G = G
  blocks_G : Blocks a a G
  lifts_V : Lifts (uncurry V)
  range_V : mm G V = V
  blocks_V : Blocks a b V
  pos : 0 < r
  scale (i : I) (u : A → K) :
    Lifts u → mv G u = u → (∀ x, a x ≠ i → u x = 0) → u ≠ 0 →
    ∃ c : K, c ≠ 0 ∧ unit (c • u)
  upper (u : A → K) :
    Lifts u → mv G u = u → unit u → ∀ j, Price (-0.001*r) (mv (tm V) u j)
  lower (u : A → K) :
    Lifts u → mv G u = u → unit u →
    Low (-0.99*r) (dot (mv (tm V) u) (mv (tm V) u))

@[expose] def signVec (s : B → Bool) : B → K :=
  fun j => if s j then 1 else -1

end
end TabOp

local macro "∀tab " A:ident R:ident ", " t:term : term =>
  `(∀ {$A $R : Type} [Reps $A $R] [Tabular $A], $t)

open TabOp in
class TableTheory : Prop where
  /-- A square matrix injective on liftable vectors has an inverse. -/
  square_inv :
    ∀ [Zoom], ∀tab A R, ∀ {M : A → A → K},
      Lifts (uncurry M) → (∀ u, Lifts u → mv M u = 0 → u = 0) →
      ∃ N, Lifts (uncurry N) ∧ mm M N = eye A ∧ mm N M = eye A
  /-- A lower bound from a witness at each replication index. -/
  replica :
    ∀ [Zoom], ∀tab B S, ∀tab T U, ∀ {f : B → K} {ρ : B → T} {p q : ℝ},
      Lifts f → Lifts ρ → Low q (tabCard T) →
      (∀ t, ∃ j, ρ j = t ∧ Low p (f j)) →
      Low (2*p + q) (dot f f)
  /-- A liftable pseudoinverse with a gain. -/
  decoder :
    ∀ [Zoom], ∀tab A R, ∀tab B S, ∀ {I : Type} {a : A → I} {b : B → I}
      {G : A → A → K} {V : A → B → K} {unit : (A → K) → Prop} {r : ℝ},
      Detects a b G V unit r →
      ∃ W, Lifts (uncurry W) ∧ Blocks b a W ∧
        mm V W = G ∧ mm W G = W ∧ tm (mm W V) = mm W V ∧
        ∀ s (y : A → K), Lifts y →
          (∀ u, Lifts u → mv G u = u → unit u → Price s (dot u y)) →
          ∀ j, Price (s + 0.98*r) (mv W y j)
  /-- Decode `y` on the range of `G` and round to signs. -/
  sign_round :
    ∀ [Zoom], ∀tab A R, ∀tab B S, ∀ {I : Type} {a : A → I} {b : B → I}
      {G : A → A → K} {V : A → B → K} {unit : (A → K) → Prop} {r : ℝ},
      Detects a b G V unit r →
      Price (-0.001*r) (tabCard A) → Price (-1.09*r) (tabCard B) →
      ∀ {y : A → K}, Lifts y →
      (∀ u, Lifts u → mv G u = u → unit u → Price (-0.9*r) (dot u y)) →
      ∃ s, Lifts s ∧ ∀ u, Lifts u → mv G u = u → unit u →
        Price (-0.55*r) (dot u (y - mv V (signVec s)))

/-! ## Hyperfinite summation -/

variable {A R B S X T : Type}

theorem tableRule_mass (t : Finset R) : (tableRule t).mass = t.card := by
  simp [tableRule, Rule.mass]

theorem tableRule_set (t : Finset R) : (tableRule t).set = ↑t :=
  Set.image_id _

theorem tableRule_eval [AddCommMonoid T] [Module ℝ T] (t : Finset R) (g : R → T) :
    (tableRule t).eval g = ∑ i ∈ t, g i := by
  simp only [Rule.eval, tableRule, id_eq, one_smul]

variable [Zoom] [Reps A R] [Reps B S]

theorem Tabulates.valid {t : Hy (Finset R)} (h : Tabulates A t) :
    Rule.Valid (Set.univ : Set A) (tableRule t) where
  signed := .of_forall (Or.inl fun _ _ => zero_le_one)
  nodes hx := by
    simp only [tableRule_set, Finset.mem_coe] at hx
    obtain ⟨a, ha⟩ := h.sound hx
    exact ⟨a, Set.mem_univ _, ha⟩
  mass := by simp only [tableRule_mass]; exact h.moderate

variable [GenericTheory] [Tabular A]
variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

instance instFiniteTabZ : (tabZ A).Finite :=
  (tabulates A).valid.finite compactZ_tabular

theorem samples_tabZ : Samples (tabZ A) (tableRule (tableZ A)) :=
  (tabulates A).valid.samples

theorem Tabulates.samples {t : Hy (Finset R)} (h : Tabulates A t) :
    Samples (tabZ A) (tableRule t) where
  valid := h.valid
  reads_k hf := (samples_tabZ.reads_k hf).congr
    (((tabulates A).ev_eq h).mono fun e => by rw [e])

@[simp] theorem tabZ_mass : (tabZ A).mass = tabCard A := by
  have h := (samples_tabZ (A := A)).mass
  simp only [tableRule_mass] at h
  exact h.uniq (reads_tabCard A)

theorem tabZ_mass_nonneg : 0 ≤ (tabZ A).mass :=
  (tabZ_mass (A := A)).symm ▸ tabCard_nonneg

instance instPosTabZ : (tabZ A).Pos :=
  pos_of_mass_nonneg tabZ_mass_nonneg

section

variable [Reps X T] [AddCommGroup T] [Module ℝ T] [RepsCart X T]
variable {f : A → X} {g : Hy (R → T)}

theorem Tabulates.reads {t : Hy (Finset R)} (h : Tabulates A t) (hf : Models f g) :
    Reads (integralZ (tabZ A) f) (∑ i ∈ t, g i) := by
  simpa only [tableRule_eval] using h.samples.reads hf

theorem ModelsOn.reads_tabInt (hf : Models f g) :
    Reads (integralZ (tabZ A) f) (∑ i ∈ tableZ A, g i) :=
  (tabulates A).reads hf

variable {p : B → A → X} {U : Set B}

theorem ModelsOn.tabIntOn {q : Hy (S × R → T)}
    (hp : ModelsOn (uncurry p) q (U ×ˢ Set.univ)) :
    ModelsOn (fun b => ∫ᶻ i, p b i ∂tabZ A)
      (fun y => ∑ i ∈ tableZ A, q (y, i)) U :=
  fun _ hb _ hy => reads_tabInt (g := fun i => q (_,i))
    (fun _ hi _ hx => hp ⟨hb,hi⟩ (hy.pair hx))

theorem LiftsOn.tabIntOn (hp : LiftsOn (uncurry p) (U ×ˢ Set.univ)) :
    LiftsOn (fun b => ∫ᶻ i, p b i ∂tabZ A) U := hp.integralZ_finite

theorem ModelsOn.tabInt {q : Hy (S × R → T)} (hp : Models (uncurry p) q) :
    Models (fun b => ∫ᶻ i, p b i ∂tabZ A) (fun y => ∑ i ∈ tableZ A, q (y, i)) :=
  (hp.restrict _).tabIntOn

theorem LiftsOn.tabInt (hp : Lifts (uncurry p)) :
    Lifts (fun b => ∫ᶻ i, p b i ∂tabZ A) := (hp.restrict _).tabIntOn

end

/-! ## Elementary evaluations

Finite support does not require liftability.
-/

omit [GenericTheory] in
theorem tabInt_congr {f g : A → X} (h : ∀ i, f i = g i) :
    integralZ (tabZ A) f = integralZ (tabZ A) g :=
  congrArg _ (funext h)

omit [GenericTheory] in
theorem tabInt_zero {f : A → X} (h : ∀ i, f i = 0) :
    integralZ (tabZ A) f = 0 :=
  (tabInt_congr h).trans (integralZ_zero _)

theorem tabInt_const (x : X) : ∫ᶻ _ : A, x ∂tabZ A = tabCard A • x := by
  rw [integralZ_const, tabZ_mass]

theorem tabInt_one : ∫ᶻ _ : A, (1:K) ∂tabZ A = tabCard A := tabZ_mass

theorem tabInt_delta [DecidableEq A] (i : A) :
    ∫ᶻ j, (if j = i then (1:K) else 0) ∂tabZ A = 1 := by
  classical
  have hm : Models (fun j => if j = i then (1:K) else 0)
      (fun j => if j = rep i then (1:ℝ) else 0) := by
    intro j _ y hy
    dsimp only
    split_ifs with h
    · exact Reads.one.congr (((hy.eq_iff (.rep i)).mp h).mono fun h => (ite_eq_left h).symm)
    · exact Reads.zero.congr ((ev_not.mpr ((hy.eq_iff (.rep i)).not.mp h)).mono
        fun h => (ite_eq_right h).symm)
  exact hm.reads_tabInt.eq Reads.one
    ((Reads.rep i).mem_tableZ.mono fun h => by rw [Finset.sum_ite_eq', ite_eq_left h])

theorem tabInt_single {f : A → X} (i : A) (h : ∀ j, j ≠ i → f j = 0) :
    integralZ (tabZ A) f = f i := by
  classical
  calc
    _ = ∫ᶻ j, (if j = i then (1:K) else 0) • f i ∂tabZ A := by
      refine tabInt_congr fun j => ?_
      split
      · next he => rw [one_smul, he]
      · next hne => rw [zero_smul, h j hne]
    _ = _ := by rw [integralZ_smul_const, tabInt_delta, one_smul]

theorem tabInt_ite_eq [DecidableEq A] (i : A) (f : A → X) :
    ∫ᶻ j, (if i = j then f j else 0) ∂tabZ A = f i :=
  (tabInt_single i fun _ h => ite_eq_right (Ne.symm h)).trans (ite_eq_left rfl)

theorem tabInt_ite_eq' [DecidableEq A] (i : A) (f : A → X) :
    ∫ᶻ j, (if j = i then f j else 0) ∂tabZ A = f i :=
  (tabInt_single i fun _ h => ite_eq_right h).trans (ite_eq_left rfl)

theorem tabInt_finset {f : A → X} (s : Finset A) (h : ∀ i, i ∉ s → f i = 0) :
    integralZ (tabZ A) f = ∑ i ∈ s, f i := by
  classical
  let g (i j) := if j = i then f j else 0
  have he : f = fun j => ∑ i ∈ s, g i j := by
    funext j
    simp only [g, Finset.sum_ite_eq]
    exact (ite_eq_left_iff.mpr (fun hj => (h _ hj).symm)).symm
  conv_lhs => rw [he, integralZ_sum]
  exact Finset.sum_congr rfl (fun _ _ => tabInt_ite_eq' _ _)

theorem tabInt_word (w : A →₀ ℤ) (f : A → X) :
    (∫ᶻ i, (w i : K) • f i ∂tabZ A) = w.sum (fun i n => n • f i) := by
  simp only [Int.cast_smul_eq_zsmul]
  exact tabInt_finset w.support fun i hi => by
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]

theorem tabInt_fintype [Fintype A] (f : A → X) :
    integralZ (tabZ A) f = ∑ i, f i :=
  tabInt_finset _ (fun _ h => (h (Finset.mem_univ _)).elim)

theorem tabInt_bool (f : Bool → X) :
    integralZ (tabZ Bool) f = f true + f false := by
  rw [tabInt_fintype, Fintype.sum_bool]

/-! ## Positivity and estimates -/

theorem tabInt_nonneg {f : A → K} (hf : Lifts f) (h : ∀ i, 0 ≤ f i) :
    0 ≤ integralZ (tabZ A) f :=
  integralZ_nonneg (hf.integrableZ _) fun i _ => h i

theorem tabInt_mono {f g : A → K} (hf : Lifts f) (hg : Lifts g)
    (h : ∀ i, f i ≤ g i) :
    integralZ (tabZ A) f ≤ integralZ (tabZ A) g :=
  integralZ_mono (hf.integrableZ _) (hg.integrableZ _) fun i _ => h i

theorem le_tabInt {f : A → K} (hf : Lifts f) (h : ∀ i, 0 ≤ f i) (i : A) :
    f i ≤ integralZ (tabZ A) f := by
  classical
  rw [← tabInt_ite_eq' i f]
  refine tabInt_mono ((LiftsOn.id.eq (.const i)).if_then_else hf (.const 0)) hf ?_
  intro j; split
  · exact le_rfl
  · exact h j

theorem tabInt_zero_iff {f : A → K} (hf : Lifts f) (h : ∀ i, 0 ≤ f i) :
    integralZ (tabZ A) f = 0 ↔ ∀ i, f i = 0 :=
  ⟨fun e i => le_antisymm ((le_tabInt hf h i).trans_eq e) (h i), tabInt_zero⟩

theorem tabInt_sq_zero_iff {f : A → K} (hf : Lifts f) :
    ∫ᶻ i, f i ^ 2 ∂tabZ A = 0 ↔ ∀ i, f i = 0 := by
  rw [tabInt_zero_iff (hf.pow _) (fun _ => sq_nonneg _)]
  simp only [sq_eq_zero_iff]

theorem tabInt_le {f : A → K} {c : K} (hf : Lifts f) (h : ∀ i, f i ≤ c) :
    integralZ (tabZ A) f ≤ tabCard A * c :=
  (tabInt_mono hf (.const c) h).trans_eq (tabInt_const c)

theorem tabInt_ge {f : A → K} {c : K} (hf : Lifts f) (h : ∀ i, c ≤ f i) :
    tabCard A * c ≤ integralZ (tabZ A) f :=
  (tabInt_const c).ge.trans (tabInt_mono (.const c) hf h)

omit [GenericTheory] in
theorem one_le_tabCard [Nonempty A] : 1 ≤ tabCard A :=
  (show tabCard (Fin 1) = 1 by rw [tabCard_fin, Nat.cast_one]).ge.trans
    (tabCard_le_of_inj (.const Classical.ofNonempty) (fun _ _ _ => Subsingleton.elim ..))

omit [GenericTheory] in
theorem tabCard_pos [Nonempty A] : 0 < tabCard A :=
  zero_lt_one.trans_le one_le_tabCard

theorem abs_tabInt_le {f : A → K} {c : K} (hf : Lifts f) (h : ∀ i, |f i| ≤ c) :
    |integralZ (tabZ A) f| ≤ tabCard A * c :=
  (abs_integralZ_le_integralZ_abs (hf.integrableZ _)).trans (tabInt_le hf.abs h)

variable [Reps X T] [AddCommGroup T] [Module ℝ T] [RepsCart X T]

theorem price_tabInt {f : A → X} {p q : ℝ} (hc : Price p (tabCard A)) (hf : Lifts f)
    (h : ∀ i, Price q (f i)) :
    Price (p + q) (integralZ (tabZ A) f) :=
  price_integralZ_finite ((tabZ_mass (A := A)).symm ▸ hc) hf fun i _ => h i

theorem high_tabInt {f : A → X} {p q : ℝ} (hc : Price p (tabCard A)) (hf : Lifts f)
    (h : ∀ i, High q (f i)) :
    High (p + q) (integralZ (tabZ A) f) :=
  high_integralZ_finite ((tabZ_mass (A := A)).symm ▸ hc) hf fun i _ => h i

omit [GenericTheory] in
theorem tabCard_ne_zero_iff : tabCard A ≠ 0 ↔ Nonempty A := by
  rcases isEmpty_or_nonempty A with h|h
  · let : Fintype A := Fintype.ofIsEmpty
    simp only [tabCard_fintype, Fintype.card_eq_zero, Nat.cast_zero,
      not_nonempty_iff.mpr h, ne_eq, not_true_eq_false]
  · exact iff_of_true tabCard_pos.ne' h

theorem low_tabInt {f : A → K} {p q : ℝ} (hc : Low p (tabCard A)) (hf : Lifts f)
    (h : ∀ i, 0 ≤ f i) (hl : ∀ i, Low q (f i)) :
    Low (p + q) (integralZ (tabZ A) f) := by
  have := tabCard_ne_zero_iff.mp hc.ne_zero
  obtain ⟨i, _, hi⟩ := compactZ_tabular.exists_isMinOn Set.univ_nonempty hf
  apply (hc.mul (hl i)).of_abs_le
  rw [abs_of_nonneg (mul_nonneg tabCard_nonneg (h i))]
  exact (tabInt_ge hf (fun _ => hi (Set.mem_univ _))).trans (le_abs_self _)

/-! ## Reindexing -/

section
variable [Tabular B]

theorem tabInt_swap {p : A → B → X} (hp : Lifts (uncurry p)) :
    (∫ᶻ i, (∫ᶻ j, p i j ∂tabZ B) ∂tabZ A) =
      ∫ᶻ j, (∫ᶻ i, p i j ∂tabZ A) ∂tabZ B :=
  integralZ_swap_finite (hp.restrict _)

section
variable {f : A → X} {g : B → X} {e : A → B}

private theorem tabInt_rel_aux
    {p : A → Prop} [DecidablePred p] {x : X}
    (uniq : ∀ i j, p i → p j → i = j) (val : ∀ i, p i → f i = x)
    (off : (¬∃ i, p i) → x = 0) :
    (∫ᶻ i, (if p i then f i else 0) ∂tabZ A) = x := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    rw [tabInt_single i (fun j h => ite_eq_right fun hj => h (uniq j i hj hi)), ite_eq_left hi, val i hi]
  · rw [off h]
    exact tabInt_zero fun i => ite_eq_right (fun hi => h ⟨i, hi⟩)

/-- Reindex along a liftable partial bijection `p`, with both sides vanishing
outside the correspondence. Only `f` has to be liftable. -/
theorem tabInt_rel {p : A → B → Prop} (hp : Lifts (uncurry p)) (hf : Lifts f)
    (ua : ∀ i i' j, p i j → p i' j → i = i')
    (ub : ∀ i j j', p i j → p i j' → j = j')
    (h : ∀ i j, p i j → f i = g j)
    (off_a : ∀ i, (¬∃ j, p i j) → f i = 0) (off_b : ∀ j, (¬∃ i, p i j) → g j = 0) :
    integralZ (tabZ A) f = integralZ (tabZ B) g := by
  classical
  let w i j := if p i j then f i else 0
  have hw : Lifts (uncurry w) := hp.if_then_else (LiftsOn.id.fst.post hf) (.const _)
  refine (tabInt_congr ?_).trans ((tabInt_swap hw).trans (tabInt_congr ?_))
  · exact fun i => (tabInt_rel_aux (ub i) (fun _ _ => rfl) (off_a i)).symm
  · exact fun j => tabInt_rel_aux (fun i i' => ua i i' j) (fun i => h i j) (off_b j)

theorem tabInt_inj (he : Lifts e) (hi : Injective e) (hf : Lifts f)
    (h : ∀ i, f i = g (e i)) (off : ∀ j, j ∉ Set.range e → g j = 0) :
    integralZ (tabZ A) f = integralZ (tabZ B) g :=
  tabInt_rel (p := fun i j => e i = j) ((LiftsOn.id.fst.post he).eq LiftsOn.id.snd) hf
    (fun _ _ _ u v => hi (u.trans v.symm))
    (fun _ _ _ u v => u.symm.trans v)
    (by rintro i _ rfl; exact h i) (fun _ n => (n ⟨_, rfl⟩).elim) off

theorem tabInt_bij (he : Lifts e) (hb : Bijective e) (hf : Lifts f)
    (h : ∀ i, f i = g (e i)) :
    integralZ (tabZ A) f = integralZ (tabZ B) g :=
  tabInt_inj he hb.1 hf h fun j hj => (hj (hb.2 j)).elim

theorem tabInt_comp (he : Lifts e) (hb : Bijective e) (hg : Lifts g) :
    ∫ᶻ i, g (e i) ∂tabZ A = integralZ (tabZ B) g :=
  tabInt_bij he hb (he.post hg) fun _ => rfl

theorem tabInt_fiberwise [DecidableEq B] (he : Lifts e) (hf : Lifts f) :
    (∫ᶻ j, (∫ᶻ i, (if e i = j then f i else 0) ∂tabZ A) ∂tabZ B) =
      integralZ (tabZ A) f := by
  rw [tabInt_swap]
  · exact tabInt_congr fun i => tabInt_ite_eq _ _
  · exact ((LiftsOn.id.snd.post he).eq LiftsOn.id.fst).if_then_else
      (LiftsOn.id.snd.post hf) (.const _)

variable {p : A → Prop} [Tabular (Subtype p)]

theorem tabInt_subtype_dite [DecidablePred p] {f : Subtype p → X} (hf : Lifts f) :
    integralZ (tabZ (Subtype p)) f =
      ∫ᶻ i, (if h : p i then f ⟨i, h⟩ else 0) ∂tabZ A :=
  tabInt_inj LiftsOn.id.val Subtype.val_injective hf
    (fun i => by rw [dite_eq_left i.prop]) fun i hi => dite_eq_right (fun h => hi ⟨⟨i,h⟩,rfl⟩)

theorem tabInt_subtype_ite [DecidablePred p] (hf : Lifts f) :
    ∫ᶻ i, f i ∂tabZ (Subtype p) =
      ∫ᶻ i, (if p i then f i else 0) ∂tabZ A :=
  tabInt_inj LiftsOn.id.val Subtype.val_injective (LiftsOn.id.val.post hf)
    (fun i => (ite_eq_left i.prop).symm) fun i hi => ite_eq_right (fun h => hi ⟨⟨i,h⟩,rfl⟩)

end

/-! ## Product, sum, and tuples -/

theorem tabInt_prod {f : A × B → X} (hf : Lifts f) :
    integralZ (tabZ (A × B)) f =
      ∫ᶻ i, (∫ᶻ j, f (i,j) ∂tabZ B) ∂tabZ A :=
  let ⟨_, h⟩ := hf
  (((tabulates A).prod (tabulates B)).reads h).eq
    ((h.tabInt (p := fun i j => f (i,j))).reads_tabInt)
    (.of_forall (Finset.sum_product ..))

theorem tabInt_prod' {p : A → B → X} (hp : Lifts (uncurry p)) :
    integralZ (tabZ (A × B)) (uncurry p) =
      ∫ᶻ i, (∫ᶻ j, p i j ∂tabZ B) ∂tabZ A :=
  tabInt_prod hp

theorem tabInt_sum {f : A ⊕ B → X} (hf : Lifts f) :
    integralZ (tabZ (A ⊕ B)) f =
      (∫ᶻ i, f (.inl i) ∂tabZ A) + ∫ᶻ j, f (.inr j) ∂tabZ B :=
  let ⟨g, h⟩ := hf
  have l : Models (fun i => f (.inl i)) (fun x => g (.inl x)) :=
    fun _ _ _ hx => h.reads_univ hx.inl
  have r : Models (fun j => f (.inr j)) (fun y => g (.inr y)) :=
    fun _ _ _ hy => h.reads_univ hy.inr
  (((tabulates A).sum (tabulates B)).reads h).eq (l.reads_tabInt.add r.reads_tabInt)
    (.of_forall (Finset.sum_disjSum ..))

theorem tabInt_option {f : Option A → X} (hf : Lifts f) :
    integralZ (tabZ (Option A)) f =
      f none + ∫ᶻ i, f (some i) ∂tabZ A := by
  have hl : Lifts (optSum A).symm :=
    lifts_sum_elim LiftsOn.id.opt_some (.const none)
  rw [← tabInt_comp hl (optSum A).symm.bijective hf, tabInt_sum (hl.post hf), add_comm]
  congr 1
  exact tabInt_single () fun _ h => (h (Subsingleton.elim ..)).elim

section

variable {ι : Type} {D E : ι → Type} [∀ i, Reps (D i) (E i)]

omit [Zoom] [GenericTheory] in
theorem lifts_piSplitAt [DecidableEq ι] (i : ι) :
    Lifts (Equiv.piSplitAt i D) :=
  (LiftsOn.id.apply i).pair (.pi fun j => LiftsOn.id.apply j.val)

omit [Zoom] [GenericTheory] in
theorem lifts_piSplitAt_symm [DecidableEq ι] (i : ι) :
    Lifts (Equiv.piSplitAt i D).symm := by
  refine .pi fun j => ?_
  by_cases h : j = i
  · subst j
    simpa only [Equiv.piSplitAt, Equiv.coe_fn_symm_mk, dite_true] using LiftsOn.id.fst
  · simp only [Equiv.piSplitAt, Equiv.coe_fn_symm_mk, dite_eq_right h]
    exact LiftsOn.id.snd.apply (⟨j,h⟩ : {j // j ≠ i})

variable [∀ i, Tabular (D i)]

omit [GenericTheory] in
theorem tabCard_pi [Fintype ι] : tabCard (∀ i, D i) = ∏ i, tabCard (D i) := by
  classical
  have hp (s : Finset ι) : Reads (∏ i ∈ s, tabCard (D i)) (∏ i ∈ s, ↑(tableZ (D i)).card) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact .one
    | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (reads_tabCard (D i)).mul ih
  exact (Tabulates.pi (t := fun i => tableZ (D i)) (fun i => tabulates (D i))).reads_tabCard.eq
    (hp _) (.of_forall (by intro; rw [Fintype.card_piFinset, Nat.cast_prod]))

variable [Finite ι] [DecidableEq ι] {f : (∀ i, D i) → X}

theorem tabInt_pi_split_outer (hf : Lifts f) (i : ι) :
    integralZ (tabZ (∀ i, D i)) f =
      ∫ᶻ a, (∫ᶻ b, f ((Equiv.piSplitAt i D).symm (a,b))
        ∂tabZ (∀ j : {j // j ≠ i}, D j)) ∂tabZ (D i) :=
  (tabInt_comp (lifts_piSplitAt_symm i) (Equiv.piSplitAt i D).symm.bijective hf).symm.trans
    (tabInt_prod ((lifts_piSplitAt_symm i).post hf))

theorem tabInt_pi_split (hf : Lifts f) (i : ι) :
    integralZ (tabZ (∀ i, D i)) f =
      ∫ᶻ b, (∫ᶻ a, f ((Equiv.piSplitAt i D).symm (a,b))
        ∂tabZ (D i)) ∂tabZ (∀ j : {j // j ≠ i}, D j) :=
  (tabInt_pi_split_outer hf i).trans (tabInt_swap ((lifts_piSplitAt_symm i).post hf))

end

end

/-! ## Grid boxes -/

open Ext.J

omit [GenericTheory] in
private theorem zed_id {x : K} (h : IntK x) : x.floor = x :=
  le_antisymm x.floor_le (h.le_floor_iff.mpr le_rfl)

omit [GenericTheory] in
theorem LiftsOn.zedFloor_of_int {f : B → K} {U : Set B} (hf : LiftsOn f U)
    (hi : ∀ i ∈ U, IntK (f i)) : LiftsOn (fun i => Zed.floor (f i)) U :=
  Zed.lifts_val_iff.mp (hf.congr fun i hu => (zed_id (hi i hu)).symm)

omit [GenericTheory] in
theorem LiftsOn.eq_cartInt {f g : B → X} {U : Set B}
    (hf : LiftsOn f U) (hg : LiftsOn g U)
    (fi : ∀ i ∈ U, CartInt (f i)) (gi : ∀ i ∈ U, CartInt (g i)) :
    LiftsOn (fun i => f i = g i) U := by
  let k (x : X) (j) := Zed.floor (Cart.coord x j)
  have aux {f : B → X} (hf : LiftsOn f U) (fi : ∀ i ∈ U, CartInt (f i)) :
      LiftsOn (fun i => k (f i)) U :=
    .pi fun j => (hf.coord.apply j).zedFloor_of_int fun i h => fi i h j
  refine ((aux hf fi).eq (aux hg gi)).congr fun i h => propext ⟨fun e => ?_, congrArg k⟩
  refine Cart.coord.injective (funext fun j => ?_)
  rw [← zed_id (fi i h j), ← zed_id (gi i h j)]
  exact congrArg Zed.val (congrFun e j)

section
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [IntegrationTheory]

theorem tabInt_gridBox_inj {e : A → B} {a b : B} {f : A → X} {g : B → X}
    (he : Lifts e) (hi : Injective e) (mem : ∀ i, e i ∈ (gridBoxZ a b).set)
    (hf : Lifts f) (h : ∀ i, f i = g (e i))
    (off : ∀ j ∈ (gridBoxZ a b).set, j ∉ Set.range e → g j = 0) :
    integralZ (tabZ A) f = integralZ (gridBoxZ a b) g := by
  classical
  let p (i j) := if e i = j then f i else 0
  have hp : LiftsOn (uncurry p) ((tabZ A).set ×ˢ (gridBoxZ a b).set) :=
    ((LiftsOn.id.fst.post he).eq_cartInt LiftsOn.id.snd
      (fun _ _ => (mem _).1) (fun _ hj => hj.2.1)).if_then_else (LiftsOn.id.fst.post hf) (.const _)
  refine (tabInt_congr ?_).trans ((integralZ_swap_finite hp).trans (integralZ_congr ?_))
  · intro i
    rw [gridBoxZ_eq_single (mem i) (fun _ _ hn => ite_eq_right (Ne.symm hn))]
    exact (ite_eq_left rfl).symm
  · exact fun j hj => tabInt_rel_aux
      (fun _ _ u v => hi (u.trans v.symm)) (by rintro i rfl; exact h i) (off j hj)

theorem tabInt_gridBox {e : A → B} {a b : B} {g : B → X}
    (he : Lifts e) (hi : Injective e) (hr : Set.range e = (gridBoxZ a b).set)
    (hg : LiftsOn g (gridBoxZ a b).set) :
    (∫ᶻ i, g (e i) ∂tabZ A) = integralZ (gridBoxZ a b) g :=
  have mem : ∀ i, e i ∈ (gridBoxZ a b).set := hr ▸ fun i => ⟨i, rfl⟩
  tabInt_gridBox_inj he hi mem (hg.comp he fun i _ => mem i) (fun _ => rfl)
    fun _ hj hn => (hn (hr.symm ▸ hj)).elim

end

omit [GenericTheory] in
theorem range_val_zed_set (b : Zed) :
    Set.range (fun i : b.set => i.val.val) = (gridBoxZ (-b.val) b.val).set := by
  ext x
  rw [mem_gridBoxZ_set_k, ← abs_le]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val.int, Zed.val_abs i.val ▸ (show (|i.val|).val ≤ b.val from i.prop)⟩
  · rintro ⟨hi,hx⟩
    exact ⟨⟨⟨x, hi⟩, Zed.val_le.mp ((Zed.val_abs _).le.trans hx)⟩, rfl⟩

theorem tabInt_zed_set [IntegrationTheory] (b : Zed) {g : K → X}
    (hg : LiftsOn g (gridBoxZ (-b.val) b.val).set) :
    (∫ᶻ i, g i.val.val ∂tabZ b.set) = integralZ (gridBoxZ (-b.val) b.val) g :=
  tabInt_gridBox (Zed.lifts_val_iff.mpr LiftsOn.id.val)
    (Zed.val_injective.comp Subtype.val_injective) (range_val_zed_set b) hg

/-! ## A weighted price estimate -/

theorem price_tabInt_smul {f : A → K} {g : A → X} {p q : ℝ}
    (hf : Lifts f) (hg : Lifts g)
    (hp : Price p (∫ᶻ i, |f i| ∂tabZ A)) (hq : ∀ i, Price q (g i)) :
    Price (p + q) (∫ᶻ i, f i • g i ∂tabZ A) := by
  rcases isEmpty_or_nonempty A with h|h
  · rw [tabInt_zero (fun i => isEmptyElim i)]
    exact .zero
  obtain ⟨i, _, hi⟩ := compactZ_tabular.exists_isMaxOn Set.univ_nonempty (hg.post Cart.lifts_size)
  apply Cart.price_size.mp
  apply (hp.mul (Cart.price_size.mpr (hq i))).of_le (Cart.size_nonneg _)
  apply (size_integralZ_le_integralZ_size (Lifts.integrableZ (hf.smul hg) _)).trans
  rw [← integralZ_mul_const]
  refine tabInt_mono ((hf.smul hg).post Cart.lifts_size) (hf.abs.mul (.const _)) fun j => ?_
  rw [Cart.size_smul]
  exact mul_le_mul_of_nonneg_left (hi (Set.mem_univ _)) (abs_nonneg _)

/-! ## Enumeration

A rank ordered by any liftable scalar score; ties need not be respected.
Sort the raw scores. Since ranks are integer-valued their order descends
faithfully. Since the comparison of scores asserted is weak, it survives
too.
-/

section
omit [GenericTheory]

omit [Zoom] in
private theorem score_order (g : R → ℝ) :
    ∃ _ : LinearOrder R, Monotone g :=
  letI := IsWellOrder.linearOrder (α := R) WellOrderingRel
  ⟨LinearOrder.lift' (fun x => toLex (g x, x))
    (fun _ _ e => congrArg (fun x => (ofLex x).2) e),
    fun a b => Prod.Lex.monotone_fst (toLex (g a, a)) (toLex (g b, b))⟩

omit [Zoom] in
private theorem score_rank (t : Finset R) (g : R → ℝ) :
    ∃ r : R → ℤ, Set.BijOn r t (Set.Ico 0 t.card) ∧
      ∀ x ∈ t, ∀ y ∈ t, r x ≤ r y → g x ≤ g y := by
  obtain ⟨o,h⟩ := score_order g
  let e := (t.orderIsoOfFin rfl).symm
  refine ⟨fun x => if hx : x ∈ t then (e ⟨x, hx⟩).val else 0, ⟨?_,?_,?_⟩, ?_⟩
  · intro x hx
    change x ∈ t at hx
    dsimp only
    rw [dite_eq_left hx]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (e _).isLt⟩
  · intro x hx y hy
    simp only [Finset.mem_coe] at hx hy
    dsimp only
    rw [dite_eq_left hx, dite_eq_left hy]
    exact fun h => congrArg Subtype.val (e.injective (Fin.ext (Int.ofNat_inj.mp h)))
  · rintro n ⟨hn,hlt⟩
    obtain ⟨x,hx⟩ := e.surjective (⟨n.toNat, by omega⟩ : Fin t.card)
    refine ⟨x,x.prop,?_⟩
    dsimp only
    rw [dite_eq_left x.prop, hx]
    exact Int.toNat_of_nonneg hn
  · intro x hx y hy
    dsimp only
    rw [dite_eq_left hx, dite_eq_left hy]
    exact fun hxy => h (e.le_iff_le.mp (Int.ofNat_le.mp hxy))

/-- A model on a discrete type induces a function if it represents at
each point. -/
theorem models_of_tabular (g : Hy (R → S))
    (h : ∀ x : Hy R, Ev (x ∈ tableZ A) → ∃ b : B, Reads b (g x)) :
    ∃ f : A → B, Models f g := by
  choose f hf using fun a => h _ (Reads.rep a).mem_tableZ
  exact ⟨f, fun _ _ _ hx => (hf _).congr
    (((Reads.rep _).ev_eq hx).mono fun e => congrArg _ e)⟩

theorem reads_tabCard_int :
    Reads (tabCard A) (↑((tableZ A).card : ℤ)) := by
  simp only [Int.cast_natCast]
  exact reads_tabCard A

theorem int_tabCard : IntK (tabCard A) := ⟨_, reads_tabCard_int⟩

private theorem reads_rank_iff {z : Zed} {n : Hy ℤ} (h : Reads z n) :
    0 ≤ z ∧ z.val < tabCard A ↔ Ev (n ∈ Set.Ico (0:ℤ) (tableZ A).card) := by
  rw [Zed.le_iff .zero h, (Zed.reads.mp h).lt_int_iff reads_tabCard_int, ← ev_and]
  rfl

theorem exists_tab_rank {f : A → K} (hf : Lifts f) :
    ∃ r : A → Zed, Lifts r ∧ Injective r ∧
      Set.range r = {z | 0 ≤ z ∧ z.val < tabCard A} ∧
      ∀ i j, r i ≤ r j → f i ≤ f j := by
  obtain ⟨g,hg⟩ := hf
  let k : Hy (R → ℤ) := (score_rank (tableZ A) g).choose
  have hk : Ev (Set.BijOn k (tableZ A) (Set.Ico (0:ℤ) (tableZ A).card) ∧
      ∀ x ∈ tableZ A, ∀ y ∈ tableZ A, k x ≤ k y → g x ≤ g y) :=
    .of_forall (score_rank _ _).choose_spec
  obtain ⟨r,hr⟩ : ∃ r : A → Zed, Models r k := by
    refine models_of_tabular k fun x hx => ?_
    have hm : Moderate ↑(k x) := by
      apply (reads_tabCard_int (A := A)).moderate.of_bound
      refine .of_abs_le ?_
      filter_upwards [hk.left, hx] with _ hb hx
      obtain ⟨h₁,h₂⟩ := hb.mapsTo hx
      exact_mod_cast abs_le_abs_of_nonneg h₁ h₂.le
    exact ⟨⟨_, _, hm.reads⟩, hm.reads⟩
  refine ⟨r, hr.lifts, ?_, Set.ext (fun z => ⟨?_,?_⟩), ?_⟩
  · intro i j e
    have hi := Reads.rep i
    have hj := Reads.rep j
    apply hi.eq hj
    have he := ((hr.reads_univ hi).eq_iff (hr.reads_univ hj)).mp e
    filter_upwards [hk.left, hi.mem_tableZ, hj.mem_tableZ, he]
      with _ hb hi hj he using hb.injOn hi hj he
  · rintro ⟨i,rfl⟩
    exact (reads_rank_iff (hr.reads_univ (.rep i))).mpr
      ((hk.left.and (Reads.rep i).mem_tableZ).mono fun h => h.1.mapsTo h.2)
  · intro hz
    have hn := (reads_rank_iff (.rep z) (A := A)).mp hz
    have he : Ev (∃ x ∈ tableZ A, k x = rep z) :=
      (hk.left.and hn).mono fun h => h.1.surjOn h.2
    obtain ⟨x,hx⟩ := ev_exists.mp he
    obtain ⟨i,hi⟩ := (tabulates A).sound hx.left
    exact ⟨i,(hr.reads_univ hi).eq (.rep z) hx.right⟩
  · intro i j h
    have hi := Reads.rep i
    have hj := Reads.rep j
    apply (hg.reads_univ hi).le (hg.reads_univ hj)
    have he := (Zed.le_iff (hr.reads_univ hi) (hr.reads_univ hj)).mp h
    filter_upwards [hk.right, hi.mem_tableZ, hj.mem_tableZ, he]
      with _ hb hi hj he using hb _ hi _ hj he

theorem TableTheory.enumerate :
    ∃ f : A → K, Lifts f ∧ Injective f ∧
      Set.range f = {x | IntK x ∧ 0 ≤ x ∧ x < tabCard A} := by
  obtain ⟨r,hr,hi,he,_⟩ := exists_tab_rank (A := A) (.const 0)
  refine ⟨_, Zed.lifts_val_iff.mpr hr, Zed.val_injective.comp hi, Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨i, rfl⟩
    have h : r i ∈ Set.range r := ⟨i,rfl⟩
    rw [he] at h
    exact ⟨(r i).int, h⟩
  · rintro ⟨h,hx⟩
    have hz : (⟨x, h⟩ : Zed) ∈ Set.range r := by rw [he]; exact hx
    obtain ⟨i,hi⟩ := hz
    exact ⟨i, congrArg Zed.val hi⟩

theorem TableTheory.separate :
    ∃ f : A → K, Lifts f ∧ ∀ i j, i ≠ j → 1 ≤ |f i - f j| := by
  obtain ⟨f,hf,hi,he⟩ := enumerate (A := A)
  have h (i) : IntK (f i) := ((Set.ext_iff.mp he (f i)).mp ⟨i,rfl⟩).1
  have aux (i j) (lt : f j < f i) : 1 ≤ |f i - f j| :=
    (le_sub_iff_add_le'.mpr ((h j).add_one_le (h i) lt)).trans (le_abs_self _)
  refine ⟨f, hf, fun i j ne => (hi.ne ne).lt_or_gt.elim ?_ (aux i j)⟩
  rw [abs_sub_comm]
  exact aux j i

end

/-! ## Prefix telescope

For commuting operators with sums on a table. Suppose `g(P)` is the
result *after applying the operator* to a sum restricted by a predicate
`P`. If adding just one more term has the expected effect (increment `f i`),
and if `g` preserves liftability of families indexed by the table itself,
then the total result is as expected.

To prove this we assign ranks and telescope over integer points
from `0` through `tabCard`. Sum the values on prefixes at every cut.
Drop the beginning or the end; either way what's left is indexed by
the original table.
-/

variable [IntegrationTheory]

open Classical in
private theorem tabInt_puncture {a b c : K} {e : A → K} (g : K → X)
    (hc : c ∈ (gridBoxZ a b).set)
    (he : Lifts e) (hi : Injective e)
    (hr : ∀ z, z ∈ Set.range e ↔ z ∈ (gridBoxZ a b).set ∧ z ≠ c)
    (hg : Lifts (fun i => g (e i))) :
    (∫ᶻ i, g (e i) ∂tabZ A) = integralZ (gridBoxZ a b) g - g c := by
  let f z := if z = c then g c else 0
  have h : integralZ (gridBoxZ a b) f = g c :=
    (gridBoxZ_eq_single hc fun _ _ hn => ite_eq_right hn).trans (ite_eq_left rfl)
  have hm (i) := (hr (e i)).mp ⟨_,rfl⟩
  rw [← h, ← integralZ_sub]
  refine tabInt_gridBox_inj he hi (fun i => (hm i).1) hg ?_ ?_
  · intro i; simp only [f, ite_eq_right (hm i).2, sub_zero]
  · intro z hz hn
    have : z = c := by_contra fun ne => hn ((hr z).mpr ⟨hz,ne⟩)
    simp only [f, this, ↓reduceIte, sub_self]

private theorem tabInt_steps_aux {r : A → K} (g : K → X)
    (he : Lifts r) (hi : Injective r)
    (hr : ∀ z, z ∈ Set.range r ↔ IntK z ∧ 0 ≤ z ∧ z < tabCard A)
    (hg : Lifts (fun i => g (r i)))
    (hg' : Lifts (fun i => g (r i + 1))) :
    (∫ᶻ i, g (r i + 1) - g (r i) ∂tabZ A) = g (tabCard A) - g 0 := by
  have hl : 0 ∈ (gridBoxZ 0 (tabCard A)).set :=
    mem_gridBoxZ_set_k.mpr ⟨.zero,le_rfl,tabCard_nonneg⟩
  have hu : tabCard A ∈ (gridBoxZ 0 (tabCard A)).set :=
    mem_gridBoxZ_set_k.mpr ⟨int_tabCard,tabCard_nonneg,le_rfl⟩
  rw [integralZ_sub, tabInt_puncture g hu he hi _ hg,
    tabInt_puncture g hl (he.add (.const 1)) (fun _ _ h => hi (add_right_cancel h)) _ hg',
    sub_sub_sub_cancel_left]
  · intro z
    rw [mem_gridBoxZ_set_k]
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨hz,h₁,h₂⟩ := (hr (r i)).mp ⟨i,rfl⟩
      have hp := add_pos_of_nonneg_of_pos h₁ zero_lt_one
      exact ⟨⟨hz.add .one, hp.le, hz.add_one_le int_tabCard h₂⟩, hp.ne'⟩
    · rintro ⟨⟨hz,h₁,h₂⟩,hne⟩
      obtain ⟨i,hi⟩ := (hr (z - 1)).mpr
        ⟨hz.sub .one, le_sub_iff_add_le.mpr (IntK.add_one_le .zero hz (lt_of_le_of_ne h₁ hne.symm)),
          (sub_lt_self _ zero_lt_one).trans_le h₂⟩
      exact ⟨i,(eq_sub_iff_add_eq.mp hi)⟩
  · intro z
    rw [mem_gridBoxZ_set_k, hr, lt_iff_le_and_ne]
    simp only [and_assoc]

theorem tabInt_steps (g : (A → Prop) → X) {f : A → X}
    (lift : ∀ p : A → A → Prop, Lifts (uncurry p) → Lifts (fun i => g (p i)))
    (step : ∀ p : A → Prop, Lifts p → ∀ i, ¬p i →
      g (fun j => j = i ∨ p j) = g p + f i) :
    integralZ (tabZ A) f = g (fun _ => True) - g (fun _ => False) := by
  obtain ⟨r,he,hi,hr⟩ := TableTheory.enumerate (A := A)
  have h (i) : IntK (r i) ∧ 0 ≤ r i ∧ r i < tabCard A :=
    (Set.ext_iff.mp hr _).mp ⟨i,rfl⟩
  have hp : Lifts (fun x : A × A => r x.2 < r x.1) :=
    let hz : Lifts (fun i => (⟨r i,(h i).1⟩ : Zed)) := Zed.lifts_val_iff.mp he
    Zed.lifts_lt (LiftsOn.id.snd.post hz) (LiftsOn.id.fst.post hz)
  have eq (i j) : (j = i ∨ r j < r i) = (r j < r i + 1) := by
    rw [← hi.eq_iff, or_comm, ← le_iff_lt_or_eq]
    exact propext ⟨fun hu => hu.trans_lt (lt_add_one _),
      fun hu => le_of_not_gt (fun hgt => hu.not_ge ((h i).1.add_one_le (h j).1 hgt))⟩
  have hp' : Lifts (fun x : A × A => r x.2 < r x.1 + 1) :=
    (((LiftsOn.id.snd.eq LiftsOn.id.fst).or hp).congr fun _ _ => eq _ _)
  have t := tabInt_steps_aux (fun z => g (fun j => r j < z)) he hi (Set.ext_iff.mp hr)
    (lift _ hp) (lift _ hp')
  rw [show (fun j => r j < tabCard A) = _ from funext (fun j => eq_true (h j).2.2),
      show (fun j => r j < 0) = _ from funext (fun j => eq_false (h j).2.1.not_gt)] at t
  refine (tabInt_congr ?_).trans t
  intro i
  rw [← funext (eq i),
    step _ (((LiftsOn.const i).pair .id).post hp) i (lt_irrefl _), add_sub_cancel_left]

end

/-!
# Vectors and matrices on tables

With entries in the zoom field. The intended algebra is on liftable
vectors/matrices, but we don't bundle this: several operations or
identities need no hypothesis. Associativity uses liftability and
Fubini.

`TabOp` API; also dot notation on liftability proofs:
`h.tabMV`, `h.tabMM` etc.
-/

open Function

variable [Zoom] {A R B S C T D U I : Type}

namespace TabOp

/-! ## Identities -/

section
variable [Reps A R] [Tabular A] (x y z : A → K)

theorem dot_comm : dot x y = dot y x :=
  tabInt_congr fun _ => mul_comm ..

theorem add_dot : dot (x + y) z = dot x z + dot y z :=
  (tabInt_congr fun _ => add_mul ..).trans (integralZ_add ..)

theorem dot_add : dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, add_dot, dot_comm y, dot_comm z]

theorem neg_dot : dot (-x) y = -dot x y :=
  (tabInt_congr fun _ => neg_mul ..).trans (integralZ_neg ..)

theorem dot_neg : dot x (-y) = -dot x y := by rw [dot_comm, neg_dot, dot_comm]

theorem sub_dot : dot (x - y) z = dot x z - dot y z :=
  (tabInt_congr fun _ => sub_mul ..).trans (integralZ_sub ..)

theorem dot_sub : dot x (y - z) = dot x y - dot x z := by
  rw [dot_comm, sub_dot, dot_comm y, dot_comm z]

@[simp] theorem zero_dot : dot 0 x = 0 :=
  tabInt_zero fun _ => zero_mul _

@[simp] theorem dot_zero : dot x 0 = 0 := (dot_comm ..).trans (zero_dot _)

variable (c : K)

theorem smul_dot : dot (c • x) y = c * dot x y :=
  (tabInt_congr fun _ => mul_assoc ..).trans (integralZ_const_mul ..)

theorem dot_smul : dot x (c • y) = c * dot x y := by
  rw [dot_comm, smul_dot, dot_comm]

end

theorem eye_eq (i : A) : eye A i i = 1 := ite_eq_left rfl

theorem eye_ne {i j : A} (h : i ≠ j) : eye A i j = 0 := ite_eq_right h

open Classical in
theorem eye_symm (i j : A) : eye A i j = eye A j i :=
  if_congr eq_comm rfl rfl

@[simp] theorem tm_eye : tm (eye A) = eye A :=
  funext fun _ => funext fun _ => eye_symm ..

section
variable [GenericTheory] [Reps A R] [Tabular A] (x : A → K) (i : A)

@[simp] theorem eye_dot : dot (eye A i) x = x i := by
  rw [dot, tabInt_single i, eye_eq, one_mul]
  exact fun j h => mul_eq_zero_of_left (eye_ne h.symm) _

@[simp] theorem dot_eye : dot x (eye A i) = x i := (dot_comm ..).trans (eye_dot ..)

end

section
variable (M P : A → B → K) (c : K)

theorem tm_apply (j i) : tm M j i = M i j := rfl

@[simp] theorem tm_tm : tm (tm M) = M := rfl

@[simp] theorem tm_zero : tm (0 : A → B → K) = 0 := rfl

theorem tm_add : tm (M + P) = tm M + tm P := rfl

theorem tm_neg : tm (-M) = -tm M := rfl

theorem tm_sub : tm (M - P) = tm M - tm P := rfl

theorem tm_smul : tm (c • M) = c • tm M := rfl

variable [Reps B S] [Tabular B] (N Q : B → C → K) (x y : B → K)

theorem mv_apply (i) : mv M x i = dot (M i) x := rfl

theorem mm_apply (i k) : mm M N i k = dot (M i) (tm N k) := rfl

theorem mm_row (i) : mm M N i = mv (tm N) (M i) :=
  funext fun _ => dot_comm ..

theorem mm_col (k) : tm (mm M N) k = mv M (tm N k) := rfl

theorem tm_mm : tm (mm M N) = mm (tm N) (tm M) :=
  funext fun _ => funext fun _ => dot_comm ..

@[simp] theorem zero_mv : mv (0 : A → B → K) x = 0 :=
  funext fun _ => zero_dot ..

theorem add_mv : mv (M + P) x = mv M x + mv P x :=
  funext fun _ => add_dot ..

theorem neg_mv : mv (-M) x = -mv M x :=
  funext fun _ => neg_dot ..

theorem sub_mv : mv (M - P) x = mv M x - mv P x :=
  funext fun _ => sub_dot ..

theorem smul_mv : mv (c • M) x = c • mv M x :=
  funext fun _ => smul_dot ..

@[simp] theorem mv_zero : mv M 0 = 0 :=
  funext fun _ => dot_zero ..

theorem mv_add : mv M (x + y) = mv M x + mv M y :=
  funext fun _ => dot_add ..

theorem mv_neg : mv M (-x) = -mv M x :=
  funext fun _ => dot_neg ..

theorem mv_sub : mv M (x - y) = mv M x - mv M y :=
  funext fun _ => dot_sub ..

theorem mv_smul : mv M (c • x) = c • mv M x :=
  funext fun _ => dot_smul ..

@[simp] theorem zero_mm : mm (0 : A → B → K) N = 0 :=
  funext fun _ => funext fun _ => zero_dot ..

theorem add_mm : mm (M + P) N = mm M N + mm P N :=
  funext fun _ => funext fun _ => add_dot ..

theorem neg_mm : mm (-M) N = -mm M N :=
  funext fun _ => funext fun _ => neg_dot ..

theorem sub_mm : mm (M - P) N = mm M N - mm P N :=
  funext fun _ => funext fun _ => sub_dot ..

theorem smul_mm : mm (c • M) N = c • mm M N :=
  funext fun _ => funext fun _ => smul_dot ..

@[simp] theorem mm_zero : mm M (0 : B → C → K) = 0 :=
  funext fun _ => funext fun _ => dot_zero ..

theorem mm_add : mm M (N + Q) = mm M N + mm M Q :=
  funext fun _ => funext fun _ => dot_add ..

theorem mm_neg : mm M (-N) = -mm M N :=
  funext fun _ => funext fun _ => dot_neg ..

theorem mm_sub : mm M (N - Q) = mm M N - mm M Q :=
  funext fun _ => funext fun _ => dot_sub ..

theorem mm_smul : mm M (c • N) = c • mm M N :=
  funext fun _ => funext fun _ => dot_smul ..

variable [GenericTheory]

@[simp] theorem eye_mv : mv (eye B) x = x := funext fun _ => eye_dot ..

@[simp] theorem mv_eye (j : B) : mv M (eye B j) = tm M j :=
  funext fun _ => dot_eye ..

@[simp] theorem eye_mm : mm (eye B) N = N :=
  funext fun _ => funext fun _ => eye_dot ..

@[simp] theorem mm_eye : mm M (eye B) = M := by
  funext i j
  rw [mm_apply, tm_eye, dot_eye]

end

section
variable [Reps A R] [Tabular A] (M N : A → A → K)

theorem trace_tm : trace (tm M) = trace M := rfl

theorem trace_add : trace (M + N) = trace M + trace N := integralZ_add ..

theorem trace_sub : trace (M - N) = trace M - trace N := integralZ_sub ..

theorem trace_eye [GenericTheory] : trace (eye A) = tabCard A :=
  (tabInt_congr eye_eq).trans tabInt_one

end

end TabOp

/-! ## Liftability -/

section
variable [Reps A R] [Reps B S] [Reps C T] [Reps D U]
open TabOp

open Classical in
theorem TabOp.lifts_eye [DiscreteZ A] : Lifts (uncurry (eye A)) :=
  (LiftsOn.id.fst.eq LiftsOn.id.snd).if_then_else (.const 1) (.const 0)

namespace LiftsOn

variable {M : A → B → K}

theorem tabRead (h : Lifts (uncurry M)) {a : D → A} {b : D → B} {s : Set D}
    (ha : LiftsOn a s) (hb : LiftsOn b s) :
    LiftsOn (fun d => M (a d) (b d)) s :=
  (ha.pair hb).post h

theorem tabTM (h : Lifts (uncurry M)) : Lifts (uncurry (tm M)) :=
  h.tabRead id.snd id.fst

theorem tabRow (h : Lifts (uncurry M)) (i) : Lifts (M i) :=
  h.tabRead (.const i) id

theorem tabCol (h : Lifts (uncurry M)) (j) : Lifts (tm M j) :=
  h.tabTM.tabRow j

theorem tabDiag {G : A → A → K} (h : Lifts (uncurry G)) :
    Lifts (fun i => G i i) := h.tabRead id id

theorem tabAdd {P : A → B → K} (h : Lifts (uncurry M)) (k : Lifts (uncurry P)) :
    Lifts (uncurry (M + P)) := h.add k

theorem tabSub {P : A → B → K} (h : Lifts (uncurry M)) (k : Lifts (uncurry P)) :
    Lifts (uncurry (M - P)) := h.sub k

theorem tabSignVec {s : B → Bool} (h : Lifts s) : Lifts (signVec s) :=
  h.standard fun b => if b then 1 else -1

variable [GenericTheory] [Tabular B]

theorem tabDotOn {x y : D → B → K} {s : Set D}
    (hx : LiftsOn (uncurry x) (s ×ˢ Set.univ)) (hy : LiftsOn (uncurry y) (s ×ˢ Set.univ)) :
    LiftsOn (fun d => dot (x d) (y d)) s :=
  (hx.mul hy).tabIntOn

theorem tabDot {x y : D → B → K} (hx : Lifts (uncurry x)) (hy : Lifts (uncurry y)) :
    Lifts (fun d => dot (x d) (y d)) :=
  (hx.mul hy).tabInt

theorem tabMV {x : B → K} (h : Lifts (uncurry M)) (hx : Lifts x) :
    Lifts (mv M x) := h.tabDot (id.snd.post hx)

theorem tabMM {N : B → C → K} (h : Lifts (uncurry M)) (k : Lifts (uncurry N)) :
    Lifts (uncurry (mm M N)) :=
  tabDot (h.tabRead id.fst.fst id.snd) (k.tabRead id.snd id.fst.snd)

theorem tabMVFam {x : D → B → K} (h : Lifts (uncurry M)) (hx : Lifts (uncurry x)) :
    Lifts (uncurry (fun d => mv M (x d))) :=
  tabDot (h.tabRead id.fst.snd id.snd) (hx.tabRead id.fst.fst id.snd)

end LiftsOn

namespace TabOp

/-! ## Associativity and adjoints -/

variable [GenericTheory]

section
variable [Tabular A] [Tabular B] {M : A → B → K}

theorem trace_mm_comm {N : B → A → K} (h : Lifts (uncurry M)) (k : Lifts (uncurry N)) :
    trace (mm M N) = trace (mm N M) := by
  unfold trace mm dot
  rw [tabInt_swap (hp := h.mul k.tabTM)]
  exact tabInt_congr fun _ => tabInt_congr fun _ => mul_comm ..

theorem dot_mv {x : A → K} {y : B → K} (h : Lifts (uncurry M))
    (hx : Lifts x) (hy : Lifts y) :
    dot x (mv M y) = dot (mv (tm M) x) y := by
  unfold mv dot
  simp only [← integralZ_const_mul, ← integralZ_mul_const]
  rw [tabInt_swap]
  · exact tabInt_congr fun j => tabInt_congr fun i => by
      rw [← mul_assoc, mul_comm (x i)]; rfl
  · exact (LiftsOn.id.fst.post hx).mul (h.mul (LiftsOn.id.snd.post hy))

theorem mv_dot {x : A → K} {y : B → K} (h : Lifts (uncurry M))
    (hy : Lifts y) (hx : Lifts x) :
    dot (mv M y) x = dot y (mv (tm M) x) :=
  (dot_mv h.tabTM hy hx).symm

end

section
variable [Tabular B] [Tabular C] {M : A → B → K} {N : B → C → K}

theorem mv_mv {x : C → K} (h : Lifts (uncurry M)) (k : Lifts (uncurry N)) (hx : Lifts x) :
    mv M (mv N x) = mv (mm M N) x := by
  funext i
  rw [mv_apply, dot_mv k (h.tabRow i) hx, mv_apply, mm_row]

theorem mm_assoc {P : C → D → K} (h : Lifts (uncurry M)) (k : Lifts (uncurry N))
    (l : Lifts (uncurry P)) :
    mm (mm M N) P = mm M (mm N P) :=
  funext fun i => funext fun j => (congrFun (mv_mv h k (l.tabCol j)) i).symm

end

/-! ## Positivity -/

section
variable [Tabular A] {x y : A → K}

theorem dot_nonneg (hx : Lifts x) : 0 ≤ dot x x :=
  tabInt_nonneg (hx.mul hx) fun _ => mul_self_nonneg _

theorem dot_self_eq_zero (hx : Lifts x) : dot x x = 0 ↔ x = 0 := by
  rw [dot, tabInt_zero_iff (hx.mul hx) (fun _ => mul_self_nonneg _),
    funext_iff (f := x)]
  simp only [mul_self_eq_zero, Pi.zero_apply]

theorem sq_le_dot (hx : Lifts x) (i) : (x i)^2 ≤ dot x x := by
  rw [sq]
  exact le_tabInt (hx.mul hx) (fun _ => mul_self_nonneg _) i

theorem dot_cauchy (hx : Lifts x) (hy : Lifts y) :
    dot x y ^ 2 ≤ dot x x * dot y y := by
  simpa only [dot, sq] using
    integralZ_mul_sq_le (hx.integrableZ (tabZ A)) (hy.integrableZ (tabZ A))

theorem mv_gram_zero [Tabular B] {M : A → B → K} {x : B → K}
    (h : Lifts (uncurry M)) (hx : Lifts x)
    (e : mv (tm M) (mv M x) = 0) : mv M x = 0 := by
  rw [← dot_self_eq_zero (h.tabMV hx), mv_dot h hx (h.tabMV hx), e, dot_zero]

end

/-! ## Orthogonal projections -/

section
variable [Tabular A]

structure IsProj (G : A → A → K) : Prop where
  lifts : Lifts (uncurry G)
  symm : tm G = G
  idem : mm G G = G

namespace IsProj

variable {G : A → A → K} {x y : A → K}

theorem eye_proj : IsProj (eye A) := ⟨lifts_eye, tm_eye, eye_mm _⟩

theorem compl (h : IsProj G) : IsProj (eye A - G) where
  lifts := lifts_eye.tabSub h.lifts
  symm := by rw [tm_sub, tm_eye, h.symm]
  idem := by rw [sub_mm, eye_mm, mm_sub, mm_eye, h.idem, sub_self, sub_zero]

omit [GenericTheory] in
theorem diag_eq (h : IsProj G) (i) : dot (G i) (G i) = G i i := by
  have e := congrFun (congrFun h.idem i) i
  rwa [mm_apply, h.symm] at e

theorem diag_nonneg (h : IsProj G) (i) : 0 ≤ G i i :=
  (dot_nonneg (h.lifts.tabRow i)).trans_eq (h.diag_eq i)

theorem diag_le_one (h : IsProj G) (i) : G i i ≤ 1 :=
  (sub_nonneg.mp (h.compl.diag_nonneg i)).trans_eq (eye_eq i)

theorem trace_nonneg (h : IsProj G) : 0 ≤ trace G :=
  tabInt_nonneg h.lifts.tabDiag h.diag_nonneg

theorem trace_le (h : IsProj G) : trace G ≤ tabCard A :=
  (tabInt_mono h.lifts.tabDiag (.const 1) h.diag_le_one).trans_eq tabInt_one

theorem mv_idem (h : IsProj G) (hx : Lifts x) : mv G (mv G x) = mv G x := by
  rw [mv_mv h.lifts h.lifts hx, h.idem]

theorem dot_commute (h : IsProj G) (hx : Lifts x) (hy : Lifts y) :
    dot x (mv G y) = dot (mv G x) y := by
  rw [dot_mv h.lifts hx hy, h.symm]

theorem dot_proj (h : IsProj G) (hx : Lifts x) (hy : Lifts y) :
    dot (mv G x) (mv G y) = dot (mv G x) y := by
  rw [h.dot_commute (h.lifts.tabMV hx) hy, h.mv_idem hx]

theorem contract (h : IsProj G) (hx : Lifts x) :
    dot (mv G x) (mv G x) ≤ dot x x := by
  have he := (dot_nonneg (h.compl.lifts.tabMV hx))
  rw [h.compl.dot_proj hx hx, sub_mv, sub_dot, eye_mv] at he
  rw [h.dot_proj hx hx]
  exact sub_nonneg.mp he

end IsProj
end

/-! ## Inverse pairs -/

section
variable [Tabular A] [Tabular B]

structure InversePair (M : A → B → K) (N : B → A → K) : Prop where
  lifts : Lifts (uncurry M)
  lifts_inv : Lifts (uncurry N)
  mul_inv : mm M N = eye A
  inv_mul : mm N M = eye B

namespace InversePair
variable {M : A → B → K} {N : B → A → K}

omit [GenericTheory] in
theorem swap (h : InversePair M N) : InversePair N M :=
  ⟨h.lifts_inv, h.lifts, h.inv_mul, h.mul_inv⟩

omit [GenericTheory] in
theorem transpose (h : InversePair M N) : InversePair (tm M) (tm N) where
  lifts := h.lifts.tabTM
  lifts_inv := h.lifts_inv.tabTM
  mul_inv := by rw [← tm_mm, h.inv_mul, tm_eye]
  inv_mul := by rw [← tm_mm, h.mul_inv, tm_eye]

theorem cancel_mv (h : InversePair M N) {x : B → K} (hx : Lifts x) :
    mv N (mv M x) = x := by
  rw [mv_mv h.lifts_inv h.lifts hx, h.inv_mul, eye_mv]

theorem mv_inj (h : InversePair M N) {x y : B → K} (hx : Lifts x) (hy : Lifts y)
    (e : mv M x = mv M y) : x = y := by
  rw [← h.cancel_mv hx, ← h.cancel_mv hy, e]

theorem cancel_mm (h : InversePair M N) {P : B → C → K} (hp : Lifts (uncurry P)) :
    mm N (mm M P) = P := by
  rw [← mm_assoc h.lifts_inv h.lifts hp, h.inv_mul, eye_mm]

theorem mm_inj (h : InversePair M N) {P Q : B → C → K}
    (hp : Lifts (uncurry P)) (hq : Lifts (uncurry Q))
    (e : mm M P = mm M Q) : P = Q := by
  rw [← h.cancel_mm hp, ← h.cancel_mm hq, e]

theorem unique (h : InversePair M N) {N' : B → A → K} (k : InversePair M N') :
    N = N' :=
  h.mm_inj h.lifts_inv k.lifts_inv (h.mul_inv.trans k.mul_inv.symm)

theorem symm {M N : A → A → K} (h : InversePair M N) (e : tm M = M) :
    tm N = N := (e ▸ h.transpose : InversePair M (tm N)).unique h

theorem same_size (h : InversePair M N) : tabCard A = tabCard B := by
  rw [← trace_eye, ← trace_eye, ← h.inv_mul, ← h.mul_inv, trace_mm_comm h.lifts h.lifts_inv]

end InversePair
end

end TabOp
end

namespace TabOp

/-! ## Block diagonal matrices -/

variable {a : A → I} {b : B → I} {c : C → I} {M P : A → B → K}

open Classical in
@[expose] def cut (a : A → I) (i : I) (x : A → K) : A → K :=
  fun j => if a j = i then x j else 0

theorem cut_eq (x : A → K) {i j} (h : a j = i) : cut a i x j = x j := ite_eq_left h

theorem cut_ne (x : A → K) {i j} (h : a j ≠ i) : cut a i x j = 0 := ite_eq_right h

theorem cut_zero (i) : cut a i 0 = 0 := funext fun _ => ite_self ..

theorem cut_eye (j) : cut a (a j) (eye A j) = eye A j := by
  funext k
  by_cases e : a k = a j
  · exact cut_eq _ e
  · rw [cut_ne _ e, eye_ne (fun f => e (congrArg _ f.symm))]

open Classical in
theorem lifts_cut [Reps A R] {x : A → K} {i} (h : Lifts (fun j => a j = i)) (hx : Lifts x) :
    Lifts (cut a i x) := h.if_then_else hx (.const 0)

namespace Blocks

theorem eye_blocks : Blocks a a (eye A) :=
  fun _ _ h => eye_ne fun e => h (congrArg _ e)

theorem transpose (h : Blocks a b M) : Blocks b a (tm M) :=
  fun _ _ e => h _ _ e.symm

theorem add (h : Blocks a b M) (k : Blocks a b P) : Blocks a b (M + P) :=
  fun _ _ e => add_eq_zero_iff_eq_neg.mpr ((h _ _ e).trans (neg_eq_zero.mpr (k _ _ e)).symm)

theorem sub (h : Blocks a b M) (k : Blocks a b P) : Blocks a b (M - P) :=
  fun _ _ e => sub_eq_zero.mpr ((h _ _ e).trans (k _ _ e).symm)

variable [Reps B S] [Tabular B]

theorem mul {N : B → C → K} (h : Blocks a b M) (k : Blocks b c N) :
    Blocks a c (mm M N) := by
  intro i l e
  refine tabInt_zero fun j => ?_
  by_cases p : a i = b j
  · exact mul_eq_zero_of_right _ (k j l (p ▸ e))
  · exact mul_eq_zero_of_left (h i j p) _

theorem mv_cut (h : Blocks a b M) (x : B → K) (i) :
    mv M (cut b i x) = cut a i (mv M x) := by
  funext j
  by_cases e : a j = i
  · subst i
    rw [cut_eq _ rfl]
    unfold mv dot
    refine tabInt_congr fun k => ?_
    by_cases p : b k = a j
    · rw [cut_eq _ p]
    · rw [h j k (Ne.symm p), zero_mul, zero_mul]
  · rw [cut_ne _ e]
    unfold mv dot
    refine tabInt_zero fun k => ?_
    by_cases p : b k = i
    · exact mul_eq_zero_of_left (h j k (p.symm ▸ e)) _
    · exact mul_eq_zero_of_right _ (cut_ne _ p)

theorem inverse [GenericTheory] [Reps A R] [Tabular A]
    {N : B → A → K} (h : Blocks a b M) (k : InversePair M N)
    (hb : ∀ i, Lifts (fun j => b j = i)) :
    Blocks b a N := by
  intro j l e
  have hl := k.lifts_inv.tabCol l
  have hp : mv M (tm N l) = eye A l := by
    rw [← mm_col, k.mul_inv, tm_eye]
  have hs : tm N l = cut b (a l) (tm N l) := by
    apply k.mv_inj hl (lifts_cut (hb _) hl)
    rw [h.mv_cut, hp, cut_eye]
  exact (congrFun hs j).trans (cut_ne _ e)

end Blocks

/-! ## Invertibility criteria -/

variable [Reps A R] [Tabular A] [Reps B S] [Tabular B] [TableTheory]

theorem inverse_of_ker {M : A → A → K} (h : Lifts (uncurry M))
    (hk : ∀ x, Lifts x → mv M x = 0 → x = 0) :
    ∃ N, InversePair M N :=
  let ⟨_,l,p,q⟩ := TableTheory.square_inv h hk
  ⟨_,h,l,p,q⟩

variable [GenericTheory]

theorem inverse_pair_of_mul {M N : A → A → K}
    (h : Lifts (uncurry M)) (k : Lifts (uncurry N)) (e : mm M N = eye A) :
    InversePair M N := by
  have hk (x) (hx : Lifts x) (hn : mv N x = 0) : x = 0 := by
    rw [← eye_mv x, ← e, ← mv_mv h k hx, hn, mv_zero]
  obtain ⟨P,hp⟩ := inverse_of_ker k hk
  have : M = P := by
    rw [← mm_eye M, ← hp.mul_inv, ← mm_assoc h k hp.lifts_inv, e, eye_mm]
  exact this.symm ▸ hp.swap

/-- Invertibility of the Gram matrix when no nontrivial liftable
combination of rows vanishes. -/
theorem inverse_gram (h : Lifts (uncurry M))
    (hk : ∀ x, Lifts x → mv (tm M) x = 0 → x = 0) :
    ∃ N, InversePair (mm M (tm M)) N :=
  inverse_of_ker (h.tabMM h.tabTM) fun x hx hx0 =>
    hk x hx (mv_gram_zero h.tabTM hx ((mv_mv h h.tabTM hx).trans hx0))

end TabOp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
