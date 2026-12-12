import OAI.Algebra.ArcAlgebra.GradedCategory

/-!
Successive pivots in the arrow basis give a linear resolution for the category of balanced words,
ordered by area.
-/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open Graded.KoszulDuality
open scoped Classical

variable {I : Type} {C : PositiveCategory I} {v x y : I}

abbrev Mask (C : PositiveCategory I) (x : I) := ∀ y, C.A x y → Prop

def unitMask (C : PositiveCategory I) (x : I) : Mask C x :=
  fun _ a => C.q a = 0

structure PivotStep (A : C.A x v) (U : Mask C v) (T B : Mask C x) : Prop where
  sub : B ≤ T

  pull {y : I} (a : C.A v y) (b : C.A x y) :
    T y b → C.comp A a b ≠ 0 → U y a ∧ ¬ B y b

  pivot {y : I} (a : C.A v y) :
    U y a → ∃ b : C.A x y, T y b ∧ C.comp A a b ≠ 0 ∧
      ∀ a', C.comp A a' b ≠ 0 → a' = a
  /-- Every removed basis vector is in the image. -/
  hit {y : I} (b : C.A x y) :
    T y b → ¬ B y b → ∃ (a : C.A v y) (c : ℂ),
      c ≠ 0 ∧ C.comp A a = c • ⌜b⌝

inductive MaskResolution (C : PositiveCategory I) (L : I → I → ℤ → Prop) :
    (x : I) → Mask C x → Prop
| base {x : I} {T : Mask C x} : (∀ y a, T y a) → MaskResolution C L x T
| node {v x : I} {U} {T B} (A : C.A x v) :
    L v x (C.q A) →
    MaskResolution C L v U → MaskResolution C L x T →
    PivotStep A U T B →
    MaskResolution C L x B

def linearShift (r : I → ℤ) (v x : I) (q : ℤ) := r v < r x ∧ q = 1

def anyShift (_ _ : I) (_ : ℤ) := True

variable {A : C.A x v} {U : Mask C v} {T B : Mask C x}

lemma MaskResolution.relax {L} (h : MaskResolution C L x T) :
    MaskResolution C anyShift x T := by
  induction h with
  | base h => exact .base h
  | node A _ _ _ ok ih ih' => exact .node A trivial ih ih' ok

def VanishesOn (T : Mask C x) (h : Coefficients (C.A x y)) := SupportedOn h (fun b => ¬ T y b)

lemma vanishesOn_basisVec {a : C.A x y} : VanishesOn T ⌜a⌝ ↔ ¬ T y a :=
  ⟨fun h => h a (by simp), fun h => SupportedOn.basisVec h⟩

lemma VanishesOn.eq {k : Coefficients (C.A x y)} (h : VanishesOn T k) {a} (ha : T y a) : k a = 0 :=
  not_not.mp fun ne => h a ne ha

lemma VanishesOn.submask {k : Coefficients (C.A x y)} (h : VanishesOn T k) (le : B ≤ T) :
    VanishesOn B k :=
  fun _ ne hb => h _ ne (le _ _ hb)

namespace PivotStep
variable (g : PivotStep A U T B)
include g

lemma cleared (h : Coefficients (C.A v y)) : VanishesOn B (extend h (C.comp A)) :=
  SupportedOn.extend fun a _ b hb hb' => (g.pull a b (g.sub _ _ hb') hb).2 hb'

lemma cleared_A : VanishesOn B ⌜A⌝ := by simpa using g.cleared ⌜C.one _⌝

lemma vanishesOn_comp_iff {h : Coefficients (C.A v y)} :
    VanishesOn T (extend h (C.comp A)) ↔ VanishesOn U h := by
  constructor
  · intro e a ha hu
    obtain ⟨b, hb, ne, un⟩ := g.pivot a hu
    have z := e.eq hb
    rw [extend_apply, extend_congr (g := fun a' =>
      if a' = a then C.comp A a' b else 0) (fun a' _ => by
        split
        · rfl
        · by_contra! e; exact absurd (un a' e) (by assumption)), extend_singleton] at z
    exact mul_ne_zero ha ne z
  · intro e
    exact SupportedOn.extend fun a ha b hb hb' => e a ha (g.pull a b hb' hb).1

lemma preimage {k : Coefficients (C.A x y)} (e : VanishesOn B k) :
    ∃ h : Coefficients (C.A v y), VanishesOn T (k - extend h (C.comp A)) := by
  have one (b : C.A x y) : ∃ h : Coefficients (C.A v y),
      k b ≠ 0 → VanishesOn T (⌜b⌝ - extend h (C.comp A)) := by
    by_cases ne : k b ≠ 0
    · by_cases hb : T y b
      · obtain ⟨a, c, hc, eq⟩ := g.hit b hb (e b ne)
        refine ⟨c⁻¹ • ⌜a⌝, fun _ => ?_⟩
        rw [extend_smul, extend_basisVec, eq, inv_smul_smul₀ hc, sub_self]
        exact SupportedOn.zero
      · exact ⟨0, by simp [vanishesOn_basisVec, hb]⟩
    · exact ⟨0, fun h => (ne h).elim⟩
  choose h hh using one
  refine ⟨extend k h, ?_⟩
  rw [extend_extend]
  nth_rw 1 [←extend_id k]
  rw [←extend_fsub]
  exact SupportedOn.extend hh

lemma pass {k : Coefficients (C.A x y)} :
    VanishesOn B k ↔ ∃ h : Coefficients (C.A v y), VanishesOn T (k - extend h (C.comp A)) := by
  refine ⟨g.preimage, ?_⟩
  rintro ⟨h, e⟩
  rw [←sub_add_cancel k (extend h (C.comp A))]
  exact SupportedOn.add (e.submask g.sub) (g.cleared h)

end PivotStep

def erasePivot (T : Mask C x) (A : C.A x v) : Mask C x :=
  fun y b => T y b ∧ (⟨y, b⟩ : Σ z, C.A x z) ≠ ⟨v, A⟩

lemma erasePivot_lt (h : T v A) : erasePivot T A < T :=
  lt_of_le_not_ge (fun _ _ p => p.1) (fun ge => (ge _ _ h).2 rfl)

lemma erasePivot_step (h : T v A)
    (top : ∀ {y} (b : C.A x y), T y b → C.q b ≤ C.q A) :
    PivotStep A (unitMask C v) T (erasePivot T A) := by
  have clear {y} (a : C.A v y) {b} (hb : T y b) (ne : C.comp A a b ≠ 0) :
      C.q a = 0 := by
    have := C.qcomp A a b ne
    have := top b hb
    have := C.nonneg a
    omega
  refine ⟨(erasePivot_lt h).le, ?_, ?_, ?_⟩
  · intro y a b hb ne
    have ha := clear a hb ne
    refine ⟨ha, fun hp => hp.2 ?_⟩
    obtain rfl : v = y := C.homologyIso a ha
    rw [C.unique a ha, C.right] at ne
    have : A = b := not_not.mp (fun e => ne (basisVec_ne e))
    subst b
    rfl
  · intro y a ha
    obtain rfl : v = y := C.homologyIso a ha
    obtain rfl := C.unique a ha
    exact ⟨A, h, by simp, fun b ne => C.unique b (clear b h ne)⟩
  · intro y b hb nb
    obtain eq : (⟨y, b⟩ : Σ z, C.A x z) = ⟨v, A⟩ := not_not.mp fun e => nb ⟨hb, e⟩
    cases eq
    exact ⟨C.one _, 1, one_ne_zero, by simp⟩

structure LinearResolution (C : PositiveCategory I) (r : I → ℤ) (x : I) (T : Mask C x) : Prop where
  tree : MaskResolution C (linearShift r) x T
  unit : T x (C.one x)
  rank_lt {y : I} (b : C.A x y) : T y b → C.q b ≠ 0 → r x < r y

lemma finite_rank {J : Type} [Finite J] {K : Type*} [Preorder K] (r : J → K) :
    WellFounded (fun i j => r i < r j) := by
  let : IsTrans J (fun i j => r i < r j) := ⟨fun _ _ _ => lt_trans⟩
  let : Std.Irrefl (fun i j => r i < r j) := ⟨fun _ => lt_irrefl _⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

lemma peak_rank {J : Type} [Finite J] (r : J → ℤ) {P : J → Prop} (h : ∃ j, P j) :
    ∃ j, P j ∧ ∀ i, P i → r i ≤ r j := by
  obtain ⟨j, hj⟩ := h
  induction j using (finite_rank (fun i => -r i)).induction with
  | h j ih =>
    by_cases m : ∀ i, P i → r i ≤ r j
    · exact ⟨j, hj, m⟩
    push Not at m
    obtain ⟨i, hi, lt⟩ := m
    exact ih i (neg_lt_neg lt) hi

/-- Existence of trees for vertex simples. -/
theorem linearResolution_unitMask [Finite I] [∀ x y, Finite (C.A x y)]
    {r} (H : ∀ x, ∃ T, LinearResolution C r x T) (x : I) :
    MaskResolution C anyShift x (unitMask C x) := by
  induction x using (finite_rank (fun i => -r i)).induction with
  | h x ih =>
    obtain ⟨T, R⟩ := H x
    suffices ∀ S ≤ T, S x (C.one x) → MaskResolution C anyShift x S →
        MaskResolution C anyShift x (unitMask C x) from this T le_rfl R.unit R.tree.relax
    intro S
    induction S using
      (Finite.wellFounded_of_trans_of_irrefl (α := Mask C x) (· < ·)).induction
    rename_i S ih'
    intro le unit tree
    obtain ⟨⟨v, A⟩, hv, top⟩ := peak_rank
      (fun z : Σ y, C.A x y => C.q z.2)
      (P := fun z => S z.1 z.2) ⟨⟨x, C.one x⟩, unit⟩
    change S v A at hv
    by_cases e : C.q A = 0
    · have : S = unitMask C x := by
        funext y a
        apply propext
        constructor
        · exact fun ha => le_antisymm ((top ⟨y, a⟩ ha).trans e.le) (C.nonneg a)
        · intro ha
          obtain rfl := C.homologyIso a ha
          rw [C.unique a ha]; exact unit
      rwa [←this]
    have rise := R.rank_lt A (le v A hv) e
    refine ih' _ (erasePivot_lt hv) ((erasePivot_lt hv).le.trans le)
      ⟨unit, ?_⟩ (.node A trivial (ih v (neg_lt_neg rise)) tree
        (erasePivot_step hv (fun {y} b => top ⟨y, b⟩)))
    intro eq
    exact ne_of_apply_ne r rise.ne (congrArg Sigma.fst eq)

end

end OAI.Algebra.ArcAlgebra

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open Graded.KoszulDuality
open scoped Classical

variable {n i : ℕ} {x v y p : Word}

lemma Dominates.trans (h : Dominates n x v) (h' : Dominates n v p) : Dominates n x p :=
  fun k hk => le_trans (h' k hk) (h k hk)

lemma AdmissibleLabel.lt (h : AdmissibleLabel n x p) (ne : p ≠ x) : area n p < area n x :=
  h.dominates.lt h.balancedSource h.balanced ne

lemma gradedCoefficients_below {f : Raw} {q : ℤ} (base : ∀ p, f p ≠ 0 → Dominates n v p) :
    SupportedOn (gradedCoefficients n x y q f) fun b => Dominates n v b.p := by
  have e : ¬∃ b : BasisArrow n x y, coefficients n x y f b ≠ 0 ∧ ¬ Dominates n v b.p := by
    intro ne
    obtain ⟨b, ⟨hb, nd⟩, top⟩ := peak_rank (fun b => area n b.p) ne
    apply nd
    apply base
    rw [←expandBasis_coefficients_at (f := f) b, expandBasis_apply,
        extend_congr (g := fun a => if a = b then 1 else 0)]
    · rw [extend_singleton (coefficients n x y f) (fun _ => (1 : ℂ)), smul_eq_mul, mul_one]
      exact hb
    · intro a ha
      by_cases d : Dominates n v a.p
      · rw [ite_eq_right (by rintro rfl; exact nd d)]
        by_contra! nz
        exact nd (d.trans (BasisArrow.below nz).dominates)
      · exact BasisArrow.triangular (top a ⟨ha, d⟩)
  intro b hb
  rw [gradedCoefficients_at] at hb
  split at hb
  · exact not_not.mp fun ne => e ⟨b, hb, ne⟩
  · contradiction

lemma composeBasis_below {a : BasisArrow n x v} {b : BasisArrow n v y} {c}
    (h : composeBasis a b c ≠ 0) : Dominates n a.p c.p ∧ Dominates n b.p c.p :=
  ⟨gradedCoefficients_below (fun _ ne => (BasisArrow.below (left_ne_zero_of_mul ne)).dominates) c h,
   gradedCoefficients_below (fun _ ne => (BasisArrow.below (right_ne_zero_of_mul ne)).dominates) c h⟩

def incidentArrow (h : AdmissibleLabel n x v) : BasisArrow n x v :=
  ⟨v, h, h.balanced.admissibleLabel⟩

lemma incidentArrow_Q (h : AdmissibleLabel n x v) : (incidentArrow h).Q = flips n x v := by
  simp [incidentArrow, BasisArrow.Q, arrowDegree]

lemma incidentArrow_basisFunction (h : AdmissibleLabel n x v) :
    (incidentArrow h).basisFunction = vertexFunction n x v := by
  have e : vertexFunction n v v = baseFunction n v v := by simp [vertexFunction, extendedUnit_self h.balanced.admissibleLabel]
  unfold BasisArrow.basisFunction incidentArrow
  dsimp
  rw [e, mul_comm, (vertexFunction_filtered h).swap.left_id]

lemma composeBasis_split (a : BasisArrow n x y) :
    composeBasis (incidentArrow a.commonLabel.1) (incidentArrow a.commonLabel.2).swap = ⌜a⌝ := by
  rw [composeBasis, BasisArrow.swap_Q, incidentArrow_Q, incidentArrow_Q,
      BasisArrow.swap_basisFunction, incidentArrow_basisFunction, incidentArrow_basisFunction]
  exact gradedCoefficients_basisFunction a

lemma vertexFunction_ne (h : CommonLabel n x v p) : vertexFunction n x v p ≠ 0 := by
  simp [vertexFunction, baseFunction_ne.mpr h]

lemma vertexFunction_step [HasMultiplicativeFiltration] (h : AdmissibleLabel n x v)
    (h' : CommonLabel n x v p)
    (step : flips n x p = flips n x v + flips n v p) :
    vertexFunction n x v * vertexFunction n v p = (vertexFunction n x v p) • vertexFunction n x
      p := by
  obtain ⟨a, ha⟩ :=
    ((vertexFunction_filtered h).mul (vertexFunction_filtered h'.2)).span_of_minimal_degree
    (by rw [h'.1.extendedWidth_eq, step])
  have e := congrFun ha p
  rw [Pi.mul_apply, vertexFunction_pivot h'.2, mul_one, Pi.smul_apply, baseFunction,
    ite_eq_left (show CommonLabel n x p p from ⟨h'.1, h'.1.balanced.admissibleLabel⟩), smul_eq_mul] at e
  rw [ha, e]
  unfold vertexFunction
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ extendedUnit_ne, mul_one]

lemma composeBasis_step [HasMultiplicativeFiltration] (h : AdmissibleLabel n x v)
    (a : BasisArrow n v y) (h' : AdmissibleLabel n x a.p)
    (step : flips n x a.p = flips n x v + flips n v a.p) :
    composeBasis (incidentArrow h) a = (vertexFunction n x v a.p) • ⌜(⟨a.p, h', a.commonLabel.2⟩ :
        BasisArrow n x y)⌝ := by
  let b : BasisArrow n x y := ⟨a.p, h', a.commonLabel.2⟩
  have q : flips n x v + a.Q = b.Q := by simp [b,BasisArrow.Q,arrowDegree,step,add_assoc]
  rw [composeBasis, incidentArrow_Q, q, incidentArrow_basisFunction, BasisArrow.basisFunction,
      ←mul_assoc, vertexFunction_step h ⟨h', a.commonLabel.1⟩ step,
    smul_mul_assoc, map_smul]
  exact congrArg _ (gradedCoefficients_basisFunction b)

structure UpperFamily (n : ℕ) (x : Word) (T : Set Word) : Prop where
  admissibleLabel {p : Word} : p ∈ T → AdmissibleLabel n x p
  top : x ∈ T
  upper {a b : Word} : AdmissibleLabel n x a → Dominates n a b → b ∈ T → a ∈ T

lemma upperFamily_singleton (hx : Balanced n x) : UpperFamily n x {x} := by
  refine ⟨fun {_} e => by obtain rfl := Set.mem_singleton_iff.mp e; exact hx.admissibleLabel, rfl, ?_⟩
  rintro a _ h d rfl
  by_contra! ne
  exact (h.lt (by simpa using ne)).not_ge d.le

inductive UpperResolution (n : ℕ) : Word → Set Word → Prop
| base {x : Word} {T} : UpperFamily n x T → (∀ p, AdmissibleLabel n x p → p ∈ T) →
    UpperResolution n x T
| node {v x : Word} {U T B} :
    UpperResolution n v U → UpperResolution n x T →
    UpperFamily n x B → B ⊆ T → T \ B = U →
    (∀ p ∈ U, flips n x p = 1 + flips n v p) →
    UpperResolution n x B

variable {U T B : Set Word}

lemma UpperResolution.upperFamily (h : UpperResolution n x T) : UpperFamily n x T := by
  cases h <;> assumption

def insertPeak (i : ℕ) (T : Set Word) : Set Word :=
  {q | ∃ t, ∃ p ∈ T, q = insertPair i t p}

lemma mem_insertPeak {t : Bool} : insertPair i t p ∈ insertPeak i T ↔ p ∈ T := by
  cases t <;> simp [insertPeak]

lemma UpperFamily.insertPeak (hi : i ≤ 2*n) (h : UpperFamily n x T) :
    UpperFamily (n+1) (insertPair i false x) (insertPeak i T) := by
  refine ⟨?_, mem_insertPeak.mpr h.top, ?_⟩
  · rintro _ ⟨_, p, hp, rfl⟩
    exact (admissibleLabel_insertPair hi).mpr (h.admissibleLabel hp)
  · rintro a _ ha d ⟨_, p, hp, rfl⟩
    obtain ⟨_, _, rfl⟩ := ha.inserted hi
    refine mem_insertPeak.mpr (h.upper ((admissibleLabel_insertPair hi).mp ha) (fun k hk => ?_) hp)
    simpa [height_insertPair_skip] using d _ ((skip_bound hi).mpr hk)

lemma UpperResolution.insertPeak (hi : i ≤ 2*n) (h : UpperResolution n x T) :
    UpperResolution (n+1) (insertPair i false x) (insertPeak i T) := by
  induction h with
  | base h all =>
    refine .base (h.insertPeak hi) (fun q hq => ?_)
    obtain ⟨_, _, rfl⟩ := hq.inserted hi
    exact mem_insertPeak.mpr (all _ ((admissibleLabel_insertPair hi).mp hq))
  | node _ _ h sub diff flips ih ih' =>
    refine .node ih ih' (h.insertPeak hi) ?_ ?_ ?_
    · rintro _ ⟨_, _, hp, rfl⟩
      exact mem_insertPeak.mpr (sub hp)
    · rw [←diff]
      ext q
      constructor
      · rintro ⟨⟨_, _, hp, rfl⟩, ne⟩
        exact mem_insertPeak.mpr ⟨hp, fun e => ne (mem_insertPeak.mpr e)⟩
      · rintro ⟨_, _, ⟨hp, ne⟩, rfl⟩
        exact ⟨mem_insertPeak.mpr hp, fun e => ne (mem_insertPeak.mp e)⟩
    · rintro _ ⟨_, p, hp, rfl⟩
      rw [flips_insertPair hi, flips_insertPair hi, flips p hp, add_assoc]

lemma upperResolution_singleton (x : BalancedWord n) : UpperResolution n x.val {x.val} := by
  induction n with
  | zero =>
    exact .base (upperFamily_singleton x.balanced) (fun _ h => h.balanced.zero.trans
        x.balanced.zero.symm)
  | succ n ih =>
    induction x using
      (finite_rank (fun z : BalancedWord (n+1) => area (n+1) z.val)).induction with
    | h x rec' =>
      rcases x.balanced.dichotomy with pale|⟨i,hi,p,e⟩
      · exact .base (upperFamily_singleton x.balanced)
          (fun _ h => pale.under x.balanced h.balanced h.dominates)
      have hx : Balanced (n+1) (insertPair i false p) := e ▸ x.balanced
      have hp := (balanced_insertPair hi).mp hx
      have T : UpperResolution (n+1) (insertPair i false p) (insertPeak i {p}) :=
        (ih ⟨p, hp⟩).insertPeak hi
      have f : AdmissibleLabel (n+1) (insertPair i false p) (insertPair i true p) :=
        (admissibleLabel_insertPair hi).mpr hp.admissibleLabel
      have lt : area (n+1) (insertPair i true p) < area (n+1) x.val := by
        rw [e]; exact f.lt (by simp)
      have U : UpperResolution (n+1) (insertPair i true p) {insertPair i true p} :=
        rec' ⟨_, f.balanced⟩ lt
      rw [e]
      refine .node U T (upperFamily_singleton hx)
        (Set.singleton_subset_iff.mpr T.upperFamily.top) ?_ ?_
      · ext q
        simp [insertPeak]
        grind [insertPair_eq]
      · simp [flips_insertPair hi, bit]

def areaRank (x : BalancedWord n) := area n x.val

variable [HasMultiplicativeFiltration]

def familyMask (x : BalancedWord n) (T : Set Word) : Mask (balancedCategory n) x :=
  fun _ a => a.p ∈ T

lemma upperResolution_step {v x : BalancedWord n}
    (u : UpperFamily n v.val U) (t : UpperFamily n x.val T) (b : UpperFamily n x.val B)
    (sub : B ⊆ T) (diff : T \ B = U)
    (step : ∀ p ∈ U, flips n x.val p = 1 + flips n v.val p) :
    ∃ A : (balancedCategory n).A x v,
      linearShift areaRank v x ((balancedCategory n).q A) ∧
        PivotStep A (familyMask v U) (familyMask x T) (familyMask x B) := by
  subst U
  have f := t.admissibleLabel u.top.1
  have cost : flips n x.val v.val = 1 := by simpa using step _ u.top
  have lt := f.lt (fun e => u.top.2 (e.symm ▸ b.top))
  refine ⟨incidentArrow f, ⟨lt, (incidentArrow_Q f).trans cost⟩, ?_⟩
  have pull {y} (a : BasisArrow n v.val y) (c : BasisArrow n x.val y)
      (hc : c.p ∈ T) (ne : composeBasis (incidentArrow f) a c ≠ 0) :
      a.p ∈ T \ B ∧ c.p ∉ B := by
    obtain ⟨d, d'⟩ := composeBasis_below ne
    have h : c.p ∉ B := fun h => u.top.2 (b.upper f d h)
    exact ⟨u.upper a.commonLabel.1 d' ⟨hc, h⟩, h⟩
  have play {y} (a : BasisArrow n v.val y) (ha : a.p ∈ T \ B) :
      ∃ z : ℂ, z ≠ 0 ∧
        composeBasis (incidentArrow f) a = z • ⌜⟨a.p, t.admissibleLabel ha.1, a.commonLabel.2⟩⌝ :=
    ⟨_, vertexFunction_ne ⟨t.admissibleLabel ha.1, a.commonLabel.1⟩, composeBasis_step f a (t.admissibleLabel ha.1) (by rw [cost]; exact step _ ha)⟩
  refine ⟨fun _ _ hb => sub hb, pull, ?_, ?_⟩
  · intro y a ha
    change a.p ∈ T \ B at ha
    let c : BasisArrow n x.val y.val := ⟨a.p, t.admissibleLabel ha.1, a.commonLabel.2⟩
    refine ⟨c, ha.1, ?_, ?_⟩
    · obtain ⟨z, hz, e⟩ := play a ha
      change composeBasis (incidentArrow f) a c ≠ 0
      simp [e, c, hz]
    · intro a' ne
      obtain ⟨_, _, e⟩ := play a' (pull a' c ha.1 ne).1
      refine BasisArrow.ext (not_not.mp fun k => ne ?_)
      change composeBasis (incidentArrow f) a' c = 0
      rw [e, Finsupp.smul_apply, basisVec_ne, smul_zero]
      intro g
      have := congrArg BasisArrow.p g
      exact k this
  · intro y c ht nb
    let a : BasisArrow n v.val y.val := ⟨c.p, u.admissibleLabel ⟨ht, nb⟩, c.commonLabel.2⟩
    exact ⟨a, play a ⟨ht, nb⟩⟩

def UpperFamily.balancedWord (h : UpperFamily n x T) : BalancedWord n :=
  ⟨x, (h.admissibleLabel h.top).balanced⟩

lemma UpperResolution.tree (h : UpperResolution n x T) :
    MaskResolution (balancedCategory n) (linearShift areaRank) h.upperFamily.balancedWord
      (familyMask _ T) := by
  induction h with
  | base _ all => exact .base (fun _ a => all _ a.commonLabel.1)
  | node u t b sub diff step ih ih' =>
    obtain ⟨A, hA, ok⟩ :=
      upperResolution_step (v := u.upperFamily.balancedWord) (x := b.balancedWord)
      u.upperFamily t.upperFamily b sub diff step
    exact .node A hA ih ih' ok

theorem balancedCategory_linearResolution (x : BalancedWord n) :
    ∃ T, LinearResolution (balancedCategory n) areaRank x T := by
  refine ⟨familyMask x {x.val}, (upperResolution_singleton x).tree, rfl, ?_⟩
  intro y a ha ne
  change a.p = x.val at ha
  unfold areaRank
  rw [←ha]
  exact a.commonLabel.2.lt (fun g => ne (by
    change flips n x.val a.p + flips n y.val a.p = 0
    rw [ha, ha.symm.trans g, flips_self, add_zero]))

end

end OAI.Algebra.ArcAlgebra
