module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Basic operations for polynomial moment weights

Parameter/weight changes, support, polynomial testing (rescaled),
additive operations, constants and atoms.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Polynomial

namespace BSD.P3.Vol

namespace IsTest

variable {a b c d : ℝ} {p q : ℝ[X]}

lemma mono (h : IsTest a b p) (ha : a ≤ c) (hb : d ≤ b) :
    IsTest c d p :=
  fun x hx => h x ⟨ha.trans hx.1, hx.2.trans hb⟩

lemma zero : IsTest a b 0 := fun _ _ => by simp
lemma one : IsTest a b 1 := fun _ _ => by simp

lemma mul (hp : IsTest a b p) (hq : IsTest a b q) : IsTest a b (p*q) := by
  intro x hx
  rw [eval_mul, abs_mul]
  exact _root_.le_trans (_root_.mul_le_of_le_one_left (abs_nonneg _) (hp x hx)) (hq x hx)

lemma of_bound_const (c : ℝ) (hc : 0 < c) (hp : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ c) :
    IsTest a b (c⁻¹ • p) := by
  intro x hx
  rw [eval_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc, mul_one]
  exact hp x hx

end IsTest

universe i₀
variable {I : Type i₀} {C : I → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)] [∀ i, Linear ℝ (C i)]
  {A B : ∀ i, C i}
  {u v w a b : I → ℝ} {F G : ∀ i, Series (A i) (B i)}

namespace PMWeight

lemma iff :
    PMWeight u a b w F ↔
      Weight (fun t : PMTest a b => |u t.i| + ell t.p.natDegree)
        (fun t => w t.i) (fun t => moment (F t.i) t.p) :=
  Iff.rfl

lemma tests (hf : PMWeight u a b w F) :
    Weight (fun t : PMTest a b => |u t.i| + ell t.p.natDegree)
      (fun t => w t.i) (fun t => moment (F t.i) t.p) :=
  hf

lemma reindex (hf : PMWeight u a b w F) {J : Type*} (r : J → I) :
    PMWeight (fun j => u (r j)) (fun j => a (r j)) (fun j => b (r j)) (fun j => w (r j))
      (fun j => F (r j)) :=
  hf.tests.reindex (fun t : PMTest (fun j => a (r j)) (fun j => b (r j)) => ⟨r t.i, t.p, t.ok⟩)

/-- Enlarge the parameter. -/
lemma mono (hf : PMWeight u a b w F) (hu : Poly v u) : PMWeight v a b w F :=
  hf.tests.mono (by growth_bound)

/-- Enlarge the support interval. -/
lemma relax (hf : PMWeight u a b w F) {a' b' : I → ℝ}
    (ha : ∀ i, a' i ≤ a i) (hb : ∀ i, b i ≤ b' i) : PMWeight u a' b' w F :=
  hf.tests.reindex (fun t : PMTest a' b' => ⟨t.i, t.p, t.ok.mono (ha _) (hb _)⟩)

lemma of_le (hf : PMWeight u a b w F) (h : ∀ i, w i ≤ v i) :
    PMWeight u a b v F :=
  hf.tests.of_le (fun _ => h _)

lemma of_le_add (hf : PMWeight u a b w F) {s : I → ℝ}
    (hs : Poly u s) (h : ∀ i, w i ≤ v i + s i) :
    PMWeight u a b v F :=
  hf.tests.of_le_add (p := fun t => s t.i) (by growth_bound) (fun _ => h _)

lemma congr (hf : PMWeight u a b w F) (h : ∀ i, F i = G i) :
    PMWeight u a b w G :=
  funext h ▸ hf

/-- Compare costs (e.g., for passing to a subquotient). -/
lemma of_ocost_le (hf : PMWeight u a b w F) {D : I → Type*}
    [∀ i, Category (D i)] [∀ i, Preadditive (D i)] [∀ i, Linear ℝ (D i)] [∀ i, CostCat (D i)]
    {U V : ∀ i, D i} {G : ∀ i, Series (U i) (V i)}
    (h : ∀ i p t, ocost (moment (G i) p) t ≤ ocost (moment (F i) p) t) :
    PMWeight u a b w G :=
  hf.tests.of_ocost_le (fun _ t => h _ _ t)

lemma of_ocost_zero
    (h : ∀ i p, IsTest (a i) (b i) p → ocost (moment (F i) p) (w i) = 0) :
    PMWeight u a b w F :=
  ScaledWeight.of_ocost_zero (fun t => h _ _ t.ok)

lemma zero : PMWeight u a b w (fun i => (0 : Series (A i) (B i))) :=
  of_ocost_zero (by intros; simp)

lemma add (hf : PMWeight u a b w F) (hg : PMWeight u a b w G) :
    PMWeight u a b w (fun i => F i + G i) :=
  (hf.tests.add hg.tests).congr (by simp)

lemma neg (hf : PMWeight u a b w F) : PMWeight u a b w (fun i => -F i) :=
  hf.tests.neg.congr (by simp)

lemma sub (hf : PMWeight u a b w F) (hg : PMWeight u a b w G) :
    PMWeight u a b w (fun i => F i - G i) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma add_max (hf : PMWeight u a b w F) (hg : PMWeight u a b v G) :
    PMWeight u a b (fun i => max (w i) (v i)) (fun i => F i + G i) :=
  (hf.of_le (fun _ => le_max_left ..)).add (hg.of_le (fun _ => le_max_right ..))

lemma test (hf : PMWeight u a b w F) {p : I → ℝ[X]}
    (hp : ∀ i, IsTest (a i) (b i) (p i))
    (hn : Moderate u (fun i => (p i).natDegree)) :
    Weight u w (fun i => moment (F i) (p i)) :=
  (hf.tests.reindex (fun i => ⟨i, p i, hp i⟩)).mono (by
    change Poly u (fun i => |u i| + ell (p i).natDegree)
    growth_bound)

lemma head (hf : PMWeight u a b w F) : Weight u w (fun i => F i 0) :=
  (hf.test (fun _ => IsTest.one) (by growth_bound)).congr (fun _ => moment_one_poly _)

/-- Conversely it suffices to prove ordinary weight bounds on moments,
allowing reindexing; take the tautological index set. -/
lemma of_test
    (h : ∀ (J : Type i₀) (v : J → ℝ) (r : J → I), Poly v (fun j => u (r j)) →
      ∀ p : J → ℝ[X], (∀ j, IsTest (a (r j)) (b (r j)) (p j)) →
      Moderate v (fun j => (p j).natDegree) →
      Weight v (fun j => w (r j)) (fun j => moment (F (r j)) (p j))) :
    PMWeight u a b w F :=
  h (PMTest a b) (fun t => |u t.i| + ell t.p.natDegree) (fun t => t.i) (by growth_bound)
    (fun t => t.p) (fun t => t.ok) (by growth_bound)

lemma cases (q : I → Prop)
    (ht : PMWeight (fun i : Subtype q => u i) (fun i => a i) (fun i => b i)
      (fun i => w i) (fun i => F i))
    (hf : PMWeight (fun i : {i // ¬ q i} => u i) (fun i => a i) (fun i => b i)
      (fun i => w i) (fun i => F i)) :
    PMWeight u a b w F :=
  ScaledWeight.cases (fun t => q t.i)
    (ht.tests.reindex (fun t : {t : PMTest a b // q t.i} => ⟨⟨_, t.2⟩, _, t.1.ok⟩))
    (hf.tests.reindex (fun t : {t : PMTest a b // ¬ q t.i} => ⟨⟨_, t.2⟩, _, t.1.ok⟩))

lemma ite (q : I → Prop) [DecidablePred q]
    (hf : PMWeight u a b w F) (hg : PMWeight u a b w G) :
    PMWeight u a b w (fun i => if q i then F i else G i) :=
  cases q ((hf.reindex Subtype.val).congr (fun i => (_root_.ite_eq_left i.2).symm))
    ((hg.reindex Subtype.val).congr (fun i => (_root_.ite_eq_right i.2).symm))

lemma of_surjective {J : Type*} {r : J → I} (hr : Function.Surjective r)
    (hf : PMWeight (fun j => u (r j)) (fun j => a (r j)) (fun j => b (r j)) (fun j => w (r j))
      (fun j => F (r j))) :
    PMWeight u a b w F := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨P, fun ⟨i, p, hp⟩ => ?_⟩
  obtain ⟨j, rfl⟩ := hr i
  exact hP ⟨j, p, hp⟩

lemma of_seq (h : ∀ r : ℕ → I, PMWeight (fun j => u (r j)) (fun j => a (r j))
    (fun j => b (r j)) (fun j => w (r j)) (fun j => F (r j))) :
    PMWeight u a b w F :=
  ScaledWeight.of_seq fun r =>
    (h (fun n => (r n).i)).tests.reindex (fun n => ⟨n, _, (r n).ok⟩)

end PMWeight

section Linear

variable {D : Type*} [Category D] [Preadditive D] [Linear ℝ D] {M N K : D}

@[simp]
lemma moment_const_comp (f : M ⟶ N) (g : Series N K) (p : ℝ[X]) :
    moment (Formal.const f ≫ g) p = f ≫ moment g p := by
  rw [moment_eq_sum, moment_eq_sum]
  simp only [Formal.const_comp_apply, Preadditive.comp_sum, Linear.comp_smul]

@[simp]
lemma moment_comp_const (f : Series M N) (g : N ⟶ K) (p : ℝ[X]) :
    moment (f ≫ Formal.const g) p = moment f p ≫ g := by
  rw [moment_eq_sum, moment_eq_sum]
  simp only [Formal.comp_const_apply, Preadditive.sum_comp, Linear.smul_comp]

lemma moment_smul {R : Type*} [Semiring R] [Linear R D] (c : R)
    (f : Series M N) (p : ℝ[X]) : moment (c • f) p = c • moment f p := by
  have h := moment_const_comp (c • 𝟙 M) f p
  simpa only [Formal.const_smul, Formal.const_id, Linear.smul_comp, Category.id_comp] using h

lemma moment_map {D' : Type*} [Category D'] [Preadditive D'] [Linear ℝ D']
    (H : D ⥤ D') [H.Additive] [H.Linear ℝ] (f : Series M N) (p : ℝ[X]) :
    moment ((Formal.map H).map f) p = H.map (moment f p) := by
  rw [moment_eq_sum, moment_eq_sum]
  simp

end Linear

omit [∀ i, CostCat (C i)] in
lemma PMWeight.map_iff {D : I → Type*} [∀ i, Category (D i)] [∀ i, Preadditive (D i)]
    [∀ i, Linear ℝ (D i)] [∀ i, CostCat (D i)] (H : ∀ i, C i ⥤ D i)
    [∀ i, (H i).Additive] [∀ i, (H i).Linear ℝ] :
    PMWeight u a b w (fun i => (Formal.map (H i)).map (F i)) ↔
      Weight (fun t : PMTest a b => |u t.i| + ell t.p.natDegree)
        (fun t => w t.i) (fun t => (H t.i).map (moment (F t.i) t.p)) := by
  rw [PMWeight.iff]
  exact ⟨fun h => h.congr (fun t => moment_map (H t.i) (F t.i) t.p),
    fun h => h.congr (fun t => (moment_map (H t.i) (F t.i) t.p).symm)⟩

namespace PMWeight

section SMul

variable {𝕜 : Type*} [RCLike 𝕜] [∀ i, Linear 𝕜 (C i)] [∀ i, CostLinear 𝕜 (C i)]
  {c : I → 𝕜}

lemma smul (hf : PMWeight u a b w F) (hc : ∀ i, ‖c i‖ ≤ Real.exp (v i)) :
    PMWeight u a b (fun i => v i + w i) (fun i => c i • F i) :=
  (hf.tests.smul (fun t => hc t.i)).congr (fun _ => (moment_smul ..).symm)

lemma smul_moderate (hf : PMWeight u a b w F) (hc : Moderate u (fun i => ‖c i‖)) :
    PMWeight u a b w (fun i => c i • F i) := by
  refine (hf.smul ?_).of_le_add hc.ell (fun _ => (add_comm ..).le)
  intro i
  rw [exp_ell, abs_norm]
  exact le_add_of_nonneg_left zero_le_one

end SMul

variable [∀ i, CostLinear ℝ (C i)]

/-- Exponential times a constant. -/
lemma atom {f : ∀ i, A i ⟶ B i} (t : I → ℝ) (hf : Weight u w f) :
    PMWeight u t t w (fun i => Formal.atom (t i) (f i)) := by
  apply of_test
  intro J v r hu p hp _
  exact ((((hf.reindex r).mono hu).smul (b := fun _ => 0) (a := fun j => (p j).eval (t (r j)))
      (by simpa using fun j => hp j _ ⟨le_rfl, le_rfl⟩)).of_le (fun _ => (zero_add _).le)).congr
    (fun _ => (moment_atom ..).symm)

lemma const {f : ∀ i, A i ⟶ B i} (hf : Weight u w f) :
    PMWeight u (fun _ => 0) (fun _ => 0) w (fun i => Formal.const (f i)) :=
  (atom _ hf).congr (fun _ => Formal.atom_zero_time ..)

lemma time (t : I → ℝ) :
    PMWeight u t t (fun _ => 0) (fun i => Formal.time (A i) (t i)) :=
  atom t ScaledWeight.id

lemma id :
    PMWeight u (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun i => 𝟙 (Formal.of (A i))) :=
  const ScaledWeight.id

lemma test_bound (hf : PMWeight u a b w F) {p : I → ℝ[X]}
    (hp : ∀ i x, x ∈ Set.Icc (a i) (b i) → |(p i).eval x| ≤ Real.exp (v i))
    (hn : Moderate u (fun i => (p i).natDegree)) :
    Weight u (fun i => v i + w i) (fun i => moment (F i) (p i)) := by
  have h := hf.test (fun i => IsTest.of_bound_const _ (Real.exp_pos _) (hp i)) ?_
  · refine (h.smul (a := fun i => Real.exp (v i)) (b := v) ?_).congr (fun i => ?_)
    · simp [abs_of_pos (Real.exp_pos _)]
    · rw [map_smul, smul_inv_smul₀ (Real.exp_pos _).ne']
  · refine hn.of_le' (fun i => ?_)
    simp only [Nat.abs_cast, Nat.cast_le]
    exact natDegree_smul_le ..

lemma test_moderate (hf : PMWeight u a b w F) {p : I → ℝ[X]}
    (hc : Moderate u v)
    (hp : ∀ i x, x ∈ Set.Icc (a i) (b i) → |(p i).eval x| ≤ v i)
    (hn : Moderate u (fun i => (p i).natDegree)) :
    Weight u w (fun i => moment (F i) (p i)) := by
  refine (hf.test_bound ?_ hn).of_le_add hc.ell (fun _ => (add_comm ..).le)
  intro i x hx
  rw [exp_ell]
  exact (hp i x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

open Filter Topology in
/-- Moments annihilate the polynomial kernel of restriction to the support.
Use `test_bound` with arbitrarily negative weights. -/
lemma moment_eq_zero (hf : PMWeight u a b w F) (i : I) (p : ℝ[X])
    (hp : ∀ x ∈ Set.Icc (a i) (b i), p.eval x = 0) :
    moment (F i) p = 0 := by
  obtain ⟨P, hP⟩ := weight_iff.mp <|
    (hf.reindex (fun _ : ℝ => i)).test_bound (p := fun _ => p) (v := fun r => r)
      (fun _ x hx => by simp [hp x hx, (Real.exp_pos _).le]) (Moderate.const ..)
  have h0 := ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero
  rw [ENNReal.ofReal_zero] at h0
  refine ocost_sep _ (fun t => nonpos_iff_eq_zero.mp (ge_of_tendsto h0 ?_))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
  simpa using hP ((t - P (|u i| + h)) - w i) h hh

lemma eq_zero (hf : PMWeight u a b w F) (i : I) (hi : b i < a i) :
    F i = 0 :=
  moment_ext fun p => by
    rw [map_zero, LinearMap.zero_apply]
    exact hf.moment_eq_zero i p (fun _ hx => (hi.not_ge (hx.1.trans hx.2)).elim)

lemma eq_atom (hf : PMWeight u a b w F) (i : I) (hi : b i ≤ a i) :
    F i = Formal.atom (a i) (F i 0) := by
  refine moment_ext fun p => ?_
  rw [moment_atom, ← moment_one_poly (F i), ← map_smul, ← sub_eq_zero, ← map_sub]
  refine hf.moment_eq_zero i _ (fun x hx => ?_)
  have : x = a i := (hx.2.trans hi).antisymm hx.1
  simp [this, eval_smul]

end PMWeight
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
