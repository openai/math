module

public import OAI.NumberTheory.Langlands.AG.ExactPair.Abelian
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Order.Filter.AtTopBot.Basic
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.GComparison
public import OAI.NumberTheory.Langlands.AG.BivReal
public import OAI.NumberTheory.Langlands.AG.QC.Abelian
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import Mathlib.Tactic.Abel
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Acceptance transfer of Chow relations by additive weights
-/

@[expose] public section

noncomputable section

/-!
## Resolution extension for additive invariants

Common refinement proof. For use on coherent sheaves with syzygy-length
filtration, blocks the bundles (stage zero). Downstream use in
`OAI.NumberTheory.Langlands.LatticeModifications.EarnAPI`: relating Chow equations to tangent Dzero.
-/

namespace OAI.NumberTheory.Langlands.AG.Accept

open _root_.CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C]
  {X Y Z K B D : C}

section

lemma slice {f : X ⟶ Y} {g : Y ⟶ Z} (s : SEPair f g)
    {a : D ⟶ Y} {b : D ⟶ B} {h : B ⟶ Z} (pb : IsPullback a b g h) :
    ∃ r : X ⟶ D, SEPair r b := by
  have := s.epi_g
  have := s.mono_f
  obtain ⟨r, ra, rb⟩ := pb.exists_lift f 0 (by rw [s.zero, zero_comp])
  refine ⟨r, ExactPair.of_kernel_condition rb ?_, mono_of_mono_fac ra,
    Abelian.epi_snd_of_isLimit _ _ pb.isLimit⟩
  have e : (kernel.ι b ≫ a) ≫ g = 0 := by
    rw [Category.assoc, pb.w, kernel.condition_assoc, zero_comp]
  have eq : s.lift _ e ≫ r = kernel.ι b :=
    pb.hom_ext (by rw [Category.assoc, ra, s.lift_f])
      (by rw [Category.assoc, rb, comp_zero, kernel.condition])
  rw [← eq, Category.assoc, cokernel.condition, comp_zero]

lemma joint {f : X ⟶ Y} {g : Y ⟶ Z} (s : SEPair f g)
    {i : K ⟶ B} {u : B ⟶ Y} (t : SEPair i u)
    {a : D ⟶ B} (r : SEPair a (u ≫ g)) :
    ∃ j : K ⟶ D, ∃ b : D ⟶ X, SEPair j b := by
  have := r.mono_f
  have := s.mono_f
  let b := s.lift (a ≫ u) (by rw [Category.assoc, r.zero])
  have pb : IsPullback a b u f := by

    have e : b ≫ f = a ≫ u := s.lift_f ..
    refine .mk' e.symm (fun _ _ _ h _ => (cancel_mono a).1 h) ?_
    intro T p q w
    have h : p ≫ u ≫ g = 0 := by
      rw [← Category.assoc, w, Category.assoc, s.zero, comp_zero]
    refine ⟨r.lift _ h, r.lift_f .., ?_⟩
    rw [← cancel_mono f, Category.assoc, e, r.lift_f_assoc, w]
  obtain ⟨j,h⟩ := slice t pb
  exact ⟨j,b,h⟩

end

/-- A filtration admitting resolutions by stage-zero blocks. -/
structure Ladder (T : C → Prop) where
  stage : ℕ → C → Prop
  mono : Monotone stage
  total {X : C} : T X ↔ ∃ n, stage n X
  extension {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    SEPair f g → T X → T Z → T Y
  cover {X : C} : T X → ∃ (B : C), stage 0 B ∧ ∃ u : B ⟶ X, Epi u
  descend {n : ℕ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    SEPair f g → stage 0 Y → stage (n+1) Z → stage n X

namespace Ladder

variable {T : C → Prop} (P : Ladder T) {n : ℕ}
  {A : Type*} [AddCommGroup A]
  {w : C → A}

lemma over (x : P.stage n X) : T X :=
  P.total.mpr ⟨_, x⟩

lemma next (x : P.stage n X) : P.stage (n+1) X := P.mono (Nat.le_succ _) X x
lemma start (x : P.stage 0 X) (n) : P.stage n X := P.mono (Nat.zero_le _) X x

variable (h : K0.IsAdditive (P.stage n) w)

include h in
lemma compare (z : P.stage (n+1) Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} (s : SEPair f g) (x : P.stage n X) (y : P.stage n Y)
    {a : D ⟶ B} {u : B ⟶ Y} (r : SEPair a (u ≫ g))
    (b : P.stage 0 B) [Epi u] :
    w Y - w X = w B - w D := by
  have d := P.descend r b z
  have t := SEPair.kernel u
  have k := P.descend t b (P.next y)
  obtain ⟨_, _, h'⟩ := joint s t r
  rw [h.rel' t k (P.start b n) y, h.rel' h' k d x]
  abel

include h in
lemma unique (z : P.stage (n+1) Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} (s : SEPair f g) (x : P.stage n X) (y : P.stage n Y)
    {f' : D ⟶ B} {g' : B ⟶ Z} (s' : SEPair f' g') (d : P.stage n D) (b : P.stage n B) :
    w Y - w X = w B - w D := by
  have := s.epi_g
  have := s'.epi_g
  obtain ⟨_, t⟩ := slice s (IsPullback.of_hasPullback g g')
  obtain ⟨W, w', v, ev⟩ := P.cover (P.extension t (P.over x) (P.over b))
  let u := v ≫ pullback.fst _ _
  let u' := v ≫ pullback.snd _ _
  have e : u ≫ g = u' ≫ g' := by simp [u,u', pullback.condition]
  have k := SEPair.kernel (u ≫ g)
  rw [P.compare h z s x y k w']
  exact (P.compare h z s' d b (u := u') (by rw [← e]; exact k) w').symm

lemma present (z : P.stage (n+1) Z) :
    ∃ X Y, P.stage n X ∧ P.stage n Y ∧ ∃ (f : X ⟶ Y) (g : Y ⟶ Z), SEPair f g := by
  obtain ⟨Y,y,g,e⟩ := P.cover (P.over z)
  have t := SEPair.kernel g
  exact ⟨_, Y, P.descend t y z, P.start y n, _, _, t⟩

include h in
lemma step : ∃ w', K0.IsAdditive (P.stage (n+1)) w' ∧
    ∀ X, P.stage n X → w' X = w X := by
  have lift (Z : C) : ∃ v, P.stage (n+1) Z → ∀ {X Y} {f : X ⟶ Y} {g : Y ⟶ Z},
      SEPair f g → P.stage n X → P.stage n Y → v = w Y - w X := by
    by_cases z : P.stage (n+1) Z
    · obtain ⟨X,Y,x,y,_,_,s⟩ := P.present z
      exact ⟨_, fun _ _ _ _ _ => P.unique h z s x y⟩
    · exact ⟨0, fun zz => (z zz).elim⟩
  choose w' eq using lift
  refine ⟨w', ⟨?_, ?_⟩, ?_⟩
  · intro X Y x y e
    obtain ⟨D,B,d,b,f,g,s⟩ := P.present x
    have r : SEPair f (g ≫ e.hom) :=
      s.of_iso (Iso.refl _) (Iso.refl _) e (by simp) (by simp)
    rw [eq _ x s d b, eq _ y r d b]
  · intro S se x y z
    have s := SEPair.of se
    have := s.epi_g
    obtain ⟨B,b,u,eu⟩ := P.cover (P.over y)
    have t := SEPair.kernel u
    have r := SEPair.kernel (u ≫ S.g)
    have k := P.descend t b y
    have d := P.descend r b z
    obtain ⟨_, _, h'⟩ := joint s t r
    rw [eq _ y t k (P.start b n), eq _ z r d (P.start b n), eq _ x h' k d]
    abel
  · intro Z z
    obtain ⟨X,Y,x,y,_,_,s⟩ := P.present (P.next z)
    rw [eq _ (P.next z) s x y, h.rel' s x y z]
    abel

/-- Every additive invariant of blocks extends. -/
lemma expand (h₀ : K0.IsAdditive (P.stage 0) w) :
    ∃ w', K0.IsAdditive T w' ∧ ∀ X, P.stage 0 X → w' X = w X := by
  let u : (n : ℕ) → {v : C → A // K0.IsAdditive (P.stage n) v} :=
    Nat.rec ⟨w,h₀⟩ fun _ v => ⟨(P.step v.2).choose, (P.step v.2).choose_spec.1⟩
  have uc {X} {n m} (x : P.stage n X) (le : n ≤ m) : (u m).1 X = (u n).1 X := by
    induction m, le using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      exact ((P.step (u i).2).choose_spec.2 X (P.mono hi X x)).trans ih
  have lift (X : C) : ∃ v, ∀ n, P.stage n X → v = (u n).1 X := by
    by_cases x : T X
    · obtain ⟨n,x⟩ := P.total.mp x
      refine ⟨(u n).1 X, fun i y => ?_⟩
      rcases le_total n i with l|l
      · exact (uc x l).symm
      · exact uc y l
    · exact ⟨0, fun _ y => (x (P.over y)).elim⟩
  choose v eq using lift
  refine ⟨v, ⟨?_, ?_⟩, fun X x => eq X 0 x⟩
  · intro X Y x y e
    obtain ⟨n,x⟩ := P.total.mp x
    obtain ⟨m,y⟩ := P.total.mp y
    have x' := P.mono (le_max_left n m) _ x
    have y' := P.mono (le_max_right n m) _ y
    rw [eq _ _ x', eq _ _ y']
    exact (u _).2.iso x' y' e
  · intro S s x y z
    obtain ⟨n,x⟩ := P.total.mp x
    obtain ⟨m,y⟩ := P.total.mp y
    obtain ⟨i,z⟩ := P.total.mp z
    have x' := P.mono (le_max_left n (max m i)) _ x
    have y' := P.mono ((le_max_left m i).trans (le_max_right n _)) _ y
    have z' := P.mono ((le_max_right m i).trans (le_max_right n _)) _ z
    rw [eq _ _ x', eq _ _ y', eq _ _ z']
    exact (u _).2.rel s x' y' z'

end OAI.NumberTheory.Langlands.AG.Accept.Ladder

/-!
## Polarization by exponential stencils
-/

namespace OAI.NumberTheory.Langlands.AG.Accept

open Filter

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]

lemma read_coeff (M : Submodule K V) (n : ℕ) (v : ℕ → V)
    (h : ∀ t : ℕ, (∑ i ∈ Finset.range n, (t : K) ^ i • v i) ∈ M)
    {m : ℕ} (lt : m < n) : v m ∈ M := by
  rw [← Submodule.Quotient.mk_eq_zero M, ← Module.forall_dual_apply_eq_zero_iff K]
  intro g
  have e : (fun i : Fin n => g (M.mkQ (v i))) = 0 := by
    refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
      ((Nat.cast_injective (R := K)).comp Fin.val_injective) ?_
    intro j
    have e : g (M.mkQ (∑ i ∈ Finset.range n, ((j : ℕ) : K) ^ i • v i)) = 0 := by
      rw [show M.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero M).mpr (h _), map_zero]
    rw [← Fin.sum_univ_eq_sum_range] at e
    simpa only [Function.comp_apply, map_sum, map_smul, smul_eq_mul] using e
  exact congrFun e ⟨m,lt⟩

variable {A : Type*} [CommRing A] [Algebra K A]

/-- Powers of elements of any additive submonoid span the algebra generated. -/
lemma powers_span (S : AddSubmonoid A) (M : Submodule K A)
    (h : ∀ x ∈ S, ∀ n : ℕ, x ^ n ∈ M)
    {x : A} (hx : x ∈ Algebra.adjoin K (S : Set A)) : x ∈ M := by
  suffices ∀ y ∈ S, ∀ n : ℕ, x * y ^ n ∈ M by simpa using this 0 S.zero_mem 0
  induction hx using Algebra.adjoin_induction generalizing M with
  | algebraMap r =>
    intro y hy n
    rw [← Algebra.smul_def]
    exact M.smul_mem _ (h y hy n)
  | add x z _ _ ih jh =>
    intro y hy n
    rw [add_mul]
    exact M.add_mem (ih M h y hy n) (jh M h y hy n)
  | mul x z _ _ ih jh =>
    intro y hy n
    rw [mul_assoc]
    exact jh (M.comap (LinearMap.mul K _ x)) (ih M h) y hy n
  | mem x hx =>
    intro y hy n
    have e := read_coeff M (n+1+1)
      (fun i => ((n+1).choose i : K) • (x ^ i * y ^ (n+1-i)))
      ?_ (m := 1) (by omega)
    · simp at e
      exact (M.smul_mem_iff (by exact_mod_cast Nat.succ_ne_zero n)).mp e
    intro t
    have g := h (t • x + y) (S.add_mem (S.nsmul_mem hx t) hy) (n+1)
    simpa [Algebra.smul_def, nsmul_eq_mul, add_pow, mul_pow, mul_comm, mul_left_comm, mul_assoc] using g

/-- A family of linear tests containing all exponentials
to increasing order detects arbitrary words in measured lines. -/
lemma stencil (S : AddSubmonoid A) (M : ℕ → Submodule K A)
    (h : ∀ᶠ d in atTop, ∀ x ∈ S,
      (∑ i ∈ Finset.range d, (i.factorial : K)⁻¹ • x ^ i) ∈ M d)
    {x : A} (hx : x ∈ Algebra.adjoin K (S : Set A)) :
    ∀ᶠ d in atTop, x ∈ M d := by
  let N : Submodule K A :=
    { carrier := {z | ∀ᶠ d in atTop, z ∈ M d}
      zero_mem' := Eventually.of_forall fun d => (M d).zero_mem
      add_mem' := fun u v => Eventually.mp u (Eventually.mono v fun d hd hu =>
        (M d).add_mem hu hd)
      smul_mem' := fun t _ h => Eventually.mono h fun d hd => (M d).smul_mem t hd }
  refine powers_span S N ?_ hx
  intro y hy n
  show ∀ᶠ d in atTop, _
  filter_upwards [h, eventually_gt_atTop n] with d hd hn
  have e := read_coeff (M d) d (fun i => (i.factorial : K)⁻¹ • y ^ i) ?_ hn
  · exact ((M d).smul_mem_iff
      (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n))).mp e
  intro t
  have g := hd (t • y) (S.nsmul_mem hy t)
  simpa [Algebra.smul_def, nsmul_eq_mul, mul_pow, mul_comm, mul_left_comm, mul_assoc] using g

variable {B : Type*} [CommRing B] [Algebra K B]

/-- Linear tests matching exponentials of all additive generators with
b-values in an auxiliary vector space. -/
def Shows (K : Type*) [Field K] [Algebra K A] [Algebra K B] (S : AddSubmonoid (A × B)) : Prop :=
  ∀ b, ((0,b) : A × B) ∈ Algebra.adjoin K (S : Set (A × B)) → b = 0

lemma shows (S : AddSubmonoid (A × B))
    (ι : B →ₗ[K] V) (inj : Function.Injective ι)
    (h : ∀ᶠ d in atTop, ∃ f : A →ₗ[K] V, ∀ x ∈ S,
        f (∑ i ∈ Finset.range d, (i.factorial : K)⁻¹ • x.1 ^ i) =
        ι (∑ i ∈ Finset.range d, (i.factorial : K)⁻¹ • x.2 ^ i)) :
    Shows K S := by
  classical
  let f (d : ℕ) := Classical.epsilon fun f : A →ₗ[K] V =>
      ∀ x ∈ S, f (∑ i ∈ Finset.range d, (i.factorial : K)⁻¹ • x.1 ^ i) =
        ι (∑ i ∈ Finset.range d, (i.factorial : K)⁻¹ • x.2 ^ i)
  let M d := LinearMap.ker (f d ∘ₗ LinearMap.fst K A B - ι ∘ₗ LinearMap.snd K A B)
  have mem (d) (x) : x ∈ M d ↔ f d x.1 = ι x.2 := sub_eq_zero

  intro b hb
  suffices ∀ᶠ d in atTop, (0,b) ∈ M d by
    obtain ⟨d,hd⟩ := this.exists
    have e : f d 0 = ι b := (mem ..).mp hd
    exact inj (by rw [← e, map_zero, map_zero])
  refine stencil S M ?_ hb
  filter_upwards [h] with d hd x hx
  rw [mem]
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd]
  exact Classical.epsilon_spec hd x hx

end OAI.NumberTheory.Langlands.AG.Accept

/-!
## Acceptance lens
-/

namespace OAI.NumberTheory.Langlands.AG.Accept

open _root_.CategoryTheory Filter Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Uniform truncated-exponential formula. -/
def Exposes (X : Space k) [Good X] : Prop :=
  ∀ᶠ d in atTop, ∀ L : QC.Line X,
    A.cap (𝟙 X) (∑ i ∈ Finset.range d, (i.factorial : ℚ)⁻¹ • c1 L ^ i) (rrClass X) =
      G.rr X (G.cl _ L.sheaf)

/-- Existence of a resolution ladder by bundles. -/
def SmoothBlocks (X : Space k) [QP X] : Prop :=
  ∃ P : Ladder (QC.CohOn (Set.univ : Set X.Pt)), P.stage 0 = QC.IsBundle

variable {X : Space k} [QP X] [Good X] [GComparison k]

def blink : A X →ₗ[ℚ] G.all X :=
  (G.rrEquiv X).symm.toLinearMap ∘ₗ
    (A.cap (𝟙 X)).toLinearMap.flip (rrClass X)

lemma Exposes.blink_eq (exp : Exposes X) :
    ∀ᶠ d in atTop, ∀ L : QC.Line X,
      blink (∑ i ∈ Finset.range d, (i.factorial : ℚ)⁻¹ • c1 L ^ i) = G.cl _ L.sheaf := by
  filter_upwards [exp] with d hd L
  exact (congrArg (G.rrEquiv X).symm (hd L)).trans (G.rrEquiv_symm_rr _)

variable {B D : Type*} [CommRing B] [Algebra ℝ B]
  [AddCommGroup D] [Module ℝ D] [Module ℚ D]

lemma SmoothBlocks.shows (r : SmoothBlocks X) (exp : Exposes X)
    (S : AddSubmonoid (RA X × B)) (ι : B →ₗ[ℝ] D) (inj : Function.Injective ι)
    (wh : ∀ d, ∃ w : QC X → D, K0.IsAdditive QC.IsBundle w ∧
      ∀ x ∈ S, ∃ L : QC.Line X, RA.of (c1 L) = x.1 ∧
        w L.sheaf = ι (∑ i ∈ Finset.range d, (i.factorial : ℝ)⁻¹ • x.2 ^ i)) :
    Shows ℝ S := by
  refine Accept.shows S ι inj ?_
  filter_upwards [exp.blink_eq] with d hd
  obtain ⟨P, hP⟩ := r
  obtain ⟨w, hw, h⟩ := wh d
  rw [← hP] at hw
  obtain ⟨w', hw', agree⟩ := P.expand hw
  obtain ⟨m, mm⟩ := K0.exists_lift hw'
  rw [hP] at agree
  refine ⟨(m ∘ₗ blink).liftBaseChange ℝ, fun x hx => ?_⟩
  obtain ⟨L,e,p⟩ := h x hx
  have g := L.isLine.isBundle

  have re : RA.of (∑ i ∈ Finset.range d, (i.factorial : ℚ)⁻¹ • c1 L ^ i) =
      ∑ i ∈ Finset.range d, (i.factorial : ℝ)⁻¹ • x.1 ^ i := by
    simp only [map_sum, map_smul, map_pow, e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← IsScalarTower.algebraMap_smul ℝ]
    simp
  rw [← re, ← p, ← agree L.sheaf g, ← mm _ g.isFinite.cohOn]
  exact (LinearMap.liftBaseChange_one_tmul ℝ (m ∘ₗ blink) _).trans (congrArg m (hd L))

end OAI.NumberTheory.Langlands.AG.Accept
