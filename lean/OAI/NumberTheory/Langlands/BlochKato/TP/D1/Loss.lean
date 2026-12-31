module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Spread
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Gush
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Coker
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unit-digit estimates at transfer scale

Only inequalities needed. The doubled normalization is bounded by 4/precision.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped Topology ENNReal
open Scale
open scoped Tower

variable {E : Point} (T : Zoom E) {X Y : Tower E.R} {p : ℕ}

lemma per_digit (hx : X.Budget p) (m : ℕ) : E.length (X.X m) ≤ m * E.length (X.X 1) := by
  induction m with
  | zero =>
    have := hx.step.subsingleton_zero
    rw [E.length_subsingleton]; exact bot_le
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ (E.length _), ← E.length_range_add_length_ker
        (X.down (Nat.succ_pos n)), (hx.step.exact n).linearMap_ker_eq,
      E.length_range_of_injective _ (hx.step.inj n)]
    exact add_le_add (E.length_submodule_le _) ih

lemma miss_index {A B : Type} [AddCommGroup A] [Module E.R A] [AddCommGroup B] [Module E.R B]
    (f : A →ₗ[E.R] B) :
    miss E f + E.length A = E.length B + E.length f.ker := by
  rw [← E.length_range_add_length_ker f, ← add_assoc, miss, E.length_quotient]
  have h := E.h_add_length (le_top (a:=f.range))
  rw [E.length_top] at h
  rw [← h]
  rfl

lemma per_miss (f : X ⟶t Y) (hx : X.Flat p) (hy : Y.Flat p)
    (fin : E.length (X.X 1) ≠ ⊤) (m : ℕ) :
    miss E (f.f m) ≤ m * miss E (f.f 1) := by
  apply (ENNReal.add_le_add_iff_right (hx.length_ne fin m)).mp
  rw [miss_index, hy.length_eq, hx.length_eq, ← mul_add, miss_index, mul_add]
  exact add_le_add le_rfl (per_digit (f.ker_budget hx hy.budget) m)

variable [Fact p.Prime]

lemma bounded_double (Z : ℕ → Type) [∀ m, AddCommGroup (Z m)] [∀ m, Module E.R (Z m)]
    {r : ℝ≥0∞} (h : ∀ m, E.length (Z m) ≤ m * r) :
    T.target.length (Double T (Z <| height p ·)) ≤ 4 * r := by
  apply le_of_tendsto (tendsto_double T _)
  refine Eventually.of_forall fun i => (mul_le_mul' le_rfl (h _)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul' _ le_rfl
  change 2 * weight i * height p i ≤ 4
  calc
    _ ≤ 2 * weight i * (2 * ENNReal.ofReal (unit i)) := by
      apply mul_le_mul' le_rfl
      have g : (height p i : ℝ) ≤ 2 * unit i := by
        rw [unit_eq]
        have t : (height p i : ℝ) ≤ i+1 := by
          exact_mod_cast height_le (Fact.out (p:=p.Prime)).one_lt i
        nlinarith [Real.log_two_gt_d9]
      simpa [ENNReal.ofReal_mul] using ENNReal.ofReal_le_ofReal g
    _ = 4 * (weight i * ENNReal.ofReal (unit i)) := by ring
    _ = 4 := by rw [weight_cancel,mul_one]

lemma loss_ker (f : X ⟶t Y) (hx : X.Flat p) (hy : Y.Flat p) :
    T.target.length (twice T (fun i => f.f (height p i))).ker ≤ 4 * E.length (f.f 1).ker := by
  rw [twice_ker]
  exact bounded_double T (fun m => (f.f m).ker) (per_digit (f.ker_budget hx hy.budget))

lemma loss_miss (f : X ⟶t Y) (hx : X.Flat p) (hy : Y.Flat p)
    (fin : E.length (X.X 1) ≠ ⊤) :
    miss T.target (twice T (fun i => f.f (height p i))) ≤ 4 * miss E (f.f 1) := by
  rw [miss, twice_coker]
  exact bounded_double T (fun m => Y.X m ⧸ (f.f m).range) (per_miss f hx hy fin)

lemma loss_fin (hx : X.Flat p) (fin : E.length (X.X 1) ≠ ⊤) :
    T.target.length (Double T (fun i => X.X (height p i))) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) fin)
    (bounded_double T (fun m => X.X m) (per_digit hx.budget))

omit [Fact p.Prime] in
lemma loss_stone (hx : X.Flat p) (fin : E.length (X.X 1) ≠ ⊤) :
    T.target.Stone (Double T (fun i => X.X (height p i))) :=
  Point.Stone.pi fun _ => (T.thick (Eventually.of_forall <| fun _ => hx.length_ne fin _)).stone

private abbrev multiple (X : Tower E.R) (p m : ℕ) :
    X.X m →ₗ[E.R] X.X m := p • LinearMap.id

omit [Fact p.Prime] in
private lemma multiple_miss (hx : X.Flat p) (m : ℕ) :
    miss E (multiple X p m) ≤ E.length (X.X 1) := by
  cases m with
  | zero =>
    have := hx.step.subsingleton_zero
    rw [miss, E.length_subsingleton]
    exact bot_le
  | succ n =>
    refine le_trans ?_ (miss_exact _ (hx.step.exact n))
    rw [miss,miss,E.length_quotient,E.length_quotient]
    refine E.h_mono (Set.Subset.refl _) ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := hx.epi (Nat.le_succ n) x
    exact ⟨y,(hx.step.u_down n y).symm⟩

omit [Fact p.Prime] in
lemma invert_digit (hx : X.Flat p) (fin : E.length (X.X 1) ≠ ⊤) (k : ℕ) :
    Surjective (twice T (fun i => p^k • LinearMap.id (M := X.X (height p i)))) := by
  let f := fun i => multiple X p (height p i)
  have van : miss T.target (twice T f) = 0 := by
    rw [miss,twice_coker]
    apply le_zero_iff.mp
    have e := ENNReal.Tendsto.mul_const (weight_tendsto.add weight_tendsto) (.inr fin)
    rw [add_zero,zero_mul] at e
    refine le_of_tendsto_of_tendsto' (tendsto_double T _) e (fun i => ?_)
    rw [two_mul]
    exact mul_le_mul' le_rfl (multiple_miss hx _)
  have sur : Surjective (twice T f) := by
    have s := loss_stone T hx fin
    rw [miss,T.target.length_quotient] at van
    exact fun y => s.reflect (s.linear_range _) van (Set.mem_univ y)
  induction k with
  | zero =>
    apply twice_epi
    intro i y
    exact ⟨y,by simp⟩
  | succ k ih =>
    intro y
    obtain ⟨x,rfl⟩ := ih y
    obtain ⟨z,rfl⟩ := sur x
    refine ⟨z, Eq.symm (twice_tri T ?_ z)⟩
    intro i v
    exact (pow_succ p k ▸ (mul_smul (p^k) p v).symm)

omit [Fact p.Prime] in
/-- If two images jointly cover a fixed multiple at every layer,
they cover after transfer. -/
lemma loss_generate {A B C : ℕ → Type}
    [∀ i, AddCommGroup (A i)] [∀ i, Module E.R (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module E.R (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module E.R (C i)]
    (hx : X.Flat p) (fin : E.length (X.X 1) ≠ ⊤)
    (f : ∀ i, X.X (height p i) →ₗ[E.R] C i)
    (g : ∀ i, A i →ₗ[E.R] C i) (h : ∀ i, B i →ₗ[E.R] C i) (k : ℕ)
    (get : ∀ i x, ∃ a b, p^k • f i x = g i a + h i b)
    (x) : ∃ a b, twice T f x = twice T g a + twice T h b := by
  obtain ⟨x,rfl⟩ := invert_digit T hx fin k x
  rw [← LinearMap.comp_apply, twice_comp]
  generalize hf : (fun i => (f i).comp (p^k • LinearMap.id)) = r
  have step (bc) : ∃ a b, T.lin r (x bc) = T.lin g a + T.lin h b := by
    have : T.lin r (x bc) ∈ (T.lin g).range ⊔ (T.lin h).range := by
      rw [← T.submodule_range, ← T.submodule_range, ← T.submodule_sup]
      exact (T.rep_lin r (x bc)).mono fun ω e => by
        rw [e,← hf]
        simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,map_nsmul]
        obtain ⟨a,b,h⟩ := get _ (T.rep (x bc) ω)

        exact Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,h.symm⟩
    obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,t⟩ := Submodule.mem_sup.mp this
    exact ⟨_,_,t.symm⟩
  choose a b h using step
  exact ⟨a,b,funext h⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
