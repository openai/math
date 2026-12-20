module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stock
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Maps

/-! Running families of validation jobs. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

variable {c : Scale} {I K : Type}

/-- Reports by base `I`. -/
@[oom_inline] abbrev Form (c : Scale) (I K : Type) := I → Report c K

variable {Y : Type} [Fintype Y]

/-- Sum lane contributions into reports (mod radix; we'll use with sums fitting). -/
def fill (c : Scale) (f : I × Y → K → ℕ) : Form c I K :=
  fun i k => ⟨(∑ y, f (i, y) k) % rad c, Nat.mod_lt _ (by oom)⟩

lemma fill_eq (c : Scale) (f : I × Y → K → ℕ) (i : I) (k : K)
    (h : (∑ y, f (i, y) k) < rad c) :
    (fill c f i k).val = ∑ y, f (i, y) k := Nat.mod_eq_of_lt h

lemma claims_iff (test : I → Y → Mark K) (form : Form c I K)
    (hf : ∀ i k, (form i k).val = ∑ y, (test i y).2 k) (r : Form c I K) :
    (∀ i, Claims (test i) (r i)) ↔ (∀ z : I × Y, (test z.1 z.2).1) ∧ r = form := by
  constructor
  · intro h
    refine ⟨fun z => (h z.1).1 z.2, ?_⟩
    ext i k
    exact ((h i).2 k).trans (hf i k).symm
  · rintro ⟨h, rfl⟩ i
    exact ⟨fun y => h (i, y), hf i⟩

/-- Aggregate across bases. -/
def roll [Fintype I] (r : Form c I K) (k : K) := ∑ i, (r i k).val

lemma roll_eq [Fintype I] (f : I × Y → K → ℕ) (form : Form c I K)
    (hf : ∀ i k, (form i k).val = ∑ y, f (i, y) k) (k) :
    roll form k = ∑ z, f z k := by
  rw [Fintype.sum_prod_type]
  simp only [roll, hf]

@[oom_hint] lemma roll_bound [Fintype I] (r : Form c I K) (k : K) :
    roll r k ≤ Nat.card I * rad c := by unfold roll; oom

variable {A S : Type} [Fintype S]

@[wire_rule] lemma inner_gates : Gates (@inner c) (c.h ^ 8) := by
  unfold inner Fin.natAdd
  wire; oom

namespace Validator

variable (v : Validator c A S K)

/-- Issue validator jobs (one per base). -/
def jobs (args : I → A) (r : Form c I K) (src : I → S → c.Inner) : I → c.Job :=
  fun i => v.job (args i) (r i) (src i)

/-- Circuit using bulk lookup for keys: reports and parameters short; source addresses
needn't be. -/
lemma jobs_gates [Fintype I] [Bus A] [Finite (Pin A)] [Finite K]
    (small : 2 * width (A × Report c K) ≤ c.h)
    (bases : Nat.card I ≤ c.E / c.H * c.p ^ 8) :
    Gates (fun p : (I → A) × Form c I K × (I → S → c.Inner) =>
      v.jobs p.1 p.2.1 p.2.2) (toll c ⌜200000⌝) := by
  change Gates (fun p : (I → A) × Form c I K × (I → S → c.Inner) =>
    let keys := tabulate c v.key (fun i => (p.1 i, p.2.1 i)) small
    fun i => (⟨v.ports.size, keys i, fun j => inner (p.2.2 i (v.ports.name j))⟩ : c.Job)) _
  wire; oom

end Validator

/-- Job product (without summing out scratch). -/
def verdict [Fintype I] (d : c.Dictionary) (x : c.Exterior) (u : c.Scratch)
    (jobs : I → c.Job) : ℚ :=
  ∏ i, ((jobs i).eval d x u : ℚ)

lemma yes_and (P Q : Prop) : yes (P ∧ Q) = yes P * yes Q := by
  by_cases h : P <;> simp [h, yes]

lemma verdict_concat {J : Type} [Fintype I] [Fintype J] (d : c.Dictionary) (x u)
    (a : I → c.Job) (b : J → c.Job) :
    verdict d x u (concat a b) = verdict d x u a * verdict d x u b := by
  rw [verdict, Fintype.prod_sum_type]; rfl

lemma audit_eq [Fintype I] (d : c.Dictionary) (x u) (P : Prop) (jobs : I → c.Job) :
    audit d x u (P, jobs) = yes P * verdict d x u jobs := by
  by_cases h : P <;> simp [audit, verdict, h, yes]

/-- Job verdict in terms of abstract marks as long as scratch access matches. -/
lemma Validator.Need.eval {v : Validator c A S K}
    {test : A → Y → (S → Bits c.q) → Mark K} {d}
    (h : v.Need test d) [Fintype I] (x u args r src)
    (raw : I → Y → Mark K)
    (eqn : ∀ i y, test (args i) y (u ∘ src i) = raw i y) :
    verdict d x u (v.jobs args r src) = yes (∀ i, Claims (raw i) (r i)) := by
  unfold Validator.Need at h
  simp_rw [verdict, Validator.jobs, h, cast_bitSign, eqn, prod_yes]

/-- Reindex a sum supported on uniquely constructed branches. -/
lemma sum_pay {B D : Type} [Fintype B] [Fintype D]
    (write : D → B) (decode : B → D) (left : Function.LeftInverse decode write)
    (wins : D → Prop) (value : B → ℚ) :
    (∑ b, if wins (decode b) ∧ b = write (decode b) then value b else 0) =
      ∑ d, if wins d then value (write d) else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun b _ => decode b) (fun d _ => write d) ?_ ?_ ?_ ?_ ?_
    <;> simp [left _]
    <;> grind

lemma short_of_width (B : Type) [Bus B] [Finite (Pin B)] (n : ℕ) (h : width B ≤ n) :
    Nat.clog 2 (Nat.card B) ≤ n := by oom [Bus.card B]

/-- Recover the last field of a private word. -/
def field {B D : Type} (write : B × D ↪ Word c) (defaultVal : D) : Word c → D :=
  Function.extend write Prod.snd fun _ => defaultVal

lemma field_write {B D : Type} (write : B × D ↪ Word c) (e : D) (b : B) (d : D) :
    field write e (write (b, d)) = d := write.injective.extend_apply ..

end OAI.NumberTheory.HeckeWeil.Flats.Press
