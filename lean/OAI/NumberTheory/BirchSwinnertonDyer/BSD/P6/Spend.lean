module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Layers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.EpochBudget

/-!
# Strict depth levels and precision

Budgets and maneuvers use linear geometry throughout. The quantities
(depth, height, precision) in actual slots must be controlled in this
stricter regime, to buy a legal pole.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}

namespace P6

variable {u : I → ℝ} {v : J → ℝ} {w : K → ℝ} {r : J → I}

/-- A depth level of exponential-linear bound. -/
@[ext] structure Rise (u : I → ℝ) where
  val : I → ℕ
  bound : ExpLin u (fun i => (val i : ℝ))

namespace Rise

instance : CoeFun (Rise u) (fun _ => I → ℕ) := ⟨val⟩

abbrev level (d : Rise u) : PLevel u :=
  ⟨d, d.bound.moderate⟩

instance : Coe (Rise u) (PLevel u) := ⟨level⟩

@[simp] lemma level_apply (d : Rise u) (i) : d.level i = d i := rfl

lemma level_injective : Function.Injective (level (u := u)) :=
  fun _ _ h => Rise.ext (congrArg PLevel.val h)

instance : PartialOrder (Rise u) := PartialOrder.lift level level_injective

@[simp] lemma level_le (d e : Rise u) : d.level ≤ e.level ↔ d ≤ e := Iff.rfl


instance : SemilatticeSup (Rise u) where
  sup d e := ⟨fun i => max (d i) (e i), by
    simp only [Nat.cast_max]
    exact d.bound.max e.bound⟩
  le_sup_left _ _ _ := le_max_left ..
  le_sup_right _ _ _ := le_max_right ..
  sup_le _ _ _ h k i := max_le (h i) (k i)

@[simp] lemma sup_apply (d e : Rise u) (i) : (d ⊔ e) i = max (d i) (e i) := rfl

lemma level_sup (d e : Rise u) : (d ⊔ e).level = d.level ⊔ e.level := rfl

abbrev const (u : I → ℝ) (n : ℕ) : Rise u :=
  ⟨fun _ => n, ExpLin.const ..⟩

instance : Nonempty (Rise u) := ⟨const _ 0⟩

@[simp] lemma const_apply (u : I → ℝ) (n : ℕ) (i) : const u n i = n := rfl

instance : Add (Rise u) where
  add d e := ⟨fun i => d i + e i, by simpa only [Nat.cast_add] using d.bound.add e.bound⟩

@[simp] lemma add_apply (d e : Rise u) (i) : (d + e) i = d i + e i := rfl

def pull (d : Rise u) (r : J → I) (hr : Lin v (u ∘ r)) : Rise v :=
  ⟨fun j => d (r j), (d.bound.comp r).mono hr⟩

@[simp] lemma pull_apply (d : Rise u) (hr : Lin v (u ∘ r)) (j) :
    d.pull r hr j = d (r j) := rfl

lemma level_pull (d : Rise u) (hr : Lin v (u ∘ r)) :
    (d.pull r hr).level = d.level.pull r hr.poly := rfl


def ceil (f : I → ℝ) (hf : ExpLin u f) : Rise u where
  val i := ⌈f i⌉₊
  bound := (hf.abs.add (ExpLin.const _ 1)).of_le fun i => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans
      ((Nat.ceil_lt_add_one (abs_nonneg _)).le.trans (le_abs_self _))

@[simp] lemma ceil_apply (f : I → ℝ) (hf : ExpLin u f) (i) : ceil f hf i = ⌈f i⌉₊ := rfl

lemma exists_bound {f : I → ℝ} (hf : ExpLin u f) : ∃ d : Rise u, ∀ i, f i ≤ d i :=
  ⟨ceil f hf, fun _ => Nat.le_ceil _⟩

abbrev ofLevel (d : PLevel u) (h : ExpLin u (fun i => (d i : ℝ))) : Rise u :=
  ⟨d,h⟩

end Rise

/-- A rail choice within an epoch budget. -/
structure Spend (b : Bgt I) where
  N : I → ℝ
  nonneg : ∀ i, 0 ≤ N i
  bound : ExpLin b.u N
  bi : Bool

namespace Spend
variable {b : Bgt I} {c : Bgt J}

abbrev rail (p : Spend b) : Rail b.u where
  N := p.N
  nonneg := p.nonneg
  bound := p.bound
  roof := b.roof
  one_le_roof := b.one_le_roof
  roof_bound := b.roof_bound
  bi := p.bi

abbrev atZone (p : Spend b) (e : Epoch) (s : Finset ℝ) : Precision (e.base s b) :=
  ⟨p.N, p.nonneg, p.bound.moderate, p.bi⟩


lemma base_eq (p : Spend b) (e : Epoch) (s : Finset ℝ) :
    (p.atZone e s).base = p.rail.pm e.toContext s := rfl

lemma embed_eq (p : Spend b) (e : Epoch) (s : Finset ℝ) :
    (p.atZone e s).embed = p.rail.soft e.toContext s := rfl

abbrev const (b : Bgt I) (N : ℝ) (h : 0 ≤ N) (bi : Bool) : Spend b :=
  ⟨fun _ => N, fun _ => h, ExpLin.const .., bi⟩

abbrev ofRise (b : Bgt I) (d : Rise b.u) (bi : Bool) : Spend b :=
  ⟨fun i => d i, fun _ => Nat.cast_nonneg _, d.bound, bi⟩

structure Change (p : Spend b) (q : Spend c) (r : J → I) : Prop where
  budget : b.Change c r
  pass : p.rail.Pass q.rail r

variable {p : Spend b} {q : Spend c}

lemma Change.prec (h : p.Change q r) (e : Epoch) (s) :
    (p.atZone e s).Change (q.atZone e s) r :=
  ⟨h.budget.can e s, h.pass.bi, h.pass.re e.toContext s⟩

lemma change_id (p : Spend b) : p.Change p id := ⟨b.change_id,p.rail.pass_id⟩

abbrev both (p : Spend b) : Spend b := { p with bi := true }

lemma change_both (p : Spend b) : p.Change p.both id := ⟨b.change_id,p.rail.pass_both⟩

lemma Change.trans {d : Bgt K} {m : Spend d} {l : K → J}
    (h : p.Change q r) (k : q.Change m l) :
    p.Change m (r ∘ l) :=
  ⟨h.budget.trans k.budget, h.pass.trans k.pass⟩


lemma Change.of_le (h : b.Change c r) (hb : p.bi = true → q.bi = true)
    (hN : ∀ j, q.N j ≤ p.N (r j)) : p.Change q r :=
  ⟨h,⟨h.param, h.roof,
    ⟨1,zero_lt_one,fun j => (one_mul _).le.trans (add_le_add_left (hN j) _)⟩, hb⟩⟩

abbrev pull (p : Spend b) (h : b.Change c r) : Spend c :=
  ⟨p.N ∘ r, fun _ => p.nonneg _, (p.bound.comp r).mono h.param, p.bi⟩

lemma change_pull (p : Spend b) (h : b.Change c r) : p.Change (p.pull h) r :=
  .of_le h id (fun _ => le_rfl)

end Spend
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
