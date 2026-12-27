module

public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Sim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Width
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir.Complete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir.Size

/-!
# 'Easy' tensor calculus

Pushing, filtering, composition. Costs add, not multiply.

General recipe to show Easy:
start with tensors already established Easy, tensor together, filter &
push to exposed outputs. Filtering by checking equalities of wires is free;
pushing to wired outputs is free. Arbitrary costed filtering/pushing via
the Reads calculus (`Runs` cost incurred on current labels). Equality
checks needn't be on finite types or even finitely many; the proof works
with pin assignments, hiding internal pins.

This file: the API.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Dim

open scoped Classical

variable {α β γ I : Type} [View α] [View β] [View γ] {c d : ℕ}

namespace Easy

variable {x : α → ℚ}

lemma mono (h : Easy c x) (l : c ≤ d) : Easy d x := by
  exact Cir.easy_iff.mpr (Cir.mono (Cir.easy_iff.mp h) l)

lemma abs_le (h : Easy c x) (a : α) : |x a| ≤ 2^c := by
  exact Cir.easy_abs h a

lemma integral (h : Easy c x) (a : α) : ∃ z : ℤ, x a = z := by
  exact Cir.integral (Cir.easy_iff.mp h) (fun _ => a)

lemma sum_abs_le [Fintype α] (h : Easy c x) : ∑ a, |x a| ≤ 2^c := by
  exact Cir.sum_abs_le h

lemma zero : Easy 0 (fun _ : α ↦ (0:ℚ)) := by
  exact Cir.Simple.zero

lemma point (a : α) [DecidableEq α] : Easy 0 (fun b ↦ if a = b then 1 else 0) := by
  exact Cir.Simple.point a

lemma bool : Easy 1 (fun _ : Bool ↦ (1:ℚ)) := by
  exact Cir.Simple.bool

lemma tensor (h : Easy c x) {y : β → ℚ} (k : Easy d y) :
    Easy (c+d) (fun p : α × β ↦ x p.1 * y p.2) := by
  exact Cir.easy_iff.mpr (Cir.tensor (Cir.easy_iff.mp h) (Cir.easy_iff.mp k))

lemma pi [Fintype I] {A : I → Type} [∀ i, View (A i)]
    {u : ∀ i, A i → ℚ} {m : I → ℕ} (h : ∀ i, Easy (m i) (u i)) :
    Easy (∑ i, m i) (fun t : ∀ i, A i ↦ ∏ i, u i (t i)) := by
  exact Cir.easy_iff.mpr (Cir.pi (fun i => Cir.easy_iff.mp (h i)))

/-- Push to exposed outputs. -/
lemma map [Fintype α] [DecidableEq β] (h : Easy c x)
    {u : α → β} (w : Wired u) :
    Easy c (fun b ↦ ∑ a, if u a = b then x a else 0) := by
  exact Cir.Simple.map_runs h (Reads.wired id w)

/-- Push with computation. -/
lemma map_runs [Fintype α] [DecidableEq β] (h : Easy c x)
    {u : α → β} (w : Runs d u) :
    Easy (c+d) (fun b ↦ ∑ a, if u a = b then x a else 0) := by
  exact Cir.Simple.map_runs h w

/-- Filter by equality and keep corresponding subtype. -/
lemma restrict_eq (h : Easy c x) {u v : α → β} (hu : Wired u) (hv : Wired v) :
    Easy c (fun a : {a // u a = v a} ↦ x a.1) := by
  exact (Cir.Simple.filters_eq h hu hv).1

lemma filter_eq (h : Easy c x) [DecidableEq β]
    {u v : α → β} (hu : Wired u) (hv : Wired v) :
    Easy c (fun a ↦ if u a = v a then x a else 0) := by
  exact (Cir.Simple.filters_eq h hu hv).2

lemma restrict_runs (h : Easy c x) {p : α → Prop} [DecidablePred p]
    (w : Runs d (fun a ↦ decide (p a))) :
    Easy (c+d) (fun a : {a // p a} ↦ x a.1) := by
  exact (Cir.Simple.filters_runs h w).1

lemma filter_runs (h : Easy c x) {p : α → Prop} [DecidablePred p]
    (w : Runs d (fun a ↦ decide (p a))) :
    Easy (c+d) (fun a ↦ if p a then x a else 0) := by
  exact (Cir.Simple.filters_runs h w).2

lemma sum_right [Fintype β] {z : α × β → ℚ} (h : Easy c z) :
    Easy c (fun a ↦ ∑ b, z (a,b)) := by
  exact Cir.Simple.sum_right h

lemma reindex (h : Easy c x) (e : α ≃ β) (w : Wired (fun a ↦ e a)) :
    Easy c (fun b ↦ x (e.symm b)) := by
  exact Cir.Simple.reindex_runs h e (Reads.wired id w)

lemma reindex_runs (h : Easy c x) (e : α ≃ β) (w : Runs d (fun a ↦ e a)) :
    Easy (c+d) (fun b ↦ x (e.symm b)) := by
  exact Cir.Simple.reindex_runs h e w

/-- Plug wires of one kernel into those of another. -/
lemma join (h : Easy c x) {y : β → ℚ} (k : Easy d y)
    {u : α → β} (w : Wired u) :
    Easy (c+d) (fun a ↦ x a * y (u a)) := by
  exact Cir.easy_iff.mpr (Cir.join (Cir.easy_iff.mp h) (Cir.easy_iff.mp k) w)

lemma mul (h : Easy c x) {y : α → ℚ} (k : Easy d y) :
    Easy (c+d) (fun a ↦ x a * y a) := by
  exact Easy.join h k Wired.id

/-- Pull along a wired isomorphism with its image. -/
lemma pull (h : Easy c x) {u : β → α} {v : α → β}
    (hu : Wired u) (hv : Wired v) (l : Function.LeftInverse v u) :
    Easy c (fun b ↦ x (u b)) := by
  exact Cir.easy_iff.mpr (Cir.pull (Cir.easy_iff.mp h) hu hv l)

lemma mulSign (h : Easy c x) {s : α → Bool} (w : Wired s) :
    Easy (c+1) (fun a ↦ if s a then -x a else x a) := by
  exact Cir.Simple.mulSign h w

/-- A decoding theorem. If one can test that the key comes from
an actual world (and worlds are determined by their keys), one gets an
Easy kernel, counting how often output a is observed over these worlds.
The key can include anything: an observable encode/decode interface.
One needn't pay for key bits, only world count. -/
lemma count {Ω : Type} [Fintype Ω] (bound : Fintype.card Ω ≤ 2^c)
    (key : Ω → β) (inj : Function.Injective key) (out : Ω → α)
    (t : Tests c (fun f ↦ ∃ ω, f.Sees key (key ω) ∧ f.Sees out (out ω))
      (fun f ω ↦ f.Sees key (key ω) ∧ f.Sees out (out ω))) [DecidableEq α] :
    Easy c (fun a ↦ ∑ ω, if out ω = a then 1 else 0) := by
  exact Cir.Simple.count bound key inj out t

/-- Count weighted by a given Easy kernel. Now cost bound need only on
number of worlds at each input, and decoding property required only
assuming genuine input bits. -/
lemma extend_count (h : Easy c x)
    {Ω : Type} [Fintype Ω] (input : Ω → α) (key : Ω → γ) (out : Ω → β)
    (bound : ∀ a, Nat.card {ω // input ω = a} ≤ 2^d)
    (inj : Function.Injective (fun ω ↦ (input ω, key ω, out ω)))
    (t : Tests d
      (fun f ↦ ∀ a, f.Sees input a → ∃ ω, input ω = a ∧ f.Sees key (key ω) ∧ f.Sees out (out ω))
      (fun f ω ↦ f.Sees input (input ω) ∧ f.Sees key (key ω) ∧ f.Sees out (out ω)))
    [DecidableEq β] :
    Easy (c+d) (fun b ↦ ∑ ω, if out ω = b then x (input ω) else 0) := by
  exact Cir.Simple.extend_count h input key out bound inj t

end Easy

namespace Sim

variable {L : Type} [AddMonoid L] [Masks L] [Fintype L] {x : (L → α) → ℚ}

lemma mono (h : Sim c x) (l : c ≤ d) : Sim d x := by
  exact Cir.mono h l

/-- Lane replication of Easy tensor. -/
lemma of_easy {z : α → ℚ} (h : Easy c z) :
    Sim c (fun a : L → α ↦ ∏ l, z (a l)) := by
  exact Cir.of_easy h

lemma abs_le (h : Sim c x) (a : L → α) :
    |x a| ≤ 2^(c * Fintype.card L) := by
  exact Cir.abs_le h a

lemma tensor (h : Sim c x) {y : (L → β) → ℚ} (k : Sim d y) :
    Sim (c+d) (fun z : L → α × β ↦ x (fun l ↦ (z l).1) * y (fun l ↦ (z l).2)) := by
  exact Cir.tensor h k

lemma pi [Fintype I] {A : I → Type} [∀ i, View (A i)]
    {u : ∀ i, (L → A i) → ℚ} {m : I → ℕ} (h : ∀ i, Sim (m i) (u i)) :
    Sim (∑ i, m i) (fun t : L → ∀ i, A i ↦ ∏ i, u i (fun l ↦ t l i)) := by
  exact Cir.pi h

lemma map [Fintype (L → α)] [DecidableEq (L → β)] (h : Sim c x)
    {u : α → β} (w : Wired u) :
    Sim c (fun b : L → β ↦ ∑ a, if (fun l ↦ u (a l)) = b then x a else 0) := by
  exact Cir.map h w

lemma join (h : Sim c x) {y : (L → β) → ℚ} (k : Sim d y)
    {u : α → β} (w : Wired u) :
    Sim (c+d) (fun a ↦ x a * y (fun l ↦ u (a l))) := by
  exact Cir.join h k w

lemma sum_right [Fintype (L → β)] {z : (L → α × β) → ℚ} (h : Sim c z) :
    Sim c (fun a ↦ ∑ b : L → β, z (fun l ↦ (a l,b l))) := by
  exact Cir.sum_right h

lemma reindex (h : Sim c x) (e : α ≃ β) (w : Wired (fun a ↦ e a)) :
    Sim c (fun b ↦ x (fun l ↦ e.symm (b l))) := by
  exact Cir.reindex h e w

lemma pull (h : Sim c x) {u : β → α} {v : α → β}
    (hu : Wired u) (hv : Wired v) (l : Function.LeftInverse v u) :
    Sim c (fun b ↦ x (fun l ↦ u (b l))) := by
  exact Cir.pull h hu hv l

lemma filter_eq (h : Sim c x) [DecidableEq (L → β)]
    {u v : α → β} (hu : Wired u) (hv : Wired v) :
    Sim c (fun a ↦ if (fun l ↦ u (a l)) = (fun l ↦ v (a l)) then x a else 0) := by
  exact Cir.filter_eq h hu hv

/-- Insert any gates on exposed pins. -/
lemma gates (h : Sim c x) [Fintype I] (g : I → Gate3 L)
    (p : I → α → Fin 3 → Bool) (w : ∀ i, Wired (p i)) :
    Sim (c + Fintype.card I)
      (fun a ↦ x a * ∏ i, (g i).eval (fun j l ↦ p i (a l) j)) := by
  exact Cir.gates h g p w

/-- Shifted equality constraints. -/
lemma glue (h : Sim c x) [Fintype I] (shift : I → L)
    {u v : I → α → Bool} (hu : ∀ i, Wired (u i)) (hv : ∀ i, Wired (v i)) :
    Sim (c + Fintype.card I) (fun a ↦
      if ∀ i l, u i (a (l + shift i)) = v i (a l) then x a else 0) := by
  exact Cir.glue h shift hu hv

end Sim
end BSD.Flat.Dim

namespace BSD.Flat.Dim

variable {Ω K : Type} [View K] [Fintype K] {c d : ℕ}

/-- From a test certificate on actual plays, obtain a completion.
This can have extra plays (Z), but they must all have oracle witnesses.
Multiplicity is controlled by agreement requirement V. -/
theorem Tests.complete {P : Fake Ω → Prop} {V : Fake Ω → Ω → Prop}
    [DecidableEq K] (h : Tests c P V)
    (key : Ω → K) (valid : ∀ f : Fake Ω, P f → ∃ k, f.Sees key k)
    (bound : Fintype.card K ≤ 2^d) :
    ∃ (Z : Type) (_ : Fintype Z) (out : Z → K),
      Easy (3*c+d) (fun k ↦ ∑ z, if out z = k then 1 else 0) ∧
      ∃ ofAct : Ω → Z, (∀ ω, out (ofAct ω) = key ω) ∧
        ∀ z, ∃ f : Fake Ω, P f ∧ f.Sees key (out z) ∧
          ∀ ω, key ω = out z → V f ω → ofAct ω = z := by
  exact Cir.completeTests h key valid bound

/-- Deterministic version: at most one play for each key value. -/
theorem Checks.complete {P : Fake Ω → Fake Ω → Prop} {key : Ω → K}
    (h : Checks c P (fun f g ↦ f.Same g key))
    (valid : ∀ f : Fake Ω, P f f → ∃ k, f.Sees key k)
    (bound : Fintype.card K ≤ 2^d) :
    ∃ (ok : K → Bool) (rep : {k // ok k} → Fake Ω),
      Easy (max c d) (fun k ↦ if ok k then 1 else 0) ∧
      (∀ ω, ok (key ω)) ∧
      (∀ k, (rep k).Sees key k.val) ∧
      (∀ k l, P (rep k) (rep l)) ∧
      (∀ k ω, P (rep k) (.trueAt ω)) := by
  exact Cir.completeChecks h valid bound

end BSD.Flat.Dim

end OAI.NumberTheory.BirchSwinnertonDyer
