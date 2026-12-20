module

public import OAI.NumberTheory.BSD.C15.PK.Basic
public import OAI.NumberTheory.BSD.AG.Metric.SupOrd
public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import OAI.NumberTheory.BSD.AG.Widths.PullOK
public import OAI.NumberTheory.BSD.C03.Lit.Defs
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Admissible fixed sections for power kernel calculations

Sections are at ordinary (not tower) level, of raw PSD width on a
given scope. At q they must also be integral (sup norm) over q.
See `secPK_iff`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C15.PK

/-! ## Utility: make a test from seeds -/

namespace Test
section
variable {W A : Type*} [AddCommMonoid W] [CommRing A]
variable {S : Sections W A} {a : W} {s : A} {u : ℚ}

/-- `T` contains the seeds, given side conditions. -/
@[expose]
def Contains (T : Test S) (P : W → A → ℚ → Prop) : Prop :=
  ∀ {a s u}, S.Sec a s → 0 < u → P a s u → T.Kill a s u

/-- Smallest test containing a given predicate. Thus even before proving the
predicate satisfies the axioms, we can define a test; if the axioms hold it
agrees with the given predicate. -/
def closure (S : Sections W A) (P : W → A → ℚ → Prop) : Test S where
  Kill a s u := S.Sec a s ∧ 0 < u ∧ ∀ T : Test S, T.Contains P → T.Kill a s u
  sec' h := h.1
  pos' h := h.2.1
  kill_zero hs hu := ⟨hs,hu,fun T _ => T.kill_zero hs hu⟩
  mono' h huv := ⟨h.1,h.2.1.trans_le huv,fun T p => (h.2.2 T p).mono huv⟩
  mul' h ht := ⟨h.1.mul ht,h.2.1,fun T p => (h.2.2 T p).mul ht⟩
  add' h g := ⟨h.1.add g.1,add_pos h.2.1 g.2.1,fun T p => (h.2.2 T p).add (g.2.2 T p)⟩
  kill_pow_iff hs hn := by
    exact ⟨fun h => ⟨hs,mul_pos (Nat.cast_pos.mpr hn) h.2.1,
      fun T p => (h.2.2 T p).root hs hn⟩,
      fun h => ⟨hs.pow _,pos_of_mul_pos_right h.2.1 (Nat.cast_nonneg _),
        fun T p => (h.2.2 T p).pow⟩⟩

variable {P Q : W → A → ℚ → Prop}

lemma contains_closure : (closure S P).Contains P :=
  fun hs hu hp => ⟨hs,hu,fun _ p => p hs hu hp⟩

lemma closure_least (T : Test S) (h : T.Contains P)
    (hs : (closure S P).Kill a s u) : T.Kill a s u := hs.2.2 T h

lemma closure_mono (h : ∀ a s u, P a s u → Q a s u)
    (hs : (closure S P).Kill a s u) : (closure S Q).Kill a s u :=
  closure_least _ (fun hs hu hp => contains_closure hs hu (h _ _ _ hp)) hs

end
end Test

/-! ## Fixed sections -/

-- Avoid trying to infer Kalg scalar action by restriction from ℂ (performance).
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open RankCircuits.EC Filter
open scoped ComplexOrder

/-- Conditions that characterize power-kernel sections. -/
structure PKAdmissible (E : Geo) (J : Scope) (q : Option Nat.Primes) (W : Width)
    (s : MarkVal) : Prop where
  raw : RawWidth false W
  scope : W.In J
  nonneg : 0 ≤ W
  mem : s ∈ sections E false W
  bound : q ≠ none → ∀ w : World, w.base = q → supOrd E W w s ≤ 1

def sectionsPK (E : Geo) (J : Scope) (q : Option Nat.Primes) : Sections Width MarkVal where
  Sec W s := ∀ S : Sections Width MarkVal,
    (∀ w x, PKAdmissible E J q w x → S.Sec w x) → S.Sec W s
  one S _ := S.one
  add' hs ht S h := (hs S h).add (ht S h)
  neg' hs S h := (hs S h).neg
  mul' hs ht S h := (hs S h).mul (ht S h)

section
variable {E : Geo} {J : Scope} {q : Option Nat.Primes} {W : Width} {s : MarkVal}

lemma sectionsPK_least (S : Sections Width MarkVal)
    (h : ∀ w x, PKAdmissible E J q w x → S.Sec w x)
    (hs : (sectionsPK E J q).Sec W s) :
    S.Sec W s := hs S h

lemma PKAdmissible.sec (hs : PKAdmissible E J q W s) :
    (sectionsPK E J q).Sec W s := fun _ h => h _ _ hs

lemma secPK (hw : RawWidth false W) (hJ : W.In J) (hn : 0 ≤ W)
    (hs : s ∈ sections E false W)
    (hb : q ≠ none → ∀ w : World, w.base = q → supOrd E W w s ≤ 1) :
    (sectionsPK E J q).Sec W s := PKAdmissible.sec ⟨hw,hJ,hn,hs,hb⟩

lemma secPK_none (hw : RawWidth false W) (hJ : W.In J) (hn : 0 ≤ W)
    (hs : s ∈ sections E false W) :
    (sectionsPK E J none).Sec W s := secPK hw hJ hn hs (by simp)

namespace Sections.Sec
variable (hs : (sectionsPK E J q).Sec W s)
include hs

private lemma weight : RawWidth false W ∧ W.In J ∧ 0 ≤ W := by
  let S : Sections Width MarkVal := {
    Sec := fun w _ => RawWidth false w ∧ w.In J ∧ 0 ≤ w
    one := ⟨.zero, .zero, le_rfl⟩
    add' h _ := h
    neg' h := h
    mul' h g := ⟨h.1.add g.1, h.2.1.add g.2.1, add_nonneg h.2.2 g.2.2⟩ }
  exact sectionsPK_least S (fun _ _ h => ⟨h.raw,h.scope,h.nonneg⟩) hs

lemma raw : RawWidth false W := hs.weight.1
lemma scope : W.In J := hs.weight.2.1
lemma nonneg : 0 ≤ W := hs.weight.2.2

lemma gen : (sectionsPK E J none).Sec W s :=
  sectionsPK_least _ (fun _ _ h => secPK_none h.raw h.scope h.nonneg h.mem) hs

lemma mono {J'} (h : J ⊆ J') : (sectionsPK E J' q).Sec W s :=
  sectionsPK_least _ (fun _ _ g => secPK g.raw (g.scope.mono h) g.nonneg g.mem g.bound) hs

end Sections.Sec

namespace Sections.Pair
variable {f : Fin 2 → MarkVal} (hf : (sectionsPK E J q).Pair W f)
include hf

lemma gen : (sectionsPK E J none).Pair W f := fun i => (hf i).gen

lemma mono {J'} (h : J ⊆ J') : (sectionsPK E J' q).Pair W f := fun i => (hf i).mono h

end Sections.Pair

end

/-- Scalar condition, only relevant for q-local. -/
@[expose]
def PKInt (q : Option Nat.Primes) (x : Kalg) : Prop :=
  q ≠ none → ∀ w : World, w.base = q → w.v x ≤ 1

lemma pkInt_none (x : Kalg) : PKInt none x := by simp [PKInt]

class SectionsAPI : Prop where
  secPK_iff {E J q W s} :
    (sectionsPK E J q).Sec W s ↔ PKAdmissible E J q W s
  secPK_zero (E) {J} (q) {W} (hw : RawWidth false W) (hJ : W.In J) (hn : 0 ≤ W) :
    (sectionsPK E J q).Sec W 0
  secPK_const_iff {E J q} {x : Kalg} :
    (sectionsPK E J q).Sec 0 (algebraMap Kalg MarkVal x) ↔ PKInt q x
  cofinite {E J W s} (hs : (sectionsPK E J none).Sec W s) :
    ∀ᶠ p in cofinite, (sectionsPK E J (some p)).Sec W s
  pull {E J q W s} (hs : (sectionsPK E J q).Sec W s)
      {A} (ha : AGSubst false false A) (ho : PullOK false false A W)
      {J'} (hJ : (pullW A W).In J') :
    (sectionsPK E J' q).Sec (pullW A W) (pullM A s)

export SectionsAPI (secPK_iff secPK_zero secPK_const_iff)

variable [SectionsAPI]
variable {E : Geo} {J : Scope} {q : Option Nat.Primes} {W : Width} {s : MarkVal} {x : Kalg}

lemma secPK_const (hx : PKInt q x) :
    (sectionsPK E J q).Sec 0 (algebraMap Kalg MarkVal x) := secPK_const_iff.mpr hx

namespace Sections.Sec

export SectionsAPI (cofinite pull)

variable (hs : (sectionsPK E J q).Sec W s)
include hs

lemma admissible : PKAdmissible E J q W s := secPK_iff.mp hs
lemma mem : s ∈ sections E false W := hs.admissible.mem

lemma bound : q ≠ none → ∀ w : World, w.base = q → supOrd E W w s ≤ 1 :=
  hs.admissible.bound

lemma resize {J'} (h : W.In J') : (sectionsPK E J' q).Sec W s :=
  secPK hs.raw h hs.nonneg hs.mem hs.bound

lemma smul (hx : PKInt q x) : (sectionsPK E J q).Sec W (x • s) := by
  rw [Algebra.smul_def]; exact hs.const_mul (secPK_const hx)

end Sections.Sec

namespace Sections.Pair

variable {f : Fin 2 → MarkVal} (hf : (sectionsPK E J q).Pair W f)
include hf

lemma evalPencil {o : Option Kalg} (h : ∀ a ∈ o, PKInt q a) :
    (sectionsPK E J q).Sec W (evalPencil o f) := by
  cases o with
  | none => exact hf 0
  | some a => exact (hf 1).sub ((hf 0).smul (h a rfl))

end Sections.Pair

lemma Test.Kill.smul {T : Test (sectionsPK E J q)} {u} (hs : T.Kill W s u)
    (hx : PKInt q x) :
    T.Kill W (x • s) u := by
  rw [Algebra.smul_def]; exact hs.const_mul (secPK_const hx)

lemma Test.kill_smul_iff (T : Test (sectionsPK E J q)) {u}
    (h : x ≠ 0) (hx : PKInt q x) (hi : PKInt q x⁻¹) :
    T.Kill W (x • s) u ↔ T.Kill W s u :=
  ⟨fun hs => (hs.smul hi).congr rfl (inv_smul_smul₀ h s), fun hs => hs.smul hx⟩

end OAI.NumberTheory.BSD.C15.PK
