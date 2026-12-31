module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Ops

/-!
# Real extraction caps

Auxiliary dictionary. Validity and quote-as-supremum directly with real
caps (floor of cap times frame denominator) on oscillator indices.
Also covers other cutoffs bounded by integer caps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal
open scoped NNReal

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}} {f : Frame s}

structure Trim (f : Frame s) where
  N : ℕ
  last : s.ι → ℕ
  le : ∀ i, last i ≤ N * f.k i

namespace Trim

def atNat (f : Frame s) (n : ℕ) : Trim f :=
  ⟨n, fun i => n * f.k i, fun _ => le_rfl⟩

def atReal (f : Frame s) (x : ℝ≥0) : Trim f :=
  ⟨⌈(x : ℝ)⌉₊, fun i => ⌊x * (f.k i : ℝ)⌋₊, fun _ => Nat.floor_le_of_le (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil (x : ℝ)) (by positivity))⟩

theorem cast (f : Frame s) (n : ℕ) : atReal f n = atNat f n := by
  simp [atReal, atNat, ← Nat.cast_mul]

variable (t : Trim f)

abbrev space : Space s where
  grade := 1
  basis i := Fin (t.last i + 1)
  bound := (f.space t.N).bound.imp fun _ h => h.mono fun i hi =>
    le_trans (by simpa [Frame.space] using t.le i) hi

def pad (i : s.ι) : t.space.basis i → (f.space t.N).basis i :=
  Fin.castLE (Nat.succ_le_succ (t.le i))

def scores (c : Scores (f.space t.N)) : Scores t.space where
  val i a := c.val i (t.pad i a)
  bound := c.bound.imp fun _ h => h.mono fun _ hi _ => hi _

/-- Extend padding slotwise to bundles. -/
abbrev padAll {ι : Type} [Finite ι] (t : ι → Trim f) {times : ι → ℝ}
    {c : ∀ o, Scores (f.space (t o).N)} :
    Route (.split _ times (fun o => (t o).scores (c o))) (.split _ times c) where
  slot := .refl _
  grade _ := rfl
  time _ := rfl
  wire i o := (t o).pad i
  row i a o := (t o).pad i (a o)
  reads _ _ _ := rfl

variable (M : Osc p L) (a b : Var → Trim f) (T : Stamp s p N L)

def caps : Caps := (fun o => (a o).N, fun o => (b o).N)

abbrev src :=
  let x := f.lhs M noPenalty (caps a a)
  Bundle.split _ x.time (fun o => (a o).scores (x.scores o)) ⊗ᵦ T.rack.src

abbrev dst :=
  let y := f.rhs M noPenalty (caps b b)
  Bundle.split _ y.time (fun o => (b o).scores (y.scores o)) ⊗ᵦ T.rack.dst

abbrev pre : Route (src M a T) (f.src M noPenalty (caps a b) T) :=
  (padAll (fun o : M.dom => a o)).pair (.refl _)

abbrev post : Route (dst M b T) (f.dst M noPenalty (caps a b) T) :=
  (padAll (fun o : M.dom => b o)).pair (.refl _)

/-- Same extraction formula (pre/post only regard the truncated indices
as indices under larger caps). -/
def entries : Entries (QpBar p) L (src M a T) (dst M b T) T.tag :=
  fun l t i y x => f.entries M (caps a b) T l t i
    ((post M a b T).row i y) ((pre M a b T).row i x)

variable [Finite L]

def read (r : Reader s (QpBar p) N D) :=
  r.read _ _ _ (entries M a b T)

lemma read_nat (f : Frame s) (c : Caps) (r : Reader s (QpBar p) N D) :
    read M (atNat f ∘ c.1) (atNat f ∘ c.2) T r = f.cap r M noPenalty c T := rfl

variable {M T} {r : Reader s (QpBar p) N D} [Process]
  (law : r.Law (localBudget f p)) (hm : M.Valid) (ht : T.Legal M)

include law hm ht

theorem valid_read :
    Valid (localBudget f p) _ _ _ (entries M a b T) ∧ read M a b T r ≤ f.quote r M T := by
  have score := law.squeeze_route (Process.valid f noPenalty (caps a b) hm ht)
      (pre M a b T) (post M a b T) (g := entries M a b T)
      (fun _ _ => .of_forall fun _ _ _ => rfl)
      (fun _ _ => .of_forall fun _ _ _ _ => by
        simp only [src, dst, Frame.src, Frame.dst, Bundle.score_pair]
        exact le_rfl)
  exact ⟨score.1, score.2.trans (le_iSup (fun c => f.cap r M noPenalty c T) _)⟩

theorem quote_real :
    f.quote r M T =
      ⨆ a : Var → ℝ≥0, ⨆ b : Var → ℝ≥0, read M (atReal f ∘ a) (atReal f ∘ b) T r := by
  refine le_antisymm (iSup_le fun c => ?_) (iSup_le fun a => iSup_le fun b =>
    (valid_read _ _ law hm ht).2)
  refine le_iSup_of_le (fun o => c.1 o) (le_iSup_of_le (fun o => c.2 o) ?_)
  simpa only [Function.comp_def, cast] using (read_nat M T f c r).ge

end Trim
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
