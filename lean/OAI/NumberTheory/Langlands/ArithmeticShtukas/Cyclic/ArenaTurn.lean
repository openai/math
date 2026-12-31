module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.RawTurn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Arena.ArenaEigen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.DetResult
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Slots

/-!
# Determinant states in geometric cycles

Translate `DeterminantStates` to raw cycles, changing sign of all
states as necessary so the creator is the geometric insertion
with no sign. The row formula involves two signs that cancel.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG LatticeModifications Step
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B C A' B' : Word n E}

variable [BM (Space k)] [Biv (Space k)]
  {θ : Equiv.Perm E} [NeZero n]

universe u

variable (p k n E) in
abbrev Crossings := ∀ (a : Word n E) (x y : Letter E) (b : Word n E),
  Corr p k (a ++ x.toStep n :: y.toStep n :: b) (a ++ y.toStep n :: x.toStep n :: b)

namespace Arena

def raw (S : Arena.{u} p k n E θ) (cross : Crossings p k n E) : TurnSpaces E θ :=
  rawTurn θ p S.space S.transfer S.rotate (fun a x y b => S.act (cross a x y b))

variable {cross : Crossings p k n E} {S : Arena.{u} p k n E θ}
  [CorrMatrix p k n E] {c : ComplexOps S.middle}

def CrossRealizes (cross : Crossings p k n E) : Prop :=
  ∀ a x y b, Realizes (cross a x y b) (crossing a (x.toStep n) (y.toStep n) b)

omit [CorrMatrix p k n E] in
private lemma out_rotate' (A : Word n E) (x : Letter E) (z) :
    S.out (S.middle.rotate A [x.toStep n] z) =
      tate p (n-1) • S.rotate A [x.toStep n] (S.out z) := by
  have e : wordDim [x.toStep n] = n - 1 := by simp [wordDim, dim]
  rw [out_rotate, e]

private lemma out_swap (hx : CrossRealizes cross) (hc : S.Compatible c)
    (a : Word n E) (x y : Letter E) (b : Word n E) (z) :
    S.out (c.op (crossing a (x.toStep n) (y.toStep n) b) z) =
      S.act (cross a x y b) (S.out z) := by
  have e : qmap ℂ (crossing a (x.toStep n) (y.toStep n) b) = crossing _ _ _ _ := by
    unfold crossing; erw [qmap_tensor, qmap_tensor, qmap_swap, qmap_one, qmap_one]
  rw [← e]
  exact hc (hx ..) _

private def transferStates (hx : CrossRealizes cross) (hc : S.Compatible c) :
    TurnMap c.cycles.turnSpaces (S.raw cross) where
  f _ := S.out
  rotate a x z := by
    change S.out (S.middle.rotate (steps n a) [x.toStep n]
      (S.middle.transfer (List.map_append ..) z)) = _
    erw [out_rotate', out_transfer]
    rfl
  swap a x y b z := by
    change S.out (S.middle.transfer ((show steps n (a ++ y :: x :: b) = _ from List.map_append ..).symm)
      (c.op (crossing (steps n a) _ _ (steps n b))
        (S.middle.transfer (List.map_append ..) z))) = _
    erw [out_transfer, out_swap hx hc, out_transfer]
    rfl

omit [NeZero n] in
private lemma out_smul (hc : S.Compatible c) {α : Corr p k A B} {f} {q : ℚ}
    (ha : Realizes α (q • f)) (x) :
    S.act α (S.out x) = (q : ℂ) • S.out (c.op (qmap ℂ f) x) := by
  rw [← hc ha, map_smul, ← IsScalarTower.algebraMap_smul ℂ q,
    map_smul, LinearMap.smul_apply, map_smul]
  rfl

theorem Generates.turn [Finite E] (coord : CoordinateExists)
    (det : DeterminantStates.{u}) (hx : CrossRealizes cross) (hc : S.Compatible c)
    (d : Lists n E) {α β} {q : ℚ} (hq : q * q = 1)
    (ha : Realizes (p := p) (k := k) α (q • creator d ℚ))
    (hb : Realizes (p := p) (k := k) β (q • (creator d ℚ)ᵀ))
    {Φ : S.middle.space []} {s} {roots} (hs : Diagonal θ s roots) (h : S.Generates Φ s) :
    ∃ t : TurnStates d roots (S.raw cross),
      (∀ a (f : TurnConfig d θ a) v, t.state f v ∈ S.mid (steps n a)) ∧
      t.state (d.initial θ) t.orbit.z = S.act α (S.out Φ) ∧
      ∀ v, S.act β (t.state (d.initial θ) v) =
        ((mass d : ℂ) * t.orbit.row v) • S.out Φ := by
  obtain ⟨O⟩ := coord n E
  obtain ⟨r⟩ := h c hc O
  obtain ⟨t, create, tear⟩ := det n E θ d s roots hs O c.cycles Φ r
  have m : qmap ℂ (creator d ℚ) = creator d ℂ := map_creator ..

  refine ⟨((transferStates hx hc).scale q).transport t, fun a f v => ?_, ?_, ?_⟩
  · exact Submodule.smul_mem _ (q : ℂ) (S.out_mid _)
  · erw [out_smul hc ha, m]
    exact congrArg (fun z => (q : ℂ) • S.out z) create
  intro v
  change S.act β ((q : ℂ) • S.out (t.state (d.initial θ) v)) = _
  erw [map_smul, out_smul hc hb, qmap_transpose, m, smul_smul, ← Rat.cast_mul, hq,
    Rat.cast_one, one_smul]
  exact congrArg (S.out ·) (tear v)

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
