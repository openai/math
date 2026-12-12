module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.RankTest
public import OAI.NumberTheory.Transcendence.Eff.TensorESA
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Detector
import OAI.AlgebraicGeometry.ZilberPink.Period.Exponentiation
import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint

/-!
# Stabilizer tests
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open Set Classical

open Period Groups PeriodBounds Matrix
open Filter _root_.Topology

variable {i : FI} (X : AffineSystem i)

variable (e : TensorExpr)

abbrev Note := e.idx X.n → ℤ
abbrev Tone := e.idx X.n → ℂ

def sound (v : Note X e) : Tone X e := Int.cast ∘ v

def chord (v : Note X e) : Subgroup (GroupGL X) :=
  (MulAction.stabilizer (GL (e.idx X.n) ℂ) (sound X e v)).comap e.eval

variable (v : Note X e)

lemma mem_chord (g) :
    g ∈ chord X e v ↔ (e.eval g).val *ᵥ sound X e v = sound X e v := Iff.rfl

lemma le_chord {G} (h : MumfordTate.FixesTensor G e v) : G ≤ chord X e v := fun g => h g

lemma chord_of {G} (h : MumfordTate.Cuts G e v) : chord X e v = G :=
  SetLike.ext (fun g => (h.mem_iff g).symm)

lemma chord_tangent (A : Square X) :
    A ∈ tangent (chord X e v) ↔ lieAction e A *ᵥ sound X e v = 0 := by
  refine stabilizer_tangent ?_ (mem_chord X e v) _
  exact (zClosed_stabilizer_vec _).comap e.regular_eval

variable [ERep X.n] [Easy X.n]

@[local effect] lemma tensor_hardwire : Eff e := Can.of_enumerate (by eff) _

instance : Easy (e.idx X.n) := ⟨by eff⟩

lemma can_comm : Can (INPUT v, getE (IsMulCommutative (chord X e v))) := by
  eff_intro u
  eff_apply esa.decide
  simp only [isMulCommutative_iff_of_setLike, mem_chord, sound, Function.comp_def]
  esa_eff

lemma can_pulse : Can (esa (fun A : Square X => lieAction e A)) := by
  induction e with
  | x =>
    change Can (esa (fun A : Square X => A))
    esa_eff
  | one =>
    change Can (esa (fun _ : Square X => (0 : Matrix Unit Unit ℂ)))
    esa_eff
  | plus e f =>
    change Can (esa (fun A : Square X => fromBlocks (lieAction e A) 0 0 (lieAction f A)))
    esa_eff
  | tens e f =>
    change Can (esa (fun A : Square X => Period.cross (lieAction e A) (lieAction f A)))
    simp only [cross_eq]
    esa_eff
  | dual e =>
    change Can (esa (fun A : Square X => -(lieAction e A)ᵀ))
    esa_eff

lemma can_chord_rank : Can (INPUT v d, esa (fun g =>
    d ≤ orbitRank (tangent (chord X e v)) (flag X g))) := by
  have := can_pulse X e
  eff_intro u d
  eff_apply can_rank
  · eff
  simp only [chord_tangent,sound,Function.comp_def]
  esa_eff

end OAI.AlgebraicGeometry.ZilberPink.Listing
