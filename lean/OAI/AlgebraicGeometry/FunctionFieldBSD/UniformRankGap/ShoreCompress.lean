module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.TiltPush
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.ShoreBound
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassPushBound

/-!
# Compression along the shore

Upon pushing a class along T, estimate its bound on D. We pass through
the thickness over D (bound loss depends on fixed T), then iterate a
contraction.
-/

open _root_.AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Tilt

open Scheme Scheme.TC

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d}
    {r : ℕ} (T : P.Tilt r)

@[expose] public def CompressShore (c : ℤ) : Prop :=
  ∀ {A : P.X.TC} {b}, P.Shore A (r*b) → P.Shore (T.hom.tcPush A) (b+c)

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]

private lemma step : ∃ c : ℤ, 0 ≤ c ∧ T.CompressShore c := by
  obtain ⟨x,hx,thick⟩ := P.bound_thick (Nat.mul_pos T.pos Nat.zero_lt_one)
  obtain ⟨y,hy,push⟩ := (T.tcFiniteD Nat.zero_lt_one).bound
    (P.polarized_D _) (P.polarized_D _) T.pos (T.onD_line _)
  refine ⟨x+y,by omega,fun {A b} ha => ⟨T.calm_push ha.calm,?_⟩⟩
  rw [T.tcD_push A Nat.zero_lt_one, ← add_assoc]
  refine push (thick ha) ?_
  rw [mul_add]
  gcongr
  exact le_mul_of_one_le_left hx (by exact_mod_cast T.pos)

public lemma eventually_compress_shore (hr : 2 ≤ r) :
    ∀ᶠ c in atTop, ∀ n, (T.pow n).CompressShore c := by
  obtain ⟨x,hx,once⟩ := step T
  have iter (n : ℕ) : (T.pow n).CompressShore (2*x) := by
    induction n with
    | zero =>
      intro A b h
      rw [pow_zero, Nat.cast_one, one_mul] at h
      rw [pow_zero_hom,id_tcPush]
      exact h.mono (by omega)
    | succ n ih =>
      intro A b h
      rw [pow_succ,Nat.cast_mul,mul_assoc] at h
      rw [pow_succ_hom,(T.pow n).tcFinite.comp T.tcFinite, two_mul, ← add_assoc]
      refine once ((ih h).mono ?_)
      rw [mul_add]
      gcongr
      exact_mod_cast hr
  filter_upwards [eventually_ge_atTop (2*x)] with c hc n A b h
  exact (iter n h).mono (by omega)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Tilt
