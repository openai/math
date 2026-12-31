module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Freeze

/-!
# Escape of probe motions on years

Criterion for reading through separation.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open ArithmeticIntersections

open LatticeModifications Supply AssayRun
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {s : Stage g.d.N} {I : Type}

open Hall
variable (W : Pallas g) {S : Finset Nat.Primes} {k : Sweep I s.Packet} {U : UFrame I}

/-- Escape calculation like `../Pallas/Wind`, allowing a converging offset. -/
lemma escaping {A : Type} (d : Donor W.T.K)
    {p : I → A → W.T.Z} {r} (lim : Tendsto p U.f (𝓝 r))
    {k : I → A → ℤ} (hk : Lags.Escapes U k) :
    W.T.Escapes (extend ∘ (fun i => p i * d.frobs (k i))) U.f := by
  intro u v ne
  let t i a := (extend (p i) a).1.toAdd
  let n i (a : Option A) := a.elim (0 : ℤ) (k i)
  have l (a) : Tendsto (fun i => t i a) U.f (𝓝 (extend r a).1.toAdd) := by
    cases a with
    | none => exact tendsto_const_nhds
    | some a => exact (continuous_fst.tendsto (r a)).comp (tendsto_pi_nhds.mp lim a)
  have h : Tendsto (fun i => |n i u - n i v|) U.f atTop := by
    cases u <;> cases v
    · exact (ne rfl).elim
    · simpa [n] using tendsto_atTop_mono (fun _ => le_abs_self _) (hk.high _)
    · simpa [n] using tendsto_atTop_mono (fun _ => le_abs_self _) (hk.high _)
    · exact hk.sep (fun e => ne (congrArg some e))

  have hw i u : (extend (p i * d.frobs (k i)) u).1.toAdd = t i u + n i u * d.P := by
    cases u <;> simp [extend,t,n,d.time, Donor.P]
  have hf := (tendsto_intCast_atTop_atTop.comp h).atTop_mul_const d.P_pos
  refine tendsto_atTop_mono ?_ (hf.atTop_add (((l u).sub (l v)).abs.neg))
  intro i
  simp only [Function.comp_apply,hw, Int.cast_abs, Int.cast_sub]
  rw [← abs_of_pos d.P_pos, ← abs_mul, abs_of_pos d.P_pos]
  have e : t i u + n i u * d.P - (t i v + n i v * d.P) =
      (↑(n i u) - ↑(n i v)) * d.P + (t i u - t i v) := by ring
  rw [e]
  exact abs_sub_abs_le_abs_add ..

lemma escapes (e : Excursion g W.T.K s I) (hk : k.Escapes U) :
    ∀ᶠ i in U.f,
      W.T.Escapes (extend ∘ (fun j => e.roll i (k.turns i j))) (k.frame i).f :=
  hk.mono fun _ h => escaping W e.d tendsto_const_nhds h

lemma escapes_after {e : Excursion g W.T.K s k.Times}
    (he : e.OK S (k.during U)) (hk : k.Escapes U) :
    ∀ᶠ i in U.f,
      W.T.Escapes (extend ∘ (fun j => e.roll ⟨i,j⟩ (k.turns i j))) (k.frame i).f := by
  filter_upwards [fiber_pre he, hk] with _ p k'
  exact escaping W e.d p k'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
