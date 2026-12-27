module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth.Dual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spectrum
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Dual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Invert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import Mathlib.FieldTheory.Finite.Extension

/-!
# Point-count spectra and duality for smooth proper
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth

open BSDSpec.Moon CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] {S : Scheme.{0}}

abbrev size (h : S ⟶ Spec (.of k)) :=
  Nat.card {s // s ≫ h = 𝟙 _}

def Letter (h : S ⟶ Spec (.of k)) (n : ℕ) (z : ℤ) : Prop :=
  0 < n → ∃ (L : Type) (_ : Field L) (_ : Finite L)
    (i : Spec (.of L) ⟶ Spec (.of k)),
    Nat.card L = Nat.card k ^ n ∧ z = Nat.card {s // s ≫ h = i}

/-- One extension in each degree. -/
def Census (h : S ⟶ Spec (.of k)) (c : ℕ → ℤ) : Prop :=
  ∀ n, Letter h n (c n)

/-- The data we need from the Weil conjectures. -/
structure Score (h : S ⟶ Spec (.of k)) (c : ℕ → ℤ) (L : ℤ → Multiset ℂ) : Prop
    extends Moon.Rational.Healthy (Nat.card k) c L where
  spectrum (w : ℕ) : Spectrum h w (L w)
  album (d : ℕ) : SmoothOfRelativeDimension d h →
    L 0 = {1} → Album (Nat.card k) d c L

variable [Finite k]

theorem exists_census (h : S ⟶ Spec (.of k)) :
    ∃ c, Census h c ∧ c 1 = size h := by
  let P (n : ℕ) (z : ℤ) := Letter h n z ∧ (n = 1 → z = size h)
  suffices ∃ c : ℕ → ℤ, ∀ n, P n (c n) from
    this.imp (fun _ H => ⟨fun n => (H n).1, (H 1).2 rfl⟩)
  apply Classical.skolem.mp
  intro n
  by_cases h1 : n = 1
  · subst n
    exact ⟨_, fun _ => ⟨k, inferInstance, inferInstance, 𝟙 _, (pow_one _).symm, rfl⟩, fun _ => rfl⟩
  by_cases hp : 0 < n
  · let p := ringChar k
    have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    have : NeZero n := ⟨hp.ne'⟩
    let L := FiniteField.Extension k p n
    exact ⟨_, fun _ => ⟨L, inferInstance, inferInstance,
      Spec.map (CommRingCat.ofHom (algebraMap k L)),
      FiniteField.natCard_extension k p n, rfl⟩, fun e => (h1 e).elim⟩
  · exact ⟨0, fun e => (hp e).elim, fun e => (h1 e).elim⟩

open Moon Land Box Rational in
private lemma land_score {X : Land} (f : X ⟶ spec k) (hs : SM f) (hp : Proper f)
    {c : ℕ → ℤ} (hc : Census f.scm c) :
    ∃ L, Score f.scm c L := by
  have hc' : Counts f c := by
    intro n hn
    obtain ⟨L,_,_,i,e,h⟩ := hc n hn
    let g : spec L ⟶ spec k := arrow i
    refine ⟨L, inferInstance, inferInstance, g, e, ?_⟩
    rw [Nat.card_congr (Samples.scmEquiv _ _), show g.scm = i from arrow_scm _]
    exact h
  obtain ⟨l,hlt,hl⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  let p : Nat.Primes := ⟨l,hl⟩
  have v : (spec k).Inv p := fun x =>
    (mem_invert_pt p x).mp ((mem_invert_spec p (𝟙 (Spec (.of k))) x.top).mpr (Nat.ne_of_lt hlt))
  let := Common.padicComplex p
  let x := pt k
  have good := healthy hs hp v x hc'
  refine ⟨_, good, spectrum_roots hs hp v x, fun d hd h0 => ⟨good, h0, fun n hn => ?_⟩⟩
  have nz : (Nat.card k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [div_eq_iff (pow_ne_zero _ nz), mul_comm, mul_comm n d, ← good.trace n hn]
  exact roots_dual v hd hp x n

theorem exists_score (h : S ⟶ Spec (.of k)) [Smooth h] [IsProper h] {c : ℕ → ℤ}
    (hc : Census h c) : ∃ L, Score h c L := by
  open Moon Land in
  let f : (spec k).over h ⟶ spec k := arrow h
  have e : f.scm = h := Moon.Land.arrow_scm _
  rw [← e] at hc ⊢
  refine land_score f ?_ ?_ hc
  · change Smooth _
    rw [e]
    infer_instance
  · change IsProper _
    rw [e]
    infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth
