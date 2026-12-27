module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Radius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.PairedSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Dials
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.Sub

/-!
# The shallow quotient – interface with winding and renewal

Exposes a paired shallow quotient at variable degree thresholds.
Two features: a comparison with actual-depth bands,
and references for computing the cost of the filling enlargement.
See `Coffee` and `Recipe`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic Probe P3 Vol Local Filling P3.Paired
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Parity _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}} [P.Saturated]
  {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}

/-- The (not necessarily lane-uniform) lattice on terms. -/
abbrev sandwich (V : Pair P.RAb ℤ)
    (tails heads : ∀ i, Subobject (V.R i)) (i) :=
  (std V.R i).subobj (tails (i - 1)) (heads i)

/-- A shallow quotient, its references and routes from disk stages. -/
structure Crown (r : Radius p) (j : ℕ) (A : PairedSlot p H) (S : ℤ → ℝ) where
  V : Pair P.RAb ℤ
  mute (i) (hi : i ≤ 0) : IsZero (V.R i)
  large (i) : 2 ≤ S i
  /-- Unweighted shallow reference. -/
  ref (i) : Subobject (V.R i)
  /-- Shoulder reference. -/
  gold (i) : Subobject (V.R i)
  heads (i) : Subobject (V.R i)
  tails (i) : Subobject (V.R i)
  rapid : Rapid p ref
  gold_close : Close p (↑) gold ref
  heads_close : Close p (↑) heads ref
  tails_close : Close p (↑) tails ref

  X (i) : Subobject (V.complex.X i)
  X_eq (i) : X i = sandwich V tails heads i
  X_sub : V.complex.IsSub X
  gold_le (i) : (std V.R).total gold i ≤ X i
  route (n i) : (A.U (r.high n) 0 i : P.RAb) ⟶ V.R i
  origin (i) : imageSubobject (route 0 i) = ref i
  inc_route {n n'} (e : n ≤ n') (i) :
    ofLE _ _ ((A.lane i).mono (r.high_mono e) 0) ≫ route n' i = route n i
  pass (n) : Pass H.blocks (A.U (r.high n) 0) (A.U (r.high (n + j)) 0)
  square (n t i) : route n i ≫ V.blocks.get t i =
    (pass n t i).restrict ≫ route (n + j) (t.dst i)
  start_section (i) : ∃ w, w ≫ route 0 i = (ref i).arrow
  start_support {i} {Z : P.RAb} {u : Z ⟶ (A.U r.cut 0 i : P.RAb)}
    (k : u ≫ route 0 i = 0) :
    imageSubobject (u ≫ (A.U r.cut 0 i).arrow) ≤ A.U r.cut (0.99 * S i) i
  cut_off {n i} {Z : P.RAb} {u : Z ⟶ (A.U (r.high n) 0 i : P.RAb)}
    (d : imageSubobject (u ≫ (A.U (r.high n) 0 i).arrow) ≤ A.U (r.high n) (2 * S i) i) :
    u ≫ route n i = 0

/-- Control by the single depth band. -/
def Froth (r : Radius p) (A : PairedSlot p H) :=
  Speed p (fun i => cokernel (ofLE _ _ ((A.lane i).anti r.cut zero_le_one)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
