module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Intake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Crown
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PCompact

/-!
# Filling package

Main output structures: coffee for economics (comparison to `flask s.cross`,
intermediate integral models, control at a reduction, probe lifts),
foil for shallow quotients (interfaces with renewal, winding).
This is intentionally the economic projection of the disk work,
not a specification of the construction of the series coordinates,
lattices etc. See `Brew` for where the fields come from, `Recipe`
for putting it together.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Landing

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic Probe P3 Vol Local Filling P3.Paired
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Parity _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}} [P.Saturated]
  {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}

variable {R : CochainComplex P.RAb ℤ}

/-- Package carrying the calculation from the fiber at the cut to
the lattice fiber in the analytic disk. -/
structure Coffee (s : Well r j A R) (L : ∀ i, Subobject (R.X i)) where
  swell : ℤ → ℤ
  poly : Poly (↑) (fun i => (swell i : ℝ))
  bark (i) : Subobject (R.X i)
  bark_eq (i) : bark i = scale p (-swell i) (L i)
  bark_le (i) : s.M i ≤ bark i
  bark_close : Close p (↑) L bark
  bark_sub : R.IsSub bark
  EU : CochainComplex P.RAb ℤ
  ED : CochainComplex P.RAb ℤ
  YD : CochainComplex P.RAb ℤ
  rho : YD ⟶ bark_sub.complex
  anchor : EU ⟶ flask s.cross
  grow : EU ⟶ ED
  burst : ED ⟶ flask rho
  anchor_qi : QuasiIso anchor
  grow_qi : QuasiIso grow
  burst_mono : Mono burst
  burst_rat : IsIso ((melt p).map burst)
  comparison :
    ∃ f, (melt p).map anchor ≫ f = (melt p).map grow ≫ (melt p).map burst ∧ QuasiIso f
  tf (i) : TF p (EU.X i)
  complete (i) : Adic.Complete p (EU.X i)
  reduction_small (n : ℕ) {Z : CochainComplex P.RAb ℤ} {q : EU ⟶ Z}
    (h : IsSES (p.val ^ n • 𝟙 EU) q) (i : ℤ) : (Z.homology i).entropy ≠ ⊤
  recover {W : P.RAb} {δ ζ} (g : Glance (W := W) s δ ζ) :
    ∃ (e : ℕ) (y : W ⟶ EU.X 1) (w : W ⟶ bark_sub.complex.X 1)
        (t : W ⟶ (flask rho).X 0),
      y ≫ EU.d 1 2 = 0 ∧
      (down.obj H.complex).IsRep (𝟭 P.RAb) 1
        (y ≫ anchor.f 1 ≫ (flask.split s.cross 1).fst ≫ (s.net 2).arrow) (p.val ^ e • δ) ∧
      w ≫ (bark 1).arrow = p.val ^ e • ζ ∧
      y ≫ (grow ≫ burst).f 1 = t ≫ (flask rho).d 0 1 + w ≫ (flask.split rho 1).inr

variable {s : Well r j A R} {L : ∀ i, Subobject (R.X i)}

namespace Coffee

variable (c : Coffee s L)

abbrev S := c.bark_sub.complex

abbrev G := flask c.rho

attribute [instance] anchor_qi grow_qi burst_mono

end Coffee

/-- With a shallow quotient as well: qi to the lattice shallow
and the bill for ED → G in terms of M→S, shoulder→X. -/
structure Foil {S : ℤ → ℝ} (c : Coffee s L) (b : Crown r j A S) where
  roll : c.YD ⟶ b.X_sub.complex
  roll_qi : QuasiIso roll
  bill {Z : CochainComplex P.RAb ℤ} {q : c.G ⟶ Z} (hq : IsSES c.burst q) (i) :
    ∃ (a : cokernel (ofLE _ _ (b.gold_le (i + 1))) ⟶ Z.X i)
      (b : Z.X i ⟶ cokernel (ofLE _ _ (c.bark_le i))), IsSES a b

attribute [instance] Foil.roll_qi

/-- Precisely the package fed into economics. -/
def Recipe (T : Plan r j A) (s : Well r j A R) (L : ∀ i, Subobject (R.X i)) :=
  ∀ fee : ℕ, ∃ (c : Coffee s L), (∀ i, fee ≤ c.swell i) ∧
    ∃ low : ℤ → ℝ, Poly (↑) low ∧
      ∀ (S : ℤ → ℝ), Poly (↑) S → low ≤ S →
        (∀ i k, |k - i| ≤ 2 → S k ≤ 2 * S i) →
        ∃ b : Crown r j A S, Nonempty (Foil c b) ∧
          ∀ i, T.e i = 1 → iter (b.V.blocks.p i - 𝟙 _) ⌈S i⌉₊ = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
