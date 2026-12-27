module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Here
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Coat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Flag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fetch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Kite.Crown
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Cross.Spectrum

/-!
# Finite-character period formula

One Kite at a time, before unfolding. For a nonzero reading vector,
`Kite.Catches.pass` determines the dual exponential of the specialized
cocycle from a period integral.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Function
open BSD.Common BSD.Plate

namespace BSD.P6.Spray

open Esis Garden Patch Filter _root_.Topology Topology
open scoped Analytic LocalNorm

variable {p : Nat.Primes} {s : Stair p} {g : Tail s}
variable {E : EC ℚ}
variable {O : Type} [CommRing O] [Algebra ℤ_[p] O] [TopologicalSpace O]

/-- The cocycle receives the projected Kite edge. -/
@[expose] public def Kite.Catches (k : Kite g) (B : Vista ℚ) {a : ℕ}
    (f : vine (s.D a) 0 ⟶ E.qp)
    (h : ((vine (s.D a) 0).scene B.emb).Feeds (E.qp.scene B.emb) 0 (0 : E.pt B.emb) (f.pt B.emb))
    (ν : (ZMod (s.D a))ˣ →* O) (z : Γ → E.cofShape → O) : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Finite A] [Algebra ℤ_[p] A]
    (q : O →ₐ[ℤ_[p]] A), IsLocallyConstant q →
      ∀ (u : ZMod (p.val ^ n) →+* A) e,
        ((k.pool B a n).coeff u * s.halo B (pushC q.toRingHom ν)).Sends e →
          Coin (E.gear p (pushC q.toRingHom (ν.comp (cycMod ℚ _)))) (rinse q z)
            (fun g => E.fetch B.emb A (h.pour A (e g)))

open Cross

namespace Kite

private def testIntegral {X : Type} [TopologicalSpace X] (M : Scene X)
    (α β : M.Form) : (X → ℂ) →ₗ[ℂ] ℂ where
  toFun w := M.integral ((w • α) * β)
  map_add' _ _ := by rw [add_smul, add_mul, map_add]
  map_smul' r w := by rw [smul_assoc, smul_mul_assoc, map_smul, RingHom.id_apply]

variable [IsModuleTopology ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]
variable {k : Kite g} {a : ℕ} {f : vine (s.D a) 0 ⟶ E.qp}
variable {ν : (ZMod (s.D a))ˣ →* O} {z : Γ → E.cofShape → O}

private def test (k : Kite g) (r : ℚ →+* ℂ) (f : vine (s.D a) 0 ⟶ E.qp)
    (y : E.cofShape → ℤ) :
    ((vine (s.D a) 0).space.pt r → ℂ) →ₗ[ℂ] ℂ :=
  testIntegral ((vine _ 0).scene r) (coat g.l.c g.r.c (k.P a) (s.Q a) r)
    (((vine _ 0).scene r).pull (E.qp.scene r).toStage (f.pt r) (E.flageta r y))

/-- The projected edge passes the period test, for any character weight. -/
public theorem Catches.pass
    {h : ((vine (s.D a) 0).scene here).Feeds (E.qp.scene here) 0 (0 : E.pt here) (f.pt here)}
    (hc : k.Catches Vista.qq f h ν z)
    (law : Law (E.gear p (ν.comp (cycMod ℚ _))) z) (cont : Continuous z)
    (y : E.cofShape → ℤ) (j : Warp p) (i : O →+* ℂ)
    (hi : ∀ a, i (algebraMap ℤ_[p] O a) = j.base a) :
    ∃ c : ℂ,
      E.Pass y j (i ∘ ν ∘ cycMod ℚ _) (rinse i z) (E.readingPeriod y * c) ∧
      ∀ (σ : ℂ ≃+* ℂ) (t : GalAbs ℚ), (∀ x, σ (qbarComplex x) = qbarComplex (t x)) →
        E.readingPeriod y * σ c = (σ (i (ν (cycMod ℚ _ t))))⁻¹ *
          ((vine (s.D a) 0).scene here).integral
            (((σ ∘ i ∘ ν ∘ phase here) • coat g.l.c g.r.c (k.P a) (s.Q a) here) *
              ((vine (s.D a) 0).scene here).pull (E.qp.scene here).toStage (f.pt here)
                (E.flageta here y)) := by
  obtain ⟨u, whole, sends⟩ := exists_whole (k.pool Vista.qq a)
    (k.deg_pool Vista.qq a)
    (fun n => k.coeff_pool Vista.qq a (Nat.le_succ n))
    (fun n => Scint.sends_vine _ (k.deg_pool ..))

  have rec_ : Receives (ν.comp (cycMod ℚ _)) z u h (ν ∘ phase here) := by
    intro n A _ _ _ q lc t
    let d := s.halo Vista.qq (pushC q.toRingHom ν)
    exact ⟨d.betti, d.deg_betti, (s.ink_halo ..).betti_at,
      hc n A q lc t _ (((sends n).coeff t).mul d)⟩

  have ray : HasPhase (phase (D := s.D a) here) := by
    refine ⟨phaseRoot _,fun x => ?_⟩
    rw [eval_phaseRoot, ← stdAddChar_one, ← stdAddChar_mul, mul_one]

  exact rec_.pass (L := test k here f y) law cont ν whole
    (k.endow whole sends h j y) ray rfl i hi

end Kite

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
