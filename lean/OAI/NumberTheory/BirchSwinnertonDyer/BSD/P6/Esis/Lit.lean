module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.Slant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour

/-!
# Galois discrepancy on the slant cone

A matching condition, with p-adic coefficients. This is where
the geometry and arithmetic calculations meet for certification
of the finite-place regulator column.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open Plate Sing

/-- Cyclotomic character with field coefficients. -/
abbrev cycQ (p : Nat.Primes) (g : GalAbs ℚ) : ℚ_[p] := (Common.cyc ℚ p g).val

namespace Lantern

variable {X : QP ℚ} (l : Lantern X) {A : Scene (X.pt here)}
variable {Y : Type} [TopologicalSpace Y] {B : Scene Y} {e : Y}
  {f : X.pt here → Y} {t : ℕ}

abbrev gact (K : Type) [CommRing K] [GalTag K] (g : GalAbs ℚ) : (l.C K).Hom (l.C K) :=
  l.slant.cone.gact (algebraMap ℚ Qbar) K g

theorem gact_smul (K : Type) [CommRing K] [GalTag K] (g : GalAbs ℚ) (r : K) (u) :
    l.gact K g (r • u) = r • l.gact K g u :=
  Dia.gact_smul ..

theorem coeff_gact {K L : Type} [CommRing K] [CommRing L] [GalTag K] [GalTag L]
    (i : K →+* L) (g) (u) :
    l.cCoeff i.toAddMonoidHom (l.gact K g u) = l.gact L g (l.cCoeff i.toAddMonoidHom u) :=
  Dia.extB_gact ..

/-- Matching. The external product is divided by the **square**
of the mass in `spark`. The twist on the discrepancy is `2(t+1)`.

Total cohomology throughout. No cocycle condition on `z`:
that comes for free from a successful match, in our application. -/
def Lit (h : A.Feeds B t e f) (p : Nat.Primes) (a b : X.B here ℚ)
    (z : GalAbs ℚ → Betti Y ℚ_[p]) : Prop :=
  ∃ u : l.C ℚ_[p],
    l.outC _ u = bCoeff _ (algebraMap ℚ ℚ_[p]).toAddMonoidHom (l.spark a b) ∧
    ∀ g, ∃ x : X.B here ℚ_[p],
      cycQ p g ^ (2*(t+1)) • l.gact ℚ_[p] g u - u = l.inC _ x ∧ h.pour _ x = z g

/-- Packets sharing a second factor combine into one matching,
so we get a single extension and lift. -/
theorem lit_sum (h : A.Feeds B t e f) (p : Nat.Primes)
    {I : Type*} [Fintype I] (w : I → ℚ)
    {a : I → X.B here ℚ} {b} {z : I → GalAbs ℚ → Betti Y ℚ_[p]}
    (hz : ∀ i, l.Lit h p (a i) b (z i)) :
    l.Lit h p (∑ i, w i • a i) b (fun g ↦ ∑ i, w i • z i g) := by
  choose u hout hm using hz
  refine ⟨∑ i, w i • u i,?_,fun g ↦ ?_⟩
  · rw [spark_sum]
    simp only [map_sum,map_rat_smul,hout]
  · choose x hi hz using fun i ↦ hm i g
    refine ⟨∑ i, w i • x i,?_,?_⟩
    · rw [map_sum,map_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_rat_smul,map_rat_smul,← hi,smul_sub,smul_comm]
    · simp only [map_sum,map_rat_smul,hz]

theorem cCoeff_smul {K L : Type} [CommRing K] [CommRing L]
    (i : K →+* L) (r : K) (u) :
    l.cCoeff i.toAddMonoidHom (r • u) = i r • l.cCoeff i.toAddMonoidHom u :=
  Dia.extB_smul ..

/-- How an integral calculation without dividing the slant
by mass² yields matching after field coefficients. -/
theorem lit_of_integral (h : A.Feeds B t e f) (p : Nat.Primes)
    {a b : X.B here ℚ} {a' b' : X.B here ℤ_[p]}
    (ha : bCoeff _ (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom a' =
      bCoeff _ (algebraMap ℚ ℚ_[p]).toAddMonoidHom a)
    (hb : bCoeff _ (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom b' =
      bCoeff _ (algebraMap ℚ ℚ_[p]).toAddMonoidHom b)
    (u : l.C ℤ_[p]) (x : GalAbs ℚ → X.B here ℤ_[p])
    (hout : l.outC _ u = bCup _ _ ((ProdCat.fst X X).B here _ a') ((ProdCat.snd X X).B here _ b'))
    (hin : ∀ g, (Common.cyc ℚ p g).val ^ (2*(t+1)) • l.gact ℤ_[p] g u - u =
      (l.mass : ℤ_[p])^2 • l.inC _ (x g)) :
    l.Lit h p a b (fun g ↦ bCoeff _ (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom (h.pour _ (x g))) := by
  refine ⟨((l.mass : ℚ_[p])^2)⁻¹ • l.cCoeff (algebraMap ℤ_[p] ℚ_[p]).toAddMonoidHom u, ?_, fun g ↦ ?_⟩
  · rw [outC_smul,outC_coeff,hout,bCoeff_bCup,
      coeff_spark,spark,← QP.Hom.B_bCoeff,← QP.Hom.B_bCoeff,ha,hb]
  · refine ⟨_, ?_, h.pour_bCoeff _ (x g)⟩
    have hc : cycQ p g ^ (2*(t+1)) =
        algebraMap ℤ_[p] ℚ_[p] ((Common.cyc ℚ p g).val ^ (2*(t+1))) := by
      rw [map_pow,PadicInt.algebraMap_apply]
    rw [gact_smul, ← coeff_gact, smul_comm, hc, ← cCoeff_smul, ← smul_sub,
      ← map_sub, hin, cCoeff_smul, map_pow, map_natCast, inC_coeff]
    exact inv_smul_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr l.pos.ne')) _

end Lantern
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
