module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Measure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Viscosity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.TwillMag

/-!
# Norm comparison

Magnitude for the integral lattice restricts to the
branch Credit coordinates. Thus the primitive norm formula,
for the given zeta cocycle satisfying the period law.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 64000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

open Common Patch _root_.Matrix Matrix Comparator.Kato
open Module hiding Finite
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {S : Finset Primes} {e : ℤ} {y : E.cofShape → ℤ}
variable {T O I : Type} [CommRing O] [Algebra ℤ_[p] O] [Fintype I] [DecidableEq I]

local notation "Z" => ℤ_[p]

namespace Ferry

section

open Function

variable [TopologicalSpace O]

/-- Relative columns and their credited coordinate, at one character. -/
structure Note (E : EC ℚ) (p : Primes) (S : Finset Primes)
    {O : Type} [CommRing O] [Algebra ℤ_[p] O] [TopologicalSpace O]
    (χ : Γ →* O) (y : E.cofShape → ℤ) (z : Γ → E.cofShape → O) (h : O) : Prop where
  edge : Relative S (E.gear p χ) (post (E.gear p χ) (fun k => (y k : O)))
  rel : Relative S (E.gear p χ) z
  cred : ∃ P : Screen O (Γ × E.cofShape), Model S (E.gear p χ) P ∧
    P.Credit ![uncurry (post (E.gear p χ) (fun k => (y k : O))), uncurry z] h

lemma Note.map {χ : Γ →* O} {z} {h} (c : Note E p S χ y z h)
    {R : Type} [CommRing R] [Algebra Z R] [TopologicalSpace R]
    (f : O →ₐ[Z] R) (cont : Continuous f) :
    Note E p S (pushC f.toRingHom χ) y (rinse f z) (f h) := by
  have pe : post (E.gear p (pushC f.toRingHom χ)) (fun k => (y k : R)) =
      rinse f.toRingHom (post (E.gear p χ) (fun k => (y k : O))) := by
    rw [rinse_post,EC.pushM_gear]
    exact congrArg _ (funext fun _ => (map_intCast f _).symm)
  constructor
  · rw [pe, ← EC.pushM_gear]; exact c.edge.push cont
  · rw [← EC.pushM_gear]; exact c.rel.push cont
  obtain ⟨P,m,cc⟩ := c.cred
  refine ⟨P.map f.toRingHom, ?_, ?_⟩
  · rw [← EC.pushM_gear]; exact m.map _
  rw [pe]
  change (P.map f.toRingHom).Credit _ (f.toRingHom h)
  convert cc.map f.toRingHom using 1
  funext i
  fin_cases i <;> rfl

variable [Fintype T] [Tight O] [IsDomain O] [IsDiscreteValuationRing O]
  [Module.Finite ℤ_[p] O] [Module.Free ℤ_[p] O]
variable {χ : T → Γ →* O} {z : T → Γ → E.cofShape → O} {h : T → O}
variable {B : Basis I ℤ_[p] (T → O)} {ρ : RepMat Γ I ℤ}

local notation "K" => ℚ_[p]

lemma redeem (hp : p ∈ S) (c : ∀ t, Note E p S (χ t) y (z t) (h t))
    (r : Reed χ B ρ)
    {b : Z} (yield_mag : Twill.Yield S ρ y (col E B z) ((b.valuation : ℤ) * Fintype.card I)) :
    (∀ t, h t ≠ 0) ∧
    ∑ t, (Algebra.norm Z (h t)).valuation =
      finrank Z O * (Fintype.card T * b.valuation) := by
  obtain ⟨V,d,v,sm,hd,v0,v1,li,mag⟩ := yield_mag
  let M := V.repS sm
  let f : M →ₛₗ[algebraMap Z K] (V.ι → K) := (V.matRep p).zInc.hom
  have hf : Injective f := (V.matRep p).zLattice.injective
  rw [V.Mag_eq _ _ _ sm] at mag
  let n : Fin 2 × I ≃ I ⊕ I :=
    { toFun := fun (l,i) => if l = 0 then .inl i else .inr i
      invFun := Sum.elim (Prod.mk 0) (Prod.mk 1)
      left_inv := fun (l,i) => by fin_cases l <;> rfl
      right_inv := fun i => by cases i <;> rfl }
  choose P model credit using fun t => (c t).cred
  let z' := ![hem E p y χ, z]
  have C : Fintype.card (Fin 2) = Fintype.card E.cofShape :=
    (Fintype.card_fin _).trans E.card_cof.symm
  have rel (t : T) (l : Fin 2) : Relative S (E.gear p (χ t)) (z' l t) := by
    fin_cases l
    · exact (c t).edge
    · exact (c t).rel
  have cc (t) : (P t).Credit (fun l => uncurry (z' l t)) (h t) := by
    convert credit t using 1
    funext l; fin_cases l <;> rfl
  let D' := d.trans (spread E B)
  have eqv (g x) (t : T) : D' (M.ρ (GalS.proj ℚ S g) x) t =
      act (E.gear p (χ t) g) (D' x t) := by
    change spread E B (d (act (V.act p g) x)) t = _
    rw [hd]
    exact r.spread_act g (d x) t
  have hw (l i g) : v (n (l,i)) g =
      f (D'.symm (fun t => B i t • z' l t g)) := by
    change _ = f (d.symm (col E B (z' l) i g))
    fin_cases l
    · rw [show z' _ = hem E p y χ by rfl, r.col_hem]
      exact v0 i g
    · exact v1 i g
  obtain ⟨mh,mt⟩ := mag_collect M f hp hf C (fun t => E.gear p (χ t)) P model
    (fun t l => z' l t) rel h cc D' eqv B n v hw
  have bill := (mt li).2.symm.trans mag
  rw [← finrank_eq_card_basis B,finrank_pi_fintype] at bill
  refine ⟨(mh.mp li).2, ?_⟩
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at bill
  norm_cast at bill
  rw [bill]
  ring

end

open BSDSpec.Kato (κ Pin PeriodLaw)
open Compass
open Brand (Λ)

variable {W : WeierstrassCurve ℤ} (R : Rig E W p)
  (pin : Pin placesQ (κ p) R.F.ρ R.F.J R.F.ζ R.F.v R.F.s)
  (D : Split p)

local notation "Y" => R.F.y e

/-- Setup for the norm argument. -/
structure Plan (S : Finset Primes) (e : ℤ) (b c : Z)
    (z : Γ → E.cofShape → D.Ω) (x : Lane p e → Λ p) : Prop where
  eligible : E.Eligible p S
  sign : e = 1 ∨ e = -1
  ne : c * (2 * b) ≠ 0
  law : Law (E.gear p (twist D.toTower)) z
  cont : Continuous z
  rule : PeriodLaw R.F pin D.toTower (R.F.X e) b z
  note (t : Lane p e) : Note E p S (wind t.val) (R.F.y e) (ticket E S D z c t) (x t)

variable {R pin D} {b c : ℤ_[p]} {z : Γ → E.cofShape → D.Ω} {x : Lane p e → Λ p}
  (plan : Plan R pin D S e b c z x)
include plan

local notation "b'" => c * (2 * b)

section

variable [TopologicalSpace O] [Tight O] [IsDomain O] [IsDiscreteValuationRing O]
  [Module.Finite ℤ_[p] O] [Module.Free ℤ_[p] O] {j : ℕ}

open PowerSeries (X)

private lemma batch [Fintype T] (τ : T → Lane p e) (f : T → Λ p →ₐ[Z] O)
    (hj : 0 < j) (H : High E p S j)
    {ζ : O} (h : Halo p j ζ)
    (prim : ∀ t, IsPrimitiveRoot (f t (1 + X)) (p.val ^ j))
    (harp : Harp Z (fun g t => fieldChar τ f t g)) :
    (∀ t, f t (x (τ t)) ≠ 0) ∧
    ∑ t, (Algebra.norm Z (f t (x (τ t)))).valuation =
      finrank Z O * (Fintype.card T * (b').valuation) := by
  have : ContinuousSMul Z O := Tight.continuousSMul
  have : IsModuleTopology Z O := Tight.isModuleTopology Z O
  have ct (t) : Continuous (f t) := Tight.continuous (f t).toRingHom
  obtain ⟨I,i,k,B,r,v,ν,reed,s⟩ := scene plan.eligible (R.vane _ plan.sign) hj H h prim harp
  let u t := rinse (f t) (ticket E S D z c (τ t))
  have nt (t) : Note E p S (fieldChar τ f t) Y (u t) (f t (x (τ t))) :=
    (plan.note (τ t)).map (f t) (ct t)
  refine redeem plan.eligible.mem nt reed ?_
  obtain ⟨w,chart⟩ := exists_chart D.toTower plan.law plan.cont (layer p j)
  obtain ⟨d,hd,read⟩ := plan.rule (layer p j)
  have hw := (R.ratio_iff pin plan.law b chart hd).mp read
  refine s.loom.yield plan.ne s.ne (reed.col_rel (fun t => (nt t).rel))
    (tide p (layer p j)) ?_ (manifest E S r d)
    (manifest_eigen R hd s plan.sign)
    (fun i k => transfer_read E S D reed ct z c (u := u) (fun _ => rfl) chart hw k i)
    (R.F.X e) ?_ (R.X_sign e plan.sign)
  · intro σ
    change r (index _ _ _) = 1
    rw [index_res,map_one]
  rw [EC.brace_int]
  exact (R.F.signs e plan.sign).2.2.1

/-- Primitive norm formula at every sufficiently high level. -/
lemma primitive (hj : 0 < j) (H : High E p S j)
    {f : Λ p →ₐ[Z] O} (h : Stone p j f) :
    (∀ t, f (x t) ≠ 0) ∧
    ∑ t, (Algebra.norm Z (f (x t))).valuation =
      Nat.totient (p.val ^ j) * (Fintype.card (Lane p e) * (b').valuation) := by
  obtain ⟨σ,hσ⟩ := h.halo.conjugation
  have prim (t : Lane p e ⊕ Lane p e) :
      IsPrimitiveRoot (dip f σ t (1 + X)) (p.val ^ j) := by
    cases t with
    | inl => exact h.prim
    | inr => exact h.prim.map_of_injective σ.injective
  obtain ⟨ne,cost⟩ := batch plan bank (dip f σ) hj H h.halo prim (h.lattice (cyc ℚ p) plan.sign hσ)
  refine ⟨fun t => ne (.inl t), ?_⟩
  rw [Fintype.sum_sum_type,h.finrank,Fintype.card_sum] at cost
  simp [dip,bank,Algebra.norm_eq_of_algEquiv] at cost
  rw [Equiv.sum_comp reverse (fun t => (Algebra.norm Z (f (x t))).valuation),add_mul,mul_add] at cost
  omega

end

open Filter

theorem Plan.norm_test : NormTest x (b') := by
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0,high E plan.eligible.mem] with j hj H
  obtain ⟨O,r,a,o,d,t,_,_,fr,_,f,h⟩ := exists_stone p j hj
  exact ⟨O,r,a,o,t,d,fr,f,h,primitive plan hj H h⟩

end Ferry
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle
