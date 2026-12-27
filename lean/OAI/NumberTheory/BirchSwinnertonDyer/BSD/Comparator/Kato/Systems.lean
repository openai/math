module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vessel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split.Transfer

/-!
# Zeta systems from branch results

Existence and uniqueness across all branches; only p-power
denominators are needed to assemble. Also a rational
identity relating classes for different inputs on a branch.
Finally, apply the length transfer lemma to obtain full
assertions given the branch conclusions for each system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Common P6 Patch Brand Length
open BSDSpec.Kato (Pin κ PeriodLaw lift System)
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

/-- Inputs to the final assembly. -/
structure Chart (E : EC ℚ) (W : WeierstrassCurve ℤ) (p : Primes)
    extends Harbor E p where
  R : Rig E W p
  pin : Pin placesQ (κ p) R.F.ρ R.F.J R.F.ζ R.F.v R.F.s
  law (v b) (z : toHarbor.base.Z) :
    PeriodLaw R.F pin T.toTower v b z.val ↔
      ∀ τ, E.Crit (R.F.y (sign τ)) p (wind τ) {p}
        ((R.F.pair (R.F.y (sign τ)) v : ℤ_[p])*b)
        (fun g i => T.cut τ (z.val g i))

lemma rigid {p : Primes} {E : EC ℚ} {S : Finset Primes} {τ : Branch p}
    {y : E.cofShape → ℤ} (hs : E.Eligible p S)
    (hy : E.Vane (sign τ) y) (z : crewCalls hs τ) (hz : z.val qbarConj = 0)
    (h : E.Crit y p (wind τ) {p} 0 z.val) :
    ∃ d : ℤ_[p], d ≠ 0 ∧ algebraMap _ (Λ p) d • (crew hs τ).cls z = 0 := by
  obtain ⟨b,w,hw⟩ := EC.exists_kato hs hy
  have hz' : E.Kato S τ y b (w + z.val) :=
    ⟨hs,hy,hw.ne,hw.relative.add (crewRelative z hz),
      add_zero b ▸ hw.crit.add h⟩
  obtain ⟨c,hc,r,he⟩ := EC.Kato.unique hz' hw
  rw [smul_add, add_right_inj] at he
  refine ⟨c*b, mul_ne_zero hc hw.ne, ?_⟩
  rw [← map_smul]
  apply ((crew hs τ).zero _).mpr
  refine ⟨r • (fun i => (y i : Λ p)), fun g => (congrFun he g).trans ?_⟩
  rw [map_smul, ← smul_sub]
  rfl

namespace Chart

variable {E : EC ℚ} {W : WeierstrassCurve ℤ} {p : Primes} {S : Finset Primes}
    (c : Chart E W p) (hs : E.Eligible p S) (τ : Branch p)

abbrev Systems := System c.R.F c.pin c.toHarbor.base
abbrev y := c.R.F.y (sign τ)
abbrev x : E.cofShape → ℤ_[p] := lift (c.R.F.X (sign τ))

lemma vane : E.Vane (sign τ) (c.y τ) :=
  c.R.vane _ (sign_cases τ)

def weight : (E.cofShape → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p] where
  toFun v := E.brace (lift (c.y τ)) v
  map_add' := E.brace_add_right _
  map_smul' _ _ := E.brace_smul_right ..

lemma weight_int (v) : c.weight τ (lift v) = c.R.F.pair (c.y τ) v := by
  have h := E.brace_cast ℤ_[p] (c.y τ) v
  rw [E.brace_int] at h
  exact h.symm

lemma weight_x : c.weight τ (c.x τ) = 2 := by
  rw [x, weight_int, show c.R.F.pair _ _ = 2 from (c.R.F.signs _ (sign_cases τ)).2.2.1]
  norm_num

/-- Read the law on cocycles. -/
lemma crit_iff (z : c.base.Z) (v b) :
    PeriodLaw c.R.F c.pin c.T.toTower v b z.val ↔
      ∀ τ, E.Crit (c.y τ) p (wind τ) {p}
        (c.weight τ (lift v) * b) (c.lower hs τ z).val := by
  simp only [weight_int]
  exact c.law v b z

section Construction

/-- Choose branch cocycles with common denominator. -/
lemma common :
    ∃ b : ℤ_[p], b ≠ 0 ∧ ∃ z : ∀ τ, crewCalls hs τ,
      ∀ τ, E.Kato S τ (c.y τ) b (z τ).val := by
  choose a w hw using fun τ => EC.exists_kato hs (c.vane τ)
  let b := ∏ τ, a τ
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun τ _ => (hw τ).ne
  have hall (τ) : ∃ z : crewCalls hs τ, E.Kato S τ (c.y τ) b z.val := by
    obtain ⟨r,hr⟩ : ∃ r, b = a τ * r := Finset.dvd_prod_of_mem a (Finset.mem_univ τ)
    rw [hr] at hb ⊢
    rw [mul_comm]
    have t := (hw τ).scale (right_ne_zero_of_mul hb)
    exact ⟨⟨_,inCalls hs t⟩, t⟩
  choose z hz using hall
  exact ⟨b,hb,z,hz⟩

variable (z : ∀ τ, crewCalls hs τ)

def combine (v : E.cofShape → ℤ_[p]) : c.base.Z :=
  ∑ τ, c.raise hs τ (algebraMap _ (Λ p) (c.weight τ v) • z τ)

lemma lower_combine (v) :
    c.lower hs τ (c.combine hs z v) =
      algebraMap _ (Λ p) (2 * c.weight τ v) • z τ := by
  rw [combine, map_sum, Fintype.sum_eq_single τ]
  · apply Subtype.ext
    funext g i
    rw [Harbor.lower_apply, Harbor.raise_apply, c.T.cut_fold, map_mul, map_ofNat]
    exact (mul_assoc _ _ _).symm
  · intro a ha
    apply Subtype.ext
    funext
    rw [Harbor.lower_apply, Harbor.raise_apply, c.T.cut_fold_ne ha.symm]
    rfl

lemma cut_combine (v g i) :
    c.T.cut τ ((c.combine hs z v).val g i) =
      algebraMap _ (Λ p) (2 * c.weight τ v) * (z τ).val g i :=
  congrFun (congrFun (congrArg Subtype.val (c.lower_combine hs τ z v)) g) i

def combineLin : (E.cofShape → ℤ_[p]) →ₗ[ℤ_[p]] (Γ → E.cofShape → c.T.Ω) where
  toFun v := (c.combine hs z v).val
  map_add' v w := by
    funext g i
    apply c.T.cut_inj
    intro τ
    simp only [Pi.add_apply, map_add, cut_combine, mul_add, add_mul]
  map_smul' r v := by
    funext g i
    apply c.T.cut_inj
    intro τ
    rw [cut_combine, map_smul, smul_eq_mul, mul_left_comm, map_mul, mul_assoc]
    rw [RingHom.id_apply, Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, map_mul (c.T.cut τ), cut_combine]
    rw [AlgHom.commutes]

end Construction

lemma exists_system : Nonempty c.Systems := by
  obtain ⟨S,hs⟩ := E.exists_eligible p
  obtain ⟨b,hb,z,hz⟩ := c.common hs
  refine ⟨{
    b := 2 * b
    ne := mul_ne_zero two_ne_zero hb
    z := c.combineLin hs z
    mem := fun v => (c.combine hs z v).property
    vanishes := fun v => ?_
    rule := fun v => (c.crit_iff hs (c.combine hs z (lift v)) v (2*b)).mpr ?_
  }⟩
  · funext i
    apply c.T.cut_inj
    intro τ
    change c.T.cut τ ((c.combine hs z v).val qbarConj i) = c.T.cut τ 0
    rw [cut_combine, (hz τ).relative.arch, Pi.zero_apply, mul_zero, map_zero]
  · intro τ
    rw [lower_combine, mul_left_comm, ← mul_assoc]
    exact (hz τ).crit.scale _

/-- Cocycles satisfying the period criterion at a given scale. -/
def Good (z : crewCalls hs τ) (a : ℤ_[p]) : Prop :=
  z.val qbarConj = 0 ∧ E.Crit (c.y τ) p (wind τ) {p} a z.val

section
variable {c hs τ} {z w : crewCalls hs τ} {a b : ℤ_[p]}

lemma Good.add (h : c.Good hs τ z a) (k : c.Good hs τ w b) :
    c.Good hs τ (z+w) (a+b) :=
  ⟨by change z.val _ + w.val _ = _; rw [h.1,k.1,zero_add], h.2.add k.2⟩

lemma Good.sub (h : c.Good hs τ z a) (k : c.Good hs τ w b) :
    c.Good hs τ (z-w) (a-b) :=
  ⟨by change z.val _ - w.val _ = _; rw [h.1,k.1,sub_self], h.2.sub k.2⟩

lemma Good.scale (h : c.Good hs τ z a) (r : ℤ_[p]) :
    c.Good hs τ (algebraMap _ (Λ p) r • z) (r*a) :=
  ⟨by
    change algebraMap _ (Λ p) r • z.val qbarConj = _
    rw [h.1,smul_zero], h.2.scale r⟩

/-- Matching scales imply matching classes, up to p-power torsion. -/
lemma Good.matching (h : c.Good hs τ z a) (k : c.Good hs τ w b)
    (r s : ℤ_[p]) (he : r*a = s*b) :
    ∃ d : ℤ_[p], d ≠ 0 ∧ algebraMap _ (Λ p) d •
      (algebraMap _ (Λ p) r • (crew hs τ).cls z -
       algebraMap _ (Λ p) s • (crew hs τ).cls w) = 0 := by
  have h' := (h.scale r).sub (k.scale s)
  rw [he,sub_self] at h'
  simpa only [map_sub, map_smul] using rigid hs (c.vane τ) _ h'.1 h'.2

end

variable (Z : c.Systems)

/-- Specialization to the branch. -/
def spec (v : E.cofShape → ℤ_[p]) : crewCalls hs τ :=
  c.lower hs τ ⟨Z.z v, Z.mem v⟩

lemma spec_apply (v g i) :
    (c.spec hs τ Z v).val g i = c.T.cut τ (Z.z v g i) := rfl

lemma spec_cls (v) : (crew hs τ).cls (c.spec hs τ Z v) =
    (c.shore hs τ).f (Z.value v) :=
  (c.shore_cls hs τ _).symm

lemma good_int (v) :
    c.Good hs τ (c.spec hs τ Z (lift v)) (c.weight τ (lift v) * Z.b) :=
  ⟨c.lower_vanish hs τ _ _ (Z.vanishes _),
   (c.crit_iff hs ⟨_,Z.mem _⟩ v Z.b).mp (Z.rule v) τ⟩

lemma good (v) :
    c.Good hs τ (c.spec hs τ Z v) (c.weight τ v * Z.b) := by
  let M : Submodule ℤ_[p] (E.cofShape → ℤ_[p]) := {
    carrier := {v | c.Good hs τ (c.spec hs τ Z v) (c.weight τ v * Z.b)}
    zero_mem' := by
      have h : lift 0 = (0 : E.cofShape → ℤ_[p]) := funext fun _ => Int.cast_zero
      rw [← h]
      exact c.good_int ..
    add_mem' := by
      intro v w hv hw
      change c.Good _ _ _ _ at *
      have e : c.spec hs τ Z (v+w) = c.spec hs τ Z v + c.spec hs τ Z w := by
        apply Subtype.ext
        funext g i
        rw [spec_apply, map_add Z.z, Pi.add_apply, Pi.add_apply, map_add]
        rfl
      rw [e, map_add, add_mul]
      exact hv.add hw
    smul_mem' := by
      intro r v hv
      change c.Good _ _ _ _ at *
      have e : c.spec hs τ Z (r • v) = algebraMap _ (Λ p) r • c.spec hs τ Z v := by
        apply Subtype.ext
        funext g i
        rw [spec_apply, map_smul Z.z, Pi.smul_apply, Pi.smul_apply,
          Algebra.smul_def, map_mul, AlgHom.commutes]
        rfl
      rw [e, map_smul, smul_eq_mul, mul_assoc]
      exact hv.scale r }
  change v ∈ M
  rw [← (Pi.basisFun ℤ_[p] _).sum_repr v]
  refine M.sum_mem fun i _ => M.smul_mem _ ?_
  have h : lift (Pi.single i 1) = Pi.basisFun ℤ_[p] _ i := by
    funext j; simp [lift, Pi.single_apply]
  rw [← h]
  exact c.good_int ..

lemma kato :
    E.Kato S τ (c.y τ) (2 * Z.b) (c.spec hs τ Z (c.x τ)).val := by
  have h := c.good hs τ Z (c.x τ)
  rw [c.weight_x] at h
  exact ⟨hs,c.vane τ,mul_ne_zero two_ne_zero Z.ne,crewRelative _ h.1,h.2⟩

lemma relation (v) :
    ∃ d : Λ p, d ≠ 0 ∧ d •
      ((2 : Λ p) • (c.shore hs τ).f (Z.value v) -
       algebraMap _ (Λ p) (c.weight τ v) • (crew hs τ).cls (c.spec hs τ Z (c.x τ))) = 0 := by
  obtain ⟨d,hd,he⟩ := (c.good hs τ Z v).matching (c.good hs τ Z (c.x τ)) 2 (c.weight τ v)
    (by rw [c.weight_x, mul_left_comm])
  rw [map_ofNat, spec_cls] at he
  exact ⟨_, (map_ne_zero_iff _ PowerSeries.C_injective).mpr hd, he⟩

lemma unique (Z' : c.Systems) (v) :
    ∃ d : ℤ_[p], d ≠ 0 ∧
      algebraMap _ c.T.Ω (d*Z'.b) • Z.value v =
        algebraMap _ c.T.Ω (d*Z.b) • Z'.value v := by
  obtain ⟨S,hs⟩ := E.exists_eligible p
  let x : c.base.H := algebraMap _ c.T.Ω Z'.b • Z.value v -
    algebraMap _ c.T.Ω Z.b • Z'.value v
  obtain ⟨d,hd,he⟩ := c.detect hs x fun τ => by
    dsimp only [x]
    rw [map_sub, Harbor.shore_scale, Harbor.shore_scale, ← spec_cls, ← spec_cls]
    exact (c.good hs τ Z v).matching (c.good hs τ Z' v) _ _ (by ring)
  refine ⟨d,hd,?_⟩
  rw [map_mul, map_mul, mul_smul, mul_smul, ← sub_eq_zero, ← smul_sub]
  exact he

open BSDSpec.Kato (Located Assertion)
open scoped _root_.Matrix

/-- Target on each system in the chart. -/
def Claimant : Prop :=
  ∀ {S} (hs : E.Eligible p S) (τ), Claim (c.kato hs τ Z)

section
variable (H : c.Claimant Z)
include H

lemma located (L : Berth (E.cof.act p)) :
    Located (c.comap L) (algebraMap _ c.T.Ω Z.b)
      (fun v => Z.value (L.mat *ᵥ v)) (c.two L).H := by
  obtain ⟨S,hs⟩ := E.exists_eligible p
  apply c.T.located_of_supports
  intro τ
  have h := Kato.located hs _ (c.kato hs τ Z) (H hs τ) L
  rw [map_mul, map_ofNat, ← (c.T.cut τ).commutes] at h
  obtain ⟨d⟩ := c.depth hs τ L
  refine ⟨_,_,_,_,_,_,_,_,_,_,_, c.landing hs τ L, c.shore hs τ, d,
    c.square hs τ L, ?_, crewFree hs _ (H hs τ), h⟩
  intro v
  exact c.relation hs τ Z _

lemma lengths :
    c.T.toTower.Lengths c.s (κ p) c.R.F.ρ placesQ c.base Z.b Z.value := by
  intro ρ A hA h
  let L : Berth (E.cof.act p) := ⟨A,ρ,hA,h⟩
  exact ⟨c.one L, c.two L, c.comap L, (board L).on_one c.T.toTower c.r,
    c.located Z H L⟩

lemma branches : System.Branches Z := by
  intro k
  let t : Branch p := k
  refine ⟨_, c.T.cut t, branch p k, c.T.continuous_cut t, c.T.cut_ψ t,
    fun S h => ?_⟩
  have h' := c.kato ((c.R.support S).mp h) t Z
  dsimp only
  rw [← sign_nat p k]
  have d := determinant h' (H _ t)
  rw [← c.R.correction t S] at d
  exact d

end

theorem assertion (H : ∀ Z, c.Claimant Z)
    (cal : BSDSpec.Kato.KummerPin c.R.F c.pin) : Assertion W p := by
  obtain ⟨S,hs⟩ := E.exists_eligible p
  exact ⟨⟨S,(c.R.support S).mpr hs⟩, placesQ, _, _, _, c.R.F, c.pin,
    c.T.toTower, c.s, c.base, cal, c.exists_system, c.unique,
    fun Z => ⟨c.lengths Z (H Z), c.branches Z (H Z)⟩⟩

end Chart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
