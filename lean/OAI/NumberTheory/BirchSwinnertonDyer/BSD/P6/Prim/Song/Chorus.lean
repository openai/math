module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TwDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Breath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Generate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Thetas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Unram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BAn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Level
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-! Covariance of the critical theta sum; trace and Betti evaluation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped LocalNorm

open Brand Patch _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped PowerSeries.WithPiTopology
variable {p : Nat.Primes} {τ : Branch p} {M : ℕ}

local notation "s" => sign τ
local notation "w" => (gUnit (sign τ) : Gauss ℤ)
local notation "χ" => wind τ
local notation "G" => GalAbs ℚ

section
variable {R : Type} [CommRing R]

/-- A finite specialization character at level `M`. -/
def Mode [NeZero M] (τ : Branch p) (f : Λ p →+* R) (ν : (ZMod M)ˣ →* R) : Prop :=
  ∀ g, f (wind τ g) = ν (cycMod ℚ M g)

lemma mode (τ : Branch p) (φ : Λ p →+* R)
    (hf : (Set.range (φ ∘ wind τ)).Finite) (t : ℕ) [NeZero t] :
    ∃ m : ℕ, 0 < m ∧ ∃ ν : (ZMod (t*p.val^m))ˣ →* R, Mode τ φ ν := by
  let f := φ.comp (trim p ∅)
  have e g : f (galAux τ ∅ g).val = φ (wind τ g) :=
    congrArg _ (trim_gust τ g)
  obtain ⟨i,k⟩ := finite_order τ ∅ f (by simp_rw [e]; exact hf)
  have hd : level p ∅ (rad p+i) ∣ t * p.val^(rad p+i) := by simp [level]
  obtain ⟨ν,hν⟩ := at_level τ ∅ f k hd
  exact ⟨rad p+i, (rad_pos p).trans_le (Nat.le_add_right ..), ν,
      fun g => (e g).symm.trans (hν g)⟩

theorem Mode.chip [NeZero M] [Palette] {φ : Λ p →+* R} {ν : (ZMod M)ˣ →* R}
    (h : Mode τ φ ν) {g : G} (hg : g ∈ gSub) :
    φ (χ g) = ν (gN (chip M g).val) := by
  rw [val_chip, gN_betaMod M hg, h]

end
variable [Palette]

/-- The algebraic logarithmic derivative, scaled by the CM sign vector. -/
def delta (τ : Branch p) (d : ℤ) (a : Paint M) : Qa :=
  gEmbed (gUnit (sign τ)) * dthetaQ d (badge a)

variable [NeZero M]

lemma delta_pos {g : G} (hg : g ∈ gSub) (d : ℤ) (a : Paint M) :
    g (delta τ d a) = delta τ d (chip M g * a) := by
  rw [delta, delta, map_mul, ← gEmbed_skew, skew_pos hg, gal_dthetaQ, map_intCast,
      gal_badge, skewPaint_pos hg]

local notation "c" => qbarConj

private lemma delta_bar (d : ℤ) (a : Paint M) :
    c (delta τ d a) = s * delta τ d (star a) := by
  rw [delta, delta, map_mul, ← gEmbed_skew, skew_conj, star_gUnit (sign_cases τ),
      zsmul_eq_mul, map_mul, map_intCast, gal_dthetaQ, map_intCast, gal_badge, chip_conj,
      skewPaint_conj, one_mul, mul_assoc]

private def cantor (τ : Branch p) (d : ℤ) (ν : (ZMod M)ˣ →* ℂ) (g : G) : ℂ :=
  ∑ a : Paint M, ν (gN a.val) * qbarComplex (g (delta τ d a))

variable {f : Λ p →+* ℂ} {ν : (ZMod M)ˣ →* ℂ}

private theorem cantor_gal (h : Mode τ f ν) (d : ℤ) (g : G) :
    cantor τ d ν g = (f (χ g))⁻¹ * cantor τ d ν 1 := by
  have pos {u : G} (hu : u ∈ gSub) : f (χ u) * cantor τ d ν u = cantor τ d ν 1 := by
    rw [h.chip hu, cantor, cantor, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (chip M u)) _ _ fun a => ?_
    rw [delta_pos hu, Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul, map_mul, ← mul_assoc]
    rfl
  have swap (u : G) : f (χ c) * cantor τ d ν (u*c) = cantor τ d ν u := by
    rw [wind_conj, map_intCast, cantor, cantor, Finset.mul_sum]
    refine Fintype.sum_equiv (show Paint M ≃ Paint M from ⟨star, star, star_star, star_star⟩) _ _ fun a => ?_
    change _ = ν (gN (star a).val) * qbarComplex (u (delta τ d (star a)))
    rw [AlgEquiv.mul_apply, delta_bar, map_mul, map_intCast, map_mul, map_intCast,
      val_star_Paint, gN_star, mul_left_comm, ← mul_assoc (s:ℂ)]
    norm_cast
    rw [← pow_two, sign_sq, Int.cast_one, one_mul]
  rw [eq_inv_mul_iff_mul_eq₀ (((Group.isUnit g).map χ).map f).ne_zero]
  by_cases hg : g ∈ gSub
  · exact pos hg
  let a := g*c
  have ha : a ∈ gSub := by unfold a; rw [← gChar_eq_one, map_mul, (gChar_eq_neg g).mpr hg]; simp
  rw [show g = a*c by simp [a, mul_assoc], map_mul, map_mul, mul_assoc, swap, pos ha]

variable {d : ℤ} {g : GalAbs ℚ} {S : Finset Nat.Primes}
local notation "L" => refE.twS S (fun q => f (χ (FPlace.arithFrob (ratPlace q))))
local notation "interval" => ((d : ℂ)^2 - d * (f (χ g))⁻¹)
local notation "arch²" => (gArch w)^2

private theorem cantor_value (h : Mode τ f ν)
    (hS : ∀ q, q ∈ S ↔ q.val ∣ M)
    (hM : gConductor ∣ M)
    (hg : Stamps g d) (hu : Mild d) (hc : (gNorm d).Coprime M) :
    dtOver eqn ℂ (refE.perZ (vane s)) * cantor τ d ν 1 =
      -(M : ℂ) * arch² * interval * L := by
  let loc := fun q => f (χ (ratPlace q).arithFrob)
  have hl (q) (hq : q ∉ S) (v : (ZMod M)ˣ) (e : v.val = q.val) :
      ν v = loc q := by
    unfold loc
    rw [h]
    congr 1
    apply Units.ext
    rw [e, cycMod_arithFrob (ratPlace q) ((hS q).not.mp hq)]
    rfl
  have nd : (gNorm d : ℂ) = (d : ℂ)^2 := by
    simpa [sq] using congrArg gArch (gNorm_in (d : Gauss ℤ))
  have F := sum_dtheta hM ν hu (chip M g) (hg.betaMod (NeZero.ne M) hc).symm S hS loc hl
  rw [← h.chip hg.mem, nd, map_intCast] at F

  rw [dt_perZ, alpha_vane, cantor]
  simp only [AlgEquiv.one_apply, delta, map_mul, qbarComplex_gEmbed,
    mul_left_comm _ (gArch w), ← Finset.mul_sum]
  dsimp only [loc] at F
  linear_combination arch² * F

private def anchor : ℚ :=
  refE.readingForm ((dt eqn).symm 1)

private lemma reading (R : Type) [Field R] [Algebra ℚ R] (x : refE.LieOver R) :
    refE.readingOver R x = (anchor : R) * dtOver eqn R x := by
  let v := (dt eqn).symm 1
  have h : dtOver eqn R (refE.lieExtend R v) = 1 := by
    refine (dtOver_extend _ _).trans ?_
    rw [show dt eqn v = 1 from LinearEquiv.apply_symm_apply _ _, map_one]
  have h2 : refE.readingOver R (refE.lieExtend R v) = (anchor : R) := by
    rw [← eq_ratCast (algebraMap ℚ R)]
    exact refE.lieBasisOver_repr (S:=R) refE.readingBasis v 0
  have e : x = dtOver eqn R x • refE.lieExtend R v :=
    (dtOver eqn R).injective (by rw [map_smul, h, smul_eq_mul, mul_one])
  conv_lhs => rw [e]
  rw [map_smul, h2, smul_eq_mul, mul_comm]

/-- Local evaluation of a complex critical cocycle, via a finite sum. -/
def Sings (j : Warp p) {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [NormedAlgebra ℚ_[p] K]
    (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (τ : Branch p) (d : ℤ) (ν : (ZMod M)ˣ →* ℂ) (r : ℂ)
    (z : GalAbs ℚ → refE.cofShape → ℂ) : Prop :=
  ∃ v : Paint M → K,
    (∀ a, algebraMap K _ (v a) = e (delta τ d a)) ∧
    ∀ x : refE.boundedOver K,
      (M : ℂ) * refE.keelCF j e x.val (z ∘ GalAbs.ratRest e) =
        -r * ∑ a : Paint M, ν (gN a.val) *
          j.base (Algebra.trace ℚ_[p] K (v a * breath K x))

section
variable (j : Warp p) (K : Port p)

omit [Palette] in
private def take (g : Gal(K/ℚ_[p])) : K →+* ℂ :=
  j.iso.toRingHom.comp
    ((algebraMap K (AlgebraicClosure ℚ_[p])).comp g.toAlgHom.toRingHom)

omit [Palette] in
private lemma totals (a : K) :
    j.base (Algebra.trace ℚ_[p] K a) = ∑ g, take j K g a := by
  unfold Warp.base
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply _ K, trace_eq_sum_automorphisms,
      map_sum, map_sum]
  rfl

omit [Palette] in
private lemma compat (g) (a : K) (d) (e : algebraMap K _ a = K.emb d) :
    take j K g a = qbarComplex ((ratPlace p).loc (K.up g) d) := by
  change j.iso ↑(g a) = _
  rw [← K.up_apply, ← j.compat]
  have he : (ratPlace p).prolong ((ratPlace p).loc (K.up g) d) =
      (K.up g) ((ratPlace p).prolong d) := (Place.finite (ratPlace p)).loc_apply _ _
  rw [he, ← K.prolong_emb, ← e, K.prolong.commutes]
  rfl

end

private theorem canon (h : Mode τ f ν) (hS : ∀ q, q ∈ S ↔ q.val ∣ M)
    (hM : gConductor ∣ M)
    (hg : Stamps g d) (hu : Mild d) (hc : (gNorm d).Coprime M)
    {j : Warp p} {r : ℂ} {z : G → refE.cofShape → ℂ}
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℚ_[p] K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}
    (hK : Sings j e τ d ν r z)
    {I : Type} [Fintype I]
    (emb : I → K →+* ℂ) (σ : I → G)
    (tr : ∀ a : K, j.base (Algebra.trace ℚ_[p] K a) = ∑ i, emb i a)
    (lifts : ∀ (i : I) (a : K) (b), algebraMap K _ a = e b → emb i a = qbarComplex (σ i b))
    (x : refE.boundedOver K) :
    refE.readingPeriod (vane s) * refE.keelCF j e x.val (z ∘ GalAbs.ratRest e) =
      arch² * r * interval * L *
        ∑ i, (f (χ (σ i)))⁻¹ * emb i (refE.readingOver K (refE.padicLogOver K x)) := by
  obtain ⟨v,hv,eval⟩ := hK
  apply mul_left_cancel₀ (show (M : ℂ) ≠ 0 by exact_mod_cast NeZero.ne M)
  rw [mul_left_comm]
  rw [eval x, EC.readingPeriod, reading, reading]
  simp_rw [tr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.mul_sum]
  have e : (∑ a : Paint M, ν (gN a.val) * emb i (v a * breath K x)) =
      cantor τ d ν (σ i) * emb i (breath K x) := by
    rw [cantor, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, lifts i _ _ (hv a), mul_assoc]
  rw [e, cantor_gal h, map_mul, map_ratCast,
    show dtOver eqn K (refE.padicLogOver K x) = breath K x from rfl]
  linear_combination -(anchor : ℂ) * r * (f (χ (σ i)))⁻¹ * emb i (breath K x) *
    cantor_value h hS hM hg hu hc

theorem pass (h : Mode τ f ν) (hS : ∀ q, q ∈ S ↔ q.val ∣ M)
    (hM : gConductor ∣ M)
    (hg : Stamps g d) (hu : Mild d) (hc : (gNorm d).Coprime M)
    {j : Warp p} {r : ℂ} {z : G → refE.cofShape → ℂ}
    (hz : ∀ᶠ K : Port p in atTop,
      @Sings p M _ _ j K inferInstance inferInstance inferInstance K.emb τ d ν r z) :
    refE.Pass (vane s) j (f ∘ χ) z (arch² * r * interval * L) := by
  rw [EC.pass_iff]
  filter_upwards [hz] with K hK x
  exact @canon p τ M _ _ f ν d g S h hS hM hg hu hc j r z
    K inferInstance inferInstance inferInstance K.emb hK
    _ _ (take j K) (fun i => (ratPlace p).loc (K.up i)) (totals j K) (compat j K) x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
