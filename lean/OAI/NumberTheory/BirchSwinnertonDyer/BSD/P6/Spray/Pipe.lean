module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Coat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Rating
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Cap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Wisp.Wisp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Kite.Period

/-!
# The critical integral

Calculates the transform of the explicit-reciprocity
differential, for every character through the right level
at any rung of the tower.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Esis Esis.Param Esis.Polar Esis.Garden Plate Patch
open scoped Common.Analytic Real
open Nat (Primes)
open _root_.Matrix Matrix

variable {E : EC ℚ} {p : Primes} {t : Style} {B M D c d : ℕ}
  {s : Stair p} {g : Tail s}

/-- Coat with twist. -/
def Kite.hue (k : Kite g) {a : ℕ} (χ : (ZMod (s.D a))ˣ → ℂ) :
    ((vine (s.D a) 0).scene here).Form :=
  (χ ∘ phase here) • coat g.l.c g.r.c (k.P a) (s.Q a) here

def Kite.alto (k : Kite g) (φ : Pose s E) (y : E.cofShape → ℤ) {a : ℕ}
    (χ : (ZMod (s.D a))ˣ → ℂ) : ℂ :=
  ((vine (s.D a) 0).scene here).integral
    (k.hue χ * ((vine (s.D a) 0).scene here).pull (E.qp.scene here).toStage
      ((φ.low a).pt here) (E.flageta here y))

open Modular.GF Y.Fleece

private lemma icy {L} [Tall L] {c : ℕ} {P : Tile L}
    (hc : c.Coprime 6) (hp : c • P ≠ 0) (M : Label L) {z : ℂ} (hz : 0 < z.im) :
    ice 1 (mount M (polarize 1 (bean 0 c P))) z = rho * V c P M z / L := by
  rw [Wisp.V_ice hc hp M hz]
  field_simp [NeZero.ne (L:ℂ)]

lemma Kite.hue_cold (k : Kite g) {a : ℕ} (χ : (ZMod (s.D a))ˣ → ℂ) :
    Cold (book (s.D a) 0 here) (k.hue χ) (bean 0 g.l.c (k.P a))
      (bean 0 g.r.c (s.Q a)) (fun M => χ (GeneralLinearGroup.det M)) := by
  intro M x hx
  have e := coat_pull g.l.c g.r.c (k.P a) (s.Q a) here M x hx
  rw [Book.pull] at e
  rw [Book.pull, Kite.hue, Stage.pull_smul_fn, Pi.smul_apply',
      Function.comp_apply, book_ch, ch_root, phase_rootPt _ _ hx, e, ← mul_smul]
  congr 1
  have hp : g.l.c • k.P a ≠ 0 := k.left.c_ne_zero a
  have hq : g.r.c • s.Q a ≠ 0 := k.right.c_ne_zero a
  rw [icy g.l.coprime6 hp _ hx, icy g.r.coprime6 hq _ hx, ← rho]
  field_simp [rho_ne]

section

variable {R : Type} [CommRing R] [TopologicalSpace R] [Algebra ℤ_[p] R]

private lemma Flies.catches {φ : Pose s E} {k : Kite g} {a : ℕ}
    {ν : (ZMod (s.D a))ˣ →* R} {z}
    (h : Flies φ k (ν.comp (cycMod ℚ _)) z) :
    k.Catches Vista.qq (φ.low a) (φ.feedsLow a here) ν z := by
  intro n A _ _ _ q l u e he
  have aj := Nat.le_add_right a n
  have nj : n ≤ a+n := Nat.le_add_left n a
  let ρ := u.comp (ZMod.castHom (pow_dvd_pow p.val nj) _)
  rw [← k.spray_pool _ aj ρ nj u] at he
  rw [← E.pushM_gear]
  exact h.spray _ l _ _ _ (through_raise _ _ (fun _ => rfl)) e he

end

namespace Job

variable [NeZero B] [NeZero M] [NeZero D]

theorem piper (j : Job E p t B M D c d) (C : Comb E) (a : ℕ)
    (u : (ZMod (rise p M a))ˣ →* ℂ) (χ : Γ →* ℂ)
    (h : ∀ g, χ g = u (cycMod ℚ _ g)) (he : χ qbarConj = ↑C.e) :
    (∑ i, (j.kite i).alto (j.swan C.toPin).pose C.y (a := a)
      (u.comp (ZMod.unitsMap (j.rising a).yard.right))) =
    four C B t c d χ * E.twS (omitAt M) (fun q => χ (ratPlace q).arithFrob) := by
  let ψ : DirichletCharacter ℂ (rise p M a) := MulChar.ofUnitHom u.toHomUnits
  have unit (z) : ψ z.val = u z := by
    simp [ψ]
  have ep : ψ (-1) = C.e := by
    rw [← he, h, cycMod_qbarConj]
    exact unit (-1)
  have J := j.rising a
  have vk (c) (hc : Nat.Coprime c (rise p D a)) :
      χ ((knock c)⁻¹) = (ψ c)⁻¹ := by
    rw [map_inv, h, ← unit, cycMod_knock (hc.of_dvd_right J.yard.right)]
  obtain ⟨Λ,tr,H⟩ := J.yard.crit C j.yard.band (j.stair.base a) c d
    J.left.coprime J.right.coprime j.left.level j.right.level (dvd_refl _) ψ ep
  have val := H (fun q => χ (ratPlace q).arithFrob) (by
    intro q hq
    rw [h, ← unit, cycMod_arithFrob _ (mt mem_omitAt.mpr hq)]
    rfl)
  have punct : omitAt (rise p M a) = omitAt M := by
    rw [rises]
    ext q
    have : NeZero p.val := ⟨p.prop.ne_zero⟩
    rw [mem_omitAt, mem_omitAt, q.prop.dvd_mul]
    exact ⟨fun h => h.elim id (fun k => (q.prop.dvd_of_dvd_pow k).trans j.dv), Or.inl⟩
  suffices (∑ i, (j.kite i).alto (j.swan C.toPin).pose C.y (a := a)
      (u.comp (ZMod.unitsMap J.yard.right))) = -(2 * π * Λ 1) by
    rw [this, val, neg_mul, neg_neg, four, vk c J.left.coprime, vk d J.right.coprime, punct]
  unfold Kite.alto
  refine Polar.critical (j.stair.large a) tr ?_ ((j.swan C.toPin).matchesLow C.y a)
  intro i
  convert! (j.kite i).hue_cold (a := a) (u.comp (ZMod.unitsMap J.yard.right)) using 1
  funext g
  exact unit (ZMod.unitsMap J.yard.right (GeneralLinearGroup.det g))


variable {j : Job E p t B M D c d} {C : Comb E} {a : ℕ}
variable {R : Type} [CommRing R] [TopologicalSpace R] [Algebra ℤ_[p] R]
variable {χ : Γ →* R} {z : Γ → E.cofShape → R}

omit [NeZero B] [NeZero M] in
private lemma pitch_one [IsModuleTopology ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R]
    {i : Tile B} (ν : (ZMod (j.stair.D a))ˣ →* R)
    (h : ∀ g, χ g = ν (cycMod ℚ _ g))
    (hz : Flies (j.swan C.toPin).pose (j.kite i) χ z)
    {w : Warp p} (f : R →+* ℂ)
    (hc : ∀ x, f (algebraMap ℤ_[p] R x) = w.base x) :
    ∃ x : ℂ, E.Pass C.y w (fun g => f (χ g)) (rinse f z) (E.readingPeriod C.y * x) ∧
      ∀ (σ : ℂ ≃+* ℂ) (g : Γ), (∀ b, σ (qbarComplex b) = qbarComplex (g b)) →
        E.readingPeriod C.y * σ x = (σ (f (χ g)))⁻¹ *
          (j.kite i).alto (j.swan C.toPin).pose C.y (a := a) (σ ∘ f ∘ ν) := by
  obtain rfl : χ = ν.comp (cycMod ℚ _) := MonoidHom.ext h
  exact hz.catches.pass hz.law hz.continuous C.y _ f hc

-- In this use of Cross we have the extra proviso, so in square style
-- the reciprocity calculation is invoked with tame primes in both rows;
-- neither row needs the ratio adjustment for a trivial tame part.
theorem Fellow.fife (hz : j.Fellow C.toPin χ z)
    (ht : Turns p M χ) (he : χ qbarConj = ↑C.e)
    (_hm : t.Square → ∃ q : Primes, q ≠ p ∧ q.val ∣ M)
    {w : Warp p} {f : R →+* ℂ} (hf : EC.Test p χ w f) :
    ∃ x : ℂ, E.Pass C.y w (fun g => f (χ g)) (rinse f z) (E.readingPeriod C.y * x) ∧
      ∀ (σ : ℂ ≃+* ℂ) (g : Γ), (∀ a, σ (qbarComplex a) = qbarComplex (g a)) →
        E.readingPeriod C.y * σ x = (σ (f (χ g)))⁻¹ *
          (σ (f (four C B t c d χ)) *
            E.twS (omitAt M) (fun q => σ (f (χ (ratPlace q).arithFrob)))) := by
  cases hf with
  | @mk O _ _ _ _ _ _ _ F hcF fin f hc =>
    obtain ⟨z,hflies,rfl⟩ := hz.tower
    obtain ⟨a,u,hu⟩ : ∃ (a : ℕ) (u : (ZMod (rise p M a))ˣ →* O),
        ∀ g, F (χ g) = u (cycMod ℚ _ g) := by
      obtain ⟨a,t,h⟩ := ht.through F.toRingHom hcF fin
      have : p.val^a*M ∣ rise p M a := by rw [rises,mul_comm]
      exact ⟨a, _, through_raise this t h⟩
    let ν := u.comp (ZMod.unitsMap (j.rising a).yard.right)
    let χ' := pushC F.toRingHom χ
    have h g : χ' g = ν (cycMod ℚ _ g) :=
      through_raise (j.rising a).yard.right u hu g
    choose x hx hξ using fun i =>
      pitch_one (C := C) (j := j) (a := a) ν h ((hflies i).map F hcF (fun _ => rfl)) f hc
    refine ⟨∑ i, x i, ?_, ?_⟩
    · rw [rinse_total, Finset.mul_sum]
      exact sums _ EC.Pass.zero EC.Pass.add hx
    intro σ g hg
    rw [map_sum, Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hξ i σ g hg), ← Finset.mul_sum]
    let f' := σ.toRingHom.comp f
    let f'' := f'.comp F.toRingHom
    let ψ := pushC f'' χ
    have value := j.piper C a (f'.toMonoidHom.comp u) ψ
      (fun g => congrArg f' (hu g))
      (show f'' (χ qbarConj) = _ by rw [he, map_intCast])
    rw [← map_four f'' (χ := χ) (fun _ => rfl)] at value
    exact congrArg (_ * ·) value

end Job
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
