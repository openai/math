module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.MPS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Vertical
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia

/-!
# Vertical and local nonsingularity tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Common

namespace BSD.P6.Patch

open Nat (Primes)
open Topology Filter Brand
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {p : Primes} {S : Finset Primes} {m n : Finset Tape} {q r : Tape}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {g : G}
open Polynomial

/-- The determinant test for ruling out local invariants of the dual. -/
def echo (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) (m : Finset Tape) (g : G) : Board p m :=
  (1 - aft ρ τ m g⁻¹).det

def echoPoly (ρ : RepMat Γ ι ℤ_[p]) (g : G) : Polynomial ℤ_[p] :=
  (arithDual ρ (blur (g⁻¹))).charpolyRev

section
variable (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) (m : Finset Tape)

theorem echoPoly_zero (g) : (echoPoly ρ g).coeff 0 = 1 := by
  rw [echoPoly, coeff_zero_eq_eval_zero]; change eval₂ _ _ _ = _; rw [eval₂_charpolyRev]; simp

theorem echo_eq (g) : echo ρ τ m g =
    (echoPoly ρ g).eval₂ (algebraMap _ _) (coat τ m g) := by
  rw [echo,aft_apply,inv_inv,echoPoly,eval₂_charpolyRev]

theorem echo_floor (hc : cycG p g = 1) :
    echo ρ τ m g ∈ (boardFloor p m).range := by
  obtain ⟨x,hx⟩ := coat_onFloor τ hc m
  have e : (boardFloor p m).comp MvPowerSeries.C = algebraMap _ _ :=
    RingHom.ext (boardFloor_C p m)
  exact ⟨(echoPoly ρ g).eval₂ MvPowerSeries.C x, by rw [echo_eq,hom_eval₂,e,hx]⟩

end

theorem echo_lone (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p)
    (hc : cycG p g = 1) (hq : q ∈ m) :
    lone p hq (echo ρ τ m g) =
      (echoPoly ρ g).eval₂ PowerSeries.C
        (groupLike p (Multiplicative.ofAdd (dial p q g))).val := by
  have e : (lone p hq).comp (algebraMap ℤ_[p] _) = PowerSeries.C :=
    RingHom.ext (lone_algebraMap p hq)
  rw [echo_eq,hom_eval₂,e,lone_coat τ hc]

theorem high_inertia (p : Primes) (a : ℤ_[p]ˣ) :
    ∃ g, Inertia (tape p) g ∧ cyc ℚ p (blur g) = a := by
  obtain ⟨g,hg,h⟩ := cyc_surjective_localInertia p a
  refine ⟨still ((ratPlace p).loc g), Eventually.of_forall fun _ => ⟨g,hg,rfl⟩,?_⟩
  rw [blur_still,cyc_loc]
  exact h

theorem Mobile.high_dec (hm : Mobile p m) :
    ∃ g, DecAt (tape p) g ∧ cycG p g = 1 ∧
      ∀ q ∈ m, dial p q g = dial p q (frob (tape p)) := by
  obtain ⟨t,ht,h⟩ := high_inertia p (cyc ℚ p (blur (frob (tape p))))⁻¹
  exact ⟨t*frob (tape p),ht.decAt.mul (Frob.frob _).decAt, by simp [cycG_apply,h],
    fun q hq => by rw [dial_mul,ht.dial_zero ((hm.static p).apart hq),zero_add]⟩

theorem Mobile.echo_high (hm : Mobile p m)
    (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) (w : Γ) :
    ∃ g, Inertia (tape p) g ∧ echo ρ τ m g =
      MvPowerSeries.C ((echoPoly ρ g).eval₂ PowerSeries.C (gal τ w).val) := by
  obtain ⟨g,hg,h⟩ := high_inertia p (cyc ℚ p w)
  refine ⟨g,hg,?_⟩
  have e : MvPowerSeries.C.comp PowerSeries.C = algebraMap ℤ_[p] (Board p m) :=
    (RingHom.ext (board_alg p m)).symm
  rw [echo_eq,hm.coat_p τ hg,hom_eval₂,e,gal_apply,h,gal_apply]

theorem rich_frob (τ : Branch p) {x} (hx : x ≠ p) :
    Rich p (gal τ (ratPlace x).arithFrob).val :=
  rich_char_nat τ _ x.prop.one_lt _ (cyc_frob p x hx)

theorem echo_lone_ne (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p)
    (hc : cycG p g = 1) (hq : q ∈ m) (hne : dial p q g ≠ 0) :
    lone p hq (echo ρ τ m g) ≠ 0 := by
  rw [echo_lone ρ τ hc hq]
  intro he
  apply (rich_groupLike p (x := Multiplicative.ofAdd (dial p q g)) hne).eval₂_of_coeff
    (P := echoPoly ρ g) (i := 0) (by rw [echoPoly_zero]; exact isUnit_one)
  rw [he]
  exact dvd_zero _

theorem Donor.cost_ne (h : Donor p m q) (hq : Returning p q)
    (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) :
    cost ρ τ m q ≠ 0 := by
  obtain ⟨r,hr,-,hn⟩ := h
  change echo _ _ _ _ ≠ 0
  intro he
  exact echo_lone_ne ρ τ ((Frob.frob q).cycG_eq_one hq) hr hn (by rw [he,map_zero])

theorem Mobile.separate (hm : Mobile p m) (hd : Donor p m (tape p))
    (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) :
    ∃ g u, DecAt (tape p) g ∧ DecAt (tape p) u ∧
      IsRelPrime (echo ρ τ m g) (echo ρ τ m u) := by
  obtain ⟨x,hx⟩ := exists_ne p
  obtain ⟨g,hg,eg⟩ := hm.echo_high ρ τ (ratPlace x).arithFrob
  obtain ⟨u,hu,hc,h⟩ := hm.high_dec
  obtain ⟨Q,hQ⟩ := echo_floor ρ τ m hc
  refine ⟨g,u,hg.decAt,hu,?_⟩
  rw [eg, ← hQ]
  apply MPS.coprime_C_map_C
  · exact (rich_frob τ hx).eval₂_of_coeff (i := 0) (by rw [echoPoly_zero]; exact isUnit_one)
  · obtain ⟨q,hq,-,hn⟩ := hd
    intro he
    exact echo_lone_ne ρ τ hc hq (by rw [h q hq]; exact hn) (by rw [← hQ,he,map_zero,map_zero])

theorem vertical_coat (τ : Branch p) {x} (hx : x ≠ p) (m)
    (P : Polynomial ℤ_[p]) (hP : P.coeff 0 = 1) :
    ¬ (p.val : Board p m) ∣ P.eval₂ (algebraMap _ _) (coat τ m (frob (tape x))) := by
  intro hd
  have h := map_dvd (trimTo p m) hd
  rw [map_natCast,trimTo_eval₂,trimTo_coat,frob_tape,blur_still,PowerSeries.algebraMap_eq] at h
  exact (rich_frob τ hx).eval₂_of_coeff (i := 0) (P := P) (by rw [hP]; exact isUnit_one) h

variable {k : Type} [Field k]

private theorem coprime_ker {R : Type} [CommRing R] {φ : R →+* k}
    (hp : (RingHom.ker φ).IsPrincipal) {a b} (h : IsRelPrime a b) (ha : φ a = 0) :
    φ b ≠ 0 := by
  intro hb
  obtain ⟨t,ht⟩ := hp.principal
  have H (x) : φ x = 0 ↔ t ∣ x := by rw [← RingHom.mem_ker,ht]; exact Ideal.mem_span_singleton
  exact ((h ((H a).mp ha) ((H b).mp hb)).map φ).ne_zero ((H t).mpr dvd_rfl)

variable {φ : Board p m →+* k}

theorem vertical_coat_ne (hp : (RingHom.ker φ).IsPrincipal) (hv : (p.val : k) = 0)
    (τ : Branch p) {x} (hx : x ≠ p)
    (P : Polynomial ℤ_[p]) (hP : P.coeff 0 = 1) :
    φ (P.eval₂ (algebraMap _ _) (coat τ m (frob (tape x)))) ≠ 0 :=
  coprime_ker hp
    (MPS.prime_p.irreducible.isRelPrime_iff_not_dvd.mpr (vertical_coat τ hx m P hP))
    (by rw [map_natCast,hv])

theorem vertical_cost_ne (hp : (RingHom.ker φ).IsPrincipal) (hv : (p.val : k) = 0)
    (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) {x} (hx : x ≠ p) :
    φ (cost ρ τ m (tape x)) ≠ 0 := by
  change φ (echo _ _ _ _) ≠ 0
  rw [echo_eq]
  exact vertical_coat_ne hp hv τ hx _ (echoPoly_zero ..)

theorem Guarded.test (h : Guarded p m) (hm : Mobile p m)
    (hp : (RingHom.ker φ).IsPrincipal) (hq : q ∈ insert (tape p) m)
    (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p) :
    ∃ g, DecAt q g ∧ φ ((1 - aft ρ τ m g).det) ≠ 0 := by
  by_contra! hh
  have fail (g) (hg : DecAt q g) : φ (echo ρ τ m g) = 0 := hh _ hg.inv
  have hd := h q hq
  rcases Finset.mem_insert.mp hq with rfl|hq
  · obtain ⟨g,u,hg,hu,hcop⟩ := hm.separate hd ρ τ
    exact coprime_ker hp hcop (fail g hg) (fail u hu)
  have he := fail (tau p q) (tau_inertia ..).decAt
  rw [echo, hm.aft_inv_tau ρ τ hq,add_smul,one_smul,sub_add_eq_sub_sub,sub_self,
    zero_sub,← neg_smul,Matrix.det_smul,Matrix.det_one,mul_one,map_pow,map_neg] at he
  have hz : φ (key p m q) = 0 := by
    by_contra hn; exact pow_ne_zero _ (neg_ne_zero.mpr hn) he
  have dv := ker_simple hp (key_simple p hq) hz (fail _ (Frob.frob q).decAt)
  obtain ⟨d,hd,hne,hn⟩ := hd
  have hz := map_dvd (lone p hd) dv
  rw [lone_key_ne p hd (Ne.symm hne),zero_dvd_iff] at hz
  exact echo_lone_ne ρ τ ((Frob.frob q).cycG_eq_one (hm.ret hq)) hd hn hz

end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
