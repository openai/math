module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam.Engine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Source
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Cardinal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll
import Mathlib.LinearAlgebra.FreeModule.PID


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam

open Nat (Primes)
open Common Patch Brand
open scoped PowerSeries.WithPiTopology

open Filter

section Orders

variable (p : Primes) {c : ℕ}

/-- The values ξ(c) escape any fixed target as the conductor grows. -/
lemma order_large (hc : 1 < c) (hp : c.Coprime p.val) (t : ℂ) :
    ∀ᶠ j in atTop, ∀ ξ : DirichletCharacter ℂ (p.val ^ j),
      ξ.IsPrimitive → ξ c ≠ t := by
  have : Fact p.val.Prime := ⟨p.2⟩
  filter_upwards [eventually_ge_atTop 3, (tendsto_pow_atTop_atTop_of_one_lt p.2.one_lt).eventually
    (eventually_gt_atTop (c ^ (p.val^2 * orderOf t)))] with j hj hj' ξ hξ he
  subst t
  let u := ZMod.unitOfCoprime c (hp.pow_right j)
  let B := orderOf (ξ c)
  have hB : 0 < B := by
    refine Nat.pos_of_dvd_of_pos ?_ (orderOf_pos u)
    rw [orderOf_dvd_iff_pow_eq_one, ← map_pow]
    change ξ (u.val ^ _) = 1
    rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
  let x : Rohrlich.band ξ B := ⟨u,(Rohrlich.mem_band _ _ _).mpr (pow_orderOf_eq_one _)⟩
  let d := Nat.card (Rohrlich.band ξ B)
  have low : 1 < c ^ d := one_lt_pow₀ hc Nat.card_pos.ne'
  have high : c ^ d < p.val ^ j :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (zero_lt_one.trans hc)
      (Rohrlich.card_band p.val j hj ξ hξ B hB)) hj'
  have pow : (↑(c ^ d) : ZMod (p.val ^ j)) = ↑(1 : ℕ) := by
    rw [Nat.cast_pow]
    change (x.val.val)^d = _
    rw [← Units.val_pow_eq_pow_val, ← SubgroupClass.coe_pow, pow_card_eq_one']
    simp
  have p2 := low.trans high
  rw [← ZMod.val_natCast_of_lt high, pow, ZMod.val_natCast_of_lt p2] at low
  exact lt_irrefl _ low

end Orders

section Lattice

variable {A : Type} [CommGroup A] (ξ : A →* ℂ)

/-- ℤ[ξ]. -/
def Cabin : Subalgebra ℤ ℂ := Algebra.adjoin ℤ (Set.range ξ)

def rider : A →* Cabin ξ :=
  ξ.codRestrict (Cabin ξ) (fun a => Algebra.subset_adjoin ⟨a,rfl⟩)

lemma exists_basis [Finite A] :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Module.Basis ι ℤ (Cabin ξ)) := by
  have : Module.Finite ℤ (Cabin ξ) := by
    change Module.Finite ℤ (Cabin ξ).toSubmodule
    rw [Module.Finite.iff_fg, Cabin, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange,
      Submonoid.closure_eq, MonoidHom.coe_mrange]
    exact Submodule.fg_span (Set.finite_range ξ)
  exact ⟨_, inferInstance, ⟨Module.Free.chooseBasis _ _⟩⟩

variable {L : Type} [CommRing L]
variable {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ L)
variable [Fintype A] (ψ : A →* L)

def cabinWeight (i : ι) (a : A) : ℤ := b.repr (ψ a) i

/-- Reconstruct the ψ-weighted sum over L tensor R, by any simultaneous evaluation. -/
lemma assemble {R : Type} [CommRing R] {S : Type} [CommRing S]
    (f : R →+* S) (g : L →+* S) (v : A → R) :
    ∑ i, g (b i) * f (∑ a, (cabinWeight b ψ i a : R) * v a) =
      ∑ a, g (ψ a) * f (v a) := by
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = g (∑ i, cabinWeight b ψ i a • b i) * f (v a) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_intCast, zsmul_eq_mul, map_mul, map_intCast]
      ring
    _ = _ := congrArg (fun x => g x * _) (b.sum_repr (ψ a))

end Lattice

section Reindex

variable {A : Type} [CommGroup A] [Fintype A]
variable {R : Type} [CommRing R] (ψ : A →* R)

/-- Four terms from the additive formula, after weighting by ψ. -/
lemma four_terms (C D X Y : R) (c d : A) (t : A → R) :
    ∑ a, ψ a *
        (C * D * t a - X * D * t (a*c) - C * Y * t (a*d⁻¹) + X * Y * t (a*c*d⁻¹)) =
      (∑ a, ψ a * t a) * ((C - ψ c⁻¹ * X) * (D - ψ d * Y)) := by
  have shift (m : R) (u : A) : ∑ a, ψ a * (m * t (a*u)) =
      (∑ a, ψ a * t a) * (ψ u⁻¹ * m) := by
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun a => ?_
    change _ = ψ (a*u) * t (a*u) * _
    rw [mul_mul_mul_comm (ψ _), ← map_mul, mul_inv_cancel_right]
    ring
  have main := shift (C*D) 1
  simp only [mul_one, inv_one, map_one, one_mul] at main
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc _ c (d⁻¹)]
  rw [main, shift, shift, shift, mul_inv_rev, inv_inv, map_mul]
  ring

end Reindex

/-! ### Additive jobs -/

open Spray Esis.Param

variable {E : EC ℚ} {p : Primes} {τ : Branch p} {h : Γ}
variable {c d j B : ℕ}

local instance ne_conductor : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩

/-- Use M = pʲ for the additive system; B prime-to-p part of the
conductor. -/
structure Train (E : EC ℚ) (p : Primes) (c d B j : ℕ) : Prop where
  left : Fuel E p c
  right : Fuel E p d
  pos : 0 < j
  divides : B ∣ E.conductor
  cop : B.Coprime p.val
  base : E.conductor ∣ B * p.val ^ j

lemma trains (hc : Fuel E p c) (hd : Fuel E p d) :
    ∃ B, NeZero B ∧ ∀ᶠ j in atTop, Train E p c d B j := by
  obtain ⟨B,k,hk,hB⟩ := split_level E.conductor p
  have dv : B ∣ E.conductor := ⟨_,hk⟩
  refine ⟨B, ⟨(Nat.pos_of_dvd_of_pos dv E.conductor_pos).ne'⟩, ?_⟩
  filter_upwards [eventually_gt_atTop k] with j hj
  exact ⟨hc, hd, Nat.zero_lt_of_lt hj, dv, hB,
    hk ▸ mul_dvd_mul dvd_rfl (pow_dvd_pow _ hj.le)⟩

abbrev Gates (p : Primes) (j : ℕ) := (ZMod (p.val ^ j))ˣ

def badge (P : Pin E) (y : E.cofShape → ℤ) (a : Gates p j) : ℤ :=
  E.brace y (-P.strokeVec a.val)

lemma badge_eq (P : Pin E) {e : ℤ} {y} (hy : E.Vane e y) (a : Gates p j) :
    badge P y a = -(thread P hy).stroke a.val := by
  rw [badge, E.brace_int, Matrix.mulVec_neg, dotProduct_neg, ← Comb.stroke_pair]; rfl

namespace Train

variable (t : Train E p c d B j)

include t

lemma large : 1 < p.val ^ j := one_lt_pow₀ p.prop.one_lt t.pos.ne'

lemma omissions : omitAt (p.val ^ j) = {p} := by
  rw [omitAt_pow _ t.pos.ne', omitAt_prime]

private lemma suitable {n : ℕ} (g : Fuel E p n) :
    Suitable E.conductor (B * p.val ^ j) n :=
  ⟨g.gt, g.safe, (g.base.of_dvd_right t.divides).mul_right (g.cop.pow_right _), g.level⟩

lemma job (a : Gates p j) :
    Job E p (.plus a.val) B (p.val ^ j) (B * p.val ^ j) c d where
  yard := ⟨⟨rfl, t.cop.pow_right _⟩, t.base, t.divides, dvd_rfl, fun h => h.elim, t.large⟩
  dv := dvd_pow_self _ t.pos.ne'
  left := t.suitable t.left
  right := t.suitable t.right

def u : Gates p j := ZMod.unitOfCoprime _ (t.left.cop.pow_right j)
def v : Gates p j := ZMod.unitOfCoprime _ (t.right.cop.pow_right j)

variable [NeZero B] (P : Pin E)

lemma bad :
    excludes c d (B * p.val ^ j) = exceptions E p c d := by
  rw [exceptions, excludes, excludes]
  congr 1
  rw [omitAt_mul, omitAt_mul, omitAt_prime, t.omissions, Finset.union_comm]
  refine Finset.Subset.antisymm
    (Finset.union_subset_union_right (omitAt_mono t.divides)) ?_
  apply Finset.union_subset Finset.subset_union_left
  have := omitAt_mono t.base
  rwa [omitAt_mul, t.omissions, Finset.union_comm] at this

/-- One additive system (after normalization). -/
def fleet (τ : Branch p) (h : Γ) (a : Gates p j) : Entries E p :=
  drive (t.job a) P τ h

lemma fleet_coach (τ : Branch p) (hh : E.axle p h ≠ 0) (a : Gates p j) :
    Coach τ h (exceptions E p c d) (t.fleet P τ h a) := by
  rw [← t.bad]
  exact drive_coach _ _ _ hh

def bill (τ : Branch p) (n : ℕ) : Λ p := n * wind τ (knock n)⁻¹

def price (τ : Branch p) (h : Γ) (y : E.cofShape → ℤ) (a : Gates p j) : Λ p :=
  algebraMap _ _ (E.axle p h) * knots B *
    (c ^ 2 * d ^ 2 * badge P y a
      - bill τ c * d ^ 2 * badge P y (a * t.u)
      - c ^ 2 * bill τ d * badge P y (a * t.v⁻¹)
      + bill τ c * bill τ d * badge P y (a * t.u * t.v⁻¹))

lemma fleet_song {y} (hy : E.Vane (sign τ) y) (a : Gates p j) :
    Song τ y (t.price P τ h y a) (seat (t.fleet P τ h a)) := by
  suffices t.price P τ h y a =
      algebraMap _ _ (E.axle p h) * four (thread P hy) B (.plus a.val) c d (wind τ) by
    rw [this]
    exact drive_song (t.job a) _ _ (fun h => h) t.omissions
  have hu : t.u.val = c := rfl
  have hv : t.v⁻¹.val = (d : ZMod (p.val ^ j))⁻¹ := rfl
  simp only [price, four, bill, Comb.cross, Comb.tip, badge_eq _ hy, Units.val_mul, hu, hv,
    Nat.cast_one, mul_one, ZMod.inv_one, Int.cast_neg]
  rw [neg_mul, ← mul_neg, ← mul_assoc _ (knots B : Λ p)]
  congr 1
  simp only [mul_neg, ← mul_assoc]
  abel

section Weight

variable {ι L : Type} [CommRing L]
variable (τ : Branch p) (h : Γ) (y : E.cofShape → ℤ)
variable (b : Module.Basis ι ℤ L) (ψ : Gates p j →* L)

/-- One coordinate of the ψ-weighted system. -/
def train (i : ι) : Entries E p :=
  ∑ a, cabinWeight b ψ i a • t.fleet P τ h a

/-- One coordinate of its multiplier. -/
def rate (i : ι) : Λ p :=
  ∑ a, (cabinWeight b ψ i a : Λ p) * t.price P τ h y a

theorem coach (hh : E.axle p h ≠ 0) (i : ι) :
    Coach τ h (exceptions E p c d) (t.train P τ h b ψ i) :=
  Coach.sum _ (fun a => (t.fleet_coach P τ hh a).zsmul _)

theorem song (hy : E.Vane (sign τ) y) (i : ι) :
    Song τ y (t.rate P τ h y b ψ i) (seat (t.train P τ h b ψ i)) :=
  weight_song (t.fleet_song P hy) _

omit [NeZero B] in
/-- The multiplier in L tensor Λ (given by components).
In particular take L = ℤ[ξ] for ξ auxiliary character, using
a ℤ-basis of L. -/
theorem reconstruct [Fintype ι] {S : Type} [CommRing S]
    (g : L →+* S) (f : Λ p →+* S) :
    ∑ i, g (b i) * f (t.rate P τ h y b ψ i) =
      (f (algebraMap _ _ (E.axle p h)) * knots B) *
        ((∑ a, g (ψ a) * badge P y a) *
          ((c ^ 2 - g (ψ t.u⁻¹) * f (bill τ c)) *
           (d ^ 2 - g (ψ t.v) * f (bill τ d)))) := by
  simp only [rate]
  rw [assemble]
  simp only [price, map_mul, map_add, map_sub, map_pow, map_natCast, map_intCast]
  simp_rw [mul_left_comm (g _) (f _ * _)]
  rw [← Finset.mul_sum]
  exact congrArg (_ * ·) (four_terms (g.toMonoidHom.comp ψ) _ _ _ _ _ _
    (fun a => (badge P y a : S)))

end Weight

end Train

/-! ### Horizontal nonvanishing -/

def visitor (ξ : DirichletCharacter ℂ (p.val ^ j)) : Gates p j →* ℂ :=
  (Units.coeHom _).comp ξ.toUnitHom

open Train (bill)

private lemma escape {C D x y : ℂ} (hc : C ≠ 0) (hd : D ≠ 0)
    {G : Type} [CommGroup G] (v : G →* ℂ) (c d : G)
    (hx : v c ≠ x / C) (hy : v d ≠ D / y) :
    (C - v c⁻¹ * x) * (D - v d * y) ≠ 0 := by
  apply mul_ne_zero <;> rw [Ne, sub_eq_zero] <;> intro h
  · apply hx
    rw [eq_div_iff hc, h, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  · exact hy ((eq_div_iff (right_ne_zero_of_mul (h ▸ hd))).mpr h.symm)

private lemma bloom (P : Pin E) {y} (hy : E.Vane (sign τ) y) :
    ∀ᶠ j in atTop, ∀ ξ : DirichletCharacter ℂ (p.val ^ j), ξ.IsPrimitive →
      ξ (-1) = (-sign τ : ℤ) →
        ∑ a, visitor ξ a * badge P y a ≠ 0 := by
  filter_upwards [(thread P hy).flood p] with j hj ξ hξ hs
  simp only [badge_eq _ hy, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Ne, neg_eq_zero]
  exact hj ξ hξ hs

/-- Nonvanishing of the weighted multiplier at f. Large enough
level (depending on f), all primitive characters of the required parity. -/
theorem rates_ne (P : Pin E) (hc : Fuel E p c) (hd : Fuel E p d)
    {y} (hy : E.Vane (sign τ) y) (hh : E.axle p h ≠ 0) (f : Λ p →+* ℂ) :
    ∀ᶠ j in atTop, ∀ (B : ℕ) (t : Train E p c d B j)
      (ξ : DirichletCharacter ℂ (p.val ^ j)),
      ξ.IsPrimitive → ξ (-1) = (-sign τ : ℤ) →
      ∀ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℤ (Cabin (visitor ξ))),
        ∑ i, (b i : ℂ) * f (t.rate P τ h y b (rider (visitor ξ)) i) ≠ 0 := by
  filter_upwards [bloom P hy,
    order_large p hc.gt hc.cop (f (bill τ c) / c ^ 2),
    order_large p hd.gt hd.cop (d ^ 2 / f (bill τ d))] with j hj hx hy B t ξ hi he ι ft b
  have : NeZero B := ⟨(Nat.pos_of_dvd_of_pos t.divides E.conductor_pos).ne'⟩
  refine ne_of_eq_of_ne (t.reconstruct P τ h y b _ (Cabin (visitor ξ)).val.toRingHom f)
    (mul_ne_zero (mul_ne_zero (pad_complex_ne f hh) (Int.cast_ne_zero.mpr (knots_ne B)))
      (mul_ne_zero (hj ξ hi he) ?_))
  exact escape (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc.ne))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne)) (visitor ξ) t.u t.v (hx ξ hi) (hy ξ hi)

/-- Meet horizontal places by ψ-weighted additive systems. -/
theorem cover (P : Pin E) (hc : Fuel E p c) (hd : Fuel E p d)
    {y} (hy : E.Vane (sign τ) y) (hh : E.axle p h ≠ 0) :
    Cover τ y h (exceptions E p c d) := by
  intro f
  obtain ⟨B, _, hj⟩ := trains hc hd
  obtain ⟨j, hj3, t, ne⟩ := ((eventually_ge_atTop 3).and
    (hj.and (rates_ne P hc hd hy hh f))).exists
  have hs : ((-sign τ : ℤ) : ℂ)^2 = 1 := by rcases hy.sign with e|e <;> simp [e]
  obtain ⟨ξ,hi,he⟩ := Rohrlich.exists_primitive p.val j hj3 _ hs
  obtain ⟨ι, ft, ⟨b⟩⟩ := exists_basis (visitor ξ)
  let ψ := rider (visitor ξ)
  exact ⟨ι, ft, t.rate P τ h y b ψ, t.train P τ h b ψ, fun i => b i,
    t.coach P τ h b ψ hh, t.song P τ h y b ψ hy, ne B t ξ hi he _ ft b⟩

/-- Transformation of the L-value ratio on each test. -/
theorem arithmetic {y : E.cofShape → ℤ} (hy : E.Vane (sign τ) y)
    {i : Warp p} {f : Λ p →+* ℂ} (hf : EC.Test p (wind τ) i f) :
    ∃ x : ℂ, ∀ (σ : ℂ ≃+* ℂ) (g : Γ),
      (∀ a, σ (qbarComplex a) = qbarComplex (g a)) →
          E.readingPeriod y * σ x = (σ (f (wind τ g)))⁻¹ *
            E.twS {p} (fun q => σ (f (wind τ (ratPlace q).arithFrob))) := by
  obtain ⟨P⟩ := Pin.nonempty E
  obtain ⟨h,hh⟩ : ∃ h, E.axle p h ≠ 0 := E.exists_comm_det p
  obtain ⟨c,hc⟩ := exists_fuel E p
  exact (cover P hc hc hy hh).arithmetic hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Steam
