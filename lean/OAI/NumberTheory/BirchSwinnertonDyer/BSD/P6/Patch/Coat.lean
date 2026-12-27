module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame

/-!
# The twist character on a patch, Euler product and guard predicate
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

open MvPowerSeries

def coat (τ : Branch p) (m : Finset Tape) : G →* Board p m where
  toFun g := C (gal τ (blur g)).val * ∏ q ∈ m, helix p m q (dial p q g)
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul, Units.val_mul, map_mul]
    simp only [dial_mul, helix_add, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm ..

section
variable (τ : Branch p)

theorem coat_apply (m g) :
    coat τ m g = C (gal τ (blur g)).val * ∏ q ∈ m, helix p m q (dial p q g) :=
  rfl

theorem unit_coat (m g) : IsUnit (coat τ m g) := (Group.isUnit g).map _

@[simp] theorem trimTo_coat (m g) : trimTo p m (coat τ m g) = (gal τ (blur g)).val := by
  simp [coat_apply]

@[simp] theorem dropTo_coat (h : n ⊆ m) (g) : dropTo p h (coat τ m g) = coat τ n g := by
  simp only [coat_apply, map_mul, map_prod, dropTo_C, dropTo_helix]
  rw [Finset.prod_subset h]
  intro q _ hq
  exact helix_off p hq _

@[simp] theorem coat_mirror (m) : coat τ m mirror = sign τ := by simp [coat_apply]

variable {g : G}

theorem coat_base (h : ∀ q ∈ m, dial p q g = 0) :
    coat τ m g = C (gal τ (blur g)).val := by
  simp +contextual [coat_apply, h]

theorem gal_eq_one (h : cycG p g = 1) : gal τ (blur g) = 1 := by
  rw [gal_apply, show cyc ℚ p _ = 1 from Units.ext h, map_one]

theorem coat_one (hc : cycG p g = 1) (h : ∀ q ∈ m, dial p q g = 0) :
    coat τ m g = 1 := by rw [coat_base τ h, gal_eq_one τ hc]; simp

theorem coat_single (hc : cycG p g = 1) (hq : q ∈ m)
    (h : ∀ r ∈ m, r ≠ q → dial p r g = 0) :
    coat τ m g = helix p m q (dial p q g) := by
  rw [coat_apply, gal_eq_one τ hc, Units.val_one, map_one, one_mul]
  exact Finset.prod_eq_single_of_mem q hq (fun r hr hn => by simp [h r hr hn])

theorem Mobile.coat_inertia (hm : Mobile p m) (hq : q ∈ m) (hg : Inertia q g) :
    coat τ m g = helix p m q (dial p q g) :=
  coat_single τ (hg.cycG_eq_one ((hm.ret hq).moving.apart _)) hq
    (fun _ hr h => hg.dial_zero (hm.apart hq hr (Ne.symm h)) _)

theorem coat_unram (ha : Away q m) (hne : Apart q (tape p)) (hg : Inertia q g) :
    coat τ m g = 1 :=
  coat_one τ (hg.cycG_eq_one hne) (fun _ hr => hg.dial_zero (ha.apart hr) _)

theorem Mobile.coat_static (hm : Mobile p m) {x} (hne : x ≠ p) (hg : Inertia (tape x) g) :
    coat τ m g = 1 :=
  coat_unram τ (hm.static x) (Eventually.of_forall (fun _ => hne)) hg

theorem Mobile.coat_p (hm : Mobile p m) (hg : Inertia (tape p) g) :
    coat τ m g = C (gal τ (blur g)).val :=
  coat_base τ (fun _ hr => hg.dial_zero ((hm.static p).apart hr) _)

theorem quietOn_coat (m) (hp : p ∈ S) : QuietOn (arena S m) (coat τ m) 1 :=
  fun _ ha _ hg => coat_unram τ (ha.mono (sub_arena ..))
    (ha.apart (mem_arena.mpr (.inl (tape_mem_grid.mpr hp)))) hg

theorem coat_conj (m u g) : coat τ m (u*g*u⁻¹) = coat τ m g := by
  rw [mul_assoc, map_mul, map_mul, mul_left_comm, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem coat_onFloor (hc : cycG p g = 1) (m) : coat τ m g ∈ (boardFloor p m).range := by
  rw [coat_apply, gal_eq_one τ hc, Units.val_one, map_one, one_mul]
  apply prod_mem
  intro q _
  exact ⟨floorSpin p m q _,rfl⟩

theorem lone_coat (hc : cycG p g = 1) (hq : q ∈ m) :
    lone p hq (coat τ m g) = (groupLike p (Multiplicative.ofAdd (dial p q g))).val := by
  rw [coat_apply, gal_eq_one τ hc, Units.val_one, map_one, one_mul, map_prod,
    Finset.prod_eq_single_of_mem q hq, lone_helix]
  intro r _ hn
  exact lone_helix_ne p hq hn _

end

/-! ## Euler product -/

def due (S : Finset Primes) (P : Primes → Polynomial ℤ_[p]) (τ : Branch p) (m) :
    Board p m :=
  product S P (algebraMap _ _) ((coat τ m).comp still)

section
variable (S) (P : Primes → Polynomial ℤ_[p]) (τ : Branch p)

theorem due_eq (m) :
    due S P τ m =
      ∏ x ∈ S.erase p, (P x).eval₂ (algebraMap _ _) (coat τ m (frob (tape x))) := rfl

theorem due_singleton (m) : due {p} P τ m = 1 := by simp [due_eq]

@[simp] theorem dropTo_eval₂ (h : n ⊆ m) (F : Polynomial ℤ_[p]) (x) :
    dropTo p h (F.eval₂ (algebraMap _ _) x) =
      F.eval₂ (algebraMap _ _) (dropTo p h x) := by
  have e : (dropTo p h).comp (algebraMap ℤ_[p] _) = algebraMap _ _ :=
    RingHom.ext (dropTo_algebraMap p h)
  rw [Polynomial.hom_eval₂, e]

@[simp] theorem trimTo_eval₂ (m) (F : Polynomial ℤ_[p]) (x) :
    trimTo p m (F.eval₂ (algebraMap _ _) x) =
      F.eval₂ (algebraMap _ _) (trimTo p m x) := by
  have e : (trimTo p m).comp (algebraMap ℤ_[p] _) = algebraMap _ _ :=
    RingHom.ext (trimTo_algebraMap p m)
  rw [Polynomial.hom_eval₂, e]

@[simp] theorem dropTo_due (h : n ⊆ m) : dropTo p h (due S P τ m) = due S P τ n := by
  simp [due_eq]

end

/-! ## Guardedness -/

/-- d is a "donor" for q if q-Frobenius is seen on the d knob. -/
def Donor (p : Primes) (m : Finset Tape) (q : Tape) : Prop :=
  ∃ d ∈ m, d ≠ q ∧ dial p d (frob q) ≠ 0

def Guarded (p : Primes) (m : Finset Tape) : Prop :=
  ∀ q ∈ insert (tape p) m, Donor p m q

theorem Donor.mono (h : Donor p m q) (e : m ⊆ n) : Donor p n q := by
  obtain ⟨d,hd,w⟩ := h
  exact ⟨d,e hd,w⟩

theorem Guarded.enlarge {x : Bool → Tape} (h : Guarded p m)
    (hd : ∀ i, Donor p m (x i)) : Guarded p (enlarge m x) := by
  intro q hq
  apply Donor.mono _ (sub_enlarge ..)
  simp only [Finset.mem_insert, mem_enlarge] at hq
  rcases hq with hp|hm|⟨i,rfl⟩
  · exact h q (Finset.mem_insert.mpr (.inl hp))
  · exact h q (Finset.mem_insert_of_mem hm)
  · exact hd i

theorem Guarded.two (h : Guarded p m) : ∃ q ∈ m, ∃ r ∈ m, r ≠ q := by
  obtain ⟨q,hq,-⟩ := h _ (Finset.mem_insert_self _ _)
  obtain ⟨r,hr,hne,-⟩ := h q (Finset.mem_insert_of_mem hq)
  exact ⟨q,hq,r,hr,hne⟩

/-! ## Tangent trick -/

open IsLocalRing

section
variable {R k : Type*} [CommRing R] [IsLocalRing R] [CommRing k] [Nontrivial k]

theorem killed_max {φ : R →+* k} {x} (h : φ x = 0) : x ∈ maximalIdeal R :=
  fun hu => (hu.map φ).ne_zero h

theorem ker_simple {φ : R →+* k} (h : (RingHom.ker φ).IsPrincipal)
    {x} (hx : x ∉ maximalIdeal R ^ 2) (hz : φ x = 0)
    {y} (hy : φ y = 0) : x ∣ y := by
  obtain ⟨t,ht⟩ := h.principal
  have H (a) : φ a = 0 ↔ t ∣ a := by
    rw [← RingHom.mem_ker, ht]
    exact Ideal.mem_span_singleton
  obtain ⟨s,rfl⟩ := (H x).mp hz
  have hu : IsUnit s := by
    rw [← notMem_maximalIdeal]
    intro hs
    rw [pow_two] at hx
    exact hx (Ideal.mul_mem_mul (killed_max ((H t).mpr dvd_rfl)) hs)
  exact hu.mul_right_dvd.mpr ((H y).mp hy)

end

private theorem lone_const_mem (hq : q ∈ m) {x} (hx : x ∈ maximalIdeal (Board p m)) :
    PowerSeries.constantCoeff (lone p hq x) ∈ maximalIdeal ℤ_[p] :=
  fun hu => hx ((isUnit_map_iff (lone p hq) x).mp
    (PowerSeries.isUnit_iff_constantCoeff.mpr hu))

private theorem lone_linear_mem (hq : q ∈ m) {x} (hx : x ∈ maximalIdeal (Board p m) ^ 2) :
    PowerSeries.coeff 1 (lone p hq x) ∈ maximalIdeal ℤ_[p] := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [map_mul, PowerSeries.coeff_one_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (lone_const_mem hq hb))
      (Ideal.mul_mem_left _ _ (lone_const_mem hq ha))
  · intro a b ha hb
    rw [map_add,map_add]
    exact Ideal.add_mem _ ha hb

private theorem lin_nat (p : Primes) (c : ℕ) :
    PowerSeries.coeff (R := ℤ_[p]) 1 c = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ℤ_[p])) c, PowerSeries.coeff_C]
  simp

private theorem lone_shift (p) (hq : q ∈ m) (c : ℕ) :
    PowerSeries.coeff 1 (lone p hq (key p m q + c)) = 1 := by
  simp [lone_key, lin_nat]

private theorem shift_simple (p) (hq : q ∈ m) (c : ℕ) :
    key p m q + c ∉ maximalIdeal (Board p m) ^ 2 := by
  intro h
  have := lone_linear_mem hq h
  rw [lone_shift] at this
  exact this isUnit_one

theorem key_simple (p) (hq : q ∈ m) :
    key p m q ∉ maximalIdeal (Board p m) ^ 2 := by
  simpa using shift_simple p hq 0

theorem Guarded.ne_square {k : Type*} [Field k] (hg : Guarded p m) {φ : Board p m →+* k}
    (h : (RingHom.ker φ).IsPrincipal) :
    ∃ q ∈ m, φ (1 + key p m q) ^ 2 ≠ 1 := by
  by_contra! hbad
  have H (q) (hq : q ∈ m) : ∃ c : ℕ, φ (key p m q + c) = 0 := by
    rcases sq_eq_one_iff.mp (hbad q hq) with e | e
    · exact ⟨0, by simpa using e⟩
    · refine ⟨2,?_⟩
      rw [map_add,map_one] at e
      rw [map_add,map_natCast]
      push_cast
      linear_combination e
  obtain ⟨q,hq,r,hr,hne⟩ := hg.two
  obtain ⟨c,hc⟩ := H q hq
  obtain ⟨d,hd⟩ := H r hr
  obtain ⟨s,hs⟩ := ker_simple h (shift_simple p hq c) hc hd
  have hmiss : PowerSeries.coeff 1 (lone p hr (key p m q + c)) = 0 := by
    simp [lone_key_ne p hr (Ne.symm hne), lin_nat]
  have e : 1 ∈ maximalIdeal ℤ_[p] := by
    rw [← lone_shift p hr d, hs, map_mul, PowerSeries.coeff_one_mul, hmiss, zero_mul,
      zero_add]
    exact Ideal.mul_mem_left _ _ (lone_const_mem hr (killed_max hc))
  exact e isUnit_one

end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
