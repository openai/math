module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Inflate

/-! # Carry clearances along axes and coefficients -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Patch SharedCat
open scoped SharedCat.Cut

variable {R : Realization} {p : Nat.Primes} {I J K : Type}
variable (S : Sense R p I)
variable (B : AxBlock (Refinement.Axis 0) J)

/-- Extend along an injection by zero. -/
def carry (e : I ↪ J) {L : Type} [AddCommMonoid L] [Preorder L] :
    (I → L) →+o (J → L) where
  toFun k := Function.extend e k 0
  map_zero' := by ext; simp [Function.extend]
  map_add' k l := by ext; simp [Function.extend]; split <;> simp
  monotone' k l h j := by simp [Function.extend]; split; exact h _; exact le_rfl


section
variable {L : Type} [AddCommMonoid L] [Preorder L] (e : I ↪ J) (k : I → L)

theorem carry_eq : carry e k = Function.extend e k 0 := rfl

@[simp] theorem carry_in (i) : carry e k (e i) = k i := e.injective.extend_apply ..

theorem carry_out {j} (h : j ∉ Set.range e) : carry e k j = 0 :=
  Function.extend_apply' _ _ _ h

@[simp] theorem carry_refl : carry (.refl I) k = k :=
  funext fun i => carry_in (.refl _) k i

theorem carry_trans (f : J ↪ K) : carry f (carry e k) = carry (e.trans f) k := by
  funext i
  by_cases h : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := h
    rw [carry_in]
    by_cases h : j ∈ Set.range e
    · obtain ⟨a,rfl⟩ := h; rw [carry_in]; exact (carry_in _ _ a).symm
    · rw [carry_out _ _ h, carry_out _ _ (fun ⟨a,ha⟩ => h ⟨a,f.injective ha⟩)]
  · rw [carry_out _ _ h, carry_out _ _ (fun ⟨a,ha⟩ => h ⟨e a,ha⟩)]

end

variable (e : I ↪ J) {k : I → ℕ}

theorem inflate_leg (r) (d : STw p I) :
    (d.inflate r e).leg = carry e d.leg := rfl

theorem carry_unet (i) :
    Twist.extendHom e (S.unet.c i).val = ((S.withB B).unet.c (e i)).val :=
  Twist.extend_unary ..

theorem carry_plain (d : SBase p I) :
    LegTwist.extendHom (L := Leg) e (LegTwist.plain d) =
      LegTwist.plain (Twist.extendHom e d) :=
  LegTwist.ext rfl (map_zero (carry e))

theorem carry_net (i) :
    LegTwist.extendHom e (S.net.c i).val = ((S.withB B).net.c (e i)).val :=
  LegTwist.ext (S.carry_unet B e i) (map_zero (carry e))

section
variable [Finite I] [Finite J]

theorem carry_ucost (k) :
    Twist.extendHom e (S.unet.cost k).val = ((S.withB B).unet.cost (carry e k)).val := by
  let f := (TMap.ofHom (Twist.extendHom (P := RefinedPole p) (S := Seam) e)).cut
  change (f (S.unet.cost k)).val = _
  apply congrArg
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [Net.cost_eq, Net.cost_eq, Net.subcost, Net.subcost, map_sum]
  refine Fintype.sum_of_injective e e.injective _ _ (fun j h => by rw [carry_out e k h, zero_nsmul])
    (fun i => ?_)
  rw [carry_in, map_nsmul]
  congr 1
  exact Subtype.ext (S.carry_unet ..)


theorem carry_cost (k) :
    LegTwist.extendHom e (S.net.cost k).val = ((S.withB B).net.cost (carry e k)).val := by
  rw [← plain_cost, ← plain_cost, carry_plain, S.carry_ucost B]

end

variable {x : Wrd I} {l : I → Leg}

theorem grid_carry_in (i) :
    (S.withB B).grid (x.reaxis e) (carry e l) (e i) = S.grid x l i :=
  S.grid_reaxis x i B e.injective (carry_in ..)

theorem grid_carry_out {j} (h : j ∉ Set.range e) :
    (S.withB B).grid (x.reaxis e) (carry e l) j = 1 :=
  S.grid_reaxis_out x B h (carry_out _ _ h)

theorem carry_grid (h : (S.grid x l).Clears k) :
    ((S.withB B).grid (x.reaxis e) (carry e l)).Clears (carry e k) := by
  intro j
  by_cases m : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := m; rw [carry_in, grid_carry_in]; exact h i
  · rw [grid_carry_out _ _ _ m]; exact Period.Clears.one

theorem carry_grid_inv (h : (S.grid x l)⁻¹.Clears k) :
    ((S.withB B).grid (x.reaxis e) (carry e l))⁻¹.Clears (carry e k) := by
  intro j
  rw [Pi.inv_apply]
  by_cases m : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := m; rw [carry_in, grid_carry_in]; exact h i
  · rw [grid_carry_out _ _ _ m, inv_one]; exact Period.Clears.one


theorem carry_basis (h : (S.basis x).Clears k) :
    ((S.withB B).basis (x.reaxis e)).Clears (carry e k) := by
  rw [← S.grid_zero] at h
  simpa only [map_zero,grid_zero] using S.carry_grid B e h

theorem carry_basis_inv (h : (S.basis x)⁻¹.Clears k) :
    ((S.withB B).basis (x.reaxis e))⁻¹.Clears (carry e k) := by
  rw [← S.grid_zero] at h
  simpa only [map_zero,grid_zero] using S.carry_grid_inv B e h

variable (C : AxBlock (Refinement.Axis 0) K)
variable (e : I ↪ K) (f : J ↪ K) {y : Wrd J} {m : J → ℕ} {r : J → Leg}

theorem join_basis (h : (S.basis x).Clears k)
    (h' : ((S.withB B).basis y).Clears m) :
    ((S.withB C).basis (x.reaxis e * y.reaxis f)).Clears (carry e k + carry f m) := by
  rw [basis_mul]
  exact (S.carry_basis C e h).tensor ((S.withB B).carry_basis C f h')

theorem join_basis_inv (h : (S.basis x)⁻¹.Clears k)
    (h' : ((S.withB B).basis y)⁻¹.Clears m) :
    ((S.withB C).basis (x.reaxis e * y.reaxis f))⁻¹.Clears (carry e k + carry f m) := by
  rw [basis_mul,Grid.inv_tensor]
  exact (S.carry_basis_inv C e h).tensor ((S.withB B).carry_basis_inv C f h')


theorem join_grid (h : (S.grid x l).Clears k)
    (h' : ((S.withB B).grid y r).Clears m) :
    ((S.withB C).grid (x.reaxis e * y.reaxis f) (carry e l + carry f r)).Clears
      (carry e k + carry f m) := by
  rw [grid_mul_add]
  exact (S.carry_grid C e h).tensor ((S.withB B).carry_grid C f h')

theorem join_grid_inv (h : (S.grid x l)⁻¹.Clears k)
    (h' : ((S.withB B).grid y r)⁻¹.Clears m) :
    ((S.withB C).grid (x.reaxis e * y.reaxis f) (carry e l + carry f r))⁻¹.Clears
      (carry e k + carry f m) := by
  rw [grid_mul_add,Grid.inv_tensor]
  exact (S.carry_grid_inv C e h).tensor ((S.withB B).carry_grid_inv C f h')

variable {n : ℕ} (hn : n ≤ S.n)

abbrev reduceA : S.per.A →+* (S.withN n).per.A :=
  MeasureTheory.SimpleFunc.mapRingHom (WInt.reduce hn)

abbrev reduceL : S.per.L →+* (S.withN n).per.L :=
  MeasureTheory.SimpleFunc.mapRingHom (WLoc.reduce hn)

theorem reduce_z : S.reduceA hn S.per.z = (S.withN n).per.z := by
  ext q
  exact WInt.reduce_z hn

theorem reduce_incl (a) :
    S.reduceL hn (S.per.incl a) = (S.withN n).per.incl (S.reduceA hn a) := by
  ext q
  exact WLoc.reduce_ι hn _

include hn

theorem red_fits {a d} (h : S.per.Fits a d) :
    (S.withN n).per.Fits (S.reduceL hn a) d := by
  refine ⟨S.reduceA hn h.integral, ?_⟩
  rw [← reduce_incl, h.incl_integral, map_mul, map_pow, reduce_incl, reduce_z]

theorem red_clears {s t : Type*} {M : Matrix s t S.per.L} {d} (h : S.per.Clears M d) :
    (S.withN n).per.Clears (M.map (S.reduceL hn)) d :=
  fun i j => S.red_fits hn (h i j)

theorem red_grid (h : (S.grid x l).Clears k) :
    ((S.withN n).grid x l).Clears k := by
  intro i
  rw [← S.reduce_grid _ _ _ hn]
  exact S.red_clears hn (h i)

theorem red_grid_inv (h : (S.grid x l)⁻¹.Clears k) :
    ((S.withN n).grid x l)⁻¹.Clears k := by
  intro i
  rw [Pi.inv_apply, ← S.reduce_grid_inv _ _ _ hn]
  exact S.red_clears hn (h i)

theorem red_basis (h : (S.basis x).Clears k) :
    ((S.withN n).basis x).Clears k := by
  intro i
  rw [← S.reduce_basis _ _ hn]
  exact S.red_clears hn (h i)

theorem red_basis_inv (h : (S.basis x)⁻¹.Clears k) :
    ((S.withN n).basis x)⁻¹.Clears k := by
  intro i
  rw [Pi.inv_apply, ← S.reduce_basis_inv _ _ hn]
  exact S.red_clears hn (h i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
