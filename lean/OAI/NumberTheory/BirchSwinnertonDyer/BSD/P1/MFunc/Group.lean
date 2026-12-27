module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MeromorphicBasic

/-!
## Group structure and evaluation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
open Filter Set Topology

/-- Normalize an arbitrary meromorphic function to use as an `MFunc`. -/
def ofMeromorphic (F : ℂ → ℂ) (h : Meromorphic F)
    (h0 : ∀ z, meromorphicOrderAt F z ≠ ⊤) : MFunc where
  toFun := toMeromorphicNFOn F univ
  nf z := meromorphicNFOn_toMeromorphicNFOn F univ trivial
  finite z := by
    rw [meromorphicOrderAt_congr
      (h.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z))]
    exact h0 z

theorem ofMeromorphic_germ (F : ℂ → ℂ) (h h0) (z : ℂ) :
    (ofMeromorphic F h h0 : ℂ → ℂ) =ᶠ[𝓝[≠] z] F :=
  h.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE trivial

instance : Mul MFunc where
  mul f g := ofMeromorphic (f.toFun * g.toFun) (f.meromorphic.mul g.meromorphic) fun z => by
    rw [meromorphicOrderAt_mul (f.meromorphic z) (g.meromorphic z)]
    exact WithTop.add_ne_top.mpr ⟨f.finite z, g.finite z⟩

instance : Inv MFunc where
  inv f := {
    toFun := f.toFun⁻¹
    nf := fun z => (f.nf z).inv
    finite := fun z => by simp [meromorphicOrderAt_inv, order_eq] }

@[simp] theorem inv_apply (f : MFunc) (z : ℂ) : f⁻¹ z = (f z)⁻¹ := rfl

theorem mul_germ (f g : MFunc) (z : ℂ) :
    (f * g : MFunc).toFun =ᶠ[𝓝[≠] z] f.toFun * g.toFun :=
  ofMeromorphic_germ _ _ _ _

instance : CommGroup MFunc where
  one_mul f := ext_germ 0 <| by simpa [show (1 : MFunc).toFun = 1 from rfl] using mul_germ 1 f 0
  mul_one f := ext_germ 0 <| by simpa [show (1 : MFunc).toFun = 1 from rfl] using mul_germ f 1 0
  mul_assoc f g h := ext_germ 0 <| by
    filter_upwards [mul_germ (f * g) h 0, mul_germ f g 0, mul_germ f (g * h) 0,
      mul_germ g h 0] with x h₁ h₂ h₃ h₄
    simp only [Pi.mul_apply] at h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, mul_assoc]
  inv_mul_cancel f := ext_germ 0 <| by
    filter_upwards [mul_germ f⁻¹ f 0, f.eventually_ne 0] with x hx hfx
    simpa [hfx] using hx
  mul_comm f g := ext_germ 0 <| by
    refine (mul_germ f g 0).trans ?_
    rw [mul_comm f.toFun]
    exact (mul_germ g f 0).symm

@[simp] theorem ord_one (z : ℂ) : (1 : MFunc).ord z = 0 :=
  ord_zero.mpr one_ne_zero

@[simp] theorem ord_mul (f g : MFunc) (z : ℂ) :
    (f * g).ord z = f.ord z + g.ord z := by
  have h := (meromorphicOrderAt_congr (mul_germ f g z)).trans
    (meromorphicOrderAt_mul (f.meromorphic z) (g.meromorphic z))
  rw [order_eq, order_eq, order_eq, ← WithTop.coe_add] at h
  exact WithTop.coe_injective h

/-- Order as an additive homomorphism. -/
def ordHom (z : ℂ) : MFunc →* Multiplicative ℤ where
  toFun f := .ofAdd (f.ord z)
  map_one' := congrArg _ (ord_one z)
  map_mul' f g := congrArg _ (ord_mul f g z)

@[simp] theorem ord_inv (f : MFunc) (z : ℂ) : f⁻¹.ord z = -f.ord z :=
  (ordHom z).map_inv f

@[simp] theorem ord_div (f g : MFunc) (z : ℂ) : (f / g).ord z = f.ord z - g.ord z :=
  map_div (ordHom z) f g

@[simp] theorem ord_pow (f : MFunc) (n : ℕ) (z : ℂ) : (f ^ n).ord z = n * f.ord z := by
  have h : (f ^ n).ord z = n • f.ord z := map_pow (ordHom z) f n
  simpa using h

@[simp] theorem ord_zpow (f : MFunc) (n : ℤ) (z : ℂ) : (f ^ n).ord z = n * f.ord z :=
  map_zpow (ordHom z) f n

@[simp] theorem ord_prod {ι : Type*} (s : Finset ι) (f : ι → MFunc) (z : ℂ) :
    (∏ i ∈ s, f i).ord z = ∑ i ∈ s, (f i).ord z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

variable {f g : MFunc} {z : ℂ}

theorem mul_near_left (h : f.ord z = 0) (g : MFunc) :
    (f * g : MFunc).toFun =ᶠ[𝓝 z] f.toFun * g.toFun :=
  (((f*g).nf z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    ((meromorphicNFAt_mul_iff_right (analyticAt h) (ord_zero.mp h)).mpr (g.nf z))).mp
    (mul_germ f g z)

theorem mul_apply_left (h : f.ord z = 0) (g : MFunc) :
    (f * g) z = f z * g z :=
  (mul_near_left h g).eq_of_nhds

theorem pow_germ (f : MFunc) (n : ℕ) (z : ℂ) :
    (f ^ n : MFunc).toFun =ᶠ[𝓝[≠] z] f.toFun ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mul_germ _ _ _).trans (ih.mul .rfl)

@[simp] theorem pow_apply (f : MFunc) (n : ℕ) (z : ℂ) : (f ^ n) z = f z ^ n := by
  have h : MeromorphicNFAt (f.toFun ^ n) z := by
    rw [← zpow_natCast]
    exact (f.nf z).zpow
  exact ((((f^n).nf z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds h).mp
    (pow_germ f n z)).eq_of_nhds

@[simp] theorem zpow_apply (f : MFunc) (n : ℤ) (z : ℂ) : (f ^ n) z = f z ^ n := by
  cases n <;> simp

theorem prod_apply {ι : Type*} (s : Finset ι) (f : ι → MFunc)
    (h : ∀ i ∈ s, (f i).ord z = 0) :
    (∏ i ∈ s, f i) z = ∏ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_apply_left h.1, ih h.2]

/-- Constant unit. -/
def const (u : ℂˣ) : MFunc :=
  ofEntire (fun _ => u) (fun _ => analyticAt_const) ⟨0, u.ne_zero⟩

@[simp] theorem const_apply (u : ℂˣ) (z : ℂ) : const u z = u := rfl

@[simp] theorem ord_const (u : ℂˣ) (z : ℂ) : (const u).ord z = 0 :=
  ord_zero.mpr u.ne_zero

@[simp] theorem const_mul_apply (u : ℂˣ) (f : MFunc) (z : ℂ) :
    (const u * f) z = u * f z :=
  mul_apply_left (ord_const u z) f

@[simp] theorem const_mul (u v : ℂˣ) : const (u * v) = const u * const v := by
  ext; simp

@[simp] theorem const_inv (u : ℂˣ) : const u⁻¹ = (const u)⁻¹ := by
  ext; simp

@[simp] theorem const_one : const 1 = 1 := by
  ext; simp

/-- The linear factor `z - a`. -/
def linear (a : ℂ) : MFunc :=
  ofEntire (fun z => z - a) (fun _ => analyticAt_id.sub analyticAt_const)
    ⟨a + 1, by simp⟩

@[simp] theorem linear_apply (a z : ℂ) : linear a z = z - a := rfl

@[simp] theorem ord_linear (a z : ℂ) : (linear a).ord z = if z = a then 1 else 0 := by
  split
  · subst z
    apply WithTop.coe_injective
    rw [← order_eq]
    exact (meromorphicOrderAt_eq_int_iff ((linear a).meromorphic a)).mpr
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, by simp⟩
  · exact ord_zero.mpr (sub_ne_zero.mpr ‹_›)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
