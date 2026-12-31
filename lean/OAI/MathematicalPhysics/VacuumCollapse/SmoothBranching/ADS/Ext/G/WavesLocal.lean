module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.WavesCookery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Local properties of the high inverse operators

Here only germs matter. Even when ingredients are estimated in a region or a
family, the resulting algebra can also be used pointwise, with just regularity.
This makes it particularly easy to establish support conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Filter

variable [Zoom] {A B Z : Type} [Bins A] [Bins B]

/-! ## Bin coordinates as linear maps -/

section

variable [AddCommGroup A] [Module KC A] [Binned A]

def binLC (i : Belt A) : A →ₗ[KC] KC where
  toFun := bin i
  map_add' := bin_add i
  map_smul' := bin_smul i

def binEquivC : A ≃ₗ[KC] (Belt A → KC) where
  toFun x i := bin i x
  invFun := rebin
  map_add' x y := funext fun i => bin_add i x y
  map_smul' c x := funext fun i => bin_smul i c x
  left_inv := Bins.rebin_bin
  right_inv f := funext fun i => Bins.bin_rebin i f

variable [Module K A] [IsScalarTower K KC A]

def binL (i : Belt A) : A →ₗ[K] KC := (binLC i).restrictScalars K
def binEquiv : A ≃ₗ[K] (Belt A → KC) := binEquivC.restrictScalars K

end

section

variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

lemma difZ_bin [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Module KC A] [IsScalarTower K KC A] [Binned A]
    {f : X → A} {x} (hf : HolAt f x) (i : Belt A) (v : X) :
    difZ (fun y => bin i (f y)) x v = bin i (difZ f x v) :=
  hf.difZ_linear (binL i) v

section

variable [Arcs A] [Prices A] [Racked A]

omit [Cart X] [Prices X] [Module K X] [AddCommGroup X] in
lemma Racked.hol_iff {f : X → A} {u} :
    Hol f u ↔ ∀ i, Hol (fun y => bin i (f y)) u :=
  ⟨fun h i _ ha hu => Racked.arc_iff.mp (h ha hu) i,
    fun h _ ha hu => Racked.arc_iff.mpr fun i => h i ha hu⟩

omit [Cart X] [Module K X] in
lemma Racked.holAt_iff {f : X → A} {x} :
    HolAt f x ↔ ∀ i, HolAt (fun y => bin i (f y)) x := by
  rw [ZoomCalc.holAt_iff]
  exact (eventually_congr <| Eventually.of_forall fun _ => Racked.hol_iff).trans
    (eventually_all.trans <| forall_congr' fun _ => ZoomCalc.holAt_iff.symm)

end

variable {o : Oven Z X} {p : ℝ} {f g : X → A} {z : Z} {x : X}

/-! ## Locality

Unconditional on coefficients (even without regularity).
-/

/-- The trivial oven (`Holds` always true). -/
def Oven.max (Z X : Type) [Add X] [SMul K X] [Prices X] : Oven Z X where
  Holds _ _ := True
  cost := 0
  mono _ _ := trivial
  const _ := trivial
  add _ _ := trivial
  mul _ _ := trivial
  diff _ _ := trivial

theorem Mixes.congr_near {F} (h : Mixes o p F) (z : Z) (e : f =ᶠ[nhdsZ x] g) :
    F z f =ᶠ[nhdsZ x] F z g := by
  induction h with
  | input i => exact e.mono fun _ => congrArg (bin i)
  | zero => exact .rfl
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih => exact EventuallyEq.rfl.mul ih
  | diff _ _ ih =>
    exact (eventually_eventually_nhdsZ ih).mono fun _ he => difZ_congr he _
  | mono _ _ ih => exact ih

omit [Cart X] [Arcs X] in
theorem Mixes.map_zero [AddCommGroup A] [SMul KC A] [Binned A]
    {F : Z → (X → A) → X → KC} (h : Mixes o p F) (z : Z) :
    F z (fun _ => 0) = fun _ => 0 := by
  induction h with
  | input => simp
  | zero => rfl
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul _ _ ih => simp [ih]
  | diff _ _ ih => simp [ih, difZ_const]
  | mono _ _ ih => exact ih

namespace Cooks

variable {F : Z → (X → A) → X → B}

theorem congr (h : Cooks o p F) (z : Z) (e : f =ᶠ[nhdsZ x] g) :
    F z f x = F z g x :=
  bin_ext fun i => eq_of_eventuallyEq_nhdsZ ((h i).congr_near z e)

theorem congr_near (h : Cooks o p F) (z : Z) (e : f =ᶠ[nhdsZ x] g) :
    F z f =ᶠ[nhdsZ x] F z g :=
  (eventually_eventually_nhdsZ e).mono fun _ => h.congr z

variable [AddCommGroup A] [SMul KC A] [Binned A]
  [AddCommGroup B] [SMul KC B] [Binned B]

omit [Cart X] [Arcs X] in
theorem map_zero (h : Cooks o p F) (z : Z) (x : X) :
    F z (fun _ => 0) x = 0 := by
  apply bin_ext
  intro i
  rw [bin_zero]
  exact congrFun ((h i).map_zero z) x

theorem of_eventually_zero (h : Cooks o p F) (z : Z)
    (e : ∀ᶠ y in nhdsZ x, f y = 0) :
    F z f x = 0 :=
  (h.congr z (g := fun _ => 0) e).trans (h.map_zero z x)

end Cooks

/-! ## Regularity -/

/-- Coefficients regular at the point in question. -/
def Oven.Tame (o : Oven Z X) (z : Z) (x : X) : Prop :=
  ∀ ⦃p c⦄, o.Holds p c → HolAt (c z) x

variable [ArcTheory]

/-- The oven for regularity at `x` alone. -/
def Oven.germ (x : X) : Oven Unit X where
  Holds _ c := HolAt (c ()) x
  cost := 0
  mono h _ := h
  const _ := .const _
  add := HolAt.add
  mul := HolAt.mul
  diff h _ := h.holAt_difZ_const _

theorem Oven.germ_tame (x : X) : (Oven.germ x).Tame () x := fun _ _ h => h

variable [Arcs A] [Prices A] [Racked A]

theorem Oven.germ_keeps {f : Unit → X → A} :
    (Oven.germ x).Keeps p f ↔ HolAt (f ()) x :=
  Racked.holAt_iff.symm

namespace Mixes

variable {F : Z → (X → A) → X → KC}

theorem holAt (h : Mixes o p F) (t : o.Tame z x)
    (hf : HolAt f x) : HolAt (F z f) x := by
  induction h with
  | input i => exact Racked.holAt_iff.mp hf i
  | zero => exact .const _
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul c _ ih => exact (t c).mul ih
  | diff _ _ ih => exact ih.holAt_difZ_const _
  | mono _ _ ih => exact ih

variable [AddCommGroup A] [SMul KC A] [Binned A]

theorem add_near (h : Mixes o p F) (t : o.Tame z x)
    (hf : HolAt f x) (hg : HolAt g x) :
    F z (fun y => f y + g y) =ᶠ[nhdsZ x] fun y => F z f y + F z g y := by
  induction h with
  | input => simp
  | zero => simp
  | add _ _ ih₁ ih₂ =>
    filter_upwards [ih₁, ih₂] with y e e'
    rw [e, e', add_add_add_comm]
  | mul _ _ ih =>
    filter_upwards [ih] with y e
    rw [e, mul_add]
  | diff h _ ih =>
    filter_upwards [eventually_eventually_nhdsZ ih, (h.holAt t hf).eventually,
      (h.holAt t hg).eventually] with y e r s
    rw [difZ_congr e, r.difZ_add s]
  | mono _ _ ih => exact ih

theorem smul_near (h : Mixes o p F) (t : o.Tame z x)
    (a : KC) (hf : HolAt f x) :
    F z (fun y => a • f y) =ᶠ[nhdsZ x] fun y => a * F z f y := by
  induction h with
  | input => simp
  | zero => simp
  | add _ _ ih₁ ih₂ =>
    filter_upwards [ih₁, ih₂] with y e e'
    rw [e, e', mul_add]
  | mul _ _ ih =>
    filter_upwards [ih] with y e
    rw [e, mul_left_comm]
  | diff h _ ih =>
    filter_upwards [eventually_eventually_nhdsZ ih, (h.holAt t hf).eventually] with y e r
    rw [difZ_congr e, (HolAt.const a).difZ_mul r, difZ_const, zero_mul, zero_add]
  | mono _ _ ih => exact ih

end Mixes

namespace Cooks

variable {F : Z → (X → A) → X → B}

theorem holAt [Arcs B] [Prices B] [Racked B] (h : Cooks o p F) (t : o.Tame z x)
    (hf : HolAt f x) : HolAt (F z f) x :=
  Racked.holAt_iff.mpr fun i => (h i).holAt t hf

variable [AddCommGroup A] [Module KC A] [Binned A]
  [AddCommGroup B] [Module KC B] [Binned B]

theorem map_add (h : Cooks o p F) (t : o.Tame z x)
    (hf : HolAt f x) (hg : HolAt g x) :
    F z (fun y => f y + g y) x = F z f x + F z g x := by
  apply bin_ext
  intro i
  rw [bin_add]
  exact eq_of_eventuallyEq_nhdsZ ((h i).add_near t hf hg)

theorem map_smul (h : Cooks o p F) (t : o.Tame z x)
    (a : KC) (hf : HolAt f x) :
    F z (fun y => a • f y) x = a • F z f x := by
  apply bin_ext
  intro i
  rw [bin_smul]
  exact eq_of_eventuallyEq_nhdsZ ((h i).smul_near t a hf)

theorem map_neg (h : Cooks o p F) (t : o.Tame z x)
    (hf : HolAt f x) : F z (fun y => -f y) x = -F z f x := by
  simpa using h.map_smul t (-1) hf

variable [Module K A] [Cart A]

theorem map_sub (h : Cooks o p F) (t : o.Tame z x)
    (hf : HolAt f x) (hg : HolAt g x) :
    F z (fun y => f y - g y) x = F z f x - F z g x := by
  simp only [sub_eq_add_neg]
  rw [h.map_add t hf hg.neg, h.map_neg t hg]

theorem map_sum (h : Cooks o p F) (t : o.Tame z x)
    {ι : Type} {s : Finset ι} {f : ι → X → A} (hf : ∀ i ∈ s, HolAt (f i) x) :
    F z (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, F z (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    have a : HolAt (fun y => ∑ j ∈ s, f j y) x :=
      HolAt.sum (f := fun y j => f j y) hf.2
    simp only [Finset.sum_insert hi]
    rw [h.map_add t hf.1 a, ih hf.2]

end Cooks

end

namespace Waves

/-! ## Transport differences

The family calculus sometimes only has access to a difference carrying
the price gain. Here are the algebraic rules for capturing it.
-/

open EE.Spot
open scoped Matrix

section

variable (g : X → M) {θ θ' : X → V} {x : X}

variable [ArcTheory]

private lemma D_sub (h : HolAt θ x) (h' : HolAt θ' x) (i j : Fin 4) :
    Cal.D i (fun y => (θ y - θ' y) j) x =
      Cal.D i (fun y => θ y j) x - Cal.D i (fun y => θ' y j) x :=
  (holAt_pi_iff.mp h j).difZ_sub (holAt_pi_iff.mp h' j) _

lemma expand_sub (h : HolAt θ x) (h' : HolAt θ' x) :
    expand g (fun y => θ y - θ' y) x = expand g θ x - expand g θ' x := by
  unfold expand
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
  simp only [nablaCov, EE.nablaCov, dv, D_sub h h']
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  abel

lemma bendY_sub (h : HolAt θ x) (h' : HolAt θ' x) :
    bendY g (fun y => θ y - θ' y) x = bendY g θ x - bendY g θ' x := by
  simp only [bendY, D_sub h h', mul_sub, Finset.sum_sub_distrib]

lemma trV_sub (h : HolAt θ x) (h' : HolAt θ' x) (v : X → V) :
    trV g (fun y => θ y - θ' y) v x = trV g θ v x - trV g θ' v x := by
  simp only [trV, expand_sub g h h', Pi.sub_apply, mul_sub, sub_smul,
    Finset.sum_sub_distrib, smul_sub]
  abel

lemma trM_sub (h : HolAt θ x) (h' : HolAt θ' x) (v : X → M) :
    trM g (fun y => θ y - θ' y) v x = trM g θ v x - trM g θ' v x := by
  simp only [trM, expand_sub g h h', Pi.sub_apply, mul_sub, sub_smul,
    Finset.sum_sub_distrib, smul_sub]
  abel

omit [ArcTheory]

variable [AddCommGroup A] [SMul KC A] [Binned A]
  (j : Fin 4 → Belt A → Belt A → X → KC) (θ θ') (v : X → A) (x)

lemma walkY_sub :
    walkY g (fun y => θ y - θ' y) v x = walkY g θ v x - walkY g θ' v x := by
  apply bin_ext
  intro i
  simp only [bin_sub, walkY, Bins.bin_rebin, Pi.sub_apply, mul_sub,
    sub_mul, Finset.sum_sub_distrib]

lemma driftY_sub :
    driftY j (fun y => θ y - θ' y) v x = driftY j θ v x - driftY j θ' v x := by
  let := Fintype.ofFinite (Belt A)
  apply bin_ext
  intro i
  simp only [bin_sub, driftY, Bins.bin_rebin, Pi.sub_apply, mul_sub, sub_mul,
    finsum_eq_sum_of_fintype, Finset.sum_sub_distrib]

end

/-! ## Complexification in the collar -/

section

open Cal (D)

variable [ArcTheory]

private lemma D_map {x : X} {f : X → KC} (hf : HolAt f x) (L : KC →ₗ[K] K) (a) :
    L (D a f x) = D a (fun y => L (f y)) x :=
  (hf.difZ_linear L _).symm

private lemma DD_map {x : X} {f : X → KC} (hf : HolAt f x) (L : KC →ₗ[K] K) (a b) :
    L (D a (D b f) x) = D a (D b (fun y => L (f y))) x := by
  have h : HolAt (D b f) x := hf.holAt_difZ_const _
  rw [D_map h]
  have e : (fun y => L (D b f y)) =ᶠ[nhdsZ x] D b (fun y => L (f y)) :=
    hf.eventually.mono fun _ hn => D_map hn L b
  exact difZ_congr e _

variable {J : Type} [Finite J]
  {g : X → Matrix (Fin 4) (Fin 4) K} {g' : X → M}
  {j : Fin 4 → J → J → X → K} {j' : Fin 4 → J → J → X → KC}
  {k : J → J → X → K} {k' : J → J → X → KC}
  {v : J → X → KC} {i : J} {x : X}
  (hv : ∀ l, HolAt (v l) x)
  (hg : ∀ a b, g' x a b = g x a b)
  (hj : ∀ a l, j' a i l x = j a i l x)
  (hk : ∀ l, k' i l x = k i l x)
include hv hg hj hk

lemma Yrow_part (L : KC →ₗ[K] K) :
    L (Yrow g' j' k' v i x) = Yrow g j k (fun l y => L (v l y)) i x := by
  let := Fintype.ofFinite J
  simp only [Yrow, finsum_eq_sum_of_fintype, hg, hj, hk, ← KC.smul_def,
    map_add, map_sum, map_smul, DD_map (hv _), D_map (hv _), smul_eq_mul]

lemma Yrow_KC :
    Yrow g' j' k' v i x =
      KC.mk (Yrow g j k (fun l y => (v l y).re) i x)
        (Yrow g j k (fun l y => (v l y).im) i x) := by
  apply KC.ext
  · simpa using Yrow_part hv hg hj hk KC.reₗ
  · simpa using Yrow_part hv hg hj hk KC.imₗ

end

end Waves

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
