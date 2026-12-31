module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWStableLocalIris

/-!
# Accounting for support gains

Integration bounds for K. In particular, a slot with rotation-invariant norm
costs less in Cauchy-Schwarz if on the support of the integrand the rotation
is constrained. The support restriction need not lift; instead of cropping
to the support we control lifted minorants there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open scoped FastAdd
set_option linter.unusedSectionVars false

variable [Zoom] [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory]

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {X T : Type} [Reps X T] {μ : MeasureZ X}
variable {p q : ℝ}

/-- Relative cost. -/
def Rate {C D : Type} [Prices C] [Prices D] (p : ℝ) (x : C) (y : D) : Prop :=
  ∀ ⦃q⦄, Price q y → Price (p+q) x

theorem int_knorm {f : X → A} (hf : IntegrableZ f μ) : IntegrableZ (fun x => knorm (f x)) μ :=
  hf.comp LiftsOn.id.knorm knorm_zero

theorem knorm_int_le [μ.Pos] {f : X → A} {g : X → K}
    (hf : IntegrableZ f μ) (hg : IntegrableZ g μ)
    (h : ∀ x ∈ μ.set, knorm (f x) ≤ g x) :
    knorm (integralZ μ f) ≤ integralZ μ g := by
  let b := integralZ μ f
  rcases (knorm_nonneg b).eq_or_lt with e | pos
  · exact e.ge.trans (integralZ_nonneg hg (fun x hx => (knorm_nonneg _).trans (h x hx)))
  have ib : IntegrableZ (fun x => pairZ b (f x)) μ :=
    hf.comp ((LiftsOn.const b).pairZ LiftsOn.id) (by simp)
  have d := integralZ_mono ib (hg.mul_left (.const (knorm b))) (fun x hx =>
    (pairZ_le ..).trans (mul_le_mul_of_nonneg_left (h x hx) pos.le))
  rw [← pairZ_integralZ_right, integralZ_const_mul] at d
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← pow_two, knorm_sq]
  exact d

theorem Rate.le {x : A} {y : K} (h : Rate p x y) (hy : 0 ≤ y) (lt : q < p) :
    knorm x ≤ mon q * y := by
  by_cases e : knorm x = 0
  · rw [e]; exact mul_nonneg (mon_pos q).le hy
  obtain ⟨r,d⟩ := exists_exact e
  have low : Low (r-p) y := by
    by_contra n
    obtain ⟨_,l,a⟩ := not_low_iff.mp n
    zprice [price_knorm_iff.mpr (h a),l,d]
  zprice +sign [low,hy,d,lt]

theorem rate_int [μ.Pos] {f : X → A} {g : X → K}
    (hf : IntegrableZ f μ) (hg : IntegrableZ g μ) (hn : ∀ x ∈ μ.set, 0 ≤ g x)
    (h : ∀ x ∈ μ.set, Rate p (f x) (g x)) :
    Rate p (integralZ μ f) (integralZ μ g) := by
  intro r hr
  rw [← price_knorm_iff]
  apply Price.close
  intro a lt
  have i := knorm_int_le hf (hg.mul_left (.const (mon (a-r))))
    (fun x hx => (h x hx).le (hn x hx) (by linarith))
  rw [integralZ_const_mul] at i
  exact Price.of_le (by zprice [hr]) (knorm_nonneg _) i

theorem price_diameter {f : A → B} (hf : IntegrableZ f volumeZ) (pf : ∀ x, Price p (f x))
    (diam : ∀ x y, f x ≠ 0 → f y ≠ 0 → Price q (x-y)) :
    Price (p + Nat.card (Cart.Index A) * q) (integralZ volumeZ f) := by
  by_cases n : integralZ volumeZ f = 0
  · rw [n]; exact Price.zero
  obtain ⟨y,-,hy⟩ := someIntegral n
  rw [← volumeZ_translate y hf]
  exact price_volumeZ (hf.lifts.afterAll (LiftsOn.id.add (.const y))) (fun _ => pf _)
    (fun x hx => by simpa using diam _ y hx hy)

/-- Split an oriented interval. -/
theorem split {f : K → B} {a b c : K} (hc : c ∈ Set.uIcc a b)
    (hf : LiftsOn f (Set.uIcc a b)) :
    integralZ (boxZ a b) f = integralZ (boxZ a c) f + integralZ (boxZ c b) f :=
  (boxZ_add_k (hf.mono (Set.union_subset
    (Set.uIcc_subset_uIcc Set.left_mem_uIcc hc)
    (Set.uIcc_subset_uIcc hc Set.right_mem_uIcc)))).symm

theorem price_box {f : K → B} {a b : K} (d : Price q (b-a))
    (hf : LiftsOn f (Set.uIcc a b)) (pf : ∀ x ∈ Set.uIcc a b, Price p (f x)) :
    Price (q+p) (integralZ (boxZ a b) f) :=
  price_integralZ_finite (by rwa [boxZ_mass_k]) (by rwa [boxZ_set_k]) (by rwa [boxZ_set_k])

private theorem near_by {a b : K} {f : K → B}
    (hf : LiftsOn f (Set.uIcc a b)) (pf : ∀ x ∈ Set.uIcc a b, Price p (f x))
    (small : ∀ x ∈ Set.uIcc a b, f x ≠ 0 → Price q (x-a)) :
    Price (q+p) (integralZ (boxZ a b) f) := by
  apply Price.close
  intro t ht
  let r := t - p
  have lt : r < q := by unfold r; linarith
  rw [show t = r + p by unfold r; ring]
  by_cases d : |b-a| ≤ mon r
  · exact price_box ((Price.mon _).of_abs_le (d.trans (le_abs_self _))) hf pf
  push Not at d
  obtain ⟨c,hc,e,far⟩ : ∃ c ∈ Set.uIcc a b, |c-a| = mon r ∧
      ∀ x ∈ Set.uIcc c b, mon r ≤ |x-a| := by
    rcases le_total a b with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at d
      have u : a + mon r ≤ b := by linarith
      rw [Set.uIcc_of_le h]
      refine ⟨_,⟨le_add_of_nonneg_right (mon_pos r).le,u⟩,
        by rw [add_sub_cancel_left,abs_of_pos (mon_pos r)],?_⟩
      rw [Set.uIcc_of_le u]; intro x hx
      exact le_trans (by linarith [hx.1]) (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at d
      have u : b ≤ a - mon r := by linarith
      rw [Set.uIcc_of_ge h]
      refine ⟨_,⟨u,sub_le_self _ (mon_pos r).le⟩,
        by rw [abs_sub_comm,sub_sub_cancel,abs_of_pos (mon_pos r)],?_⟩
      rw [Set.uIcc_of_ge u]; intro x hx
      rw [abs_sub_comm]
      exact le_trans (by linarith [hx.2]) (le_abs_self _)
  have z : integralZ (boxZ c b) f = 0 := by
    by_contra n
    obtain ⟨x,hx,ne⟩ := someIntegral n
    rw [boxZ_set_k] at hx
    have h := small x (Set.uIcc_subset_uIcc hc Set.right_mem_uIcc hx) ne
    zprice +sign [far x hx,h,lt]
  have sub := Set.uIcc_subset_uIcc Set.left_mem_uIcc hc
  rw [split hc hf,z,add_zero]
  exact price_box (by rw [← price_abs_iff,e]; exact Price.mon _) (hf.mono sub) (fun x hx => pf x (sub hx))

theorem diameter {a b : K} {f : K → B}
    (hf : LiftsOn f (boxZ a b).set) (pf : ∀ x ∈ (boxZ a b).set, Price p (f x))
    (diam : ∀ x ∈ (boxZ a b).set, ∀ y ∈ (boxZ a b).set,
      f x ≠ 0 → f y ≠ 0 → Price q (x-y)) :
    Price (q+p) (integralZ (boxZ a b) f) := by
  by_cases n : integralZ (boxZ a b) f = 0
  · rw [n]; exact Price.zero
  obtain ⟨x,hx,ne⟩ := someIntegral n
  rw [boxZ_set_k] at hf pf diam hx
  have aux y (hy : y ∈ Set.uIcc a b) :=
    let sub := Set.uIcc_subset_uIcc hx hy
    near_by (hf.mono sub) (fun _ h => pf _ (sub h))
      (fun _ h hn => diam _ (sub h) _ hx hn ne)
  rw [split hx hf, boxZ_symm_k (hf.mono (Set.uIcc_subset_uIcc hx Set.left_mem_uIcc))]
  exact (aux _ Set.left_mem_uIcc).neg.add (aux _ Set.right_mem_uIcc)

/-- Uniform compact support under orthogonal motion. -/
theorem family_orth (e : X → A → A) {U : Set X}
    (orth : ∀ t ∈ U, KOrth (e t))
    {f : A → B} (hf : IntegrableZ f volumeZ) :
    SupportFamilyZ (fun t z => f (e t z)) U volumeZ.set := by
  obtain ⟨p,h⟩ := hf.boundSupport
  obtain ⟨s,c,m⟩ := exists_compactZ_of_price (A := A) p
  exact ⟨s,c,fun _ _ => trivial,fun t ht z _ ne =>
    m _ ((orth t ht).price_iff.mp (h _ ne))⟩

theorem mean_orth [μ.Finite] (one : μ.mass = 1) (e : X → A → A)
    (orth : ∀ t, KOrth (e t)) (le : Lifts (fun p : X × A => e p.1 p.2))
    {f : A → B} (hf : IntegrableZ f volumeZ) :
    IntegrableZ (fun z => ∫ᶻ t, f (e t z) ∂μ) volumeZ ∧
    integralZ volumeZ f = ∫ᶻ z, ∫ᶻ t, f (e t z) ∂μ := by
  let g z t := f (e t z)
  have l : LiftsOn (Function.uncurry g) (volumeZ.set ×ˢ μ.set) :=
    hf.lifts.afterAll (le.afterAll (LiftsOn.id.snd.pair LiftsOn.id.fst))
  have s : SupportZ (Function.uncurry g) (volumeZ.set ×ˢ μ.set) :=
    (SupportFamilyZ.of_compact μ.compact_set ..).uncurry (family_orth _ (fun t _ => orth t) hf)
  refine ⟨integrableZ_integralZ l s,?_⟩
  rw [integralZ_swap l s]
  simp only [g,(orth _).integralZ_comp hf,integralZ_const,one,one_smul]

/-! ## Restricted mass -/

/-- The weight has small total price on s; tested against integrable functions. -/
def Saving (w : A → K) (p : ℝ) (s : Set A) : Prop :=
  ∀ ⦃f : A → K⦄, IntegrableZ f volumeZ → (∀ z, f z ≠ 0 → z ∈ s) →
  ∀ ⦃r : ℝ⦄, (∀ z, Rate r (f z) (w z)) → Price (r+p) (integralZ volumeZ f)

namespace Saving

variable {w : A → K} {s s' : Set A}

theorem base (iw : IntegrableZ w volumeZ) (pw : Price p (integralZ volumeZ w))
    (h : ∀ z, 0 ≤ w z) : Saving w p s :=
  fun _ i _ _ d => rate_int i iw (fun _ _ => h _) (fun _ _ => d _) pw

theorem step (hw : Saving w p s')
    (e : K → A → A) (orth : ∀ t, KOrth (e t)) (le : Lifts (fun u : K × A => e u.1 u.2))
    (inv : ∀ t z, w (e t z) = w z)
    (hull : ∀ t z, e t z ∈ s → z ∈ s')
    (diam : ∀ z, ∀ a ∈ Set.Icc (0:K) 1, ∀ b ∈ Set.Icc (0:K) 1,
      e a z ∈ s → e b z ∈ s → Price q (a-b)) :
    Saving w (p+q) s := by
  intro f i sub r d
  obtain ⟨j,h⟩ := mean_orth (μ := boxZ 0 1) (by simp [boxZ_mass_k]) e orth le i
  rw [h, show r+(p+q) = (q+r)+p by ring]
  apply hw j
  · intro z ne
    obtain ⟨a,-,ha⟩ := someIntegral ne
    exact hull a z (sub _ ha)
  · intro z t low
    rw [add_assoc]
    have set : (boxZ (0:K) 1).set = Set.Icc (0:K) 1 := by rw [boxZ_set_k,Set.uIcc_of_le zero_le_one]
    exact diameter (i.lifts.afterAll (le.afterAll (LiftsOn.id.pair (.const z))))
      (fun _ _ => d _ (by rwa [inv]))
      (fun a ha b hb na nb => diam z a (set ▸ ha) b (set ▸ hb) (sub _ na) (sub _ nb))

private theorem egg (a b : K) : a*b ≤ a^2+b^2 := by
  rcases le_total (a*b) 0 with h|h
  · exact h.trans (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have d := two_mul_le_add_sq a b
  rw [two_mul,add_mul] at d
  exact (le_add_of_nonneg_right h).trans d

private theorem young (a b c : K) (hc : 0 < c) :
    a*b - c*b^2 ≤ (c⁻¹)*a^2 := by
  rw [← div_eq_inv_mul, le_div_iff₀ hc]
  rw [sub_mul, mul_assoc a, mul_assoc c, mul_comm _ c, sub_le_iff_le_add]
  convert egg a (c*b) using 1
  ring

/-- Restricted Cauchy-Schwarz at price level. The integrand itself can have
smaller support than suggested by the majorant. -/
theorem CS (hw : Saving (fun z => (w z)^2) p s)
    {g : A → K} (ig : IntegrableZ (fun z => (g z)^2) volumeZ)
    (pg : Price q (∫ᶻ z, (g z)^2))
    {f : A → B} (hf : IntegrableZ f volumeZ) (sub : ∀ z, f z ≠ 0 → z ∈ s)
    (le : ∀ z, knorm (f z) ≤ w z * g z) :
    Price ((p+q)/2) (integralZ volumeZ f) := by
  let c := mon ((p-q)/2)
  let fee z := c * (g z)^2
  let rest z := max (knorm (f z) - fee z) 0
  have ifee : IntegrableZ fee volumeZ := ig.mul_left (.const c)
  have pc := ExactPrice.mon ((p-q)/2)
  have cost : Price ((p+q)/2) (integralZ volumeZ fee) := by
    unfold fee c; rw [integralZ_const_mul]; zprice [pg]
  have ir : IntegrableZ rest volumeZ :=
    ((int_knorm hf).sub ifee).comp (LiftsOn.id.max (.const 0)) (max_self _)
  rw [← price_knorm_iff]
  refine Price.of_le ?_ (knorm_nonneg _) (knorm_int_le hf (ir.add ifee)
    (fun _ _ => sub_le_iff_le_add.mp (le_max_left ..)))
  rw [integralZ_add]
  refine Price.add ?_ cost
  have hc : 0 < c := mon_pos _
  rw [show (p+q)/2 = -((p-q)/2)+p by ring]
  apply hw ir
  · intro z n
    apply sub
    intro e
    apply n
    unfold rest
    rw [e,knorm_zero]
    exact max_eq_right (sub_nonpos.mpr (mul_nonneg hc.le (sq_nonneg _)))
  · intro z r h
    exact (pc.inv.price.mul h).of_le (le_max_right ..) (max_le
      ((sub_le_sub_right (le z) _).trans (young _ _ _ hc))
      (mul_nonneg (inv_nonneg.mpr hc.le) (sq_nonneg _)))

end Saving

/-! ## L² costs -/

/-- A soft signal with a cost bound. -/
structure Bill (p : ℝ) (x : A → B) : Prop where
  soft : SoftZ x
  price : Price p (knorm2 x)

namespace Bill

variable {x y : A → B}

theorem int (h : Bill p x) : IntegrableZ x volumeZ := h.soft.integrableZ

theorem lifts (h : Bill p x) : Lifts x := h.int.lifts

theorem int_sq (h : Bill p x) : IntegrableZ (fun z => knorm (x z)^2) volumeZ :=
  (int_knorm h.int).comp (LiftsOn.id.pow 2) (show (0:K)^2=0 by norm_num)

theorem price_sq (h : Bill p x) : Price (2*p) (∫ᶻ z, knorm (x z)^2) := by
  simp only [knorm_sq, ← h.int.knorm2_sq]
  simpa using h.price.pow 2

theorem saving (h : Bill 0 x) (s : Set A) : Saving (fun z => knorm (x z)^2) 0 s :=
  Saving.base h.int_sq (by simpa using h.price_sq) (fun _ => sq_nonneg _)

theorem mono (h : Bill p x) (le : q ≤ p) : Bill q x := ⟨h.soft,h.price.mono le⟩

theorem of_sq (h : SoftZ x) (cost : Price (2*p) (∫ᶻ z, knorm (x z)^2)) : Bill p x := by
  simp only [knorm_sq, ← h.integrableZ.knorm2_sq] at cost
  exact ⟨h, by zprice [cost]⟩

theorem add (h : Bill p x) (g : Bill p y) : Bill p (x+y) :=
  ⟨h.soft.add g.soft, h.int.price_knorm2_add g.int h.price g.price⟩

theorem ksmul (h : Bill p x) {c : K} (hc : Price q c) : Bill (q+p) (c • x) :=
  ⟨h.soft.const_smul c, by rw [knorm2_smulK]; exact hc.abs.mul h.price⟩

theorem via (h : Bill p x) (g : SoftZ y) (d : ∀ z, Rate q (y z) (x z)) :
    Bill (q+p) y := by
  apply of_sq g
  rw [mul_add]
  apply rate_int ((int_knorm g.integrableZ).comp (LiftsOn.id.pow 2) (show (0:K)^2=0 by norm_num))
    h.int_sq (fun _ _ => sq_nonneg _) _ h.price_sq
  intro z _ r hr
  have hy := d z (price_knorm_iff.mp (show Price (r/2) (knorm (x z)) by zprice [hr]))
  zprice [price_knorm_iff.mpr hy]

variable [Module KC B] [IsScalarTower K KC B] [UnitaryCart B]

theorem smul (h : Bill p x) {c : KC} (hc : Price q c) : Bill (q+p) (c • x) :=
  ⟨h.soft.const_smul c, by rw [knorm2_smul]; zprice [hc,h.price]⟩

theorem kip (h : Bill p x) (g : Bill q y) : Price (p+q) (kip2 x y) :=
  h.int.price_kip2 g.int h.price g.price

theorem eye_cost [RotateTheory] [PhaseTheory] (h : Bill p x) : Bill p (eye x) :=
  ⟨soft_eye h.soft,price_eye h.soft h.price⟩

end Bill

/-! ## Two-slot costs -/

variable {f : A × A → B}

theorem int_slice (h : IntegrableZ f volumeZ) (z) :
    IntegrableZ (fun w => f (z,w)) volumeZ := by
  refine (h.lifts.afterAll ((LiftsOn.const z).pair LiftsOn.id)).integrable_volumeZ ?_
  obtain ⟨t,h⟩ := h.boundSupport
  exact ⟨t,fun w ne => (h (z,w) ne).snd⟩

theorem int_swap (h : IntegrableZ f volumeZ) : IntegrableZ (fun z => f (Prod.swap z)) volumeZ := by
  refine (h.lifts.afterAll (LiftsOn.id.snd.pair LiftsOn.id.fst)).integrable_volumeZ ?_
  obtain ⟨t,h⟩ := h.boundSupport
  exact ⟨t,fun z ne => (h (Prod.swap z) ne).snd.pair (h (Prod.swap z) ne).fst⟩

theorem volume_swap (h : IntegrableZ f volumeZ) :
    (∫ᶻ z, f (Prod.swap z)) = integralZ volumeZ f := by
  have o : KOrth (Prod.swap (α := A) (β := A)) := fun z w => by
    rw [pairZ_prod,pairZ_prod,add_comm]; rfl
  exact o.integralZ_comp h

theorem int_inner (h : IntegrableZ f volumeZ) :
    IntegrableZ (fun z => ∫ᶻ w, f (z,w)) volumeZ := by
  apply integrableZ_integralZ
  · simpa [volumeZ_set] using! h.lifts
  · simpa [volumeZ_set] using! h.support

variable {u v : A → K} {g : A × A → K}

/-- Fiber integral carries rate multiplying a density in the first variable. -/
theorem price_marginal (iu : IntegrableZ u volumeZ) (pu : Price p (integralZ volumeZ u))
    (nu : ∀ z, 0 ≤ u z)
    (ig : IntegrableZ g volumeZ) (d : ∀ z, Price q (∫ᶻ w, g (z,w))) :
    Price (q+p) (∫ᶻ x, g x * u x.1) := by
  have i := ig.mul_right (iu.lifts.afterAll LiftsOn.id.fst)
  rw [volumeZ_prod i]
  refine rate_int (int_inner i) iu (fun _ _ => nu _) ?_ pu
  intro z _ r hr
  change Price _ (∫ᶻ w, g (z,w) * u z)
  rw [integralZ_mul_const]
  exact (d z).mul hr

/-- Tensor majorant, allowing subpower factors. -/
theorem price_tensor (iu : IntegrableZ u volumeZ) (pu : Price p (integralZ volumeZ u))
    (nu : ∀ z, 0 ≤ u z)
    (iv : IntegrableZ v volumeZ) (pv : Price q (integralZ volumeZ v))
    (nv : ∀ z, 0 ≤ v z)
    (hf : IntegrableZ f volumeZ) (h : ∀ z w, Rate 0 (f (z,w)) (u z * v w)) :
    Price (q+p) (integralZ volumeZ f) := by
  rw [volumeZ_prod hf]
  refine rate_int (int_inner hf) iu (fun _ _ => nu _) ?_ pu
  intro z _ r hr
  rw [add_comm]
  refine rate_int (int_slice hf z) iv (fun _ _ => nv _) ?_ pv
  intro w _ t ht
  simpa only [zero_add] using h z w (hr.mul ht)

theorem schur (iu : IntegrableZ (fun z => (u z)^2) volumeZ) (pu : Price 0 (∫ᶻ z, (u z)^2))
    (iv : IntegrableZ (fun z => (v z)^2) volumeZ) (pv : Price 0 (∫ᶻ z, (v z)^2))
    (ig : IntegrableZ g volumeZ) (ng : ∀ z, 0 ≤ g z)
    (d : ∀ z, Price p (∫ᶻ w, g (z,w))) (d' : ∀ z, Price p (∫ᶻ w, g (w,z)))
    (hf : IntegrableZ f volumeZ) (h : ∀ z w, knorm (f (z,w)) ≤ g (z,w) * (u z * v w)) :
    Price p (integralZ volumeZ f) := by
  rw [← price_knorm_iff]
  have i := ig.mul_right (iu.lifts.afterAll LiftsOn.id.fst)
  have j := ig.mul_right (iv.lifts.afterAll LiftsOn.id.snd)
  refine Price.of_le ?_ (knorm_nonneg _) (knorm_int_le hf (i.add j) ?_)
  · rw [integralZ_add, ← volume_swap j, ← add_zero p]
    have b := price_marginal iv pv (fun _ => sq_nonneg _) (int_swap ig) d'
    exact (price_marginal iu pu (fun _ => sq_nonneg _) ig d).add b
  · rintro ⟨z,w⟩ -
    rw [← mul_add]
    refine (h z w).trans (mul_le_mul_of_nonneg_left ?_ (ng _))
    exact Saving.egg _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan
