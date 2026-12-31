module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Limits and directional derivatives

Elementary operations for `LimZ` and `HasDifZ`. The latter is a price limit
along a single line. The API here does not require any higher regularity or
arc hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Filter Set

variable {A B : Type}

/-! ## Price topology -/

section
variable [Prices A] {x : A} {S : Set A}

section
variable [Sub A]

/-- Punctured neighbourhood. -/
@[expose] def puncturedZ (x : A) : Filter A := nhdsZ x ⊓ 𝓟 {y | y ≠ x}

theorem puncturedZ_le : puncturedZ x ≤ nhdsZ x := inf_le_left

theorem eventually_ne_puncturedZ : ∀ᶠ y in puncturedZ x, y ≠ x :=
  mem_inf_of_right (mem_principal_self _)

theorem disc_mem_nhdsZ (p : ℝ) : disc p x ∈ nhdsZ x := mem_nhdsZ.mpr (.disc p x)

theorem eventually_high_nhdsZ (p : ℝ) : ∀ᶠ y in nhdsZ x, High p (y - x) :=
  disc_mem_nhdsZ p

theorem mem_nhdsZ_iff :
    S ∈ nhdsZ x ↔ ∃ p, ∀ y, Price p (y - x) → y ∈ S :=
  ⟨fun h =>
    let ⟨q, h⟩ := mem_nhdsZ.mp h
    let ⟨p, hp⟩ := exists_gt q
    ⟨p, fun _ hy => h (hy.high hp)⟩, fun ⟨p, h⟩ =>
    mem_nhdsZ.mpr ⟨p, fun _ hy => h _ (mem_disc.mp hy).price⟩⟩

theorem hasBasis_nhdsZ : (nhdsZ x).HasBasis (fun _ : ℕ => True) (fun n => disc n x) := by
  rw [hasBasis_iff]
  intro S
  rw [mem_nhdsZ]
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt p
    exact ⟨n, trivial, (disc_anti hn.le).trans h⟩
  · exact fun ⟨n, _, h⟩ => ⟨n, h⟩

instance : (nhdsZ x).IsCountablyGenerated := hasBasis_nhdsZ.isCountablyGenerated

instance : (puncturedZ x).IsCountablyGenerated := by
  unfold puncturedZ
  infer_instance

theorem eventually_nhdsZ_iff {P : A → Prop} :
    (∀ᶠ y in nhdsZ x, P y) ↔ ∃ p, ∀ y, Price p (y - x) → P y :=
  mem_nhdsZ_iff

theorem eventually_puncturedZ_iff {P : A → Prop} :
    (∀ᶠ y in puncturedZ x, P y) ↔ ∃ p, ∀ y, Price p (y - x) → y ≠ x → P y :=
  eventually_inf_principal.trans eventually_nhdsZ_iff

variable [Sub B] [Prices B] {f : A → B}

theorem contAtZ_iff : ContAtZ f x ↔ Tendsto f (nhdsZ x) (nhdsZ (f x)) :=
  ⟨fun h _ hS =>
    let ⟨p, hS⟩ := mem_nhdsZ.mp hS
    let ⟨q, h⟩ := h p
    mem_map.mpr (mem_nhdsZ.mpr ⟨q, fun _ hy => hS (h hy)⟩),
   fun h p => mem_nhdsZ.mp (mem_map.mp (h (disc_mem_nhdsZ p)))⟩

theorem ContAtZ.tendsto (h : ContAtZ f x) : Tendsto f (nhdsZ x) (nhdsZ (f x)) :=
  contAtZ_iff.mp h

theorem ContAtZ.comp {C : Type} [Sub C] [Prices C] {g : B → C}
    (hg : ContAtZ g (f x)) (hf : ContAtZ f x) : ContAtZ (fun x => g (f x)) x :=
  contAtZ_iff.mpr (hg.tendsto.comp hf.tendsto)

end

variable [AddCommGroup A]

theorem eventually_puncturedZ_zero_iff {P : A → Prop} :
    (∀ᶠ y in puncturedZ 0, P y) ↔ ∃ p, ∀ y, Price p y → y ≠ 0 → P y := by
  simp only [eventually_puncturedZ_iff, sub_zero]

variable [PriceGroup A]

theorem mem_of_mem_nhdsZ (h : S ∈ nhdsZ x) : x ∈ S := (mem_nhdsZ.mp h).mem

theorem of_eventually_nhdsZ {P : A → Prop} (h : ∀ᶠ y in nhdsZ x, P y) : P x :=
  (mem_nhdsZ.mp h).mem

theorem eq_of_eventuallyEq_nhdsZ {B : Type*} {f g : A → B} (h : f =ᶠ[nhdsZ x] g) :
    f x = g x :=
  (mem_nhdsZ.mp h).mem

theorem eventually_eventually_nhdsZ {P : A → Prop} (h : ∀ᶠ y in nhdsZ x, P y) :
    ∀ᶠ y in nhdsZ x, ∀ᶠ z in nhdsZ y, P z :=
  let ⟨p, h⟩ := mem_nhdsZ.mp h
  mem_nhdsZ.mpr ⟨p, fun _ hy => mem_nhdsZ.mpr ⟨p, fun _ hz => h (disc_subset hy hz)⟩⟩

instance : (nhdsZ x).NeBot where
  ne' e := of_eventually_nhdsZ (P := fun _ => False) (x := x) (by rw [e]; exact eventually_bot)

end

instance [Zoom] {x : K} : (puncturedZ x).NeBot where
  ne' e := by
    have h : ∀ᶠ _ in puncturedZ x, False := e.symm ▸ eventually_bot
    obtain ⟨p, h⟩ := eventually_puncturedZ_iff.mp h
    exact h (x + mon p) (by rw [add_sub_cancel_left]; exact .mon _) (ne_of_gt (lt_add_of_pos_right _ (mon_pos p)))

/-! ## Limits -/

section
variable {ι : Type} {l : Filter ι} [Prices A] {f g : ι → A} {x y : A}

section
variable [Sub A]

theorem LimZ.high (h : LimZ l f x) (p : ℝ) : ∀ᶠ i in l, High p (f i - x) :=
  let ⟨q, hq⟩ := exists_gt p
  (h q).mono fun _ hi => hi.high hq

theorem limZ_iff : LimZ l f x ↔ Tendsto f l (nhdsZ x) :=
  ⟨fun h _ hS =>
    let ⟨p, hS⟩ := mem_nhdsZ.mp hS
    mem_map.mpr ((h.high p).mono fun _ hi => hS hi),
   fun h p => (h.eventually (eventually_high_nhdsZ p)).mono fun _ hi => hi.price⟩

theorem LimZ.tendsto (h : LimZ l f x) : Tendsto f l (nhdsZ x) :=
  limZ_iff.mp h

theorem LimZ.congr (h : LimZ l f x) (e : f =ᶠ[l] g) : LimZ l g x :=
  limZ_iff.mpr (h.tendsto.congr' e)

theorem LimZ.mono {l' : Filter ι} (h : LimZ l f x) (e : l' ≤ l) : LimZ l' f x :=
  limZ_iff.mpr (h.tendsto.mono_left e)

theorem LimZ.comp {ι' : Type} {l' : Filter ι'} {φ : ι' → ι} (h : LimZ l f x) (e : Tendsto φ l' l) :
    LimZ l' (fun i => f (φ i)) x :=
  limZ_iff.mpr (h.tendsto.comp e)

theorem LimZ.id : LimZ (nhdsZ x) (fun y => y) x := limZ_iff.mpr tendsto_id

theorem LimZ.punctured : LimZ (puncturedZ x) (fun y => y) x := LimZ.id.mono puncturedZ_le

theorem Convs.limZ {f : ℕ → A} (h : Convs f x) : LimZ atTop f x := h

theorem LimZ.convs {f : ℕ → A} (h : LimZ atTop f x) : Convs f x := h

variable [Prices B] [Sub B]

theorem contAtZ_iff_limZ {g : A → B} : ContAtZ g x ↔ LimZ (nhdsZ x) g (g x) :=
  contAtZ_iff.trans limZ_iff.symm

theorem LimZ.cont {g : A → B} (h : LimZ l f x) (c : ContAtZ g x) :
    LimZ l (fun i => g (f i)) (g x) :=
  limZ_iff.mpr (c.tendsto.comp h.tendsto)

theorem LimZ.pair {g : ι → B} {y : B} (hf : LimZ l f x) (hg : LimZ l g y) :
    LimZ l (fun i => (f i, g i)) (x, y) :=
  fun p => (hf p).and (hg p)

theorem LimZ.fst {f : ι → A × B} {x} (h : LimZ l f x) :
    LimZ l (fun i => (f i).1) x.1 :=
  fun p => (h p).mono fun _ hi => hi.fst

theorem LimZ.snd {f : ι → A × B} {x} (h : LimZ l f x) :
    LimZ l (fun i => (f i).2) x.2 :=
  fun p => (h p).mono fun _ hi => hi.snd

end

section
variable {J : Type} {E : J → Type} [∀ j, Prices (E j)] [∀ j, Sub (E j)]
  {f : ι → ∀ j, E j} {x : ∀ j, E j}

theorem LimZ.apply (h : LimZ l f x) (j) : LimZ l (fun i => f i j) (x j) :=
  fun p => (h p).mono fun _ hi => hi.apply j

theorem limZ_pi_iff [Finite J] : LimZ l f x ↔ ∀ j, LimZ l (fun i => f i j) (x j) :=
  ⟨LimZ.apply, fun h p => eventually_all.mpr (fun j => h j p)⟩

end

section
variable [AddCommGroup A] [PriceGroup A] {p : ℝ}

theorem LimZ.const (x : A) : LimZ l (fun _ => x) x :=
  fun _ => Eventually.of_forall fun _ => by rw [sub_self]; exact .zero

theorem LimZ.eventually_price (h : LimZ l f x) (hx : Price p x) :
    ∀ᶠ i in l, Price p (f i) :=
  (h p).mono fun _ hi => by simpa only [sub_add_cancel] using hi.add hx

theorem LimZ.eventually_low (h : LimZ l f x) (hx : Low p x) :
    ∀ᶠ i in l, Low p (f i) :=
  (h.high p).mono fun _ hi => by simpa only [add_sub_cancel] using hx.add hi

theorem LimZ.exists_price [PriceFinite A] (h : LimZ l f x) :
    ∃ p, ∀ᶠ i in l, Price p (f i) :=
  let ⟨p, hp⟩ := ZoomCalc.exists_price x
  ⟨p, h.eventually_price hp⟩

section
variable [l.NeBot]

theorem LimZ.sub_price (h : LimZ l f x) (hy : ∀ᶠ i in l, Price p (f i - y)) : Price p (x - y) :=
  let ⟨_, hi, hy⟩ := ((h p).and hy).exists
  hi.sub_symm.sub_trans hy

theorem LimZ.price (h : LimZ l f x) (hp : ∀ᶠ i in l, Price p (f i)) : Price p x := by
  simpa only [sub_zero] using h.sub_price (y := 0) (by simpa only [sub_zero] using hp)

theorem LimZ.uniq (hx : LimZ l f x) (hy : LimZ l f y) : x = y :=
  eq_of_price fun p => hx.sub_price (hy p)

end

theorem LimZ.add (hf : LimZ l f x) (hg : LimZ l g y) :
    LimZ l (fun i => f i + g i) (x + y) := by
  intro p
  filter_upwards [hf p, hg p] with i h k
  rw [← sub_add_sub_comm]
  exact h.add k

theorem LimZ.neg (hf : LimZ l f x) : LimZ l (fun i => -f i) (-x) := by
  intro p
  filter_upwards [hf p] with i h
  rw [← neg_sub']
  exact h.neg

theorem LimZ.sub (hf : LimZ l f x) (hg : LimZ l g y) :
    LimZ l (fun i => f i - g i) (x - y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem LimZ.sum {J : Type*} {s : Finset J} {f : ι → J → A} {x : J → A}
    (h : ∀ j ∈ s, LimZ l (fun i => f i j) (x j)) :
    LimZ l (fun i => ∑ j ∈ s, f i j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .const _
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

variable [Ring B] [Prices B] [Module B A] [PriceSMul B A]

omit [PriceGroup A] in
theorem LimZ.const_smul_of_price {b : B} (hf : LimZ l f x) (hb : Price p b) :
    LimZ l (fun i => b • f i) (b • x) := by
  intro q
  filter_upwards [hf (q-p)] with i hi
  simpa only [smul_sub, add_sub_cancel] using hb.smul hi

omit [PriceGroup A] in
theorem LimZ.const_smul [PriceFinite B] (hf : LimZ l f x) (b : B) :
    LimZ l (fun i => b • f i) (b • x) :=
  let ⟨_, hb⟩ := ZoomCalc.exists_price b
  hf.const_smul_of_price hb

theorem LimZ.smul_of_price {g : ι → B} {b : B} {q : ℝ}
    (hg : LimZ l g b) (hf : LimZ l f x) (hb : Price p b) (hx : Price q x) :
    LimZ l (fun i => g i • f i) (b • x) := by
  intro r
  filter_upwards [hg (r-q), hf.eventually_price hx, hf (r-p)] with i hi hj hk
  have h₁ := hi.smul hj
  have h₂ := hb.smul hk
  rw [sub_smul, sub_add_cancel] at h₁
  rw [smul_sub, add_sub_cancel] at h₂
  exact h₁.sub_trans h₂

theorem LimZ.smul [PriceFinite A] [PriceFinite B] {g : ι → B} {b : B}
    (hg : LimZ l g b) (hf : LimZ l f x) :
    LimZ l (fun i => g i • f i) (b • x) :=
  let ⟨_, hb⟩ := ZoomCalc.exists_price b
  let ⟨_, hx⟩ := ZoomCalc.exists_price x
  hg.smul_of_price hf hb hx

end

theorem LimZ.mul [Ring A] [PriceGroup A] [PriceMul A] [PriceFinite A]
    (hf : LimZ l f x) (hg : LimZ l g y) :
    LimZ l (fun i => f i * g i) (x * y) := hf.smul hg

theorem LimZ.inv [Field A] [PriceGroup A] [PriceMul A] [PriceInv A]
    (h : LimZ l f x) (hx : x ≠ 0) : LimZ l (fun i => (f i)⁻¹) x⁻¹ := by
  obtain ⟨q, hq⟩ := exists_low hx
  intro p
  filter_upwards [h.eventually_low hq, h (p+q+q)] with i hi hj
  have e : (f i)⁻¹ - x⁻¹ = (x - f i) / x / f i := by
    field_simp [hx, hi.ne_zero]
  rw [e]
  simpa only [add_sub_cancel_right] using (hj.sub_symm.div hq).div hi

section
variable [Zoom] [AddCommGroup A] [Module K A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem LimZ.coord (h : LimZ l f x) :
    LimZ l (fun i => Cart.coord (f i)) (Cart.coord x) := by
  intro p
  filter_upwards [h p] with i hi
  rwa [← map_sub, Cart.price_coord]

theorem LimZ.linear_fam (hf : LimZ l f x) (L : ι → A →ₗ[K] B) (L₀ : A →ₗ[K] B)
    (hL : ∀ v, LimZ l (fun i => L i v) (L₀ v)) :
    LimZ l (fun i => L i (f i)) (L₀ x) := by
  let := Fintype.ofFinite (Cart.Index A)
  have h : LimZ l (fun i => ∑ j, Cart.coord (f i) j • L i (Cart.unit j))
      (∑ j, Cart.coord x j • L₀ (Cart.unit j)) :=
    .sum fun j _ => (hf.coord.apply j).smul (hL _)
  simpa only [← map_smul, ← map_sum, Cart.sum_coord] using h

theorem LimZ.linear (hf : LimZ l f x) (L : A →ₗ[K] B) :
    LimZ l (fun i => L (f i)) (L x) :=
  hf.linear_fam (fun _ => L) L fun _ => .const _

theorem LimZ.bilinear {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    {g : ι → B} {y : B} (hf : LimZ l f x) (hg : LimZ l g y) (L : A →ₗ[K] B →ₗ[K] C) :
    LimZ l (fun i => L (f i) (g i)) (L x y) :=
  hg.linear_fam (fun i => L (f i)) (L x) fun v => hf.linear (L.flip v)

end

end

/-! ## Directional derivatives -/

variable [Zoom] {X : Type}

section
variable [Add X] [SMul K X] {x v : X}

section
variable [Sub A] [SMul K A] [Prices A] {f g : X → A} {a : A}

theorem hasDifZ_iff_limZ :
    HasDifZ f x v a ↔ LimZ (puncturedZ 0)
      (fun t : K => t⁻¹ • (f (x + t • v) - f x)) a :=
  forall_congr' fun _ => eventually_puncturedZ_zero_iff.symm

theorem HasDifZ.limZ (h : HasDifZ f x v a) :
    LimZ (puncturedZ 0) (fun t : K => t⁻¹ • (f (x + t • v) - f x)) a :=
  hasDifZ_iff_limZ.mp h

theorem HasDifZ.congr_value {b} (h : HasDifZ f x v a) (e : a = b) : HasDifZ f x v b := e ▸ h

theorem hasDifZ_of_exists (h : ∃ a, HasDifZ f x v a) :
    HasDifZ f x v (difZ f x v) := by
  rw [difZ, dite_eq_left h]
  exact h.choose_spec

@[simp] theorem slopeZ_zero (f : X → A) (x v) : slopeZ f x v 0 = difZ f x v :=
  ite_eq_left rfl

theorem slopeZ_of_ne (f : X → A) (x v) {t} (ht : t ≠ 0) :
    slopeZ f x v t = t⁻¹ • (f (x + t • v) - f x) := ite_eq_right ht

variable [Sub B] [SMul K B] [Prices B]

theorem HasDifZ.pair {g : X → B} {b : B} (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun x => (f x, g x)) x v (a, b) :=
  hasDifZ_iff_limZ.mpr (hf.limZ.pair hg.limZ)

theorem HasDifZ.fst {f : X → A × B} {a} (h : HasDifZ f x v a) :
    HasDifZ (fun x => (f x).1) x v a.1 :=
  hasDifZ_iff_limZ.mpr h.limZ.fst

theorem HasDifZ.snd {f : X → A × B} {a} (h : HasDifZ f x v a) :
    HasDifZ (fun x => (f x).2) x v a.2 :=
  hasDifZ_iff_limZ.mpr h.limZ.snd

end

section
variable {J : Type} {E : J → Type} [∀ j, Sub (E j)] [∀ j, SMul K (E j)] [∀ j, Prices (E j)]
  {f : X → ∀ j, E j} {a : ∀ j, E j}

theorem HasDifZ.apply (h : HasDifZ f x v a) (j) :
    HasDifZ (fun x => f x j) x v (a j) :=
  hasDifZ_iff_limZ.mpr (h.limZ.apply j)

theorem hasDifZ_pi_iff [Finite J] :
    HasDifZ f x v a ↔ ∀ j, HasDifZ (fun x => f x j) x v (a j) :=
  ⟨HasDifZ.apply, fun h => hasDifZ_iff_limZ.mpr (limZ_pi_iff.mpr fun j => (h j).limZ)⟩

end

section
variable [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A] {f : X → A} {a b : A}

theorem HasDifZ.uniq (h : HasDifZ f x v a) (g : HasDifZ f x v b) : a = b :=
  h.limZ.uniq g.limZ

theorem HasDifZ.difZ (h : HasDifZ f x v a) : difZ f x v = a :=
  (hasDifZ_of_exists ⟨_, h⟩).uniq h

theorem HasDifZ.limZ_slopeZ (h : HasDifZ f x v a) :
    LimZ (nhdsZ 0) (slopeZ f x v) a := by
  intro p
  obtain ⟨q, hq⟩ := h p
  refine eventually_nhdsZ_iff.mpr ⟨q, fun t ht => ?_⟩
  rw [sub_zero] at ht
  by_cases e : t = 0
  · rw [e, slopeZ_zero, h.difZ, sub_self]
    exact .zero
  rw [slopeZ_of_ne _ _ _ e]
  exact hq t ht e

end

section
variable [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A] {f g : X → A} {a b : A}

theorem HasDifZ.const (c : A) : HasDifZ (fun _ => c) x v 0 :=
  fun _ => ⟨0, fun _ _ _ => by rw [sub_self, smul_zero, sub_self]; exact .zero⟩

@[simp] theorem difZ_const (c : A) (x v : X) : difZ (fun _ => c) x v = 0 :=
  (HasDifZ.const c).difZ

theorem HasDifZ.add (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun x => f x + g x) x v (a + b) :=
  hasDifZ_iff_limZ.mpr ((hf.limZ.add hg.limZ).congr
    (Eventually.of_forall fun _ => by beta_reduce; rw [← smul_add, sub_add_sub_comm]))

theorem HasDifZ.neg (hf : HasDifZ f x v a) :
    HasDifZ (fun x => -f x) x v (-a) :=
  hasDifZ_iff_limZ.mpr (hf.limZ.neg.congr
    (Eventually.of_forall fun _ => by beta_reduce; rw [← smul_neg, neg_sub']))

theorem HasDifZ.sub (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun x => f x - g x) x v (a - b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem HasDifZ.sum {J : Type*} {s : Finset J} {f : X → J → A} {a : J → A}
    (h : ∀ j ∈ s, HasDifZ (fun x => f x j) x v (a j)) :
    HasDifZ (fun x => ∑ j ∈ s, f x j) x v (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .const _
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

omit [PriceGroup A] in
theorem HasDifZ.const_smul [PriceSMul K A] (hf : HasDifZ f x v a) (c : K) :
    HasDifZ (fun x => c • f x) x v (c • a) :=
  hasDifZ_iff_limZ.mpr ((hf.limZ.const_smul c).congr
    (Eventually.of_forall fun _ => by beta_reduce; rw [← smul_sub, smul_comm]))

variable [PriceSMul K A] [PriceFinite A]

theorem HasDifZ.limZ_value (h : HasDifZ f x v a) :
    LimZ (puncturedZ 0) (fun t : K => f (x + t • v)) (f x) := by
  have h' := ((LimZ.punctured (x := (0 : K))).smul h.limZ).add (.const (f x))
  rw [zero_smul, zero_add] at h'
  apply h'.congr
  filter_upwards [eventually_ne_puncturedZ] with t ht
  rw [smul_inv_smul₀ ht, sub_add_cancel]

variable [Ring B] [Module K B] [Prices B] [PriceFinite B]
  [Module B A] [PriceSMul B A] [IsScalarTower K B A] [SMulCommClass K B A]

/-- Product rule (an additional compatible action). -/
theorem HasDifZ.smul' {f : X → B} {a : B}
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun x => f x • g x) x v (a • g x + f x • b) := by
  apply hasDifZ_iff_limZ.mpr
  apply ((hf.limZ.smul hg.limZ_value).add (hg.limZ.const_smul (f x))).congr
  apply Eventually.of_forall
  intro t
  beta_reduce
  rw [← smul_comm _ (f x), smul_assoc, ← smul_add, sub_smul, smul_sub (f x), sub_add_sub_cancel]

theorem HasDifZ.smul {f : X → K} {a : K}
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun x => f x • g x) x v (a • g x + f x • b) :=
  hf.smul' hg

end

theorem HasDifZ.mul [Ring A] [Module K A] [Prices A] [PriceGroup A] [PriceFinite A]
    [PriceMul A] [PriceSMul K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {f g : X → A} {a b : A} (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) :
    HasDifZ (fun x => f x * g x) x v (a * g x + f x * b) :=
  hf.smul' hg

theorem HasDifZ.pow [CommRing A] [Module K A] [Prices A] [PriceGroup A] [PriceFinite A]
    [PriceMul A] [PriceSMul K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {f : X → A} {a : A} (hf : HasDifZ f x v a) (n : ℕ) :
    HasDifZ (fun x => f x ^ n) x v (n * f x ^ (n-1) * a) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact .const _
  | succ n ih =>
    simp only [pow_succ]
    apply (ih.mul hf).congr_value
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, Nat.succ_sub_one, pow_succ, Nat.cast_succ (n+1)]
      ring

section
variable [Field A] [Module K A] [Prices A] [PriceGroup A] [PriceFinite A]
    [PriceMul A] [PriceInv A] [PriceSMul K A] [IsScalarTower K A A]
    {f g : X → A} {a b : A}

theorem HasDifZ.inv (h : HasDifZ f x v a) (hx : f x ≠ 0) :
    HasDifZ (fun x => (f x)⁻¹) x v (-a / (f x)^2) := by
  apply hasDifZ_iff_limZ.mpr
  rw [div_eq_mul_inv, sq]
  apply (h.limZ.neg.mul ((h.limZ_value.mul (.const (f x))).inv (mul_ne_zero hx hx))).congr
  obtain ⟨q, hq⟩ := exists_low hx
  filter_upwards [h.limZ_value.eventually_low hq] with t ht
  rw [← smul_neg, smul_mul_assoc]
  congr 1
  field_simp [hx, ht.ne_zero]
  ring

theorem HasDifZ.div [SMulCommClass K A A]
    (hf : HasDifZ f x v a) (hg : HasDifZ g x v b) (hx : g x ≠ 0) :
    HasDifZ (fun x => f x / g x) x v ((a * g x - f x * b) / (g x)^2) := by
  simp only [div_eq_mul_inv]
  apply (hf.mul (hg.inv hx)).congr_value
  field_simp
  ring

end

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem HasDifZ.linear {f : X → A} {a : A} (hf : HasDifZ f x v a) (L : A →ₗ[K] B) :
    HasDifZ (fun x => L (f x)) x v (L a) := by
  apply hasDifZ_iff_limZ.mpr
  simpa only [map_smul, map_sub] using hf.limZ.linear L

theorem HasDifZ.linear_fam {f : X → A} {a : A} (hf : HasDifZ f x v a)
    (L : X → A →ₗ[K] B) (L' : A →ₗ[K] B)
    (hL : ∀ w, HasDifZ (fun x => L x w) x v (L' w)) :
    HasDifZ (fun x => L x (f x)) x v (L' (f x) + L x a) := by
  let Lq (t : K) := t⁻¹ • (L (x + t • v) - L x)
  apply hasDifZ_iff_limZ.mpr
  have h : LimZ (puncturedZ 0) (fun t => Lq t (f (x + t • v))) (L' (f x)) :=
    hf.limZ_value.linear_fam Lq L' fun w => (hL w).limZ
  apply (h.add (hf.limZ.linear (L x))).congr
  apply Eventually.of_forall
  intro t
  simp only [Lq, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub]
  rw [← smul_add, sub_add_sub_cancel]

theorem HasDifZ.bilinear {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    {f : X → A} {a} {g : X → B} {b} (hf : HasDifZ f x v a) (hg : HasDifZ g x v b)
    (L : A →ₗ[K] B →ₗ[K] C) :
    HasDifZ (fun x => L (f x) (g x)) x v (L a (g x) + L (f x) b) :=
  hg.linear_fam (fun x => L (f x)) (L a) fun w => hf.linear (L.flip w)

end

end

/-! ## Lines and directions -/

section
variable [AddCommGroup X] [Module K X] {x v : X}

theorem HasDifZ.id [Prices X] [PriceGroup X] : HasDifZ (fun x => x) x v v := by
  refine fun _ => ⟨0, fun _ _ ht => ?_⟩
  rw [add_sub_cancel_left, inv_smul_smul₀ ht, sub_self]
  exact .zero

@[simp] theorem difZ_id [Prices X] [PriceGroup X] (x v : X) : difZ (fun x => x) x v = v :=
  HasDifZ.id.difZ

section
variable [Sub A] [SMul K A] [Prices A] {f g : X → A} {a : A}

theorem hasDifZ_line_iff :
    HasDifZ (fun t : K => f (x + t • v)) 0 1 a ↔ HasDifZ f x v a := by
  simp only [HasDifZ, smul_eq_mul, mul_one, zero_add, zero_smul, add_zero]

theorem HasDifZ.congr_line {Y : Type} [AddCommGroup Y] [Module K Y]
    {g : Y → A} {y w : Y} (h : HasDifZ f x v a)
    (e : ∀ᶠ t in nhdsZ (0 : K), f (x + t • v) = g (y + t • w)) : HasDifZ g y w a := by
  have e₀ : f x = g y := by
    simpa only [zero_smul, add_zero] using of_eventually_nhdsZ e
  apply hasDifZ_iff_limZ.mpr
  apply h.limZ.congr
  filter_upwards [e.filter_mono puncturedZ_le] with t ht
  rw [ht, e₀]

variable [Prices X] [PriceGroup X] [PriceSMul K X] [PriceFinite X]

theorem limZ_line (x v : X) : LimZ (nhdsZ 0) (fun t : K => x + t • v) x := by
  simpa only [zero_smul, add_zero] using
    (LimZ.const x).add ((LimZ.id (x := (0 : K))).smul (.const v))

theorem HasDifZ.congr (h : HasDifZ f x v a) (e : f =ᶠ[nhdsZ x] g) :
    HasDifZ g x v a :=
  h.congr_line ((limZ_line x v).tendsto.eventually e)

end

section
variable [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A] {f g : X → A}

private theorem difZ_transfer {Y : Type} [Add Y] [SMul K Y] {g : Y → A} {y w : Y}
    (e : f x = g y) (h : ∀ a, HasDifZ f x v a ↔ HasDifZ g y w a) :
    difZ f x v = difZ g y w := by
  by_cases hp : ∃ a, HasDifZ f x v a
  · exact ((h _).mp (hasDifZ_of_exists hp)).difZ.symm
  have hq := mt (exists_congr h).mpr hp
  rw [difZ, difZ, dite_eq_right hp, dite_eq_right hq, e]

theorem difZ_line : difZ (fun t : K => f (x + t • v)) 0 1 = difZ f x v :=
  difZ_transfer (by rw [zero_smul, add_zero]) fun _ => hasDifZ_line_iff

theorem difZ_congr_line {Y : Type} [AddCommGroup Y] [Module K Y]
    {g : Y → A} {y w : Y} (e : ∀ᶠ t in nhdsZ (0 : K), f (x + t • v) = g (y + t • w)) :
    difZ f x v = difZ g y w :=
  difZ_transfer (by simpa only [zero_smul, add_zero] using of_eventually_nhdsZ e)
    fun _ => ⟨fun h => h.congr_line e, fun h => h.congr_line (e.mono fun _ => Eq.symm)⟩

variable [Prices X] [PriceGroup X] [PriceSMul K X] [PriceFinite X]

theorem difZ_congr (e : f =ᶠ[nhdsZ x] g) (v : X) : difZ f x v = difZ g x v :=
  difZ_congr_line ((limZ_line x v).tendsto.eventually e)

theorem iterZ_congr (e : f =ᶠ[nhdsZ x] g) (n : ℕ) (v : Fin n → X) :
    iterZ n f x v = iterZ n g x v := by
  induction n generalizing x with
  | zero =>
    simp only [iterZ_zero]
    exact eq_of_eventuallyEq_nhdsZ e
  | succ n ih =>
    rw [iterZ_succ, iterZ_succ]
    apply difZ_congr
    filter_upwards [eventually_eventually_nhdsZ e] with y hy
    exact ih hy _

end

variable [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]

theorem HasDifZ.dir_zero (f : X → A) (x : X) : HasDifZ f x 0 0 :=
  fun _ => ⟨0, fun _ _ _ => by
    rw [smul_zero, add_zero, sub_self, smul_zero, sub_self]
    exact .zero⟩

@[simp] theorem difZ_dir_zero (f : X → A) (x : X) : difZ f x 0 = 0 :=
  (HasDifZ.dir_zero f x).difZ

omit [PriceGroup A] in
theorem smul_slopeZ (f : X → A) (x v : X) (t : K) :
    t • slopeZ f x v t = f (x + t • v) - f x := by
  by_cases ht : t = 0
  · rw [ht, zero_smul, zero_smul, add_zero, sub_self]
  rw [slopeZ_of_ne _ _ _ ht, smul_inv_smul₀ ht]

theorem HasDifZ.dir_smul [PriceSMul K A] {f : X → A} {a : A}
    (h : HasDifZ f x v a) (c : K) : HasDifZ f x (c • v) (c • a) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul, zero_smul]
    exact dir_zero f x
  have e : Tendsto (fun t => t*c) (puncturedZ 0) (puncturedZ 0) := by
    apply tendsto_inf.mpr
    refine ⟨?_, tendsto_principal.mpr (eventually_ne_puncturedZ.mono fun _ ht => mul_ne_zero ht hc)⟩
    simpa only [zero_mul] using ((LimZ.punctured (x := 0)).mul (.const c)).tendsto
  apply hasDifZ_iff_limZ.mpr
  apply ((h.limZ.comp e).const_smul c).congr
  apply Eventually.of_forall
  intro t
  beta_reduce
  rw [← mul_smul, mul_inv_rev, mul_inv_cancel_left₀ hc, mul_smul]

end

/-! ## Coefficients -/

section
variable [AddCommGroup A] [Module K A] [Prices A] {f g : K → A}

@[simp] theorem coeffZ_zero (f : K → A) : coeffZ f 0 = f 0 := by
  simp [coeffZ]

@[simp] theorem coeffZ_one (f : K → A) : coeffZ f 1 = difZ f 0 1 := by
  rw [coeffZ, iterZ_succ]
  simp

variable [PriceGroup A]

theorem coeffZ_congr (e : f =ᶠ[nhdsZ 0] g) (n : ℕ) : coeffZ f n = coeffZ g n := by
  rw [coeffZ, coeffZ, iterZ_congr e]

end

/-! ## Formal changes of variables

Affine pullbacks preserve lines; this even identifies the fallback values in
`difZ`. No regularity hypothesis.
-/

theorem iterZ_succ' [Add X] [SMul K X] [Sub A] [SMul K A] [Prices A]
    (n : ℕ) (f : X → A) (x : X) (v : Fin (n+1) → X) :
    iterZ (n+1) f x v =
      iterZ n (fun y => difZ f y (v (Fin.last n))) x (fun i => v i.castSucc) := by
  induction n generalizing x with
  | zero =>
    simp only [iterZ_succ, iterZ_zero]
    rfl
  | succ n ih =>
    rw [iterZ_succ]
    simp_rw [ih]
    rw [iterZ_succ (f := fun y => difZ f y _)]
    rfl

section
variable {Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]

theorem iterZ_change {P : X → Y} {n : ℕ} {v : Fin n → X} {w : Fin n → Y}
    (h : ∀ i x (t : K), P (x + t • v i) = P x + t • w i)
    (f : Y → A) (x : X) :
    iterZ n (fun x => f (P x)) x v = iterZ n f (P x) w := by
  induction n generalizing x with
  | zero => rw [iterZ_zero, iterZ_zero]
  | succ n ih =>
    rw [iterZ_succ, iterZ_succ]
    apply difZ_congr_line
    apply Eventually.of_forall
    intro t
    rw [← h]
    exact ih (fun i => h i.succ) _

theorem iterZ_linear (n : ℕ) (f : Y → A) (P : X →ₗ[K] Y) (x : X) (v) :
    iterZ n (fun x => f (P x)) x v = iterZ n f (P x) (fun i => P (v i)) :=
  iterZ_change (fun _ _ _ => by rw [map_add, map_smul]) f x

theorem iterZ_add_const (n : ℕ) (f : X → A) (x c : X) (v) :
    iterZ n (fun x => f (x + c)) x v = iterZ n f (x + c) v :=
  iterZ_change (P := fun x => x + c) (fun _ _ _ => add_right_comm ..) f x

theorem iterZ_line (n : ℕ) (f : X → A) (x v : X) :
    iterZ n (fun t : K => f (x + t • v)) 0 (fun _ => 1) = iterZ n f x (fun _ => v) := by
  rw [iterZ_change (P := fun t : K => x + t • v) (w := fun _ => v), zero_smul, add_zero]
  intro i y t
  rw [smul_eq_mul, mul_one, add_smul, add_assoc]

theorem coeffZ_line (f : X → A) (x v : X) (n : ℕ) :
    coeffZ (fun t : K => f (x + t • v)) n =
      (n.factorial : K)⁻¹ • iterZ n f x (fun _ => v) := by
  rw [coeffZ, iterZ_line]

end

section
variable [Add X] [SMul K X] [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]

@[simp] theorem iterZ_const_zero (n : ℕ) (x : X) (v) :
    iterZ n (fun _ => (0 : A)) x v = 0 := by
  induction n with
  | zero => rw [iterZ_zero]
  | succ n ih => rw [iterZ_succ']; simpa only [difZ_const] using ih (fun i => v i.castSucc)

theorem iterZ_const_succ (n : ℕ) (a : A) (x : X) (v) :
    iterZ (n+1) (fun _ => a) x v = 0 := by
  rw [iterZ_succ']
  simp

@[simp] theorem coeffZ_const_zero (n : ℕ) : coeffZ (fun _ => (0 : A)) n = 0 := by
  simp [coeffZ]

theorem coeffZ_const_succ (a : A) (n : ℕ) : coeffZ (fun _ => a) (n+1) = 0 := by
  simp [coeffZ, iterZ_const_succ]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
