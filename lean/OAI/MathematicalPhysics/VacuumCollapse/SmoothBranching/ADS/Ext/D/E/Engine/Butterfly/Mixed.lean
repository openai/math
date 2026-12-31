module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Extracting squarefree coefficients

How to talk about coefficients affinely polarized at the level of germs,
in particular manipulate them without large extensionality or infinite
series arguments. The coefficients are simply mixed derivatives (in our
zoom field). Under regularity we can view this as Taylor expansion at the
center with repeated-index terms thrown away.

* `mixed S f`: coefficient indexed by a set of knobs `S`.
* `affine a v z`: affine family at `a`, controlled by knobs `z`;
  `v` specifies the direction per knob. Then
  `variation f a v S`: coefficient after pulling back to knob space.
  Equivalently the derivatives of `f` itself.
* No assumption of finite-dimensionality of the original argument
  space, just finitely many knobs.
* Relevance e.g. F D10 and C12: extraction of individual packet
  interactions from the true solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Classical

variable [Zoom]

variable {A B C X σ τ : Type}

/-- Center plus linear change. -/
def affine [AddCommMonoid X] [SMul K X] (a : X) (v : σ → X) (z : σ → K) : X :=
  a + ∑ᶠ i, z i • v i

theorem affine_eq [AddCommMonoid X] [SMul K X] [Fintype σ]
    (a : X) (v : σ → X) (z : σ → K) :
    affine a v z = a + ∑ i, z i • v i := by
  rw [affine, finsum_eq_sum_of_fintype]

/-- The knob basis vector. -/
def unit (i : σ) : σ → K := Pi.single i 1

section
variable [Sub A] [SMul K A] [Prices A] [Add X] [SMul K X]

/-- Polarized coefficient at `a`, with directions indexed by `S`. -/
@[no_expose]
def variation (f : X → A) (a : X) (v : σ → X) (S : Finset σ) : A :=
  iterZ S.card f a (fun i => v (S.equivFin.symm i))

theorem variation_eq (f : X → A) (a : X) (v : σ → X) (S : Finset σ) :
    variation f a v S = iterZ S.card f a (fun i => v (S.equivFin.symm i)) := by
  rw [variation]

/-- The squarefree coefficient `S` of `f` at zero. -/
def mixed (S : Finset σ) (f : (σ → K) → A) : A :=
  variation f 0 unit S

@[simp] theorem variation_empty (f : X → A) (a : X) (v : σ → X) :
    variation f a v ∅ = f a := by
  unfold variation
  exact iterZ_zero ..

@[simp] theorem mixed_empty (f : (σ → K) → A) : mixed ∅ f = f 0 :=
  variation_empty ..

@[simp] theorem variation_singleton (f : X → A) (a : X) (v : σ → X) (i : σ) :
    variation f a v {i} = difZ f a (v i) := by
  rw [variation_eq]
  have h (n : ℕ) (hn : n = 1) (e : Fin n → ↥({i} : Finset σ)) :
      iterZ n f a (fun j => v (e j)) = difZ f a (v i) := by
    subst n
    rw [iterZ_succ, Finset.mem_singleton.mp (e 0).property]
    simp only [iterZ_zero]
  exact h _ (Finset.card_singleton i) _

@[simp] theorem mixed_singleton (f : (σ → K) → A) (i : σ) :
    mixed {i} f = difZ f 0 (unit i) :=
  variation_singleton ..

theorem variation_congr_dir (f : X → A) (a : X) {v w : σ → X} {S : Finset σ}
    (h : ∀ i ∈ S, v i = w i) :
    variation f a v S = variation f a w S := by
  rw [variation_eq, variation_eq]
  exact congrArg (iterZ S.card f a) (funext fun i => h _ (S.equivFin.symm i).2)
end

/-! ## Passing between knobs and directions -/

@[simp] theorem unit_self (i : σ) : unit i i = 1 := by simp [unit]

theorem unit_of_ne {i j : σ} (h : i ≠ j) : unit j i = 0 := by simp [unit, h]

theorem unit_apply [DecidableEq σ] (i j : σ) : unit i j = if j = i then 1 else 0 := by
  split
  · subst j; exact unit_self ..
  · exact unit_of_ne ‹_›

section

variable [AddCommGroup X] [Module K X]

@[simp] theorem affine_zero (a : X) (v : σ → X) :
    affine a v 0 = a := by simp [affine]

variable [Finite σ]

theorem affine_add (a : X) (v : σ → X) (z y : σ → K) :
    affine a v (z + y) = affine (affine a v z) v y := by
  let := Fintype.ofFinite σ
  simp only [affine_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_assoc]

theorem affine_unit (a : X) (v : σ → X) (t : K) (i : σ) :
    affine a v (t • unit i) = a + t • v i := by
  let := Fintype.ofFinite σ
  rw [affine_eq, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [unit_of_ne hji]
  · simp

theorem affine_step (a : X) (v : σ → X) (i : σ) (z : σ → K) (t : K) :
    affine a v (z + t • unit i) = affine a v z + t • v i := by
  rw [affine_add, affine_unit]

end

variable [AddCommGroup A] [Module K A] [Prices A]

section
variable [PriceGroup A] [AddCommGroup X] [Module K X]

theorem variation_affine [Finite σ] (f : X → A) (a : X) (v : σ → X) (z : σ → K)
    (S : Finset σ) :
    variation (fun y => f (affine a v y)) z unit S =
    variation f (affine a v z) v S := by
  rw [variation_eq, variation_eq]
  exact iterZ_change (P := affine a v) (fun _ _ _ => affine_step ..) f _

theorem variation_eq_mixed [Finite σ] (f : X → A) (a : X) (v : σ → X) (S : Finset σ) :
    variation f a v S = mixed S (fun z => f (affine a v z)) := by
  rw [mixed, variation_affine, affine_zero]

theorem variation_diagonal (f : X → A) (a v : X) (S : Finset σ) :
    variation f a (fun _ => v) S =
      (S.card.factorial : K) • coeffZ (fun t : K => f (a + t • v)) S.card := by
  rw [variation_eq, coeffZ_line, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast Nat.factorial_ne_zero _

theorem variation_congr [Prices X] [PriceGroup X] [PriceSMul K X] [PriceFinite X]
    {a} {f g : X → A} (h : f =ᶠ[nhdsZ a] g) (v : σ → X) (S : Finset σ) :
    variation f a v S = variation g a v S := by
  rw [variation_eq, variation_eq, iterZ_congr h]

theorem mixed_congr [Finite σ] {f g : (σ → K) → A} (h : f =ᶠ[nhdsZ 0] g) (S : Finset σ) :
    mixed S f = mixed S g :=
  variation_congr h ..

end

/-! ## Under regularity -/

variable [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

variable [ArcTheory]

section Enumeration

theorem variation_enum {f : B → A} {a} (h : HolAt f a) (v : σ → B)
    {S : Finset σ} {n} (e : Fin n ≃ S) :
    variation f a v S = iterZ n f a (fun i => v (e i)) := by
  have : n = S.card := by simpa using Fintype.card_congr e
  subst n
  rw [variation_eq, ← h.iterZ_perm _ (e.trans S.equivFin)]
  simp

theorem mixed_enum [Finite σ] {f : (σ → K) → A} (h : HolAt f 0)
    {S : Finset σ} {n} (e : Fin n ≃ S) :
    mixed S f = iterZ n f 0 (fun i => unit (e i)) :=
  variation_enum h _ _

/-- Enumeration indifference despite no price structure on the argument space. -/
theorem variation_affine_enum [AddCommGroup X] [Module K X] [Finite σ]
    {f : X → A} {a} {v : σ → X} (h : HolAt (fun z => f (affine a v z)) 0)
    {S : Finset σ} {n} (e : Fin n ≃ S) :
    variation f a v S = iterZ n f a (fun i => v (e i)) := by
  rw [variation_eq_mixed, mixed_enum h e]
  refine (iterZ_change (P := affine a v) (w := fun i => v (e i))
    (fun _ _ _ => affine_step ..) f 0).trans ?_
  rw [affine_zero]

theorem variation_reindex [AddCommGroup X] [Module K X] [Finite σ]
    {f : X → A} {a} {v : σ → X} (h : HolAt (fun z => f (affine a v z)) 0)
    {S : Finset σ} {T : Finset τ} (e : S ≃ T) {w : τ → X}
    (he : ∀ i : S, v i = w (e i)) :
    variation f a v S = variation f a w T := by
  rw [variation_affine_enum h (T.equivFin.symm.trans e.symm), variation_eq]
  simp [he]

end Enumeration

section

variable [DecidableEq σ] {S : Finset σ} {i : σ}

omit [Zoom] [ArcTheory] in
private theorem insert_enum (hi : i ∉ S) :
    ∃ e : Fin (S.card + 1) ≃ ↥(insert i S), (e 0).val = i ∧
      ∀ j, (e j.succ).val = (S.equivFin.symm j).val := by
  let f : Fin (S.card + 1) → ↥(insert i S) := Fin.cons ⟨i, Finset.mem_insert_self _ _⟩
    (fun j => ⟨_, Finset.mem_insert_of_mem (S.equivFin.symm j).2⟩)
  refine ⟨Equiv.ofBijective f ?_, by change (f 0).val = i; simp [f],
    fun j => by change (f j.succ).val = _; simp [f]⟩
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_, by simp [hi]⟩
  rintro ⟨a, ha⟩
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact ⟨0, by simp [f]⟩
  · exact ⟨(S.equivFin ⟨a, ha⟩).succ, by simp [f]⟩

theorem variation_insert {f : B → A} {a} (h : HolAt f a) (v : σ → B) (hi : i ∉ S) :
    variation f a v (insert i S) =
      difZ (fun x => variation f x v S) a (v i) := by
  obtain ⟨e, e0, ej⟩ := insert_enum hi
  rw [variation_enum h v e, iterZ_succ]
  simp only [e0, ej, variation_eq]

theorem variation_insert' {f : B → A} {a} (h : HolAt f a) (v : σ → B) (hi : i ∉ S) :
    variation f a v (insert i S) =
      variation (fun x => difZ f x (v i)) a v S := by
  obtain ⟨e, e0, ej⟩ := insert_enum hi
  have es (j : Fin S.card) : finRotate _ j.castSucc = j.succ := by
    simp [finRotate_apply]
  rw [variation_enum h v ((finRotate _).trans e), iterZ_succ']
  simp only [Equiv.trans_apply, finRotate_last, e0, es, ej, variation_eq]

theorem mixed_insert [Finite σ] {f : (σ → K) → A} (h : HolAt f 0) (hi : i ∉ S) :
    mixed (insert i S) f = mixed S (fun x => difZ f x (unit i)) :=
  variation_insert' h _ hi

end

variable [Finite σ]

section Linearity

variable {f g : (σ → K) → A}

theorem mixed_linear (hf : HolAt f 0) (L : A →ₗ[K] B) (S : Finset σ) :
    mixed S (fun z => L (f z)) = L (mixed S f) := by
  simp only [mixed, variation_eq, hf.iterZ_linear L]

theorem mixed_add (hf : HolAt f 0) (hg : HolAt g 0) (S : Finset σ) :
    mixed S (fun z => f z + g z) = mixed S f + mixed S g := by
  simp only [mixed, variation_eq, hf.iterZ_add hg]

theorem mixed_sub (hf : HolAt f 0) (hg : HolAt g 0) (S : Finset σ) :
    mixed S (fun z => f z - g z) = mixed S f - mixed S g := by
  simp only [mixed, variation_eq, hf.iterZ_sub hg]

theorem mixed_neg (hf : HolAt f 0) (S : Finset σ) :
    mixed S (fun z => -f z) = -mixed S f :=
  mixed_linear hf (-LinearMap.id) _

theorem mixed_smul (hf : HolAt f 0) (c : K) (S : Finset σ) :
    mixed S (fun z => c • f z) = c • mixed S f :=
  mixed_linear hf (c • LinearMap.id) _

theorem mixed_sum {ι : Type*} {s : Finset ι} {f : (σ → K) → ι → A}
    (h : ∀ i ∈ s, HolAt (fun z => f z i) 0) (S : Finset σ) :
    mixed S (fun z => ∑ i ∈ s, f z i) = ∑ i ∈ s, mixed S (fun z => f z i) := by
  simp only [mixed, variation_eq, HolAt.iterZ_sum h]

omit [ArcTheory] [Finite σ] in
@[simp] theorem mixed_zero (S : Finset σ) : mixed S (fun _ => (0 : A)) = 0 := by
  simp [mixed, variation_eq]

theorem mixed_const {S : Finset σ} (h : S.Nonempty) (c : A) :
    mixed S (fun _ => c) = 0 := by
  obtain ⟨s, i, hi, rfl⟩ := Finset.Nonempty.exists_cons_eq h
  rw [Finset.cons_eq_insert, mixed_insert (.const _) hi]
  simp
end Linearity

theorem mixed_bilinear [DecidableEq σ] {f : (σ → K) → A} {g : (σ → K) → B}
    (hf : HolAt f 0) (hg : HolAt g 0) (L : A →ₗ[K] B →ₗ[K] C) (S : Finset σ) :
    mixed S (fun z => L (f z) (g z)) = ∑ T ∈ S.powerset, L (mixed T f) (mixed (S \ T) g) := by
  induction S using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert i s hi ih =>
    have cf := hf.holAt_difZ_const (unit i)
    have cg := hg.holAt_difZ_const (unit i)
    have he : (fun x => difZ (fun z => L (f z) (g z)) x (unit i)) =ᶠ[nhdsZ 0]
        fun x => L (difZ f x (unit i)) (g x) + L (f x) (difZ g x (unit i)) := by
      filter_upwards [hf.eventually, hg.eventually] with x hx hy
      exact hx.difZ_bilinear hy L _
    rw [mixed_insert (hf.bilinear hg L) hi, mixed_congr he,
      mixed_add (cf.bilinear hg L) (hf.bilinear cg L), ih cf hg, ih hf cg,
      Finset.sum_powerset_insert hi, add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht => ?_)
      (Finset.sum_congr rfl fun t ht => ?_)
    all_goals
      have ht : i ∉ t := fun h => hi (Finset.mem_powerset.mp ht h)
    · rw [Finset.insert_sdiff_of_notMem s ht, mixed_insert hg (by simp [hi])]
    · have h : insert i s \ insert i t = s \ t := by grind
      rw [h, mixed_insert hf ht]

theorem mixed_mul [DecidableEq σ] {f g : (σ → K) → KC}
    (hf : HolAt f 0) (hg : HolAt g 0) (S : Finset σ) :
    mixed S (fun z => f z * g z) = ∑ T ∈ S.powerset, mixed T f * mixed (S \ T) g :=
  mixed_bilinear hf hg (LinearMap.mul K KC) _

/-! ## Estimates and recentering -/

omit [ArcTheory] [Finite σ] in
theorem price_unit (i : σ) : Price 0 (unit i) := by
  intro j
  rw [unit_apply]
  split
  · exact .one
  · exact .zero

theorem price_mixed {f : (σ → K) → A} {p r : ℝ}
    (hf : Hol f (disc r 0)) (hp : ∀ z ∈ disc r 0, Price p (f z)) (S : Finset σ) :
    Price (p - S.card * r) (mixed S f) := by
  rw [mixed, variation_eq, show p - S.card * r = p + S.card * (0 - r) by ring]
  exact hf.price_iterZ_disc' hp mem_disc_self _ (fun _ => price_unit _)

section Recenter
variable [AddCommGroup X] [Module K X] {a : X} {v : σ → X} {f : X → A}

theorem hol_variation {U : Set (σ → K)}
    (hf : Hol (fun z => f (affine a v z)) U)
    (hw : WideZ U) (S : Finset σ) :
    Hol (fun z => variation f (affine a v z) v S) U := by
  simp_rw [← variation_affine, variation_eq]
  exact hf.hol_iterZ_const hw ..

theorem hasDifZ_variation [DecidableEq σ] {z : σ → K}
    (hf : HolAt (fun y => f (affine a v y)) z)
    {S : Finset σ} {i : σ} (hi : i ∉ S) :
    HasDifZ (fun y => variation f (affine a v y) v S) z (unit i)
      (variation f (affine a v z) v (insert i S)) := by
  simp_rw [← variation_affine, variation_insert hf unit hi, variation_eq]
  exact (hf.holAt_iterZ_const ..).hasDifZ _

/-- Taking variations again in remaining knobs after recentering. -/
theorem mixed_variation [DecidableEq σ] (hf : HolAt (fun y => f (affine a v y)) 0)
    {S T : Finset σ} (h : Disjoint S T) :
    mixed S (fun z => variation f (affine a v z) v T) =
      variation f a v (S ∪ T) := by
  induction S using Finset.induction_on generalizing T with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hi', hd⟩ := Finset.disjoint_insert_left.mp h
    have hh : HolAt (fun z => variation f (affine a v z) v T) 0 := by
      obtain ⟨r, hr⟩ := hf
      exact ⟨_, hol_variation hr (.disc ..) T⟩
    rw [mixed_insert hh hi]
    have h' : Disjoint s (insert i T) := Finset.disjoint_insert_right.mpr ⟨hi, hd⟩
    rw [Finset.insert_union, ← Finset.union_insert, ← ih h']
    exact mixed_congr (hf.eventually.mono fun _ hz => (hasDifZ_variation hz hi').difZ) _

end Recenter

/-! ## Commuting with differentiation -/

omit [Prices B] [Arcs B] [Cart B] [ArcTheory] [Finite σ] in
theorem mixed_slice (f : (σ → K) × B → A) (S : Finset σ) (x : B) :
    mixed S (fun z => f (z, x)) = variation f (0, x) (fun i => (unit i, 0)) S := by
  rw [mixed, variation_eq, variation_eq]
  apply iterZ_change (P := fun z => (z, x))
  intros
  simp

/-- The mixed derivatives vary holomorphically in a spectator variable. -/
theorem holAt_mixed {f : (σ → K) × B → A} {x : B} (hf : HolAt f (0, x)) (S : Finset σ) :
    HolAt (fun y => mixed S (fun z => f (z, y))) x := by
  simp_rw [mixed_slice, variation_eq]
  exact (hf.holAt_iterZ_const ..).comp ((HolAt.const _).pair .id)

omit [Finite σ] in
theorem variation_difZ {f : B → A} {x} (hf : HolAt f x) (v : σ → B)
    (w : B) (S : Finset σ) :
    variation (fun y => difZ f y w) x v S = difZ (fun y => variation f y v S) x w := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih =>
    rw [variation_insert (hf.holAt_difZ_const w) v hi,
      difZ_congr (hf.eventually.mono fun _ hy => ih hy)]
    symm
    rw [difZ_congr (hf.eventually.mono fun _ hy => variation_insert hy v hi)]
    simp_rw [variation_eq]
    exact (hf.holAt_iterZ_const ..).difZ_comm ..

/-- Spectator differentiation commutes with taking the coefficient. -/
theorem mixed_difZ {f : (σ → K) × B → A} {x} (hf : HolAt f (0, x))
    (w : B) (S : Finset σ) :
    mixed S (fun z => difZ (fun y => f (z, y)) x w) =
      difZ (fun y => mixed S (fun z => f (z, y))) x w := by
  have eq : (fun z => difZ (fun y => f (z, y)) x w) =
      (fun z => difZ f (z, x) (0, w)) := by
    funext z
    apply difZ_congr_line
    exact Filter.Eventually.of_forall (by simp)
  rw [eq, mixed_slice (fun u => difZ f u (0, w)), variation_difZ hf]
  simp_rw [mixed_slice]
  apply difZ_congr_line
  exact Filter.Eventually.of_forall (by simp)

/-! ## Faces -/

omit [ArcTheory] [Finite σ] in
/-- The mixed coefficient only sees its own face. -/
theorem mixed_project (f : (σ → K) → A) (S : Finset σ)
    (P : (σ → K) →ₗ[K] (σ → K)) (h : ∀ i ∈ S, P (unit i) = unit i) :
    mixed S f = mixed S (fun z => f (P z)) := by
  calc mixed S f
    _ = variation f 0 (fun i => P (unit i)) S :=
      variation_congr_dir f 0 (fun i hi => (h i hi).symm)
    _ = _ := by rw [mixed, variation_eq, variation_eq, iterZ_linear, map_zero]

/-- Exact divisibility after vanishing on the faces. -/
theorem mixed_factor {p : ℝ} {f : (σ → K) → A} {S : Finset σ}
    (hf : Hol f (disc 0 0)) (hp : ∀ z, High 0 z → Price p (f z))
    (hv : ∀ z, High 0 z → ∀ i ∈ S, z i = 0 → f z = 0) :
    ∃ g : (σ → K) → A,
      Hol g (disc 0 0) ∧ (∀ z, High 0 z → Price p (g z)) ∧
      g 0 = mixed S f ∧
      ∀ z, High 0 z → f z = (∏ i ∈ S, z i) • g z := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, hp, by simp, by simp⟩
  | @insert i s hi ih =>
    let P : (σ → K) →ₗ[K] (σ → K) := LinearMap.id - LinearMap.smulRight (LinearMap.proj i) (unit i)
    have Pe (z) : P z = z - z i • unit i := rfl
    have Pi (z) : P z i = 0 := by simp [Pe]
    have PH {z} (hz : High 0 z) : High 0 (P z) :=
      hz.sub (by simpa using (hz.apply i).smul_price (price_unit i))
    have lh {z} (hz : High 0 z) {t} (ht : t ∈ delta) :
        High 0 (P z + t • unit i) :=
      (PH hz).add (by simpa using High.smul_price ht (price_unit i))
    let d (z : σ → K) := slopeZ f (P z) (unit i) (z i)
    have dh : Hol d (disc 0 0) := by
      intro u hu hu'
      refine hf.hol_slopeZ ((hu.linear P).pair ((Arc.const _).pair (hu.apply i))) ?_
      intro t ht
      have hz : High 0 (u t) := by simpa [disc] using hu' ht
      exact ⟨by simpa [disc] using PH hz, price_unit i, hz.apply i⟩
    have dp (z) (hz : High 0 z) : Price p (d z) := by
      dsimp only [d]
      rw [slopeZ_eq_shiftZ]
      exact (hf (.line ..) (fun _ ht => by simpa [disc] using lh hz ht)).price_shift
        (fun _ ht => hp _ (lh hz ht)) _ (hz.apply i)
    have dv (z) (hz : High 0 z) (j) (hj : j ∈ s) (e : z j = 0) : d z = 0 := by
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      have he (t) (ht : t ∈ delta) : f (P z + t • unit i) = 0 :=
        hv _ (lh hz ht) _ (Finset.mem_insert_of_mem hj) (by simp [Pe, unit_of_ne hji, e])
      have h0 := he _ zero_mem_delta
      simp only [zero_smul, add_zero] at h0
      by_cases hzi : z i = 0
      · dsimp only [d]
        rw [hzi, slopeZ_zero]
        calc
          _ = difZ (fun _ : σ → K => (0 : A)) (P z) (unit i) :=
            difZ_congr_line (by
              filter_upwards [disc_mem_nhdsZ 0] with t ht
              exact he _ (by simpa [disc, delta] using ht))
          _ = 0 := by simp
      · dsimp only [d]
        rw [slopeZ_of_ne _ _ _ hzi, he _ (hz.apply i), h0, sub_zero, smul_zero]
    obtain ⟨g, gh, gp, ge, gv⟩ := ih dh dp dv
    refine ⟨g, gh, gp, ?_, ?_⟩
    · have hP (j) (hj : j ∈ s) : P (unit j) = unit j := by
        simp [Pe, unit_of_ne (ne_of_mem_of_not_mem hj hi).symm]
      rw [ge, mixed_insert ⟨_, hf⟩ hi,
        mixed_project d s P hP, mixed_project (fun z => difZ f z (unit i)) s P hP]
      congr 1
      funext z
      dsimp only [d]
      rw [Pi, slopeZ_zero, Pe (P z), Pi, zero_smul, sub_zero]
    · intro z hz
      rw [Finset.prod_insert hi, mul_smul, ← gv z hz]
      dsimp only [d]
      rw [smul_slopeZ,
        hv _ (PH hz) _ (Finset.mem_insert_self ..) (Pi z), Pe, sub_add_cancel, sub_zero]

/-- One extra order beyond the cost from every face. -/
theorem faces {p q : ℝ} {f : (σ → K) → A} {S : Finset σ}
    (hf : Hol f (disc 0 0)) (hp : ∀ z, High 0 z → Price p (f z))
    (hv : ∀ z, High 0 z → ∀ i ∈ S, z i = 0 → f z = 0)
    {z : σ → K} {r : σ → ℝ} (hq : 0 < q) (hz : Price q z)
    (hr : ∀ i ∈ S, Price (r i) (z i)) :
    Price (p + q + ∑ i ∈ S, r i) (f z - (∏ i ∈ S, z i) • mixed S f) := by
  obtain ⟨g, gh, gp, ge, gv⟩ := mixed_factor hf hp hv
  rw [← ge, gv z (hz.high hq), ← smul_sub, add_comm]
  refine (Price.prod hr).smul ?_
  have h (y) (hy : y ∈ disc 0 (0 : σ → K)) := gp y (by simpa [disc] using hy)
  have hy : z ∈ disc 0 (0 : σ → K) := by simpa [disc] using hz.high hq
  simpa using gh.price_sub_disc (q := q) h hy mem_disc_self (by simpa)

/-! ## Reproduction

A simple universal stencil trick. To any prescribed accuracy,
one finite linear combination of evaluations captures the coefficient.
It works uniformly over all target Cartesian spaces. Thus closed linear
relations, even coupling many components, propagate through extraction.
-/

set_option genSizeOf false in
set_option genInjectivity false in
/-- A finite stencil in knob space. -/
structure Stencil (σ : Type) where
  idx : Type
  [fin : Fintype idx]
  z : idx → σ → K
  c : idx → K

attribute [instance] Stencil.fin

def Stencil.eval {R : Type} [AddCommMonoid R] [SMul K R]
    (d : Stencil σ) (f : (σ → K) → R) : R :=
  ∑ j, d.c j • f (d.z j)

/-- A step: evaluate on a difference quotient. -/
private def step (d : Stencil σ) (i : σ) (q : ℝ) : Stencil σ where
  idx := d.idx ⊕ d.idx
  z := Sum.elim (fun j => d.z j + mon q • unit i) d.z
  c := Sum.elim (fun j => d.c j * mon (-q)) (fun j => -(d.c j * mon (-q)))

omit [Prices A] [Arcs A] [Cart A] [ArcTheory] [Finite σ] in
private theorem eval_step (d : Stencil σ) (i : σ) (q : ℝ) (f : (σ → K) → A) :
    (step d i q).eval f = d.eval (fun z => mon (-q) • (f (z + mon q • unit i) - f z)) := by
  dsimp only [Stencil.eval, step]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp [smul_smul, sub_eq_add_neg]

theorem reproduce (r p e : ℝ) (S : Finset σ) :
    ∃ d : Stencil σ, (∀ j, d.z j ∈ disc r 0) ∧
      ∀ {R : Type} [AddCommGroup R] [Module K R] [Prices R] [Arcs R] [Cart R]
        (f : (σ → K) → R), Hol f (disc r 0) → (∀ z ∈ disc r 0, Price p (f z)) →
        Price e (d.eval f - mixed S f) := by
  induction S using Finset.induction_on generalizing p with
  | empty =>
    refine ⟨⟨Unit, fun _ => 0, fun _ => 1⟩, fun _ => mem_disc_self, ?_⟩
    intro R _ _ _ _ _ f _ _
    dsimp only [Stencil.eval]
    rw [Fintype.sum_unique, mixed_empty, one_smul, sub_self]
    exact .zero
  | @insert i s hi ih =>
    obtain ⟨d, hd, ih⟩ := ih (p + 0 - r)
    obtain ⟨b, hb⟩ := exists_price d.c
    obtain ⟨q, hq, hqe⟩ : ∃ q : ℝ, r < q ∧ e ≤ b + (-q + (p + 2 * (q - r))) := by
      obtain ⟨q, hq⟩ := exists_gt (max r (e - b - p + 2 * r))
      exact ⟨q, (max_lt_iff.mp hq).1, by linarith only [(max_lt_iff.mp hq).2]⟩
    have pm : Price q (mon q • unit i) := by simpa using (Price.mon q).smul (price_unit i)
    have dy (j) : d.z j + mon q • unit i ∈ disc r (d.z j) := by
      simpa [disc] using pm.high hq
    refine ⟨step d i q, ?_, ?_⟩
    · rintro (j | j)
      · exact disc_subset (hd j) (dy j)
      · exact hd j
    intro R _ _ _ _ _ f hf hp
    rw [eval_step, mixed_insert ⟨_, hf⟩ hi]
    apply Price.sub_trans _ (ih _ (hf.hol_difZ_const (.disc ..) (unit i))
      (fun _ hz => hf.price_difZ_disc hp hz (price_unit i)))
    rw [Stencil.eval, Stencil.eval, ← Finset.sum_sub_distrib]
    refine Price.sum fun j _ => ?_
    rw [← smul_sub]
    refine ((hb.apply j).smul ?_).mono hqe
    have hz := hd j
    have hp' := (hf.center hz).price_sub_difZ_disc
      (fun _ hx => hp _ (disc_subset hz hx)) (dy j) (q := q) (by simpa)
    have hh : HolAt f (d.z j) := ⟨_, hf.center hz⟩
    rw [add_sub_cancel_left, hh.difZ_dir_smul] at hp'
    simpa only [smul_sub, smul_smul, ← mon_add, neg_add_cancel, mon_zero,
      one_smul] using (Price.mon (-q)).smul hp'

/-! ## Affine special cases -/

/-- Coefficients of an affine family (arbitrary data in a type with zero). -/
def slot [Zero X] (a : X) (v : σ → X) (S : Finset σ) : X :=
  if h : S.Nonempty then
    if S.card = 1 then v h.choose else 0
  else a

section
variable [Zero X]

omit [Zoom] [ArcTheory] [Finite σ]

@[simp] theorem slot_empty (a : X) (v : σ → X) : slot a v ∅ = a := by simp [slot]

@[simp] theorem slot_singleton (a : X) (v : σ → X) (i : σ) : slot a v {i} = v i := by
  have h := Finset.singleton_nonempty i
  simp [slot, h, Finset.mem_singleton.mp h.choose_spec]

theorem slot_large (a : X) (v : σ → X) {S : Finset σ} (h : 1 < S.card) :
    slot a v S = 0 := by
  simp [slot, Finset.card_pos.mp (Nat.zero_lt_of_lt h), h.ne']

theorem slot_map {Y : Type} [Zero Y] (a : X) (v : σ → X) (S : Finset σ)
    {f : X → Y} (hf : f 0 = 0) :
    f (slot a v S) = slot (f a) (fun i => f (v i)) S := by
  unfold slot
  split
  · split
    · rfl
    · exact hf
  · rfl

end

theorem mixed_affine (a : A) (v : σ → A) (S : Finset σ) :
    mixed S (affine a v) = slot a v S := by
  rw [← variation_eq_mixed (fun x => x)]
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨s, i, hi, rfl⟩ := Finset.Nonempty.exists_cons_eq h
  rw [Finset.cons_eq_insert, variation_insert' .id v hi]
  simp_rw [difZ_id]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hc : 1 < (insert i s).card := by
      rw [Finset.card_insert_of_notMem hi]
      exact Nat.succ_lt_succ (Finset.card_pos.mpr hs)
    rw [slot_large a v hc, variation_eq_mixed, mixed_const hs]

omit [ArcTheory] in
theorem hol_affine (a : A) (v : σ → A) (U) :
    Hol (affine a v) U := by
  let := Fintype.ofFinite σ
  rw [funext (affine_eq a v)]
  intro g hg _
  exact .add (.const _) (.sum fun i _ => .smul (hg.apply i) (.const _))

/-- Real-knob rescaling, one factor per slot. -/
theorem variation_rescale [AddCommGroup X] [Module K X]
    {f : X → A} {a : X} {v : σ → X} (h : HolAt (fun z => f (affine a v z)) 0)
    (c : σ → K) (S : Finset σ) :
    variation f a (fun i => c i • v i) S = (∏ i ∈ S, c i) • variation f a v S := by
  let e := S.equivFin.symm
  have h₁ (i : σ) (z : σ → K) (t : K) :
      affine a v (z + t • c i • unit i) = affine a v z + t • c i • v i := by
    rw [smul_smul, smul_smul, affine_step]
  have h₂ : variation (fun z => f (affine a v z)) 0 (fun i => c i • unit i) S =
      variation f a (fun i => c i • v i) S := by
    rw [variation_eq, variation_eq,
      iterZ_change (w := fun i => c (e i) • v (e i)) (fun _ => h₁ _), affine_zero]
  rw [← h₂, variation_eq_mixed f a v, mixed, variation_eq, variation_eq,
    h.iterZ_dir_smul (fun i => c (e i)), e.prod_comp (fun i => c i), Finset.prod_coe_sort]

omit [ArcTheory] in
theorem affine_map {Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (L : X →ₗ[K] Y) (a : X) (v : σ → X) (z : σ → K) :
    L (affine a v z) = affine (L a) (fun i => L (v i)) z := by
  let := Fintype.ofFinite σ
  simp [affine_eq]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly
