module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Higher directional derivatives and liftable families on discs

Additional API for the analytic arc calculus (`ArcTheory`).

* The iterated derivatives `iterZ` are multilinear, symmetric,
  analytic, give Taylor expansions, obey directional price estimates.
* Automatic lifting in discs, with a parameter principle
  (`liftsOn_disc_prod`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open scoped FastAdd
open Filter Set

variable [Zoom] [ArcTheory]
variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {f : A → B} {x : A} {S : Set A} {n : ℕ} {p q r : ℝ}

/-! ## Multilinearity and symmetry -/

theorem Hol.hol_iterZ_const (h : Hol f S) (hw : WideZ S) (n : ℕ) (v : Fin n → A) :
    Hol (fun x => iterZ n f x v) S := by
  induction n with
  | zero => simpa only [iterZ_zero] using h
  | succ n ih =>
    simp only [iterZ_succ]
    exact (ih _).hol_difZ_const hw _

theorem HolAt.holAt_iterZ_const (h : HolAt f x) (n : ℕ) (v : Fin n → A) :
    HolAt (fun y => iterZ n f y v) x :=
  let ⟨_, h⟩ := h
  ⟨_, h.hol_iterZ_const (.disc ..) n v⟩

/-- Any slot can be differentiated last. -/
theorem HolAt.iterZ_succAbove (h : HolAt f x) (v : Fin (n+1) → A) (i : Fin (n+1)) :
    iterZ (n+1) f x v = difZ (fun y => iterZ n f y (fun j => v (i.succAbove j))) x (v i) := by
  induction n generalizing x with
  | zero =>
    rw [show i = 0 by omega, Fin.succAbove_zero]
    exact iterZ_succ ..
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.succAbove_zero]
      exact iterZ_succ ..
    · rw [iterZ_succ]
      simp only [iterZ_succ, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
      rw [(h.holAt_iterZ_const n _).difZ_comm (v j.succ)]
      refine difZ_congr ?_ _
      filter_upwards [h.eventually] with y hy
      rw [← ih hy (fun i => v i.succ) j, iterZ_succ]

theorem HolAt.iterZ_injective (h : HolAt f x) (v : Fin n → A)
    {σ : Fin n → Fin n} (hσ : Function.Injective σ) :
    iterZ n f x (fun i => v (σ i)) = iterZ n f x v := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    choose τ hτ using fun i : Fin n => Fin.exists_succAbove_eq (hσ.ne i.succ_ne_zero)
    have inj : Function.Injective τ := fun _ _ e =>
      Fin.succ_injective _ (hσ (by rw [← hτ, ← hτ, e]))
    rw [iterZ_succ, h.iterZ_succAbove v (σ 0)]
    refine difZ_congr ?_ _
    filter_upwards [h.eventually] with y hy
    rw [← ih hy (fun i => v ((σ 0).succAbove i)) inj]
    simp only [hτ]

theorem HolAt.iterZ_perm (h : HolAt f x) (v : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    iterZ n f x (fun i => v (σ i)) = iterZ n f x v :=
  h.iterZ_injective v σ.injective

open Function

theorem HolAt.iterZ_update [DecidableEq (Fin (n+1))] (h : HolAt f x)
    (v : Fin (n+1) → A) (i : Fin (n+1)) (a : A) :
    iterZ (n+1) f x (update v i a) =
      difZ (fun y => iterZ n f y (fun j => v (i.succAbove j))) x a := by
  rw [h.iterZ_succAbove _ i, update_self]
  simp only [update_of_ne (Fin.succAbove_ne _ _)]

/-- Bundle the higher derivative as a multilinear map. -/
@[expose] def HolAt.iterZMultilinear (h : HolAt f x) (n : ℕ) :
    MultilinearMap K (fun _ : Fin n => A) B where
  toFun := iterZ n f x
  map_update_add' := by
    cases n with
    | zero => intro _ _ i; exact Fin.elim0 i
    | succ n =>
      intro _ v i a b
      rw [h.iterZ_update, h.iterZ_update, h.iterZ_update]
      exact (h.holAt_iterZ_const ..).difZ_dir_add ..
  map_update_smul' := by
    cases n with
    | zero => intro _ _ i; exact Fin.elim0 i
    | succ n =>
      intro _ v i c a
      rw [h.iterZ_update, h.iterZ_update]
      exact (h.holAt_iterZ_const ..).difZ_dir_smul ..

theorem HolAt.iterZMultilinear_apply (h : HolAt f x) (v : Fin n → A) :
    h.iterZMultilinear n v = iterZ n f x v :=
  rfl

theorem HolAt.iterZ_dir_smul (h : HolAt f x) (c : Fin n → K) (v : Fin n → A) :
    iterZ n f x (fun i => c i • v i) = (∏ i, c i) • iterZ n f x v :=
  (h.iterZMultilinear n).map_smul_univ ..

theorem HolAt.iterZ_dir_const_smul (h : HolAt f x) (c : K) (v : Fin n → A) :
    iterZ n f x (fun i => c • v i) = c^n • iterZ n f x v := by
  simpa using h.iterZ_dir_smul (fun _ => c) v

/-! ## Multilinear operations -/

section
omit [ArcTheory]

theorem Arc.prod_finset {C : Type} [CommRing C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [IsScalarTower K C C] [SMulCommClass K C C]
    {ι : Type*} {s : Finset ι} {g : K → ι → C}
    (h : ∀ i ∈ s, Arc (fun t => g t i)) : Arc (fun t => ∏ i ∈ s, g t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Arc.const _
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact Arc.mul (h _ (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

variable {ι : Type} [Finite ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Prices (E i)]
    [∀ i, Arcs (E i)] [∀ i, Cart (E i)]

omit [Finite ι] [Cart B] [Arcs B] [Prices B] in
theorem multilinear_coord [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Cart.Index (E i))]
    (L : MultilinearMap K E B) (v : ∀ i, E i) :
    L v = ∑ j : ∀ i, Cart.Index (E i),
      (∏ i, Cart.coord (v i) (j i)) • L (fun i => Cart.unit (j i)) := by
  simp_rw [← L.map_smul_univ, ← L.map_sum (fun i j => Cart.coord (v i) j • Cart.unit j), Cart.sum_coord]

theorem Arc.multilinear {v : K → ∀ i, E i} (h : Arc v) (L : MultilinearMap K E B) :
    Arc (fun t => L (v t)) := by
  classical
  let := Fintype.ofFinite ι
  let := fun i => Fintype.ofFinite (Cart.Index (E i))
  simp_rw [multilinear_coord L (v _)]
  refine .sum fun j _ => .smul (.prod_finset fun i _ => ?_) (.const _)
  exact ((h.apply i).linear Cart.coord.toLinearMap).apply (j i)

theorem Hol.multilinear {X : Type} [Arcs X] {T : Set X} {v : X → ∀ i, E i}
    (h : Hol v T) (L : MultilinearMap K E B) : Hol (fun x => L (v x)) T :=
  fun _ hg d => (h hg d).multilinear L

end

theorem HolAt.iterZ_coord [Fintype (Cart.Index A)] (h : HolAt f x) (v : Fin n → A) :
    iterZ n f x v = ∑ j : Fin n → Cart.Index A,
      (∏ i, Cart.coord (v i) (j i)) • iterZ n f x (fun i => Cart.unit (j i)) :=
  multilinear_coord (h.iterZMultilinear n) v

theorem Hol.hol_iterZ (h : Hol f S) (hw : WideZ S) (n : ℕ) :
    Hol (fun z : A × (Fin n → A) => iterZ n f z.1 z.2) (S ×ˢ univ) := by
  apply hol_prod
  · intro x hx
    exact Hol.id.multilinear ((h.atZ (hw.near hx)).iterZMultilinear n)
  · exact fun _ _ => h.hol_iterZ_const hw ..

theorem HolAt.holAt_iterZ (h : HolAt f x) (n : ℕ) (v : Fin n → A) :
    HolAt (fun z : A × (Fin n → A) => iterZ n f z.1 z.2) (x,v) :=
  let ⟨_, h⟩ := h
  (h.hol_iterZ (.disc ..) n).atZ ((NearZ.disc ..).prod .univ)

/-! ## Arithmetic -/

section
variable {C : Type}
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

-- Linear operations commute.

theorem HolAt.iterZ_linear (h : HolAt f x) (L : B →ₗ[K] C)
    (n : ℕ) (v : Fin n → A) :
    iterZ n (fun x => L (f x)) x v = L (iterZ n f x v) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterZ_succ, iterZ_succ, ← (h.holAt_iterZ_const ..).difZ_linear]
    exact difZ_congr (h.eventually.mono fun _ hy => ih hy _) _

theorem HolAt.iterZ_fst {f : A → B × C} (h : HolAt f x)
    (n : ℕ) (v : Fin n → A) :
    iterZ n (fun x => (f x).1) x v = (iterZ n f x v).1 :=
  h.iterZ_linear (LinearMap.fst ..) n v

theorem HolAt.iterZ_snd {f : A → B × C} (h : HolAt f x)
    (n : ℕ) (v : Fin n → A) :
    iterZ n (fun x => (f x).2) x v = (iterZ n f x v).2 :=
  h.iterZ_linear (LinearMap.snd ..) n v

theorem HolAt.iterZ_pair {g : A → C} (hf : HolAt f x) (hg : HolAt g x)
    (n : ℕ) (v : Fin n → A) :
    iterZ n (fun x => (f x, g x)) x v = (iterZ n f x v, iterZ n g x v) :=
  Prod.ext ((hf.pair hg).iterZ_fst n v).symm ((hf.pair hg).iterZ_snd n v).symm

variable {g : A → B}

theorem HolAt.iterZ_neg (h : HolAt f x)
    (n : ℕ) (v : Fin n → A) :
    iterZ n (fun x => -f x) x v = -iterZ n f x v :=
  h.iterZ_linear (-LinearMap.id) n v

theorem HolAt.iterZ_add (hf : HolAt f x) (hg : HolAt g x)
    (n : ℕ) (v : Fin n → A) :
    iterZ n (fun x => f x + g x) x v = iterZ n f x v + iterZ n g x v := by
  have e := (hf.pair hg).iterZ_linear (LinearMap.fst K B B + LinearMap.snd ..) n v
  rw [hf.iterZ_pair hg] at e
  exact e

theorem HolAt.iterZ_sub (hf : HolAt f x) (hg : HolAt g x)
    (n : ℕ) (v : Fin n → A) :
    iterZ n (fun x => f x - g x) x v = iterZ n f x v - iterZ n g x v := by
  have e := (hf.pair hg).iterZ_linear (LinearMap.fst K B B - LinearMap.snd ..) n v
  rw [hf.iterZ_pair hg] at e
  exact e

theorem HolAt.iterZ_const_smul (h : HolAt f x) (c : K)
    (n : ℕ) (v : Fin n → A) :
    iterZ n (fun x => c • f x) x v = c • iterZ n f x v :=
  h.iterZ_linear (c • LinearMap.id) n v

theorem HolAt.iterZ_sum {ι : Type*} {s : Finset ι} {f : A → ι → B}
    (h : ∀ i ∈ s, HolAt (fun x => f x i) x) (n : ℕ) (v : Fin n → A) :
    iterZ n (fun x => ∑ i ∈ s, f x i) x v =
      ∑ i ∈ s, iterZ n (fun x => f x i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' := fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [(h _ (Finset.mem_insert_self ..)).iterZ_add (HolAt.sum h'), ih h']

theorem HolAt.iterZ_apply {ι : Type} [Finite ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Prices (E i)]
    [∀ i, Arcs (E i)] [∀ i, Cart (E i)]
    {f : A → ∀ i, E i} (h : HolAt f x) (i : ι)
    (n : ℕ) (v : Fin n → A) :
    iterZ n (fun x => f x i) x v = iterZ n f x v i :=
  h.iterZ_linear (LinearMap.proj i) n v

end

/-! ## Price estimates -/

theorem Hol.price_iterZ_scaled (h : Hol f S) (hw : WideZ S) (hp : ∀ y ∈ S, Price p (f y))
    (n : ℕ) {v : Fin n → A} {q : Fin n → ℝ}
    (hv : ∀ i y, y ∈ S → ∀ t ∈ delta, y + t • mon (-q i) • v i ∈ S) :
    ∀ y ∈ S, Price (p + ∑ i, q i) (iterZ n f y v) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    intro y hy
    rw [iterZ_succ, Fin.sum_univ_succ, add_comm (q 0), ← add_assoc]
    exact (h.hol_iterZ_const hw ..).price_difZ_scaled (ih fun i => hv i.succ) (hv 0 y hy)

omit [ArcTheory] in
theorem mapsTo_scaled_disc {v : A} (hv : Price q v) (r : ℝ) (x : A) :
    Set.MapsTo (fun t => x + t • mon (-(q-r)) • v) delta (disc r x) := by
  rw [neg_sub]
  have h := (Price.mon (r-q)).smul hv
  rw [sub_add_cancel] at h
  exact mapsTo_line_disc x h

theorem Hol.price_iterZ_disc (h : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) {y} (hy : y ∈ disc r x)
    (n : ℕ) {v : Fin n → A} {q : Fin n → ℝ} (hv : ∀ i, Price (q i) (v i)) :
    Price (p + ∑ i, (q i - r)) (iterZ n f y v) :=
  h.price_iterZ_scaled (.disc ..) hp n
    (fun i z hz _ ht => disc_subset hz (mapsTo_scaled_disc (hv i) r z ht)) y hy

theorem Hol.price_iterZ_disc' (h : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) {y} (hy : y ∈ disc r x)
    (n : ℕ) {v : Fin n → A} (hv : Price q v) :
    Price (p + n*(q-r)) (iterZ n f y v) := by
  simpa [mul_sub] using h.price_iterZ_disc hp hy n (fun i => hv.apply i)

/-! ## Taylor expansion -/

theorem HolAt.coeffZ_line_scaled (h : HolAt f x) (v : A) (q : ℝ) (n : ℕ) :
    mon q ^ n • coeffZ (fun t : K => f (x + t • mon (-q) • v)) n =
      (n.factorial : K)⁻¹ • iterZ n f x (fun _ => v) := by
  rw [coeffZ_line, smul_comm, ← h.iterZ_dir_const_smul, mon_neg,
    smul_inv_smul₀ (mon_pos q).ne']

theorem Hol.price_taylor_scaled (h : Hol f S) (hx : NearZ x S)
    (hp : ∀ y ∈ S, Price p (f y))
    {z} (hd : ∀ t ∈ delta, x + t • mon (-q) • (z-x) ∈ S) (hq : 0 < q)
    (n : ℕ) :
    Price (p + n*q) (f z - ∑ i ∈ Finset.range n,
      (i.factorial : K)⁻¹ • iterZ i f x (fun _ => z-x)) := by
  have e := (h (.line _ _) (fun _ ht => hd _ ht)).price_sub_sum_range
    (fun _ ht => hp _ (hd _ ht)) hq (.mon q) n
  simp_rw [(h.atZ hx).coeffZ_line_scaled] at e
  rwa [mon_neg, smul_inv_smul₀ (mon_pos q).ne', add_sub_cancel] at e

theorem Hol.convs_taylor_scaled (h : Hol f S) (hx : NearZ x S)
    {z} (hd : ∀ t ∈ delta, x + t • mon (-q) • (z-x) ∈ S) (hq : 0 < q) :
    Convs (fun n => ∑ i ∈ Finset.range n,
      (i.factorial : K)⁻¹ • iterZ i f x (fun _ => z-x)) (f z) := by
  have e := (h (.line _ _) (fun _ ht => hd _ ht)).convs_sum_range ((Price.mon q).high hq)
  simp_rw [(h.atZ hx).coeffZ_line_scaled] at e
  rwa [mon_neg, smul_inv_smul₀ (mon_pos q).ne', add_sub_cancel] at e

theorem Hol.convs_taylor_disc (h : Hol f (disc r x)) {z} (hz : z ∈ disc r x) :
    Convs (fun n => ∑ i ∈ Finset.range n,
      (i.factorial : K)⁻¹ • iterZ i f x (fun _ => z-x)) (f z) := by
  obtain ⟨q, hq, hd⟩ := mem_disc.mp hz
  exact h.convs_taylor_scaled (.disc ..) (fun _ ht => mapsTo_scaled_disc hd _ _ ht)
    (sub_pos.mpr hq)

theorem Hol.price_taylor_disc (h : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) {z}
    (hz : z ∈ disc r x) (hd : Price q (z-x)) (n : ℕ) :
    Price (p + n*(q-r)) (f z - ∑ i ∈ Finset.range n,
      (i.factorial : K)⁻¹ • iterZ i f x (fun _ => z-x)) := by
  obtain ⟨s, hs, hs'⟩ := mem_disc.mp hz
  have hmax : Price (max q s) (z-x) := by rcases max_choice q s with e|e <;> rwa [e]
  refine (h.price_taylor_scaled (.disc ..) hp
    (fun _ ht => mapsTo_scaled_disc hmax _ _ ht)
    (sub_pos.mpr (hs.trans_le (le_max_right ..))) n).mono ?_
  gcongr
  exact le_max_left ..

omit [ArcTheory] [Cart A] [Arcs A] [Prices A] [Cart B] [Arcs B] in
theorem iterZ_one (f : A → B) (x : A) (v) :
    iterZ 1 f x v = difZ f x (v 0) := by
  rw [iterZ_succ]
  simp only [iterZ_zero]

theorem Hol.price_sub_difZ_disc (h : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) {z} (hz : z ∈ disc r x) (hd : Price q (z-x)) :
    Price (p+2*(q-r)) (f z - f x - difZ f x (z-x)) := by
  simpa [Finset.sum_range_succ, iterZ_one, ← sub_sub] using h.price_taylor_disc hp hz hd 2

theorem Hol.price_sub_difZ2_disc (h : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) {z} (hz : z ∈ disc r x) (hd : Price q (z-x)) :
    Price (p+3*(q-r)) (f z - f x - difZ f x (z-x) -
      (2 : K)⁻¹ • difZ (fun y => difZ f y (z-x)) x (z-x)) := by
  simpa [Finset.sum_range_succ, iterZ_succ, Nat.factorial, ← sub_sub]
    using h.price_taylor_disc hp hz hd 3

/-- Linearize a nearby pair difference with a fixed slope map. -/
theorem Hol.price_secant_disc (h : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y))
    {y z} (hy : y ∈ disc r x) (hz : z ∈ disc r x)
    {s : ℝ} (hs : s ≤ q) (hy' : Price s (y-x)) (hd : Price q (z-y)) :
    Price (p+q-r+s-r) (f z - f y - difZ f x (z-y)) := by
  apply Price.sub_trans (b := difZ f y (z-y))
  · apply ((h.center hy).price_sub_difZ_disc (fun _ ht => hp _ (disc_subset hy ht))
      (by rwa [disc_eq hy]) hd).mono
    rw [two_mul, ← add_assoc, add_sub_assoc _ s, add_sub_assoc _ q]
    gcongr
  · exact (h.hol_difZ_const (.disc ..) _).price_sub_disc
      (fun _ hu => h.price_difZ_disc hp hu hd) hy mem_disc_self hy'

theorem Hol.eqOn_disc_of_iterZ {g : A → B} (hf : Hol f (disc r x)) (hg : Hol g (disc r x))
    (e : ∀ n v, iterZ n f x v = iterZ n g x v) :
    EqOn f g (disc r x) := by
  intro z hz
  have h := hf.convs_taylor_disc hz
  simp_rw [e] at h
  exact h.uniq (hg.convs_taylor_disc hz)

theorem Hol.eqOn_disc_of_eventuallyEq {g : A → B}
    (hf : Hol f (disc r x)) (hg : Hol g (disc r x)) (e : f =ᶠ[nhdsZ x] g) :
    EqOn f g (disc r x) :=
  hf.eqOn_disc_of_iterZ hg (iterZ_congr e)

section

variable {ι : Type} [Finite ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Prices (E i)]
    [∀ i, Arcs (E i)] [∀ i, Cart (E i)]
    {f : (∀ i, E i) → B} {r : ι → ℝ} {x y z : ∀ i, E i}

theorem Hol.price_iterZ_box (h : Hol f (box r x))
    (hp : ∀ y ∈ box r x, Price p (f y)) (hy : y ∈ box r x)
    (n : ℕ) {v : Fin n → ∀ i, E i} {q : Fin n → ℝ}
    (hv : ∀ i j, Price (r j + q i) (v i j)) :
    Price (p + ∑ i, q i) (iterZ n f y v) :=
  h.price_iterZ_scaled (.box ..) hp n
    (fun i _ hz _ ht => mapsTo_scaled_box hz (hv i) ht) y hy

theorem Hol.convs_taylor_box (h : Hol f (box r x)) (hz : z ∈ box r x) :
    Convs (fun n => ∑ i ∈ Finset.range n,
      (i.factorial : K)⁻¹ • iterZ i f x (fun _ => z-x)) (f z) := by
  have hv : High 0 (boxScale r (z-x)) := by
    rw [map_sub, ← mem_disc, boxScale_mem_disc]
    exact hz
  obtain ⟨q, hq, hv⟩ := hv
  exact h.convs_taylor_scaled ((WideZ.box ..).near mem_box_self)
    (fun _ ht => mapsTo_scaled_box mem_box_self (price_boxScale.mp hv) ht) hq

theorem Hol.price_taylor_box (h : Hol f (box r x))
    (hp : ∀ y ∈ box r x, Price p (f y)) (hz : z ∈ box r x)
    (hd : ∀ i, Price (r i + q) (z i - x i)) (n : ℕ) :
    Price (p + n*q) (f z - ∑ i ∈ Finset.range n,
      (i.factorial : K)⁻¹ • iterZ i f x (fun _ => z-x)) := by
  have hv : High 0 (boxScale r (z-x)) := by
    rw [map_sub, ← mem_disc, boxScale_mem_disc]
    exact hz
  obtain ⟨s, hs, hv⟩ := hv
  have hq : Price q (boxScale r (z-x)) := price_boxScale.mpr hd
  have hmax : Price (max q s) (boxScale r (z-x)) := by
    rcases max_choice q s with e|e <;> rwa [e]
  refine (h.price_taylor_scaled ((WideZ.box ..).near mem_box_self) hp
    (fun _ ht => mapsTo_scaled_box mem_box_self (price_boxScale.mp hmax) ht)
    (hs.trans_le (le_max_right ..)) n).mono ?_
  gcongr
  exact le_max_left ..

end

/-! ## Automatic lifting on discs

A pointwise bounded liftable family, depending analytically on a
parameter in a disc, lifts jointly with the parameter. The key step is
to vary one scalar parameter at a time and use interpolation for bounded
families of arcs. -/

variable {R T X Y : Type}
    [Reps X Y] [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T]
    {U : Set X}

omit [ArcTheory] in
theorem LiftsOn.polyK {g : X → K} (h : LiftsOn g U) (P : Polynomial K) :
    LiftsOn (fun u => P.eval (g u)) U := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact .sum fun _ _ => .mul (.const _) (h.pow _)

private abbrev LB (g : X → B) (U : Set X) :=
  LiftsOn g U ∧ ∃ p, ∀ u ∈ U, Price p (g u)

private theorem lb_step {g : K → X → B}
    (h : ∀ u ∈ U, Arc (fun t => g t u)) (hl : ∀ t ∈ delta, LB (g t) U)
    (hr : 0 < r) {v : X → K} (hv : LiftsOn v U) (hd : ∀ u ∈ U, Price r (v u)) :
    LB (fun u => g (v u) u) U := by
  have ha := fun u : U => h _ u.2
  have hb (t) (ht : t ∈ delta) : ∃ p, ∀ u : U, Price p (g t u) :=
    let ⟨_, hb⟩ := (hl t ht).2
    ⟨_, fun u => hb _ u.2⟩
  constructor
  · apply LiftsOn.limit
    intro p
    obtain ⟨n, t, P, ht, -, e⟩ := arc_interp ha hb hr p
    refine ⟨fun u => ∑ j, (P j).eval (v u) • g (t j) u, ?_,
      fun u hu => (e ⟨u, hu⟩ _ (hd u hu)).sub_symm⟩
    exact .sum fun j _ => .smul (hv.polyK _) (hl _ ((ht j).high hr)).1
  · obtain ⟨p, hp⟩ := arc_uniform_price ha hb hr
    exact ⟨p, fun u hu => hp _ (hd u hu) ⟨u, hu⟩⟩

variable {g : A → X → B}

-- Vary finitely many scalar arguments of uniformly small price.

private theorem lb_sum
    (h : ∀ u ∈ U, Hol (fun y => g y u) (disc r x))
    (hl : ∀ y ∈ disc r x, LB (g y) U)
    {ι : Type} {a : ι → A} (ha : ∀ i, Price r (a i))
    (hq : 0 < q) {v : ι → X → K} (hv : ∀ i, LiftsOn (v i) U)
    (hd : ∀ i u, u ∈ U → Price q (v i u)) (s : Finset ι) :
    ∀ y ∈ disc r x, LB (fun u => g (y + ∑ i ∈ s, v i u • a i) u) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, add_zero] using hl
  | insert i s hi ih =>
    intro y hy
    simp only [Finset.sum_insert hi]
    let w u := ∑ j ∈ s, v j u • a j
    refine lb_step (g := fun t u => g (y + (t • a i + w u)) u) ?_ ?_ hq (hv i) (hd i)
    · intro u hu
      have hw : High r (w u) := by
        have hp : Price (q+r) (w u) := .sum fun j _ => (hd j u hu).smul (ha j)
        exact hp.high (lt_add_of_pos_left _ hq)
      simp only [add_comm (_ • a i) (w u), ← add_assoc]
      exact ((h u hu).center (disc_subset hy (add_mem_disc hw))).line (ha i)
    · intro t ht
      simp only [← add_assoc]
      exact ih _ (disc_subset hy (mapsTo_line_disc y (ha i) ht))

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

private theorem lb_disc
    (h : ∀ u ∈ U, Hol (fun y => g y u) (disc r x))
    (hl : ∀ y ∈ disc r x, LB (g y) U)
    (hq : r < q) {v : X → A} (hv : LiftsOn v U)
    (hd : ∀ u ∈ U, Price q (v u - x)) :
    LB (fun u => g (v u) u) U := by
  let := Fintype.ofFinite (Cart.Index A)
  let a i := mon r • Cart.unit (A := A) i
  have ha (i) : Price r (a i) := by
    simpa only [add_zero] using (Price.mon r).smul (Cart.price_unit i)
  let w i u := Cart.coord (v u - x) i / mon r
  have hw (i) : LiftsOn (w i) U := by
    simp only [w, div_eq_mul_inv]
    exact ((hv.sub (.const x)).coord.apply i).mul (.const _)
  have hd' (i u) (hu : u ∈ U) : Price (q-r) (w i u) :=
    (Cart.price_iff.mp (hd u hu) i).div (ExactPrice.mon _).low
  have e := lb_sum h hl ha (sub_pos.mpr hq) hw hd' Finset.univ x mem_disc_self
  simpa only [a, w, ← mul_smul, div_mul_cancel₀ _ (mon_pos _).ne',
    Cart.sum_coord, add_sub_cancel] using e

omit [ArcTheory] in
theorem LiftsOn.glue_disc {C D : Type} [Reps C D] {f : X → C}
    {v : X → A} (hv : LiftsOn v U) (hd : MapsTo v U (disc r x))
    (h : ∀ q, r < q → LiftsOn f {u ∈ U | Price q (v u - x)}) :
    LiftsOn f U := by
  have : Nonempty {q : ℚ // r < q} :=
    let ⟨q, hq⟩ := exists_rat_gt r
    ⟨⟨q, hq⟩⟩
  refine LiftsOn.glue (fun q : {q : ℚ // r < q} => fun u => High q.1 (v u - x))
    (fun _ => .high (hv.sub (.const _)) _) ?_ ?_
  · intro u hu
    obtain ⟨p, hp, hd⟩ := mem_disc.mp (hd hu)
    obtain ⟨q, hr, hq⟩ := exists_rat_btwn hp
    exact ⟨⟨q, hr⟩, hd.high hq⟩
  · exact fun q => (h _ q.2).mono fun _ hu => ⟨hu.1, High.price hu.2⟩

theorem liftsOn_disc_diag
    (h : ∀ u ∈ U, Hol (fun y => g y u) (disc r x))
    (hb : ∀ y ∈ disc r x, ∃ p, ∀ u ∈ U, Price p (g y u))
    (hl : ∀ y ∈ disc r x, LiftsOn (g y) U)
    {v : X → A} (hv : LiftsOn v U) (hd : MapsTo v U (disc r x)) :
    LiftsOn (fun u => g (v u) u) U := by
  apply LiftsOn.glue_disc hv hd
  intro q hq
  refine (lb_disc (fun _ hu => h _ hu.1) ?_ hq (hv.mono fun _ hu => hu.1)
    (fun _ hu => hu.2)).1
  intro y hy
  obtain ⟨p, hb⟩ := hb y hy
  exact ⟨(hl _ hy).mono (fun _ hu => hu.1), p, fun _ hu => hb _ hu.1⟩

/-- A pointwise bounded family of analytic functions on a disc, lifting
pointwise as a function of the family index, lifts jointly. -/
theorem liftsOn_disc_prod {f : A → X → B}
    (h : ∀ u ∈ U, Hol (fun y => f y u) (disc r x))
    (hb : ∀ y ∈ disc r x, ∃ p, ∀ u ∈ U, Price p (f y u))
    (hl : ∀ y ∈ disc r x, LiftsOn (f y) U) :
    LiftsOn (fun z => f z.1 z.2) (disc r x ×ˢ U) := by
  refine liftsOn_disc_diag (U := disc r x ×ˢ U) (g := fun y z => f y z.2)
    (fun _ hz => h _ hz.2) ?_ ?_ (.fst .id) (fun _ hz => hz.1)
  · intro y hy
    obtain ⟨p, hb⟩ := hb y hy
    exact ⟨p, fun _ hz => hb _ hz.2⟩
  · exact fun y hy => (hl y hy).comp (.snd .id) (fun _ hz => hz.2)

theorem liftsOn_delta_prod {f : K → X → B}
    (h : ∀ u ∈ U, Arc (fun t => f t u))
    (hb : ∀ t ∈ delta, ∃ p, ∀ u ∈ U, Price p (f t u))
    (hl : ∀ t ∈ delta, LiftsOn (f t) U) :
    LiftsOn (fun z => f z.1 z.2) (delta ×ˢ U) := by
  have h := fun u hu => (h u hu).hol
  rw [delta_eq_disc] at h hb hl ⊢
  exact liftsOn_disc_prod h hb hl

/-- Analytic on a disc implies liftable. -/
theorem Hol.lifts_disc (h : Hol f (disc r x)) :
    LiftsOn f (disc r x) := by
  refine liftsOn_disc_diag (g := fun y _ => f y) (fun _ _ => h) ?_
    (fun _ _ => .const _) .id (fun _ hy => hy)
  intro y _
  obtain ⟨p, hp⟩ := ZoomCalc.exists_price (f y)
  exact ⟨p, fun _ _ => hp⟩

theorem Arc.lifts_delta {f : K → B} (h : Arc f) : LiftsOn f delta := by
  have h := h.hol
  rw [delta_eq_disc] at h ⊢
  exact h.lifts_disc

theorem liftsOn_univ_prod {f : A → X → B}
    (h : ∀ u ∈ U, Hol (fun y => f y u) univ)
    (hb : ∀ y, ∃ p, ∀ u ∈ U, Price p (f y u))
    (hl : ∀ y, LiftsOn (f y) U) :
    LiftsOn (fun z => f z.1 z.2) (univ ×ˢ U) := by
  apply LiftsOn.of_price_comp (.fst .id)
  intro p
  obtain ⟨r, hr⟩ := exists_lt p
  refine (liftsOn_disc_prod
    (fun u hu => (h u hu).mono (subset_univ (disc r 0)))
    (fun _ _ => hb _) (fun _ _ => hl _)).mono ?_
  rintro ⟨y, u⟩ ⟨⟨_, hu⟩, hy⟩
  exact ⟨mem_disc.mpr (by simpa only [sub_zero] using hy.high hr), hu⟩

theorem Hol.lifts_univ (h : Hol f univ) : Lifts f := by
  apply LiftsOn.of_price
  intro p
  obtain ⟨r, hr⟩ := exists_lt p
  refine (h.mono (subset_univ (disc r 0))).lifts_disc.mono ?_
  rintro y ⟨_, hy⟩
  simpa only [mem_disc, sub_zero] using hy.high hr

section

variable {ι : Type} [Finite ι] {E F : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Prices (E i)]
    [∀ i, Arcs (E i)] [∀ i, Cart (E i)]
    [∀ i, Reps (E i) (F i)] [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
    [∀ i, RepsCart (E i) (F i)]
    {r : ι → ℝ} {x : ∀ i, E i}

theorem liftsOn_box_prod {f : (∀ i, E i) → X → B}
    (h : ∀ u ∈ U, Hol (fun y => f y u) (box r x))
    (hb : ∀ y ∈ box r x, ∃ p, ∀ u ∈ U, Price p (f y u))
    (hl : ∀ y ∈ box r x, LiftsOn (f y) U) :
    LiftsOn (fun z => f z.1 z.2) (box r x ×ˢ U) := by
  have hs := liftsOn_disc_prod (f := fun y => f ((boxScale r).symm y))
    (fun u hu => hol_box_iff.mp (h u hu))
    (fun _ hy => hb _ (boxScale_symm_mem_box.mpr hy))
    (fun _ hy => hl _ (boxScale_symm_mem_box.mpr hy))
  have hv : LiftsOn (fun z => (boxScale r z.1, z.2)) (box r x ×ˢ U) :=
    .pair (.linear (.fst .id) (boxScale (A := E) r).toLinearMap) (.snd .id)
  simpa only [LinearEquiv.symm_apply_apply] using
    hs.comp hv (fun _ hz => ⟨boxScale_mem_disc.mpr hz.1, hz.2⟩)

theorem Hol.lifts_box {f : (∀ i, E i) → B} (h : Hol f (box r x)) :
    LiftsOn f (box r x) := by
  have hv : LiftsOn (boxScale r) (box r x) :=
    LiftsOn.id.linear (boxScale (A := E) r).toLinearMap
  simpa only [LinearEquiv.symm_apply_apply] using
    (hol_box_iff.mp h).lifts_disc.comp hv (fun _ hy => boxScale_mem_disc.mpr hy)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
