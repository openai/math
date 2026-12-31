module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorGMetreOrient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Grade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-! # Holomorphic response on a space of commands

`Canvas`: A bounded function on an admissible ball, analytic on lines.
The ball lives in a filtered module (think regularity and width
constraints on commands); output can be an arbitrary product of
Cartesian spaces (all entries of the response report). Thus we can
differentiate the whole response with `difZ`. Directional derivatives
are themselves canvases. We get symmetry and Taylor estimates, with
loss governed by ball size.

* Estimate scalar secants and lift by completeness.
* Analyze iterates through scalar observables, using holomorphy
  on finite parameter spaces.

Compared with a Banach-space treatment there are two mild asymmetries:
the domain filtration may not separate points, while values in the
ambient output space needn't have any finite price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Filter
open scoped FastAdd

variable [Zoom]

/-! ## Scalar tests -/

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B]

/-- A good projection. -/
structure Tests (L : B →ₗ[K] K) : Prop where
  price {p b} : Price p b → Price p (L b)
  arc {f : K → B} : Arc f → Arc (fun t => L (f t))

/-- Price and arcs can be tested against coordinates. -/
class Tested (B : Type) [AddCommGroup B] [Module K B] [Prices B] [Arcs B] : Prop where
  price {p : ℝ} {b : B} : (∀ ⦃L⦄, Tests L → Price p (L b)) → Price p b
  arc {f : K → B} : (∀ ⦃L⦄, Tests L → Arc (fun t => L (f t))) → Arc f

namespace Tested

theorem ext [Tested B] [PriceGroup B] {x y : B}
    (h : ∀ ⦃L⦄, Tests L → L x = L y) : x = y := by
  refine sub_eq_zero.mp (zero_of_price fun p => price fun L hL => ?_)
  rw [map_sub, h hL, sub_self]
  exact Price.zero

private theorem coord [Cart B] (i : Cart.Index B) :
    Tests ((LinearMap.proj i).comp Cart.coord.toLinearMap) where
  price hb := Cart.price_iff.mp hb i
  arc hf := Cart.arc_iff.mp hf i

-- The type ascriptions reduce elaboration cost by delaying unification
-- of some applied linear maps.

instance (priority := low) [Cart B] : Tested B where
  price h := Cart.price_iff.mpr fun i => (h (coord (B := B) i) : _)
  arc h := Cart.arc_iff.mpr fun i => (h (coord (B := B) i) : _)

variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C]

private theorem fst {L : B →ₗ[K] K} (h : Tests L) :
    Tests (L.comp (LinearMap.fst K B C)) where
  price hb := h.price hb.fst
  arc hf := h.arc hf.fst

private theorem snd {L : C →ₗ[K] K} (h : Tests L) :
    Tests (L.comp (LinearMap.snd K B C)) where
  price hb := h.price hb.snd
  arc hf := h.arc hf.snd

instance [Tested B] [Tested C] : Tested (B × C) where
  price h := ⟨price fun _ g => (h (fst (C := C) g) : _), price fun _ g => (h (snd (B := B) g) : _)⟩
  arc h := ⟨arc fun _ g => (h (fst (C := C) g) : _), arc fun _ g => (h (snd (B := B) g) : _)⟩

variable {ι : Type} {D : ι → Type} [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
  [∀ i, Prices (D i)] [∀ i, Arcs (D i)]

private theorem proj (i) {L : D i →ₗ[K] K} (h : Tests L) :
    Tests (L.comp (LinearMap.proj i)) where
  price hb := h.price (hb.apply i)
  arc hf := h.arc (hf.apply i)

instance [∀ i, Tested (D i)] : Tested (∀ i, D i) where
  price h i := price fun _ g => (h (proj i g) : _)
  arc h i := arc fun _ g => (h (proj i g) : _)

end Tested

/-! ## Domain filtration -/

structure Scale (A : Type) [AddCommGroup A] [Module K A] extends Grade A where
  smul {p q : ℝ} {t : K} {v : A} : Price p t → fits q v → fits (p + q) (t • v)

variable {A : Type} [AddCommGroup A] [Module K A]
  {r p q : ℝ} {x u v w : A}

namespace Scale
variable (s : Scale A)

/-- Admissible directions. -/
def space : Submodule K A where
  carrier := {v | ∃ q, s.fits q v}
  zero_mem' := ⟨0, s.zero⟩
  add_mem' := by
    rintro _ _ ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨min p q, s.add (s.mono hp (min_le_left ..)) (s.mono hq (min_le_right ..))⟩
  smul_mem' := by
    rintro a _ ⟨q, hq⟩
    obtain ⟨p, hp⟩ := exists_price a
    exact ⟨_, s.smul hp hq⟩

theorem mem (hv : s.fits q v) : v ∈ s.space := ⟨q, hv⟩

theorem smul_sub {t : K} (ht : Price (r - q) t) (hv : s.fits q v) :
    s.fits r (t • v) := by
  simpa only [sub_add_cancel] using s.smul ht hv

theorem smul_zero {t : K} (ht : Price 0 t) (hv : s.fits r v) :
    s.fits r (t • v) := by
  simpa only [zero_add] using s.smul ht hv

theorem smul_eventually (hv : v ∈ s.space) (r : ℝ) :
    ∀ᶠ t in nhdsZ (0 : K), s.fits r (t • v) := by
  obtain ⟨q, hq⟩ := hv
  refine ⟨r - q, fun t ht => s.smul_sub ?_ hq⟩
  simpa only [sub_zero] using (mem_disc.mp ht).price

theorem eventually (hx : s.fits r x) (hv : v ∈ s.space) :
    ∀ᶠ t in nhdsZ (0 : K), s.fits r (x + t • v) :=
  (s.smul_eventually hv r).mono fun _ => s.add hx

end Scale

/-! ## Response on lines -/

/-- Analytic response on an admissible ball. -/
structure Canvas (s : Scale A) (r p : ℝ) (f : A → B) : Prop where
  price {x : A} : s.fits r x → Price p (f x)
  arc {x v : A} : s.fits r x → s.fits r v → Arc (fun t => f (x + t • v))

namespace Canvas
open scoped RealArith
variable {s : Scale A} {f : A → B} {L : B →ₗ[K] K}

theorem project (h : Canvas s r p f) (hl : Tests L) :
    Canvas s r p (fun x => L (f x)) where
  price hx := hl.price (h.price hx)
  arc hx hv := hl.arc (h.arc hx hv)

variable [ArcTheory]

section Scalar
variable {F : A → K} (h : Canvas s r p F)
include h

/-- Holomorphic on finite-dimensional probes. -/
theorem probe {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    (hx : s.fits r x) (P : C →ₗ[K] A)
    (hP : ∀ y, Price q y → s.fits r (P y)) :
    Hol (fun y => F (x + P y)) (disc q 0) := by
  refine hol_of_line fun y hy v hv => ?_
  have hy' : Price q y := by simpa only [sub_zero] using (mem_disc.mp hy).price
  exact (h.arc (s.add hx (hP y hy')) (hP v hv)).congr fun t _ => by
    rw [map_add, map_smul, ← add_assoc]

theorem hol_line (hx : s.fits r x) (hv : s.fits q v) :
    Hol (fun t : K => F (x + t • v)) (disc (r - q) 0) :=
  h.probe hx ((LinearMap.id : K →ₗ[K] K).smulRight v) (fun _ ht => s.smul_sub ht hv)

omit [ArcTheory] in
theorem price_line (hx : s.fits r x) (hv : s.fits q v) :
    ∀ t ∈ disc (r - q) (0 : K), Price p (F (x + t • v)) :=
  fun _ ht => h.price (s.add hx (s.smul_sub
    (by simpa only [sub_zero] using (mem_disc.mp ht).price) hv))

private theorem scalar_slope (hx : s.fits r x) (hv : s.fits q v)
    {m : ℝ} (hm : r - q < m) {t : K} (ht : Price m t) (ht0 : t ≠ 0) :
    Price (p + 2 * (q - r) + m) (t⁻¹ • (F (x + t • v) - F x) - difZ F x v) := by
  obtain ⟨j, hj⟩ := exists_exact ht0
  have hmj := hj.price_iff.mp ht
  have H := h.hol_line hx hv
  have hz : t ∈ disc (r - q) (0 : K) := by
    rw [mem_disc, sub_zero]
    exact ht.high hm
  have e := H.price_sub_difZ_disc (h.price_line hx hv) hz
    (q := j) (by rw [sub_zero]; exact hj.price)
  simp only [zero_smul, add_zero, sub_zero] at e
  rw [(H.at_disc mem_disc_self).difZ_eq_smul t, difZ_line] at e
  have d := hj.inv.price.smul e
  rw [smul_sub, inv_smul_smul₀ ht0] at d
  exact d.mono (by rarith [hmj])

private theorem scalar_price_dif (hx : s.fits r x) (hv : s.fits q v) :
    Price (p + (q - r)) (difZ F x v) := by
  have h1 := (h.hol_line hx hv).price_difZ_disc (h.price_line hx hv) mem_disc_self .one
  rw [difZ_line] at h1
  exact h1.mono (by rarith)

end Scalar

variable [Tested B] [PriceComplete B]

omit [ArcTheory] in
private theorem recover (a : (B →ₗ[K] K) → K)
    (h : ∀ t : ℝ, ∃ b, ∀ L, Tests L → Price t (L b - a L)) :
    ∃ b, ∀ L, Tests L → L b = a L := by
  choose f hf using h
  have hc : PriceCauchy (fun n => f n) := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ⟨n, fun i hi j hj => Tested.price fun L hl => ?_⟩
    rw [map_sub]
    exact ((hf i L hl).mono (hn.le.trans (Nat.cast_le.mpr hi))).sub_trans
      ((hf j L hl).sub_symm.mono (hn.le.trans (Nat.cast_le.mpr hj)))
  obtain ⟨b, hb⟩ := hc.complete
  refine ⟨b, fun L hl => sub_eq_zero.mp (zero_of_price fun t => ?_)⟩
  obtain ⟨i, hi, hti⟩ := ((hb t).and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t))).exists
  have e := hl.price hi
  rw [map_sub] at e
  exact e.sub_symm.sub_trans ((hf i L hl).mono hti)

omit [Zoom] [ArcTheory] in
private theorem small_scale (p q r j : ℝ) :
    ∃ m, r - q < m ∧ j ≤ p + 2 * (q - r) + m := by
  obtain ⟨m, hm⟩ := exists_gt (max (r - q) (j - (p + 2 * (q - r))))
  obtain ⟨hm1, hm2⟩ := max_lt_iff.mp hm
  exact ⟨m, hm1, by rarith [hm2]⟩

variable (h : Canvas s r p f)
include h

/-- The limit here is uniform (even for an infinite set of output coordinates).
First estimate errors on all scalar projections, then use completeness
to reconstruct the simultaneous values. -/
theorem hasDifZ (hx : s.fits r x) (hv : v ∈ s.space) :
    HasDifZ f x v (difZ f x v) := by
  obtain ⟨q, hv⟩ := hv
  have est (j : ℝ) : ∃ m, ∀ t : K, Price m t → t ≠ 0 →
      ∀ L, Tests L → Price j (L (t⁻¹ • (f (x + t • v) - f x)) -
        difZ (fun y => L (f y)) x v) := by
    obtain ⟨m, hm, hj⟩ := small_scale p q r j
    refine ⟨m, fun _ ht ht0 L hl => ?_⟩
    rw [map_smul, map_sub]
    exact ((h.project hl).scalar_slope hx hv hm ht ht0).mono hj
  obtain ⟨b, hb⟩ := recover (B := B) (fun L => difZ (fun y => L (f y)) x v) fun j => by
    obtain ⟨m, hm⟩ := est j
    exact ⟨_, hm (mon m) (.mon m) (mon_pos m).ne'⟩
  refine hasDifZ_of_exists ⟨b, fun j => ?_⟩
  obtain ⟨m, hm⟩ := est j
  exact ⟨m, fun t ht hn => Tested.price fun L hl => by rw [map_sub, hb L hl]; exact hm t ht hn L hl⟩

theorem has_project (hx : s.fits r x) (hv : v ∈ s.space) (hl : Tests L) :
    HasDifZ (fun y => L (f y)) x v (L (difZ f x v)) := by
  intro j
  obtain ⟨m, hm⟩ := h.hasDifZ hx hv j
  refine ⟨m, fun _ ht ht0 => ?_⟩
  simpa only [map_sub, map_smul] using hl.price (hm _ ht ht0)

theorem project_dif (hx : s.fits r x) (hv : v ∈ s.space) (hl : Tests L) :
    L (difZ f x v) = difZ (fun y => L (f y)) x v :=
  (h.has_project hx hv hl).difZ.symm

/-- Differentiate in a fixed direction. -/
theorem step (hv : s.fits q v) :
    Canvas s r (p + (q - r)) (fun y => difZ f y v) where
  price hx := Tested.price fun L hl => by
    rw [h.project_dif hx (s.mem hv) hl]
    exact (h.project hl).scalar_price_dif hx hv
  arc {x u} hx hu := Tested.arc fun L hl => by
    refine arc_of_hasDifZ (f := fun _ y => L (f y)) (x := fun t => x + t • u)
      (v := fun _ => v) ?_ ?_
    · exact fun _ ht => h.has_project (s.add hx (s.smul_zero (High.price ht) hu)) (s.mem hv) hl
    · refine (s.eventually hx (s.mem hv)).mono fun _ hm => ?_
      exact ((h.project hl).arc hm hu).congr fun t _ => by dsimp only; rw [add_right_comm]

theorem slope (hx : s.fits r x) (hv : s.fits q v)
    {m : ℝ} (hm : r - q < m) {t : K} (ht : Price m t) (ht0 : t ≠ 0) :
    Price (p + 2 * (q - r) + m) (t⁻¹ • (f (x + t • v) - f x) - difZ f x v) :=
  Tested.price fun L hl => by
    rw [map_sub, map_smul, map_sub, h.project_dif hx (s.mem hv) hl]
    exact (h.project hl).scalar_slope hx hv hm ht ht0

theorem iter (n : ℕ) {q : Fin n → ℝ} {v : Fin n → A}
    (hv : ∀ i, s.fits (q i) (v i)) :
    Canvas s r (p + ∑ i, (q i - r)) (fun y => iterZ n f y v) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [iterZ_succ]
    rw [Fin.sum_univ_succ, add_comm (q _ - r), ← add_assoc]
    exact (ih fun i => hv i.succ).step (hv 0)

theorem project_iter (hx : s.fits r x) (n : ℕ) {v : Fin n → A}
    (hv : ∀ i, v i ∈ s.space) (hl : Tests L) :
    L (iterZ n f x v) = iterZ n (fun y => L (f y)) x v := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    choose q hq using (show ∀ i : Fin n, ∃ q, s.fits q (v i.succ) from fun i => hv i.succ)
    rw [iterZ_succ, iterZ_succ, (h.iter n hq).project_dif hx (hv 0) hl]
    exact difZ_congr_line ((s.eventually hx (hv 0)).mono fun _ ht => ih ht fun i => hv i.succ)

theorem taylor (hx : s.fits r x) (hv : s.fits q v) (hq : r < q) (n : ℕ) :
    Price (p + n * (q - r)) (f (x + v) -
      ∑ i ∈ Finset.range n, (i.factorial : K)⁻¹ • iterZ i f x (fun _ => v)) :=
  Tested.price fun L hl => by
    have h1 : (1 : K) ∈ disc (r - q) 0 := by
      rw [mem_disc, sub_zero]
      exact Price.one.high (sub_neg.mpr hq)
    have e := ((h.project hl).hol_line hx hv).price_taylor_disc
      ((h.project hl).price_line hx hv) h1 (q := 0) (by rw [sub_zero]; exact .one) n
    have he (i : ℕ) := (iterZ_line i (fun y => L (f y)) x v).trans
      (h.project_iter hx i (fun _ => s.mem hv) hl).symm
    simpa only [map_sub, map_sum, map_smul, sub_zero, zero_sub, neg_sub, one_smul, he] using e

theorem increment (hx : s.fits r x) (hv : s.fits q v) (hq : r < q) :
    Price (p + (q - r)) (f (x + v) - f x) := by
  simpa using h.taylor hx hv hq 1

theorem tangent (hx : s.fits r x) (hv : s.fits q v) (hq : r < q) :
    Price (p + 2 * (q - r)) (f (x + v) - f x - difZ f x v) := by
  rw [sub_sub]
  simpa [Finset.sum_range_succ, iterZ_one] using h.taylor hx hv hq 2

theorem cubic (hx : s.fits r x) (hv : s.fits q v) (hq : r < q) :
    Price (p + 4 * (q - r)) (f (x + v) - f x - difZ f x v -
      (2 : K)⁻¹ • difZ2 f x v v - (6 : K)⁻¹ • difZ3 f x v v v) := by
  have h3 : Nat.factorial 3 = 6 := rfl
  simpa [Finset.sum_range_succ, iterZ_one, iterZ_two_apply, iterZ_three_apply,
    Nat.factorial_two, h3, ← sub_sub] using h.taylor hx hv hq 4

/-! ## Symmetry and linearity -/

theorem project_dif2 (hx : s.fits r x) (hv : v ∈ s.space) (hw : w ∈ s.space) (hl : Tests L) :
    L (difZ2 f x v w) = difZ2 (fun y => L (f y)) x v w :=
  h.project_iter hx 2 (v := ![v, w]) (by intro i; fin_cases i; exact hv; exact hw) hl

-- Additivity and symmetry from a two-dimensional probe.

private theorem projected_pair (hx : s.fits r x) (hv : v ∈ s.space) (hw : w ∈ s.space) (hl : Tests L) :
    L (difZ f x (v + w)) = L (difZ f x v) + L (difZ f x w) ∧
    L (difZ2 f x v w) = L (difZ2 f x w v) := by
  let P := (LinearMap.fst K K K).smulRight v + (LinearMap.snd K K K).smulRight w
  have Pv : P (1, 0) = v := by simp [P]
  have Pw : P (0, 1) = w := by simp [P]
  let F := fun y => L (f y)
  let G := fun y => F (x + P y)
  have hG : HolAt G 0 := by
    obtain ⟨a, ha⟩ := hv
    obtain ⟨b, hb⟩ := hw
    refine ((h.project hl).probe hx (q := max (r - a) (r - b)) P (fun y hy => ?_)).at_disc mem_disc_self
    exact s.add (s.smul_sub (hy.fst.mono (le_max_left ..)) ha)
      (s.smul_sub (hy.snd.mono (le_max_right ..)) hb)
  have E (y a) : difZ G y a = difZ F (x + P y) (P a) := by
    refine difZ_congr_line (Eventually.of_forall fun t => ?_)
    simp only [G, map_add, map_smul, add_assoc]
  constructor
  · rw [h.project_dif hx (s.space.add_mem hv hw) hl, h.project_dif hx hv hl, h.project_dif hx hw hl]
    have e := hG.difZ_dir_add (1, 0) (0, 1)
    rw [E, E, E, map_add, map_zero, add_zero, Pv, Pw] at e
    exact e
  · have E2 (a b) : difZ2 G 0 a b = difZ2 F x (P a) (P b) := by
      refine difZ_congr_line (Eventually.of_forall fun t => ?_)
      simp only [E, zero_add, map_smul]
    rw [h.project_dif2 hx hv hw hl, h.project_dif2 hx hw hv hl]
    have e := hG.triadic.d2.swap (v := (1, 0)) (w := (0, 1)) Submodule.mem_top Submodule.mem_top
    rw [E2, E2, Pv, Pw] at e
    exact e

variable [PriceGroup B]

theorem lin (hx : s.fits r x) : LinOn s.space (difZ f x) where
  add hv hw := Tested.ext fun L hl => by rw [map_add]; exact (h.projected_pair hx hv hw hl).1
  smul c hv := Tested.ext fun L hl => by
    rw [map_smul, h.project_dif hx (s.space.smul_mem _ hv) hl]
    exact ((h.has_project hx hv hl).dir_smul c).difZ

theorem pair (hx : s.fits r x) : Sym2On s.space (difZ2 f x) where
  left hw := by
    obtain ⟨_, hw⟩ := hw
    exact (h.step hw).lin hx
  swap hv hw := Tested.ext fun _ hl => (h.projected_pair hx hv hw hl).2

theorem triadic (hx : s.fits r x) : Triadic f x s.space where
  d1 := h.lin hx
  d2 := h.pair hx
  d3 := {
    left := fun hv hw => by
      obtain ⟨_, hw⟩ := hw
      exact ((h.step hw).pair hx).left hv
    swap12 := fun hu hv hw => by
      obtain ⟨_, hw⟩ := hw
      exact ((h.step hw).pair hx).swap hu hv
    swap23 := fun hu hv hw =>
      difZ_congr_line ((s.eventually hx hu).mono fun _ ht => (h.pair ht).swap hv hw)
  }

/-! ## Stability -/

theorem translate_increment (hx : s.fits r x) {a b : ℝ}
    (hw : s.fits a w) (hv : s.fits b v) (ha : r < a) (hab : a ≤ b) :
    Price (p + (b - r) + (a - r))
      (f (x + w + v) - f (x + w) - (f (x + v) - f x)) := by
  have e : p + (b - r) + (a - r) ≤ p + 2 * (b - r) := by rarith [hab]
  have h' := s.add hx (s.mono hw ha.le)
  have hb := lt_of_lt_of_le ha hab
  exact ((h.tangent h' hv hb).mono e).sub_trans (((h.step hv).increment hx hw ha).sub_trans
    ((h.tangent hx hv hb).mono e).sub_symm)

end Canvas

/-! ## Changing charts

Covering a response by another via linear change of data (such as a
rotation) or changing between dictionaries of profiles. Need agreement
only when both inputs are good; no openness in an ambient space is needed.
-/

structure Cover (s t : Scale A) (r : ℝ) (f g : A → B)
    (P : A →ₗ[K] A) (Q : B →ₗ[K] B) : Prop where
  left : ∃ p, Canvas s r p f
  price {k b} : Price k b → Price k (Q b)
  eq {a} : s.fits r a → t.fits r (P a) → Q (f a) = g (P a)

namespace Cover
variable {s t : Scale A} {f g : A → B} {P : A →ₗ[K] A} {Q : B →ₗ[K] B}
  [Tested B] [PriceGroup B] [PriceComplete B] [ArcTheory]
  (h : Cover s t r f g P Q)
include h

theorem dif (hx : s.fits r x) (jx : t.fits r (P x))
    (hv : v ∈ s.space) (jv : P v ∈ t.space) :
    Q (difZ f x v) = difZ g (P x) (P v) := by
  obtain ⟨_, hf⟩ := h.left
  have d : HasDifZ (fun a => Q (f a)) x v (Q (difZ f x v)) := by
    intro k
    obtain ⟨m, hm⟩ := hf.hasDifZ hx hv k
    exact ⟨m, fun _ hs hn => by simpa only [map_sub, map_smul] using h.price (hm _ hs hn)⟩
  symm
  refine (d.congr_line ?_).difZ
  filter_upwards [s.eventually hx hv, t.eventually jx jv] with c hc jc
  rw [← map_smul, ← map_add] at jc ⊢
  exact h.eq hc jc

theorem step (hv : v ∈ s.space) (jv : P v ∈ t.space) :
    Cover s t r (fun x => difZ f x v) (fun x => difZ g x (P v)) P Q where
  left := by
    obtain ⟨_, hf⟩ := h.left
    obtain ⟨_, hv⟩ := hv
    exact ⟨_, hf.step hv⟩
  price := h.price
  eq hx jx := h.dif hx jx hv jv

variable (hx : s.fits r x) (jx : t.fits r (P x))
include hx jx

theorem dif2 (hv : v ∈ s.space) (hw : w ∈ s.space)
    (jv : P v ∈ t.space) (jw : P w ∈ t.space) :
    Q (difZ2 f x v w) = difZ2 g (P x) (P v) (P w) :=
  (h.step hw jw).dif hx jx hv jv

theorem dif3 (hu : u ∈ s.space) (hv : v ∈ s.space) (hw : w ∈ s.space)
    (ju : P u ∈ t.space) (jv : P v ∈ t.space) (jw : P w ∈ t.space) :
    Q (difZ3 f x u v w) = difZ3 g (P x) (P u) (P v) (P w) :=
  (h.step hw jw).dif2 hx jx hu hv ju jv

open Tint
variable {Z W : Type} [Hue A Z] [Hue B W] [Tint Z A] [Tint W B]
  [AddCommGroup Z] [Module KC Z] [Plus Z A] [Turns Z A]

omit h hx jx [ArcTheory] in
private theorem both {z : Z} (hz : tint P z ∈ pigment t.space) :
    P (re z) ∈ t.space ∧ P (im z) ∈ t.space := by
  obtain ⟨h1, h2⟩ := hz
  simp only [tint, re_pack, im_pack] at h1 h2
  exact ⟨h1, h2⟩

theorem v1 {v : Z} (hv : v ∈ pigment s.space) (jv : tint P v ∈ pigment t.space) :
    tint Q (var1 f x v) = var1 g (P x) (tint P v) := by
  obtain ⟨j, k⟩ := both jv
  simp only [tint, var1, re_pack, im_pack, h.dif hx jx hv.1 j, h.dif hx jx hv.2 k]

theorem v2 {v w : Z} (hv : v ∈ pigment s.space) (hw : w ∈ pigment s.space)
    (jv : tint P v ∈ pigment t.space) (jw : tint P w ∈ pigment t.space) :
    tint Q (var2 f x v w) = var2 g (P x) (tint P v) (tint P w) := by
  obtain ⟨vr, vi⟩ := both jv
  obtain ⟨wr, wi⟩ := both jw
  change tint Q (tint2 (difZ2 f x) v w) = tint2 (difZ2 g (P x)) _ _
  simp only [tint, tint2, re_pack, im_pack, map_sub, map_add,
    h.dif2 hx jx hv.1 hw.1 vr wr, h.dif2 hx jx hv.1 hw.2 vr wi,
    h.dif2 hx jx hv.2 hw.1 vi wr, h.dif2 hx jx hv.2 hw.2 vi wi]

theorem v3 {u v w : Z} (hu : u ∈ pigment s.space)
    (hv : v ∈ pigment s.space) (hw : w ∈ pigment s.space)
    (ju : tint P u ∈ pigment t.space) (jv : tint P v ∈ pigment t.space)
    (jw : tint P w ∈ pigment t.space) :
    tint Q (var3 f x u v w) = var3 g (P x) (tint P u) (tint P v) (tint P w) := by
  obtain ⟨ur, ui⟩ := both ju
  obtain ⟨vr, vi⟩ := both jv
  obtain ⟨wr, wi⟩ := both jw
  change tint Q (tint3 (difZ3 f x) u v w) = tint3 (difZ3 g (P x)) _ _ _
  simp only [tint, tint3, re_pack, im_pack, map_sub, map_add,
    h.dif3 hx jx hu.1 hv.1 hw.1 ur vr wr, h.dif3 hx jx hu.1 hv.1 hw.2 ur vr wi,
    h.dif3 hx jx hu.1 hv.2 hw.1 ur vi wr, h.dif3 hx jx hu.1 hv.2 hw.2 ur vi wi,
    h.dif3 hx jx hu.2 hv.1 hw.1 ui vr wr, h.dif3 hx jx hu.2 hv.1 hw.2 ui vr wi,
    h.dif3 hx jx hu.2 hv.2 hw.1 ui vi wr, h.dif3 hx jx hu.2 hv.2 hw.2 ui vi wi]

end Cover

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre
