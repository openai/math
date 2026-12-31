module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit

/-!
# Scalar arrays

Bundling for compactness arguments like the site-array mass solve.
Like `Phase` but with one scalar per site.

Maximum and absolute maximum, on unbundled arrays.
Real-factor contraction estimates, compact fixed points, and propagation
of arcs to such fixed points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

namespace Wave
open Ultra ZoomCalc

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R] {U : Set X}

/-- Bundled liftable scalar array. -/
structure Reed where
  val : Site → K
  lifts : Lifts val

namespace Reed

instance : CoeFun Reed (fun _ => Site → K) := ⟨val⟩

@[ext] theorem ext {x y : Reed} (h : ∀ i, x i = y i) : x = y := by
  cases x; cases y; cases funext h; rfl

instance : Reps Reed (ℝ → ℝ) where
  Reads x f := ∀ ⦃i : Site⦄ ⦃y : Hy ℝ⦄, Reads i y → Reads (x i) (f y)
  exists_reads x := ⟨x.lifts.model, fun i _ hi => x.lifts.models (Set.mem_univ i) hi⟩
  unique h g := ext fun i => (h (.rep i)).uniq (g (.rep i))
  congr h g _ y hy := (h hy).congr (g.mono fun e => congrFun e y)

theorem reads_iff {x : Reed} {f : Hy (ℝ → ℝ)} :
    Reads x f ↔ ∀ ⦃i : Site⦄ ⦃y : Hy ℝ⦄, Reads i y → Reads (x i) (f y) := Iff.rfl

theorem lifts_eval : Lifts (fun p : Reed × Site => p.1 p.2) :=
  ⟨fun p => p.1 p.2, fun _ _ _ h => h.fst h.snd⟩

theorem liftsOn_iff (f : X → Reed) (U : Set X) :
    LiftsOn f U ↔ LiftsOn (fun p : X × Site => f p.1 p.2) {p | p.1 ∈ U} := by
  constructor
  · rintro ⟨g, h⟩
    exact ⟨fun p => g p.1 p.2, fun _ ha _ hx => h ha hx.fst hx.snd⟩
  · rintro ⟨g, h⟩
    exact ⟨fun x i => g (x, i), fun a ha _ hx i _ hy => h (a := (a,i)) ha (.pair hx hy)⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.reed {f : X → Reed} {i : X → Site}
    (hf : LiftsOn f U) (hi : LiftsOn i U) : LiftsOn (fun a => f a (i a)) U :=
  (hf.pair hi).post lifts_eval

private def expand (x : Reed) : Phase := ⟨fun i _ => x i, .pi fun _ => x.lifts⟩

private def project (φ : Phase) : Reed := ⟨fun i => φ i 0, φ.lifts.apply 0⟩

private theorem lifts_project : Lifts project :=
  (liftsOn_iff _ _).mpr ((Phase.lifts_eval.apply 0).restrict _)

theorem box_compact [GenericTheory] [TorusTheory] {a b : Site → K}
    (ha : Lifts a) (hb : Lifts b) :
    CompactZ {x : Reed | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
  let S := {φ : Phase | ∀ i c, φ i c ∈ Set.Icc (a i) (b i)}
  have hc : CompactZ S := Phase.box_compact (expand ⟨a, ha⟩) (expand ⟨b, hb⟩)
  have h : {x : Reed | ∀ i, x i ∈ Set.Icc (a i) (b i)} = project '' S := by
    ext x
    constructor
    · intro hx
      exact ⟨expand x, fun i _ => hx i, rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact fun i => hφ i 0
  rw [h]
  exact hc.image (lifts_project.restrict _)

end Reed

namespace Lock

/-- Maximum (if attained). -/
def peak (x : Site → K) : K := x (Classical.epsilon fun i => ∀ j, x j ≤ x i)

/-- Maximum norm (used on liftable arrays). -/
def size (x : Site → K) : K := peak (fun i => |x i|)

variable {x y : Site → K} {B : K}

theorem exists_peak (x : Site → K) : ∃ i, x i = peak x := ⟨_, rfl⟩

theorem peak_le (h : ∀ i, x i ≤ B) : peak x ≤ B := h _

theorem exists_size (x : Site → K) : ∃ i, |x i| = size x := exists_peak _

theorem size_le (h : ∀ i, |x i| ≤ B) : size x ≤ B := h _

theorem price_size {p : ℝ} (h : Price p x) : Price p (size x) :=
  (h _).abs

theorem size_nonneg (x : Site → K) : 0 ≤ size x := abs_nonneg _

section
variable [GenericTheory]

theorem le_peak (h : Lifts x) (i : Site) : x i ≤ peak x := by
  obtain ⟨j, -, hj⟩ := Site.compact.exists_isMaxOn Set.univ_nonempty h
  exact Classical.epsilon_spec (p := fun k => ∀ l, x l ≤ x k)
    ⟨j, fun _ => hj (Set.mem_univ _)⟩ i

theorem abs_le_size (h : Lifts x) (i : Site) : |x i| ≤ size x :=
  le_peak h.abs i

theorem size_price_iff {p : ℝ} (h : Lifts x) : Price p (size x) ↔ Price p x :=
  ⟨fun g i => g.of_abs_le ((abs_le_size h i).trans (le_abs_self _)),
   price_size⟩

theorem size_sub_le (hx : Lifts x) (hy : Lifts y) : size (x - y) ≤ size x + size y :=
  size_le fun i => (abs_sub _ _).trans (add_le_add (abs_le_size hx i) (abs_le_size hy i))

theorem size_sub_triangle (hx : Lifts x) (hy : Lifts y) {z : Site → K} (hz : Lifts z) :
    size (x - y) ≤ size (x - z) + size (z - y) :=
  size_le fun i => (abs_sub_le (x i) (z i) (y i)).trans
    (add_le_add (abs_le_size (hx.sub hz) i) (abs_le_size (hz.sub hy) i))

theorem eq_of_size_sub_nonpos (hx : Lifts x) (hy : Lifts y) (h : size (x - y) ≤ 0) :
    x = y := funext fun i =>
  sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_le_size (hx.sub hy) i).trans h))

variable {f : X → Site → K}

theorem liftsOn_peak
    (h : LiftsOn (Function.uncurry f) {p | p.1 ∈ U}) :
    LiftsOn (fun a => peak (f a)) U := by
  refine (h.mono fun _ hp => hp.1).maxOn Site.compact (fun a ha => ?_)
  have hl : Lifts (f a) :=
    h.comp (.pair (.const a) .id) (fun _ _ => ha)
  obtain ⟨i, hi⟩ := exists_peak (f a)
  refine ⟨⟨i, Set.mem_univ _, hi⟩, ?_⟩
  rintro _ ⟨j, -, rfl⟩
  exact le_peak hl j

theorem liftsOn_size
    (h : LiftsOn (Function.uncurry f) {p | p.1 ∈ U}) :
    LiftsOn (fun a => size (f a)) U :=
  liftsOn_peak h.abs

end

/-! ## Real-factor contractions -/

/-- A contracting step (not necessarily mapping into the same set).
The domain convention is to restrict to arrays known liftable. -/
structure Damps (θ : ℝ) (T : (Site → K) → Site → K) (s : Set (Site → K)) : Prop where
  nonneg : 0 ≤ θ
  lt : θ < 1
  input ⦃x : Site → K⦄ : x ∈ s → Lifts x
  output ⦃x : Site → K⦄ : x ∈ s → Lifts (T x)
  bound ⦃x : Site → K⦄ : x ∈ s → ∀ ⦃y⦄, y ∈ s → size (T x - T y) ≤ K.real θ * size (x - y)

namespace Damps

variable {θ p : ℝ} {T : (Site → K) → Site → K} {s : Set (Site → K)}

theorem mono (h : Damps θ T s) {s' : Set (Site → K)} (hs : s' ⊆ s) : Damps θ T s' where
  nonneg := h.nonneg
  lt := h.lt
  input _ hx := h.input (hs hx)
  output _ hx := h.output (hs hx)
  bound _ hx _ hy := h.bound (hs hx) (hs hy)

theorem nonnegK (h : Damps θ T s) : 0 ≤ K.real θ := by
  simpa only [map_zero] using K.real_strictMono.monotone h.nonneg

theorem ltK (h : Damps θ T s) : K.real θ < 1 := by
  simpa only [map_one] using K.real_strictMono h.lt

variable [GenericTheory]

theorem abs_bound (h : Damps θ T s) (hx : x ∈ s) (hy : y ∈ s) (i : Site) :
    |T x i - T y i| ≤ K.real θ * size (x - y) :=
  (abs_le_size ((h.output hx).sub (h.output hy)) i).trans (h.bound hx hy)

theorem price (h : Damps θ T s) (hx : x ∈ s) (hy : y ∈ s) (hp : Price p (x - y)) :
    Price p (T x - T y) := by
  have hs := price_size hp
  apply (size_price_iff ((h.output hx).sub (h.output hy))).mp
  apply Price.of_le _ (size_nonneg _) (h.bound hx hy)
  simpa only [zero_add] using (Price.real θ).mul hs

/-- Error estimate by residual. -/
theorem estimate (h : Damps θ T s) (hx : x ∈ s) (he : T x = x) (hy : y ∈ s) :
    size (x - y) ≤ size (T y - y) / K.real (1 - θ) := by
  rw [map_sub, map_one, le_div_iff₀ (sub_pos.mpr h.ltK), mul_comm, sub_mul, one_mul,
    sub_le_iff_le_add']
  have b := h.bound hx hy
  rw [he] at b
  exact (size_sub_triangle (h.input hx) (h.input hy) (h.output hy)).trans
    (add_le_add_left b _)

theorem of_residual (h : Damps θ T s) (hx : x ∈ s) (he : T x = x) (hy : y ∈ s)
    (hp : Price p (T y - y)) : Price p (x - y) := by
  have hs := price_size hp
  apply (size_price_iff ((h.input hx).sub (h.input hy))).mp
  apply Price.of_le _ (size_nonneg _) (h.estimate hx he hy)
  simpa only [sub_zero] using hs.div (ExactPrice.real (sub_pos.mpr h.lt).ne').low

theorem eq_of (h : Damps θ T s) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : size (x - y) ≤ size (T x - T y)) : x = y := by
  apply eq_of_size_sub_nonpos (h.input hx) (h.input hy)
  by_contra! he
  exact (hxy.trans (h.bound hx hy)).not_gt (mul_lt_of_lt_one_left he h.ltK)

theorem unique (h : Damps θ T s) (hx : x ∈ s) (ex : T x = x) (hy : y ∈ s) (ey : T y = y) :
    x = y :=
  h.eq_of hx hy (by rw [ex, ey])

theorem exists_fixed (h : Damps θ T s) (hne : s.Nonempty)
    (hc : CompactZ {x : Reed | x.val ∈ s}) (hm : Set.MapsTo T s s)
    (hl : LiftsOn (fun p : Reed × Site => T p.1.val p.2) {p | p.1.val ∈ s}) :
    ∃ x ∈ s, T x = x := by
  have hr : LiftsOn (fun x : Reed => size (T x.val - x.val)) {x | x.val ∈ s} :=
    liftsOn_size (hl.sub (Reed.lifts_eval.restrict _))
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, hx, g⟩ := hc.exists_isMinOn ⟨⟨y, h.input hy⟩, hy⟩ hr
  refine ⟨x.val, hx, h.eq_of (hm hx) hx ?_⟩
  exact g (show (⟨T x.val, h.output hx⟩ : Reed) ∈ _ from hm hx)

/-- Implicit interpolation for arrays, e.g. gas and mass solves.
Assume the step preserves arcs through a price neighborhood, with
no loss on the scale `p`. -/
theorem arc_fixed [ArcTheory] (p : ℝ) {T : K → (Site → K) → Site → K}
    {x : K → Site → K}
    (h : ∀ t ∈ delta, Damps θ (T t) s)
    (hx : ∀ t ∈ delta, x t ∈ s)
    (he : ∀ t ∈ delta, T t (x t) = x t)
    (hs : ∀ y, Lifts y → High p (y - x 0) → y ∈ s)
    (ha : ∀ y : K → Site → K, Arc y → (∀ t ∈ delta, Lifts (y t)) →
      (∀ t ∈ delta, High p (y t - x 0)) → Arc (fun t => T t (y t)))
    (hp : ∀ t ∈ delta, Price p (T t (x 0) - x 0)) :
    Arc x := by
  let d := {v : Site → K | Lifts v ∧ Price p v}
  let test (y : K → Site → K) := Arc y ∧ (∀ t ∈ delta, Lifts (y t)) ∧
    ∀ t ∈ delta, High p (y t - x 0)
  let res (i : Site) t z := T t z i - z i
  have xo := hx 0 zero_mem_delta
  have mem {y} (hy : test y) {t} (ht : t ∈ delta) : y t ∈ s :=
    hs _ (hy.2.1 t ht) (hy.2.2 t ht)
  have hi : ArcImplicitZ x d test res (fun _ => p) := {
    seed := ⟨fun _ => x 0,
      ⟨.const _, fun _ _ => (h 0 zero_mem_delta).input xo,
        fun _ _ => by rw [sub_self]; exact .zero⟩, rfl⟩
    step y hy v hv a aa am _ := by
      refine ⟨fun i => (hy.1 i).add (aa.smul (.const (v i))),
        fun t ht => (hy.2.1 t ht).add (.smul (.const (a t)) hv.1), fun t ht => ?_⟩
      rw [add_sub_right_comm]
      refine (hy.2.2 t ht).add ?_
      simpa only [zero_add] using (mem_delta.mp (am ht)).smul_price hv.2
    solution i t ht := sub_eq_zero.mpr (congrFun (he t ht) i)
    residual y hy i := (ha y hy.1 hy.2.1 hy.2.2 i).sub (hy.1 i)
    price y hy i t ht := by
      have py := (hy.2.2 t ht).price
      have g := (h t ht).price (mem hy ht) xo py
      exact ((g.sub_trans (hp t ht)).sub_trans py.sub_symm) i
    inverse y hy t ht q _ g := by
      refine ⟨.smul (.const (mon (-q))) (.sub ((h t ht).input (hx t ht)) (hy.2.1 t ht)), ?_⟩
      have u := (h t ht).of_residual (hx t ht) (he t ht) (mem hy ht) (p := p+q) g
      simpa only [add_comm p q, ← add_assoc, neg_add_cancel, zero_add] using
        (Price.mon (-q)).smul u }
  exact hi.arc_linear LinearMap.id (fun y hy => hy.1) (r := p) (fun _ hv => hv.2)

end Damps

end Lock

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
