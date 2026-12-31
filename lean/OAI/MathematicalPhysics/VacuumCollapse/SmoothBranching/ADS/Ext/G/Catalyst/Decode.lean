module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.CatalystTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import Mathlib.NumberTheory.Real.Irrational

/-!
# Integer lattices and reading a catalyst
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Integer lattices on Cartesian shapes

Use `snap`ping to work with canonical (eventually unique)
representatives. Includes real sums, permutation and encoding.
-/

section
namespace Plate

open ZoomCalc Ultra

variable [Zoom]

def Integer (x : ℝ) : Prop := ∃ z : ℤ, x = z

omit [Zoom] in
theorem Integer.snap {x : ℝ} (h : Integer x) : snapZ x = x := by
  obtain ⟨z, rfl⟩ := h
  rw [snapZ, Int.floor_eq_iff.mpr (show (z : ℝ) ≤ z+1/2 ∧ _ by constructor <;> linarith)]

/-- Exact representatives of integers. -/
structure Tally (a : K) (x : Hy ℝ) : Prop where
  reads : Reads a x
  int : Ev (Integer x)

namespace Tally

variable {a b : K} {x y : Hy ℝ}

theorem cast {z : Hy ℤ} (h : Reads a (↑z)) : Tally a (↑z) :=
  ⟨h, .of_forall ⟨z, rfl⟩⟩

theorem tally (ha : IntK a) : ∃ x : Hy ℝ, Tally a x :=
  let ⟨_, h⟩ := ha
  ⟨_, cast h⟩

theorem integer (h : Tally a x) : IntK a :=
  let ⟨_, e⟩ := ev_exists.mp h.int
  ⟨_, h.reads.congr e⟩

theorem congr (h : Tally a x) (e : Ev (x = y)) : Tally a y :=
  ⟨h.reads.congr e, (e.and h.int).mono fun ⟨g, t⟩ => g ▸ t⟩

theorem le (h : Tally a x) (k : Tally b y) (d : a ≤ b) : Ev (x ≤ y) := by
  obtain ⟨m, e⟩ := ev_exists.mp h.int
  obtain ⟨n, f⟩ := ev_exists.mp k.int
  have t := ((h.reads.congr e).le_int_iff (k.reads.congr f)).mp d
  filter_upwards [t, e, f] with i p r s
  rw [r, s]
  exact_mod_cast p

theorem unique (h : Tally a x) (k : Tally a y) : Ev (x = y) :=
  ((h.le k le_rfl).and (k.le h le_rfl)).mono fun ⟨p, q⟩ => p.antisymm q

theorem eq_iff (h : Tally a x) (k : Tally b y) : a = b ↔ Ev (x = y) :=
  ⟨fun e => h.unique (e.symm ▸ k), h.reads.eq k.reads⟩

theorem snap (ha : IntK a) (h : Reads a x) : Tally a (snapZ x) := by
  obtain ⟨m, k⟩ := ha
  apply (cast k).congr
  have l := k.ev_lt (h.add (.real (1/2))) (lt_add_of_pos_right a
    (by simpa using K.real_strictMono (by norm_num : (0:ℝ) < 1/2)))
  have u := (h.add (.real (1/2))).ev_lt (k.add .one) (by rw [map_div₀, map_one, map_ofNat]; linarith)
  filter_upwards [l, u] with i p q
  rw [snapZ, Int.floor_eq_iff.mpr ⟨p.le, q⟩]

theorem fixed (h : Tally a x) : Ev (snapZ x = x) :=
  h.int.mono fun t => t.snap

theorem add (h : Tally a x) (k : Tally b y) : Tally (a+b) (x+y) :=
  ⟨h.reads.add k.reads, (h.int.and k.int).mono
    fun ⟨⟨m, e⟩, ⟨n, f⟩⟩ => ⟨m+n, by rw [e, f, Int.cast_add]⟩⟩

theorem sub (h : Tally a x) (k : Tally b y) : Tally (a-b) (x-y) :=
  ⟨h.reads.sub k.reads, (h.int.and k.int).mono
    fun ⟨⟨m, e⟩, ⟨n, f⟩⟩ => ⟨m-n, by rw [e, f, Int.cast_sub]⟩⟩

theorem neg (h : Tally a x) : Tally (-a) (-x) :=
  ⟨h.reads.neg, h.int.mono fun ⟨m, e⟩ => ⟨-m, by rw [e, Int.cast_neg]⟩⟩

theorem mul (h : Tally a x) (k : Tally b y) : Tally (a*b) (x*y) :=
  ⟨h.reads.mul k.reads, (h.int.and k.int).mono
    fun ⟨⟨m, e⟩, ⟨n, f⟩⟩ => ⟨m*n, by rw [e, f, Int.cast_mul]⟩⟩

theorem nat (n : ℕ) : Tally (↑n) (↑n) :=
  ⟨.natCast n, .of_forall ⟨n, (Int.cast_natCast _).symm⟩⟩

theorem zero : Tally 0 0 := by simpa using nat 0
theorem one : Tally 1 1 := by simpa using nat 1
theorem two : Tally 2 2 := by simpa using nat 2

theorem between {z : Hy ℝ} (h : Reads a x) (k : Reads b y)
    (l : Ev (x ≤ z)) (u : Ev (z ≤ y)) : Moderate z := by
  have d : Moderate (z-x) :=
    (k.sub h).moderate.of_bound (.of_le (l.mono fun t => sub_nonneg.mpr t)
      (u.mono fun t => by gcongr))
  simpa using d.add h.moderate

theorem floor (h : Tally a x) : Tally a (↑⌊x⌋) :=
  h.congr (h.int.mono fun ⟨m, e⟩ => by rw [e, Int.floor_intCast])

end Tally

structure Span (a b : K) (x y : Hy ℤ) : Prop where
  lo : Reads a (↑x)
  hi : Reads b (↑y)

variable {a b : K} {x y : Hy ℤ}

theorem Span.index {c : K} {z : Hy ℤ} (h : Span a b x y) (r : Reads c (↑z)) :
    c ∈ (gridBoxZ a b).set ↔ Ev (z ∈ Finset.Icc x y) := by
  have i : IntK c := ⟨_, r⟩
  simp only [mem_gridBoxZ_set_k, i, true_and, h.lo.le_int_iff r, r.le_int_iff h.hi,
    Finset.mem_Icc, ev_and]

theorem Span.inhabits {z : Hy ℤ} (h : Span a b x y) (v : Ev (z ∈ Finset.Icc x y)) :
    ∃ c ∈ (gridBoxZ a b).set, Reads c (↑z) := by
  have m : Moderate (↑z) :=
    Tally.between h.lo h.hi (v.mono fun t => by exact_mod_cast (Finset.mem_Icc.mp t).1)
      (v.mono fun t => by exact_mod_cast (Finset.mem_Icc.mp t).2)
  obtain ⟨c, r⟩ := m.exists_value
  exact ⟨_, (h.index r).mpr v, r⟩

theorem Span.floors {c : K} {r : Hy ℝ} (h : Span a b x y) (hc : c ∈ (gridBoxZ a b).set)
    (t : Tally c r) : Ev (⌊r⌋ ∈ Finset.Icc x y) :=
  (h.index t.floor.reads).mp hc

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem Span.sum [IntegrationTheory] (h : Span a b x y)
    {f : K → B} {g : Hy (ℤ → S)}
    (hf : ∀ ⦃c⦄, c ∈ (gridBoxZ a b).set → ∀ ⦃z : Hy ℤ⦄, Reads c (↑z) → Reads (f c) (g z)) :
    Reads (integralZ (gridBoxZ a b) f) (∑ z ∈ Finset.Icc x y, g z) := by
  have model : ModelsOn f (fun r => g ⌊r+1/2⌋) (gridBoxZ a b).set := by
    intro c hc r hr
    exact hf hc (Tally.snap (mem_gridBoxZ_set_k.mp hc).1 hr).reads
  refine (reads_gridBoxZ_k model h.lo h.hi).congr (.of_forall ?_)
  exact Finset.sum_congr rfl fun z _ =>
    congrArg g (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩)

/-! ### Lattices -/

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

def Exact (a : A) (x : Hy R) :=
  ∀ i, Tally (Cart.coord a i) (RepsCart.coord (A := A) x i)

variable {c d : A} {u v : Hy R}

theorem Exact.reads (h : Exact c u) : Reads c u :=
  RepsCart.reads_iff.mpr fun i => (h i).reads

theorem Exact.integer (h : Exact c u) : CartInt c :=
  fun i => (h i).integer

theorem Exact.unique (h : Exact c u) (k : Exact c v) : Ev (u = v) := by
  have t : Ev (∀ i, RepsCart.coord (A := A) u i = RepsCart.coord (A := A) v i) :=
    Filter.eventually_all.mpr fun i => (h i).unique (k i)
  exact t.mono fun p => (RepsCart.coord (A := A)).injective (funext p)

theorem Exact.congr (h : Exact c u) (e : Ev (u = v)) : Exact c v :=
  fun i => (h i).congr (e.mono fun t => congrArg (fun r : R => RepsCart.coord (A := A) r i) t)

theorem Exact.pair {b : B} {y : Hy S} (h : Exact c u) (k : Exact b y) :
    Exact (c, b) (u, y) := by
  rintro (i | i)
  · exact h i
  · exact k i

theorem Exact.fst {p : A × B} {z : Hy (R × S)} (h : Exact p z) : Exact p.1 z.1 :=
  fun i => h (.inl i)

theorem Exact.snd {p : A × B} {z : Hy (R × S)} (h : Exact p z) : Exact p.2 z.2 :=
  fun i => h (.inr i)

theorem Exact.pi {ι : Type} [Finite ι] {a : ι → A} {x : Hy (ι → R)}
    (h : ∀ i, Exact (a i) (x i)) : Exact a x :=
  fun ⟨i, j⟩ => h i j

theorem Tally.exact {x : Hy ℝ} (h : Tally a x) : Exact a x := fun _ => h
theorem Exact.tally {x : Hy ℝ} (h : Exact a x) : Tally a x := h ()

variable (A) in
def snap (x : R) : R :=
  (RepsCart.coord (A := A)).symm (fun i => snapZ (RepsCart.coord (A := A) x i))

theorem snapped (hc : CartInt c) (h : Reads c u) : Exact c (snap A u) := by
  intro i
  simp only [snap, LinearEquiv.apply_symm_apply]
  exact Tally.snap (hc i) (RepsCart.reads_iff.mp h i)

theorem exact_of_int (h : CartInt c) : ∃ u : Hy R, Exact c u :=
  ⟨_, snapped h (.rep _)⟩

variable (A) in
def floorVec (x : R) : Cart.Index A → ℤ :=
  fun i => ⌊RepsCart.coord (A := A) x i⌋

variable (A) in
def uncode (z : Cart.Index A → ℤ) : R :=
  (RepsCart.coord (A := A)).symm (fun i => (z i : ℝ))

theorem uncode_coord (z : Cart.Index A → ℤ) :
    RepsCart.coord (A := A) (uncode A z) = fun i => (z i : ℝ) :=
  LinearEquiv.apply_symm_apply ..

theorem uncode_inj : Function.Injective (uncode A) := by
  intro z w e
  have := congrArg (RepsCart.coord (A := A)) e
  rw [uncode_coord, uncode_coord] at this
  exact funext fun i => Int.cast_injective (congrFun this i)

variable (A) in
open Classical in
def codes (x y : R) : Finset (Cart.Index A → ℤ) :=
  letI := Fintype.ofFinite (Cart.Index A)
  Finset.Icc (floorVec A x) (floorVec A y)

variable (A) in
def points (x y : R) : Finset R :=
  (codes A x y).map ⟨uncode A, uncode_inj⟩

theorem mem_codes {x y : R} {z} :
    z ∈ codes A x y ↔
      ∀ i, z i ∈ Finset.Icc (floorVec A x i) (floorVec A y i) := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  simp only [codes, Finset.mem_Icc, forall_and]
  rfl

structure Panel (a b : A) (x y : Hy R) : Prop where
  lo : Exact a x
  hi : Exact b y

theorem panel_exists (h : CartInt c) (k : CartInt d) :
    ∃ u v : Hy R, Panel c d u v :=
  let ⟨_, g⟩ := exact_of_int h
  let ⟨_, f⟩ := exact_of_int k
  ⟨_, _, g, f⟩

namespace Panel

theorem span (p : Panel c d u v) (i) :
    Span (Cart.coord c i) (Cart.coord d i) (floorVec A u i) (floorVec A v i) :=
  ⟨(p.lo i).floor.reads, (p.hi i).floor.reads⟩

theorem point (p : Panel c d u v) {a : A} {x : Hy R}
    (ha : a ∈ (gridBoxZ c d).set) (h : Exact a x) : Ev (x ∈ points A u v) := by
  obtain ⟨i, l, g⟩ := mem_gridBoxZ_set.mp ha
  have m (j) : Ev (floorVec A x j ∈ Finset.Icc (floorVec A u j) (floorVec A v j)) :=
    (p.span j).floors (mem_gridBoxZ_set_k.mpr ⟨i j, l j, g j⟩) (h j)
  have t : Ev (floorVec A x ∈ codes A u v) := by
    simp only [mem_codes]
    exact Filter.eventually_all.mpr m
  have hx : Exact a (uncode A (floorVec A x)) := by
    intro j
    simp only [uncode_coord]
    exact (h j).floor
  filter_upwards [t, hx.unique h] with k hk e
  exact Finset.mem_map.mpr ⟨_, hk, e⟩

theorem sound (p : Panel c d u v) {x : Hy R} (hx : Ev (x ∈ points A u v)) :
    ∃ a ∈ (gridBoxZ c d).set, Exact a x := by
  obtain ⟨z, hz⟩ := ev_exists.mp (show Ev (∃ z ∈ codes A u v, uncode A z = x) from
    hx.mono fun g => Finset.mem_map.mp g)
  choose a ma ra using fun i => (p.span i).inhabits (z := z i)
    (hz.mono fun g => mem_codes.mp g.1 i)
  simp only [mem_gridBoxZ_set_k] at ma
  refine ⟨Cart.coord.symm a, mem_gridBoxZ_set.mpr ?_, Exact.congr ?_ (hz.mono fun g => g.2)⟩
  · simp only [CartInt, Cart.LE, LinearEquiv.apply_symm_apply]
    exact ⟨fun i => (ma i).1, fun i => (ma i).2.1, fun i => (ma i).2.2⟩
  · intro i
    simp only [uncode_coord, LinearEquiv.apply_symm_apply]
    exact Tally.cast (ra i)

variable {f : A → B} {g : Hy (R → S)}

omit [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S] in
theorem model
    (h : ∀ ⦃a⦄, a ∈ (gridBoxZ c d).set → ∀ ⦃x : Hy R⦄, Exact a x → Reads (f a) (g x)) :
    ModelsOn f (g ∘ snap A) (gridBoxZ c d).set :=
  fun _ ha _ hr => h ha (snapped (mem_gridBoxZ_set.mp ha).1 hr)

theorem sum [IntegrationTheory] (p : Panel c d u v)
    (h : ∀ ⦃a⦄, a ∈ (gridBoxZ c d).set → ∀ ⦃x : Hy R⦄, Exact a x → Reads (f a) (g x)) :
    Reads (integralZ (gridBoxZ c d) f) (∑ x ∈ points A u v, g x) := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  let L := Cart.coord (A := A)
  let E := RepsCart.coord (A := A) (R := R)
  have k : ModelsOn (fun a => f (L.symm a)) (fun x => g (snap A (E.symm x)))
      (gridBoxZ (L c) (L d)).set := by
    intro a ha x hx
    apply model h
    · exact Cart.reindex_coord.mem_gridBox_iff.mp
        (by rwa [LinearEquiv.apply_symm_apply])
    · rw [RepsCart.reads_iff]
      simp only [L, E, LinearEquiv.apply_symm_apply]
      exact hx
  have e := gridBoxZ_reindex (a := L c) (b := L d) (f := f) Cart.reindex_coord.symm
    (by simpa [L] using (model h).lifts)
  simp only [L, LinearEquiv.symm_apply_apply] at e
  rw [← e]
  have r := reads_gridBoxZ_pi (a' := floorVec A u) (b' := floorVec A v)
    k (fun i => (p.span i).lo) (fun i => (p.span i).hi)
  refine r.congr (.of_forall ?_)
  intro _
  rw [points, Finset.sum_map]
  refine Finset.sum_congr rfl fun z _ => congrArg g ?_
  change snap A (uncode A z) = uncode A z
  rw [snap, uncode_coord]
  exact congrArg E.symm (funext fun i => Integer.snap ⟨_, rfl⟩)

theorem mass [IntegrationTheory] (p : Panel c d u v) :
    Tally (gridBoxZ c d).mass (points A u v).card := by
  refine ⟨?_, .of_forall ⟨_, (Int.cast_natCast _).symm⟩⟩
  simpa [integralZ_const] using p.sum (f := fun _ => (1:K)) (g := fun _ => (1:ℝ))
    (fun _ _ _ _ => .one)

end Panel

theorem invol [IntegrationTheory] (hc : CartInt c) (hd : CartInt d)
    {f : A → B} (hf : LiftsOn f (gridBoxZ c d).set)
    {φ : A → A} (h : LiftsOn φ (gridBoxZ c d).set)
    (k : ∀ a ∈ (gridBoxZ c d).set, φ a ∈ (gridBoxZ c d).set ∧ φ (φ a) = a) :
    integralZ (gridBoxZ c d) (fun x => f (φ x)) = integralZ (gridBoxZ c d) f := by
  obtain ⟨u, v, p⟩ := panel_exists hc hd
  obtain ⟨g, hg⟩ := hf
  obtain ⟨ψ, hψ⟩ := h
  let q : Hy (R → R) := fun x => snap A (ψ x)
  have qp {a} (ha : a ∈ (gridBoxZ c d).set) {x : Hy R} (hx : Exact a x) :
      Exact (φ a) (q x) := snapped (mem_gridBoxZ_set.mp (k a ha).1).1 (hψ ha hx.reads)
  have ev : Ev (∀ x ∈ points A u v, q x ∈ points A u v ∧ q (q x) = x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨a, ha, t⟩ := p.sound hx
    obtain ⟨m, e⟩ := k a ha
    have j := qp ha t
    have j' := qp m j
    rw [e] at j'
    exact (p.point m j).and (j'.unique t)
  have rhs := p.sum (f := f) (g := g) (fun _ ha _ hx => hg ha hx.reads)
  have lhs := p.sum (f := fun a => f (φ a)) (g := fun x => g (q x))
    (fun a ha _ hx => hg (k a ha).1 (qp ha hx).reads)
  apply lhs.eq rhs
  filter_upwards [ev] with i e
  refine Finset.sum_bij (fun x _ => q x) (fun x hx => (e x hx).1) ?_
    (fun x hx => ⟨_, (e x hx).1, (e x hx).2⟩) (fun _ _ => rfl)
  exact fun x hx y hy d => (e x hx).2.symm.trans ((congrArg q d).trans (e y hy).2)

/-! ### Encoding -/

open Classical

theorem eq_flags {X Y : Type} [Reps X Y] {U : Set X} {f g : X → K}
    (hf : LiftsOn f U) (hg : LiftsOn g U)
    (i : ∀ x ∈ U, IntK (f x)) (j : ∀ x ∈ U, IntK (g x)) :
    Flags (fun x => decide (f x = g x)) U := by
  obtain ⟨r, h⟩ := hf
  obtain ⟨s, k⟩ := hg
  refine ⟨fun x => decide (snapZ (r x) = snapZ (s x)), fun {x} hx _ hy => ?_⟩
  have t := (Tally.snap (i x hx) (h hx hy)).eq_iff (Tally.snap (j x hx) (k hx hy))
  by_cases e : f x = g x
  · exact (t.mp e).mono fun z => by simp [e, z]
  · exact (ev_not.mpr (mt t.mpr e)).mono fun z => by simpa [e] using z

/- Enumeration on the real side, with positive ordinal numbers. -/

omit [Zoom] in
theorem numbering {X : Type} (S : Finset X) :
    ∃ t : X → ℝ, (∀ x ∈ S, Integer (t x) ∧ t x ∈ Set.Icc 1 (S.card : ℝ)) ∧
      Set.InjOn t S := by
  let e := Fintype.equivFin ↥S
  let t x : ℝ := if h : x ∈ S then ((e ⟨x, h⟩).val+1 : ℕ) else 0
  refine ⟨t, fun x hx => ?_, fun x hx y hy eq => ?_⟩
  · rw [show t x = _ from dite_eq_left hx]
    refine ⟨⟨_, (Int.cast_natCast _).symm⟩, ?_, ?_⟩
    · exact_mod_cast Nat.succ_pos _
    · have r : (e ⟨x, hx⟩).val + 1 ≤ S.card := by
        simpa using (e ⟨x, hx⟩).isLt
      exact_mod_cast r
  · change x ∈ S at hx
    change y ∈ S at hy
    simp [t, hx, hy] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))

theorem encoding [IntegrationTheory] (hc : CartInt c) (hd : CartInt d) :
    ∃ t : A → K,
      LiftsOn t (gridBoxZ c d).set ∧
      (∀ a ∈ (gridBoxZ c d).set, IntK (t a) ∧ t a ∈ Set.Icc 1 (gridBoxZ c d).mass) ∧
      Set.InjOn t (gridBoxZ c d).set := by
  obtain ⟨u, v, p⟩ := panel_exists hc hd
  let S : Hy (Finset R) := points A u v
  let f : Hy (R → ℝ) := (numbering S).choose
  have make (a : A) : ∃ z : K, a ∈ (gridBoxZ c d).set →
      (IntK z ∧ z ∈ Set.Icc 1 (gridBoxZ c d).mass) ∧
      ∀ ⦃x : Hy R⦄, Exact a x → Tally z (f x) := by
    by_cases ha : a ∈ (gridBoxZ c d).set
    swap
    · exact ⟨0, fun h => (ha h).elim⟩
    obtain ⟨x, hx⟩ := exact_of_int (mem_gridBoxZ_set.mp ha).1
    have e : Ev (Integer (f x) ∧ 1 ≤ f x ∧ f x ≤ S.card) :=
      (p.point ha hx).mono fun h => (numbering S).choose_spec.1 _ h
    obtain ⟨i, g⟩ := ev_and.mp e
    obtain ⟨l, r⟩ := ev_and.mp g
    obtain ⟨z, hz⟩ := (Tally.between .one p.mass.reads l r).exists_value
    have k : Tally z (f x) := ⟨hz, i⟩
    exact ⟨z, fun _ => ⟨⟨k.integer, Reads.one.le hz l, hz.le p.mass.reads r⟩,
      fun _ hy => k.congr ((hx.unique hy).mono fun q => congrArg f q)⟩⟩
  choose t ht using make
  refine ⟨t, (Panel.model (fun a ha _ hx => ((ht a ha).2 hx).reads)).lifts,
    fun a ha => (ht a ha).1, fun a ha b hb eq => ?_⟩
  obtain ⟨x, hx⟩ := exact_of_int (mem_gridBoxZ_set.mp ha).1
  obtain ⟨y, hy⟩ := exact_of_int (mem_gridBoxZ_set.mp hb).1
  have e := (Tally.eq_iff ((ht a ha).2 hx) ((ht b hb).2 hy)).mp eq
  apply hx.reads.eq hy.reads
  filter_upwards [p.point ha hx, p.point hb hy, e] with j
  exact fun g h k => (numbering S).choose_spec.2 g h k

theorem coder [IntegrationTheory] (hc : CartInt c) (hd : CartInt d) :
    let S := (gridBoxZ c d).set
    let b := (gridBoxZ c d).mass + 1
    0 < b ∧ IntK b ∧
    ∃ (t : A → K) (r : K → A × K), LiftsOn t S ∧ LiftsOn r {i | IntK i} ∧
      (∀ x ∈ S, IntK (t x) ∧ t x ∈ Set.Icc 1 b ∧ r (t x) = (x, 1)) ∧
      ∀ i, ((r i).2 = 1 ∧ (r i).1 ∈ S ∧ t (r i).1 = i) ∨ (r i).2 = 0 := by
  intro S b
  obtain ⟨_, _, p⟩ := panel_exists hc hd
  obtain ⟨t, L, k, h⟩ := encoding hc hd
  let f i x := if i = t x then (x, (1:K)) else (0, 0)
  let r i := integralZ (gridBoxZ c d) (f i)
  have re x (hx : x ∈ S) : r (t x) = (x, 1) := by
    unfold r
    rw [gridBoxZ_eq_single hx]
    · exact ite_eq_left rfl
    · exact fun y hy n => ite_eq_right fun e => n (h hy hx e.symm)
  refine ⟨add_pos_of_nonneg_of_pos (gridBoxZ_mass_nonneg _ _) zero_lt_one,
    p.mass.integer.add .one, t, r, L, ?_, ?_, ?_⟩
  · apply liftsOn_gridBoxZ (.const c) (.const d) (fun _ _ => hc) (fun _ _ => hd)
    refine (eq_flags (X := K × A) LiftsOn.id.fst (L.comp LiftsOn.id.snd (fun _ g => g.2))
      (fun _ g => g.1) (fun _ g => (k _ g.2).1)).split ?_
    rintro (_|_)
    · exact (LiftsOn.const (0, 0)).congr fun _ g => (ite_eq_right (of_decide_eq_false g.2)).symm
    · exact (LiftsOn.id.snd.pair (.const _)).congr fun _ g => (ite_eq_left (of_decide_eq_true g.2)).symm
  · intro x hx
    obtain ⟨i, l, u⟩ := k x hx
    exact ⟨i, ⟨l, u.trans (lt_add_one _).le⟩, re _ hx⟩
  · intro i
    by_cases g : ∃ x ∈ S, i = t x
    · obtain ⟨x, hx, rfl⟩ := g
      rw [re x hx]
      exact .inl ⟨rfl, hx, rfl⟩
    · have z : r i = 0 := (integralZ_congr
        (g := fun _ => 0) (fun x hx => ite_eq_right fun e => g ⟨x, hx, e⟩)).trans (integralZ_zero _)
      exact .inr (z ▸ rfl)

end

theorem badge [IntegrationTheory] {c d : WSlot K} {fee : ℝ} (hf : fee ≤ 0)
    (hc : CartInt c) (hd : CartInt d) (hm : Price fee (gridBoxZ c d).mass) :
    Nonempty (Badge (gridBoxZ c d).set fee) := by
  obtain ⟨pos, int, t, r, L, k, a, b⟩ := coder hc hd
  exact ⟨⟨_, pos, int, hm.add (Price.one.mono hf), t, _, _, L, k.fst, k.snd,
    fun hx => (a _ hx).1, fun hx => (a _ hx).2.1,
    fun hx => congrArg Prod.fst (a _ hx).2.2,
    fun hx => congrArg Prod.snd (a _ hx).2.2, b⟩⟩

end Plate
end

/-!
# Reading a catalyst
-/

open ZoomCalc Ultra Plate

variable [Zoom]

/-- First pass relating a real and semantic catalyst.
Once checking succeeds, use `Stamp`. -/
structure Header (r : ℝ) (raw : Hy (Catalyst ℝ)) (c : Catalyst K) : Prop where
  good : Ev (raw.GoodR (freqR r))
  offset : Reads c.offset raw.offset
  count : Tally c.count raw.count
  mirrors : Tally c.mirrors raw.mirrors
  cap : Tally c.cap raw.cap
  band : Tally c.band raw.band

variable {r : ℝ} {raw : Hy (Catalyst ℝ)} {c : Catalyst K}
  {i j z : K} {x y : Hy ℝ}

namespace Header

theorem create (g : Ev (raw.GoodR (freqR r)))
    (o : Reads c.offset raw.offset) (n : Reads c.count raw.count)
    (m : Reads c.mirrors raw.mirrors) (cp : Reads c.cap raw.cap) (b : Reads c.band raw.band) :
    Header r raw c :=
  let k (x : ℝ) (h : ∃ n : ℤ, ↑n = x) : Integer x :=
    h.imp fun _ hx => hx.symm
  ⟨g, o, ⟨n, g.mono fun t => k _ t.count_int⟩, ⟨m, g.mono fun t => k _ t.mirrors_int⟩,
    ⟨cp, g.mono fun t => k _ t.cap_int⟩, ⟨b, g.mono fun t => k _ t.band_int⟩⟩

theorem rack {z : K} (t : Tally z x) : Span 0 (z-1) 0 (⌊x⌋-1) := by
  constructor
  · simp only [Int.cast_zero]; exact .zero
  · simp only [Int.cast_sub, Int.cast_one]
    exact t.floor.reads.sub .one

theorem dils (h : Header r raw c) : Span 0 (c.count-1) 0 (⌊raw.count⌋-1) :=
  rack h.count

theorem row (h : Header r raw c) : Span 0 (c.mirrors-1) 0 (⌊raw.mirrors⌋-1) :=
  rack h.mirrors

theorem ids (h : Header r raw c) :
    Span 0 (2*c.mirrors-1) 0 (2*⌊raw.mirrors⌋-1) := by
  constructor
  · simp only [Int.cast_zero]; exact .zero
  · simp only [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_ofNat]
    exact ((Tally.two.mul h.mirrors.floor).sub .one).reads

theorem side (h : Header r raw c) :
    Span (-c.band) c.band (-⌊raw.band⌋) ⌊raw.band⌋ := by
  exact ⟨by simp only [Int.cast_neg]; exact h.band.floor.reads.neg, h.band.floor.reads⟩

theorem offset_pos (h : Header r raw c) : 0 ≤ c.offset :=
  h.offset.nonneg (h.good.mono fun t => t.offset_nonneg)

theorem count_ge (h : Header r raw c) : 1 ≤ c.count :=
  Reads.one.le h.count.reads (h.good.mono fun t => t.count_ge)

theorem mirrors_ge (h : Header r raw c) : 1 ≤ c.mirrors :=
  Reads.one.le h.mirrors.reads (h.good.mono fun t => t.mirrors_ge)

theorem floor_eq (tx : Tally z x) : Ev ((⌊x⌋ : ℝ) = x) :=
  tx.floor.unique tx

theorem factor_bound (h : Header r raw c)
    (hd : i ∈ c.dilations.set) (tx : Tally i x) : Ev (raw.factor x ∈ Set.Icc 1 2) := by
  filter_upwards [h.good, h.dils.floors hd tx, floor_eq tx] with k g d e
  simpa only [e] using g.factor_mem _ d

theorem weight_bound (h : Header r raw c) {b : Hy ℝ} (hub : Ev (raw.BoundR b))
    (hd : i ∈ c.dilations.set) (tx : Tally i x) : Ev (|raw.weight x| ≤ b) := by
  filter_upwards [hub, h.dils.floors hd tx, floor_eq tx] with k g d e
  simpa only [e] using g.weight_le _ d

theorem amp_bound (h : Header r raw c) {b : Hy ℝ} (hub : Ev (raw.BoundR b))
    (hd : i ∈ c.idSet) (tx : Tally i x) (t) : Ev (|raw.amp x t| ≤ b) := by
  filter_upwards [hub, h.ids.floors hd tx, floor_eq tx] with k g d e
  simpa only [e] using g.amp_le _ d t

end Header

structure Stamp (r : ℝ) (raw : Hy (Catalyst ℝ)) (c : Catalyst K) : Prop
    extends Header r raw c where
  fits : c.Fits raw

namespace Stamp

theorem create (g : Ev (raw.GoodR (freqR r))) (h : c.Fits raw) : Stamp r raw c :=
  ⟨Header.create g h.offset h.count h.mirrors h.cap h.band, h⟩

theorem factor (h : Stamp r raw c) (hd : i ∈ c.dilations.set) (tx : Tally i x) :
    Reads (c.factor i) (raw.factor x) :=
  (h.fits.factor hd tx.reads).congr (tx.fixed.mono fun e => congrArg raw.factor e)

theorem weight (h : Stamp r raw c) (hd : i ∈ c.dilations.set) (tx : Tally i x) :
    Reads (c.weight i) (raw.weight x) :=
  (h.fits.weight hd tx.reads).congr (tx.fixed.mono fun e => congrArg raw.weight e)

theorem amp (h : Stamp r raw c) (hd : i ∈ c.idSet) (tx : Tally i x) :
    Reads (c.amp i) (raw.amp x) :=
  (h.fits.amp hd tx.reads).congr (tx.fixed.mono fun e => congrArg raw.amp e)

theorem factor_mem (h : Stamp r raw c) (hd : i ∈ c.dilations.set) :
    c.factor i ∈ Set.Icc 1 2 := by
  obtain ⟨x, t⟩ := Tally.tally (mem_gridBoxZ_set_k.mp hd).1
  have k := h.factor hd t
  have b := h.factor_bound hd t
  exact ⟨Reads.one.le k (b.mono fun e => e.1), k.le Tally.two.reads (b.mono fun e => e.2)⟩

theorem factor_ne (h : Stamp r raw c) (hd : i ∈ c.dilations.set) : c.factor i ≠ 0 :=
  (zero_lt_one.trans_le (h.factor_mem hd).1).ne'

theorem rate (h : Stamp r raw c) (hd : i ∈ c.dilations.set)
    (tx : Tally i x) (hy : Reads z y) : Reads (c.rate z i) (raw.rate y x) :=
  (.add (.div .one ((h.factor hd tx).pow _) (pow_ne_zero _ (h.factor_ne hd))) (h.offset.mul hy))

inductive Prize (c : Catalyst K) : K → Prop
  | offset : Prize c c.offset
  | count : Prize c c.count
  | mirrors : Prize c c.mirrors
  | weight {i : K} : i ∈ c.dilations.set → Prize c (c.weight i)
  | amp {i : K} : i ∈ c.idSet → ∀ t, Prize c (c.amp i t)

theorem award (h : Stamp r raw c) (q : ℝ) (b : Ev (raw.BoundR (freqR r ^ q)))
    (k : Prize c z) : Price (-(r*q)) z := by
  rw [← mul_neg]
  apply Price.of_mon
  cases k with
  | offset =>
    rw [abs_of_nonneg h.offset_pos]
    exact h.offset.le (reads_pow r q) (b.mono fun e => e.offset_le)
  | count =>
    rw [abs_of_nonneg (zero_le_one.trans h.count_ge)]
    exact h.count.reads.le (reads_pow r q) (b.mono fun e => e.count_le)
  | mirrors =>
    rw [abs_of_nonneg (zero_le_one.trans h.mirrors_ge)]
    exact h.mirrors.reads.le (reads_pow r q) (b.mono fun e => e.mirrors_le)
  | weight hd =>
    obtain ⟨w, t⟩ := Tally.tally (mem_gridBoxZ_set_k.mp hd).1
    exact (h.weight hd t).abs.le (reads_pow r q) (h.weight_bound b hd t)
  | amp hd i =>
    obtain ⟨w, t⟩ := Tally.tally (mem_gridBoxZ_set_k.mp hd).1
    exact (h.amp hd t i).abs.le (reads_pow r q) (h.amp_bound b hd t i)

theorem paid (q : ℝ) (t : Tally z x)
    (v : Ev (x ∈ Set.Icc (freqR r ^ q) (2 * freqR r ^ q))) :
    0 < z ∧ ExactPrice (-(r*q)) z := by
  have lo := (reads_pow r q).le t.reads (v.mono fun e => e.1)
  have hi := t.reads.le (Tally.two.reads.mul (reads_pow r q)) (v.mono fun e => e.2)
  have p := (mon_pos _).trans_le lo
  have cost := (Price.ofNat 2).mul (Price.mon (r * -q))
  rw [zero_add] at cost
  rw [← mul_neg]
  exact ⟨p, cost.of_abs_le (by rw [abs_of_pos p]; exact hi.trans (le_abs_self _)),
    (ExactPrice.mon _).low.of_abs_le (by rwa [abs_of_pos (mon_pos _), abs_of_pos p])⟩

theorem sound (h : Stamp r raw c) : c.Good r := by
  obtain ⟨cp, cs⟩ := paid (r:=r) (3*σG) h.cap (h.good.mono fun t => t.cap_mem)
  obtain ⟨bp, bs⟩ := paid (r:=r) (1/1000) h.band (h.good.mono fun t => t.band_mem)
  rw [← mul_div_assoc, mul_one] at bs
  have k : ∀ {z}, Prize c z → Price (-(r*τG)) z :=
    fun {_} => h.award _ (h.good.mono fun t => t.bound)
  refine ⟨h.offset_pos, h.count_ge, h.count.integer, h.mirrors_ge, h.mirrors.integer,
    cp, h.cap.integer, cs, bp, h.band.integer, bs, fun _ => h.factor_mem,
    h.fits.factor.lifts, h.fits.weight.lifts, h.fits.amp.lifts, fun i => ?_,
    k .offset, k .count, k .mirrors, fun _ hd => k (.weight hd),
    fun _ hd t => k (.amp hd t)⟩
  have t : (0 : K) ∈ c.idSet :=
    mem_gridBoxZ_set_k.mpr ⟨.zero, le_rfl, by linarith [h.mirrors_ge]⟩
  exact (h.amp t .zero i).eq .one (h.good.mono fun g => g.amp_zero i)

/-! ### Sharpness -/

theorem zpow_reads (t : Reads z x) (hn : z ≠ 0) (p : ℤ) : Reads (z ^ p) (x ^ p) := by
  cases p with
  | ofNat n => simpa using t.pow n
  | negSucc n => simpa [zpow_negSucc] using (t.pow (n+1)).inv (pow_ne_zero _ hn)

theorem interp [IntegrationTheory] (h : Stamp r raw c)
    {s : Hy ℝ} (f : ∀ n, Ev (raw.FineR n (freqR r) s)) (p : ℤ) :
    (∫ᶻ i, c.weight i * c.factor i ^ p ∂c.dilations) = if p = -2 then 1 else 0 := by
  have lhs := h.dils.sum (f := fun i => c.weight i * c.factor i ^ p)
    (g := fun j => raw.weight j * raw.factor j ^ p)
    (fun _ hd _ tx => (h.weight hd (.cast tx)).mul
      (zpow_reads (h.factor hd (.cast tx)) (h.factor_ne hd) p))
  have rhs : Reads (if p = -2 then (1:K) else 0) (if p = -2 then (1:ℝ) else 0) := by
    by_cases k : p = -2
    · simpa only [ite_eq_left k] using (Reads.one : Reads (1:K) 1)
    · simpa only [ite_eq_right k] using (Reads.zero : Reads (0:K) 0)
  exact lhs.eq rhs ((f p.natAbs).mono fun t => t.interp p le_rfl)

theorem mirror (p : Bool) (t : Reads i x) : Reads (mirrorID p i) (mirrorID p x) := by
  cases p
  · exact (Tally.two.reads.mul t).add .zero
  · exact (Tally.two.reads.mul t).add .one

theorem spectral (h : Stamp r raw c) {p} (k : z ∈ c.spectrum p) :
    ∃ x : Hy ℝ, Reads z x ∧ ∃ n, ∀ m ≥ n, Ev (x ∈ raw.spectrumR m p) := by
  obtain ⟨i, hi, j, hj, w, ⟨a, b, rfl⟩, rfl⟩ := k
  obtain ⟨I, t⟩ := (mem_gridBoxZ_set_k.mp hi).1
  obtain ⟨J, u⟩ := (mem_gridBoxZ_set_k.mp hj).1
  have v := ((Reads.intCast a).add ((Reads.intCast b).mul Tally.two.reads.sqrt)).mul
    (h.rate hj (.cast u) (mirror p t))
  refine ⟨_, v, max a.natAbs b.natAbs, fun n le => ?_⟩
  obtain ⟨l, r⟩ := max_le_iff.mp le
  exact (((h.row.index t).mp hi).and ((h.dils.index u).mp hj)).mono
    fun k => ⟨I, k.1, J, k.2, a, b, l, r, rfl⟩

theorem sharp [IntegrationTheory] (h : Stamp r raw c) {slack : K} {s : Hy ℝ}
    (f : ∀ n, Ev (raw.FineR n (freqR r) s)) (hs : Reads slack s) : c.Sharp slack := by
  have k {z} (k : Prize c z) : Price 0 z := by
    apply Price.close
    intro q qn
    obtain ⟨n, hn⟩ := exists_nat_gt (r/(-q))
    refine (h.award _ ((f n).mono fun t => t.bound) k).mono ?_
    rw [← mul_div_assoc, mul_one]
    have := (div_lt_iff₀ (neg_pos.mpr qn)).mp hn
    linarith [show r / (n+1:ℝ) ≤ -q by rw [div_le_iff₀ (by positivity)]; linarith]
  refine ⟨k .offset, k .count, k .mirrors, fun _ hd => k (.weight hd),
    fun _ hd t => k (.amp hd t), h.interp f, fun p a ha b hb => ?_⟩
  obtain ⟨x, t, i, hx⟩ := h.spectral ha
  obtain ⟨y, u, j, hy⟩ := h.spectral hb
  apply ((Tally.two.reads.mul hs).mul (t.abs.add u.abs)).le (t.add u).abs
  filter_upwards [f (max i j), hx _ (le_max_left i j), hy _ (le_max_right i j)]
    with _ g m n using g.gap p _ m _ n

end Stamp

namespace Playback

def entry (f : Hy (ℝ → ℝ)) (z : K) : K := K.of (f (snapZ (rep z)))

theorem read_entry {f : Hy (ℝ → ℝ)} (h : IntK z) (t : Reads z x)
    (m : Moderate (f (snapZ x))) : Reads (entry f z) (f (snapZ x)) := by
  have e := (Tally.snap h (.rep z)).unique (Tally.snap h t)
  have u := m.reads.congr (e.mono fun a => congrArg f a.symm)
  rw [entry, u.of_eq]
  exact m.reads

def semantic (raw : Hy (Catalyst ℝ)) : Catalyst K where
  offset := K.of raw.offset
  count := K.of raw.count
  mirrors := K.of raw.mirrors
  cap := K.of raw.cap
  band := K.of raw.band
  factor := entry raw.factor
  weight := entry raw.weight
  amp z i := entry (fun x => raw.amp x i) z

theorem decode (g : Ev (raw.GoodR (freqR r))) : Stamp r raw (semantic raw) := by
  have w := reads_pow r τG
  have o := (Tally.between .zero w (g.mono fun t => t.offset_nonneg)
    (g.mono fun t => t.bound.offset_le)).reads
  have n := (Tally.between .one w (g.mono fun t => t.count_ge)
    (g.mono fun t => t.bound.count_le)).reads
  have m := (Tally.between .one w (g.mono fun t => t.mirrors_ge)
    (g.mono fun t => t.bound.mirrors_le)).reads
  have l := reads_pow r (3*σG)
  have cp := (Tally.between l (Tally.two.reads.mul l)
    (g.mono fun t => t.cap_mem.1) (g.mono fun t => t.cap_mem.2)).reads
  have u := reads_pow r (1/1000)
  have b := (Tally.between u (Tally.two.reads.mul u)
    (g.mono fun t => t.band_mem.1) (g.mono fun t => t.band_mem.2)).reads
  have h : Header r raw (semantic raw) := Header.create g o n m cp b
  have bd := g.mono fun t => t.bound
  have ok {z : Hy ℝ} (t : Ev (|z| ≤ freqR r ^ τG)) : Moderate z :=
    Tally.between w.neg w (t.mono fun e => (abs_le.mp e).1) (t.mono fun e => (abs_le.mp e).2)
  refine ⟨h, o, n, m, cp, b, ?_, ?_, ?_⟩
  · intro i hd x r
    have k := (mem_gridBoxZ_set_k.mp hd).1
    have v := h.factor_bound hd (Tally.snap k r)
    exact read_entry (f := raw.factor) k r
      (Tally.between .one Tally.two.reads (v.mono fun e => e.1) (v.mono fun e => e.2))
  · intro i hd x r
    have k := (mem_gridBoxZ_set_k.mp hd).1
    exact read_entry (f := raw.weight) k r (ok (h.weight_bound bd hd (Tally.snap k r)))
  · intro z hd x r t
    have k := (mem_gridBoxZ_set_k.mp hd).1
    exact read_entry (f := fun x => raw.amp x t) k r (ok (h.amp_bound bd hd (Tally.snap k r) t))

end Playback

theorem Header.label_panel (h : Header r raw c) {beats : K} {br : Hy ℝ} (b : Tally beats br) :
    Panel c.loLabel (c.hiLabel beats) raw.loLabel (raw.hiLabel br) := by
  have z := Tally.zero.exact
  have a := Tally.one.exact
  have n := Tally.one.neg.exact
  constructor
  · exact .pair
      (.pair (.pair z (.pair z (.pair (.pi fun _ => n)
          (.pair (.pi fun _ => n) (.pi fun _ => .pi fun _ => n)))))
        (.pair (.pair z (.pair h.cap.neg.exact (.pi fun _ => h.cap.neg.exact)))
          (.pair z (.pair z z))))
      (.pair z h.band.neg.exact)
  · exact .pair
      (.pair (.pair ((Tally.nat nAct).sub .one).exact
          (.pair (b.sub .one).exact (.pair (.pi fun _ => a)
            (.pair (.pi fun _ => a) (.pi fun _ => .pi fun _ => a)))))
        (.pair (.pair h.cap.exact (.pair h.cap.exact (.pi fun _ => h.cap.exact)))
          (.pair (h.mirrors.sub .one).exact (.pair (h.count.sub .one).exact a))))
      (.pair Tally.two.exact h.band.exact)

/-! ### Addressing slots -/

namespace Address

theorem digits (n : ℕ) : z ∈ (gridBoxZ (0:K) ((n:K)-1)).set ↔
    ∃ i : ℕ, i < n ∧ z = i := by
  rw [mem_gridBoxZ_set_k]
  constructor
  · rintro ⟨h, l, u⟩
    induction n with
    | zero => norm_num at u; linarith
    | succ n ih =>
      rw [Nat.cast_succ, add_sub_cancel_right] at u
      rcases u.lt_or_eq with d|e
      · obtain ⟨i, k, q⟩ := ih (le_sub_iff_add_le.mpr (h.add_one_le (.natCast _) d))
        exact ⟨i, Nat.lt_succ_of_lt k, q⟩
      · exact ⟨_, Nat.lt_succ_self _, e⟩
  · rintro ⟨i, k, rfl⟩
    exact ⟨.natCast _, Nat.cast_nonneg _, le_sub_iff_add_le.mpr (by exact_mod_cast k)⟩

theorem copy : z ∈ (gridBoxZ (0:K) 1).set ↔ z = 0 ∨ z = 1 := by
  rw [mem_gridBoxZ_set_k]
  constructor
  · rintro ⟨h, l, u⟩
    rcases l.lt_or_eq with d|e
    · right
      exact u.antisymm (by simpa using IntK.zero.add_one_le h d)
    · exact .inl e.symm
  · rintro (rfl|rfl) <;> simp

theorem leafDigit : z ∈ (gridBoxZ (0:K) 2).set ↔ ∃ i : Fin 3, z = i.val := by
  simpa [Fin.exists_iff, show (3:K)-1 = 2 by norm_num] using digits (z:=z) 3

theorem pair_box {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {z : A × B} {l r : A} {d e : B} :
    z ∈ (gridBoxZ (l, d) (r, e)).set ↔
      z.1 ∈ (gridBoxZ l r).set ∧ z.2 ∈ (gridBoxZ d e).set := by
  rw [gridBoxZ_set_prod]
  rfl

variable {s : WSlot K} {l : Label K} {beats : K}

theorem slot : s ∈ (c.slots beats).set ↔ SlotBox c beats s := by
  simp only [slots, loSlot, hiSlot, pair_box, digits, copy]
  constructor
  · exact fun ⟨⟨i, j, p⟩, b, m, d, k⟩ => ⟨i, j, p, b, m, d, k⟩
  · exact fun ⟨i, j, p, b, m, d, k⟩ => ⟨⟨i, j, p⟩, b, m, d, k⟩

theorem label : l ∈ (c.labels beats).set ↔ LabelBox c beats l := by
  simp only [labels, loLabel, hiLabel, pair_box, leafDigit]
  exact ⟨fun ⟨a, b, k⟩ => ⟨a, b, k⟩, fun ⟨a, b, k⟩ => ⟨a, b, k⟩⟩

omit [Zoom] in
theorem index {α : Type} [Semiring α] [CharZero α] {s : WSlot α} {i : ℕ}
    (h : s.group = i) : s.index = i :=
  let e : s.group = s.index := Classical.epsilon_spec (p := fun j : ℕ => s.group = j) ⟨_, h⟩
  Nat.cast_injective (e.symm.trans h)

omit [Zoom] in
theorem leaf {α : Type} [Semiring α] [CharZero α] {l : Label α} {i : Fin 3}
    (h : l.2.1 = i.val) : l.leaf = i :=
  let e : l.2.1 = l.leaf.val :=
    Classical.epsilon_spec (p := fun j : Fin 3 => l.2.1 = j.val) ⟨_, h⟩
  Fin.ext (Nat.cast_injective (e.symm.trans h))

theorem index_read {x : Hy (WSlot ℝ)} (hs : s ∈ (c.slots beats).set)
    (h : Exact s x) : Ev (x.index = s.index) := by
  obtain ⟨_, -, e⟩ := (slot.mp hs).group
  rw [index e]
  exact ((h.fst.fst.tally.eq_iff (Tally.nat _)).mp e).mono fun t => index t

theorem leaf_read {x : Hy (Label ℝ)} (hl : l ∈ (c.labels beats).set)
    (h : Exact l x) : Ev (x.leaf = l.leaf) := by
  obtain ⟨_, e⟩ := (label.mp hl).leaf
  rw [leaf e]
  exact ((h.snd.fst.tally.eq_iff (Tally.nat _)).mp e).mono fun t => leaf t

theorem boxes (c : Catalyst K) (beats) : BoxRules c beats where
  slot := slot
  label := label
  index := index
  leaf := leaf
  via_index := ⟨fun x => WSlot.index (snap (WSlot K) x),
    fun _ hs _ hx => index_read hs (snapped (mem_gridBoxZ_set.mp hs).1 hx)⟩
  via_leaf := ⟨fun x => Label.leaf (snap (Label K) x),
    fun _ hl _ hx => leaf_read hl (snapped (mem_gridBoxZ_set.mp hl).1 hx)⟩

theorem slot_ends (h : c.Good r) (b : IntK beats) :
    CartInt c.loSlot ∧ CartInt (c.hiSlot beats) := by
  simp only [loSlot, hiSlot, loBandlet, hiBandlet, cartInt_prod, cartInt_pi, cartInt_k]
  have n := IntK.one.neg
  exact ⟨⟨⟨.zero, .zero, (fun _ => n), (fun _ => n), fun _ _ => n⟩,
      ⟨.zero, h.cap_int.neg, fun _ => h.cap_int.neg⟩, .zero, .zero, .zero⟩,
    ⟨(IntK.natCast _).sub .one, b.sub .one, (fun _ => .one), (fun _ => .one), fun _ _ => .one⟩,
    ⟨h.cap_int, h.cap_int, fun _ => h.cap_int⟩, h.mirrors_int.sub .one, h.count_int.sub .one, .one⟩

theorem label_ends (h : c.Good r) (b : IntK beats) :
    CartInt c.loLabel ∧ CartInt (c.hiLabel beats) := by
  obtain ⟨u, v⟩ := slot_ends h b
  exact ⟨cartInt_prod.mpr ⟨u, cartInt_prod.mpr
      ⟨cartInt_k.mpr .zero, cartInt_k.mpr h.band_int.neg⟩⟩,
    cartInt_prod.mpr ⟨v, cartInt_prod.mpr
      ⟨cartInt_k.mpr Tally.two.integer, cartInt_k.mpr h.band_int⟩⟩⟩

/-! ### Parity -/

def shade (x : ℝ) : Bool := decide (⌊x⌋ % 2 ≠ 0)

theorem hue (h : Tally z x) : Ev (shade x = color z) := by
  by_cases k : IntK (z/2)
  · have c : color z = false := by simp [color, k]
    obtain ⟨m, r⟩ := k
    have t : Tally z (2*(m:ℝ)) := by
      convert Tally.two.mul (Tally.cast r) using 1
      ring
    rw [c]
    exact (h.floor.unique t).mono fun e => by
      have : ⌊x⌋ = 2*m := by exact_mod_cast e
      simp [shade, this]
  · have c : color z = true := by simp [color, k]
    have t : Reads (z/2) ((⌊x⌋:ℝ)/2) := h.floor.reads.div Tally.two.reads (by norm_num)
    have n : Ev (⌊x⌋ % 2 ≠ 0) := by
      exact ev_not.mpr fun d => k ⟨⌊x⌋/2, t.congr (d.mono fun e => by
        rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
        exact_mod_cast (show ⌊x⌋ = ⌊x⌋/2*2 by omega))⟩
    exact n.mono fun e => by simp [c, shade, e]

theorem color_flags : Flags color {j | IntK j} :=
  ⟨fun x => shade (snapZ x), fun _ hj _ h => hue (Tally.snap hj h)⟩

theorem color_add_one (h : IntK z) : color (z+1) = !(color z) := by
  obtain ⟨x, t⟩ := Tally.tally h
  apply ev_const.mp
  filter_upwards [hue t, hue (t.add .one)] with i a b
  rw [← a, ← b, shade, shade, Int.floor_add_one]
  by_cases g : ⌊x⌋ % 2 ≠ 0
  · simp [g, show (⌊x⌋+1)%2=0 by omega]
  · simp [not_ne_iff.mp g, show (⌊x⌋+1)%2≠0 by omega]

end Address

/-! ### Triad -/

namespace Variance

omit [Zoom] in
theorem pell (a b : ℤ) (h : (a:ℝ)*a - 2*(b*b : ℝ) = 0) : (a:ℝ) = 0 ∧ (b:ℝ) = 0 := by
  by_cases bz : (b:ℝ) = 0
  · rw [bz] at h
    exact ⟨by nlinarith, bz⟩
  exfalso
  have q : Real.sqrt 2 ^ 2 = ((a:ℝ)/b)^2 := by
    rw [Real.sq_sqrt (by norm_num), div_pow, eq_div_iff (pow_ne_zero _ bz)]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with e|e
  · exact irrational_sqrt_two.ne_rational a b e
  · exact irrational_sqrt_two.ne_rational (-a) b (by rw [Int.cast_neg, neg_div]; exact e)

theorem int_low (h : IntK z) (k : z ≠ 0) : Low 0 z := by
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  rcases lt_or_gt_of_ne k with p|p
  · rw [abs_of_neg p]
    linarith [h.add_one_le .zero p]
  · rw [abs_of_pos p]
    simpa using IntK.zero.add_one_le h p

theorem norm_gap {a b : K} (u : IntK a) (v : IntK b) (nz : a ≠ 0 ∨ b ≠ 0) :
    Low 0 (a*a - 2*(b*b)) := by
  obtain ⟨m, r⟩ := u
  obtain ⟨n, s⟩ := v
  have x := Tally.cast r
  have y := Tally.cast s
  have w := (x.mul x).sub (Tally.two.mul (y.mul y))
  apply int_low w.integer
  intro h
  have t := (w.eq_iff .zero).mp h
  rcases nz with h|h
  · exact h (r.eq .zero (t.mono fun e => (pell m n e).1))
  · exact h (s.eq .zero (t.mono fun e => (pell m n e).2))

theorem root : ExactPrice 0 (K.sqrt 2) := by
  have two : ExactPrice 0 (2:K) := ⟨.ofNat _, int_low Tally.two.integer (by norm_num)⟩
  simpa using two.sqrt (by norm_num)

theorem combo_exact {a b : K} (u : IntK a) (v : IntK b) (pa : Price 0 a) (pb : Price 0 b)
    (nz : a ≠ 0 ∨ b ≠ 0) : ExactPrice 0 (combo a b) := by
  have w := pb.mul root.price
  rw [add_zero] at w
  refine ⟨pa.add w, fun h => ?_⟩
  apply norm_gap u v nz
  have t := h.mul_price (pa.sub w)
  rw [combo, add_zero, ← sq_sub_sq, mul_pow, K.sq_sqrt (by norm_num)] at t
  convert t using 1
  ring

theorem slope_low : Price 0 (K.sqrt (1 / (1 + 1 / K.sqrt 2))) := by
  have r : 0 < K.sqrt 2 := by simp
  have v : 1 ≤ 1 + 1 / K.sqrt 2 := le_add_of_nonneg_right (by positivity)
  have h : Low 0 (1 + 1 / K.sqrt 2) :=
    ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact v.trans (le_abs_self _))
  simpa using (Price.one.div h).sqrt

theorem triad : Triad where
  lambda_sum := by simp [Fin.sum_univ_three, lambda]
  slope_sum := by simp [Fin.sum_univ_three, slope]
  variance := by
    have r : 0 < K.sqrt 2 := by simp
    have t := K.sq_sqrt (by positivity : 0 ≤ 1 / (1 + 1 / K.sqrt 2))
    simp [Fin.sum_univ_three, lambda, slope] at t ⊢
    rw [t]
    field_simp
  lambda_price i := by
    fin_cases i
    · exact .one
    · exact root
    · have t : ExactPrice 0 (combo 1 1) :=
        combo_exact .one .one .one .one (.inl one_ne_zero)
      rw [combo, one_mul] at t
      exact t.neg
  slope_price i := by
    fin_cases i
    · exact slope_low
    · exact slope_low.neg
    · exact Price.zero
  combo_exact := combo_exact
  color_flags := Address.color_flags
  color_add_one := Address.color_add_one

end Variance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst
