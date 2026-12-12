import OAI.Geometry.Skein.FramedCurve.Arcs

/-!
Ordered lifts of red and blue endpoints give angular motions with a lower bound on the number of
crossings.
-/

/-! Ordered angle lifts. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Checkerboard
open Skein.FramedCurve
open Set Filter Function
open scoped _root_.Topology

variable {n : ℕ}

lemma spins_gap {x y : ℝ} (e : spin x = spin y) (l : y < x) :
    y + 1 ≤ x := by
  rcases spin_eq.mp e with ⟨m, rfl⟩
  have : 0 < m := by exact_mod_cast (by linarith : 0 < (m : ℝ))
  have : (1:ℝ) ≤ m := by exact_mod_cast (by omega : (1:ℤ) ≤ m)
  linarith

lemma spins_eq {x y : ℝ} (e : spin x = spin y) (l : y < x+1) (r : x < y+1) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (l.not_ge (spins_gap e.symm h)).elim
  · exact h
  · exact (r.not_ge (spins_gap e h)).elim

lemma spin_zero : spin 0 = 1 := by simp [spin]

lemma spin_add (x y : ℝ) : spin (x+y) = spin x * spin y := by
  unfold spin
  rw [mul_add, Circle.exp_add]

lemma spin_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    spin (∑ i ∈ s, f i) = ∏ i ∈ s, spin (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spin_zero]
  | insert a s h ih => rw [Finset.sum_insert h,Finset.prod_insert h,spin_add,ih]

/-- Angular product of the points in a finite set. -/
def angleProduct (E : Set Circle) : Circle := ∏ᶠ θ ∈ E, θ

lemma angleProduct_union {E F : Set Circle} (d : Disjoint E F) (ce : E.Finite) (cf : F.Finite) :
    angleProduct (E ∪ F) = angleProduct E * angleProduct F :=
  finprod_mem_union d ce cf

lemma angleProduct_range {ι : Type*} [Fintype ι] {f : ι → Circle} (hi : Injective f) :
    angleProduct (range f) = ∏ i, f i := by
  simp only [angleProduct, finprod_mem_range hi, finprod_eq_prod_of_fintype]

/-- Ordered lift. -/
structure OrderedLifts (x : Fin n → ℝ) : Prop where
  mono : StrictMono x
  span : ∀ i j, x i < x j + 1

def angleSet (x : Fin n → ℝ) := range (spin ∘ x)

variable {x y : Fin n → ℝ}

lemma OrderedLifts.inj (hx : OrderedLifts x) : Injective (spin ∘ x) :=
  fun i j e => hx.mono.injective (spins_eq e (hx.span j i) (hx.span i j))

lemma OrderedLifts.ncard (hx : OrderedLifts x) : (angleSet x).ncard = n := by
  rw [angleSet, ncard_range_of_injective hx.inj]
  simp

lemma OrderedLifts.angleProduct_eq (hx : OrderedLifts x) :
    angleProduct (angleSet x) = spin (∑ i, x i) := by
  rw [angleSet, angleProduct_range hx.inj, spin_sum]
  rfl

/-! ## Uniqueness -/

lemma OrderedLifts.unique (hx : OrderedLifts x) (hy : OrderedLifts y) (e : angleSet x = angleSet y)
    (s : ∑ i, x i = ∑ i, y i) : x = y := by
  classical
  have matchable : ∀ i, ∃ j, spin (x i) = spin (y j) := by
    intro i
    have mem : spin (x i) ∈ angleSet x := ⟨i, rfl⟩
    obtain ⟨j, h⟩ := e ▸ mem
    exact ⟨j, h.symm⟩
  choose σ h using matchable
  have inj : Injective σ := by
    intro i j he
    apply hx.inj
    simp only [comp_apply, h, he]
  have surj := Finite.injective_iff_surjective.mp inj
  have sums : ∑ i, x i = ∑ i, y (σ i) := by
    rw [s]
    exact ((Equiv.ofBijective σ ⟨inj, surj⟩).sum_comp y).symm
  have le : ∀ i, x i ≤ y (σ i) := by
    intro i
    by_contra! l
    have g := spins_gap (h i) l
    apply sums.not_gt
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, l⟩
    by_contra! r
    have g' := spins_gap (h j).symm r
    linarith [hx.span i j, hy.span (σ j) (σ i)]
  have matched (i) : x i = y (σ i) := by
    by_contra! d
    exact sums.not_lt (Finset.sum_lt_sum (fun j _ => le j)
      ⟨i, Finset.mem_univ _, (le i).lt_of_ne d⟩)
  let F := finite_range y
  have card : F.toFinset.card = n := by
    rw [← ncard_eq_toFinset_card _ F, ncard_range_of_injective hy.mono.injective]
    simp
  apply Eq.trans (b := ⇑(F.toFinset.orderEmbOfFin card))
  · exact Finset.orderEmbOfFin_unique card
      (fun i => F.mem_toFinset.mpr ⟨σ i, (matched i).symm⟩) hx.mono
  · exact (Finset.orderEmbOfFin_unique card
      (fun i => F.mem_toFinset.mpr (mem_range_self _)) hy.mono).symm

private lemma shift_lift [NeZero n] (x : Fin n → ℝ) (inj : Injective (spin ∘ x))
    (h : ∀ i j, x i < x j + 1) (m : ℤ) :
    ∃ y : Fin n → ℝ, (∀ i j, y i < y j+1) ∧ spin ∘ y = spin ∘ x ∧
      ∑ i, y i = (∑ i, x i) + m := by
  classical
  induction m using Int.induction_on with
  | zero => exact ⟨x,h,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨y, hy, e, s⟩ := ih
    have yi : Injective y := (show Injective (spin ∘ y) by rw [e]; exact inj).of_comp
    obtain ⟨j, -, bot⟩ := Finset.univ.exists_min_image y Finset.univ_nonempty
    have b (i) (ne : i ≠ j) : y j < y i :=
      (bot i (Finset.mem_univ _)).lt_of_ne (yi.ne ne.symm)
    refine ⟨fun i => y i + if i = j then 1 else 0, ?_, ?_, ?_⟩
    · intro i k
      dsimp only
      split
      next eq =>
        subst i
        split
        next eq => subst k; linarith
        next ne => linarith [b k ne]
      next => split <;> linarith [hy i k]
    · rw [← e]; funext i
      simp only [comp_apply]
      split
      · rw [spin_period]
      · rw [add_zero]
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), s]
      push_cast
      ring
  | pred k ih =>
    obtain ⟨y, hy, e, s⟩ := ih
    have yi : Injective y := (show Injective (spin ∘ y) by rw [e]; exact inj).of_comp
    obtain ⟨j, -, top⟩ := Finset.univ.exists_max_image y Finset.univ_nonempty
    have b (i) (ne : i ≠ j) : y i < y j :=
      (top i (Finset.mem_univ _)).lt_of_ne (yi.ne ne)
    refine ⟨fun i => y i + if i = j then -1 else 0, ?_, ?_, ?_⟩
    · intro i k
      dsimp only
      split
      next => split <;> linarith [hy i k]
      next ne =>
        split
        next eq => subst k; linarith [b i ne]
        next => linarith [hy i k]
    · rw [← e]; funext i
      simp only [comp_apply]
      split
      · exact spin_eq.mpr ⟨-1, by simp⟩
      · rw [add_zero]
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), s]
      push_cast
      ring

lemma orderedLifts_exists (n : ℕ) (hn : 0 < n) (E : Set Circle) (count : E.ncard = n)
    (T : ℝ) (matchCog : angleProduct E = spin T) :
    ∃ x : Fin n → ℝ, OrderedLifts x ∧ angleSet x = E ∧ ∑ i, x i = T := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  have fin := finite_of_ncard_ne_zero (s := E) (by rw [count]; exact hn.ne')
  let := fin.fintype
  let e : Fin n ≃ E := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, count])
  choose y hy s using fun i => spin_bij.surjOn (mem_univ (e i : Circle))
  have yi : Injective (spin ∘ y) := by
    intro i j q
    simp only [comp_apply, s] at q
    exact e.injective (Subtype.ext q)
  have ran : range (spin ∘ y) = E := by
    ext θ
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      rw [comp_apply, s]; exact (e i).property
    · intro t
      refine ⟨e.symm ⟨θ, t⟩, ?_⟩
      simp only [comp_apply, s, e.apply_symm_apply]
  have eq : spin T = spin (∑ i, y i) := by
    rw [← matchCog, ← ran, angleProduct_range yi, spin_sum]
    rfl
  obtain ⟨m, rel⟩ := spin_eq.mp eq
  obtain ⟨z, hz, zz, sz⟩ := shift_lift y yi (by
    intro i j; linarith [(hy i).2, (hy j).1]) m
  have zi : Injective z := (show Injective (spin ∘ z) by rwa [zz]).of_comp
  let F := finite_range z
  have card : F.toFinset.card = n := by
    rw [← ncard_eq_toFinset_card _ F, ncard_range_of_injective zi]; simp
  let X := F.toFinset.orderEmbOfFin card
  have rx : range X = range z := by
    simp [X, Finset.range_orderEmbOfFin]
  choose σ act using fun i => (rx ▸ (mem_range_self i : X i ∈ range X) : X i ∈ range z)
  have σi : Injective σ := fun i j q => X.injective
    (by rw [← act, ← act, q])
  refine ⟨X, ⟨X.strictMono, ?_⟩, ?_, ?_⟩
  · intro i j
    rw [← act, ← act]; apply hz
  · rw [angleSet, range_comp, rx, ← range_comp, zz, ran]
  · calc
      _ = ∑ i, z (σ i) := Finset.sum_congr rfl fun i _ => (act i).symm
      _ = ∑ i, z i := (Equiv.ofBijective σ
        ⟨σi, Finite.injective_iff_surjective.mp σi⟩).sum_comp z
      _ = T := sz.trans rel.symm

/-! ## Smoothness -/

lemma OrderedLifts.near {x : ℝ → Fin n → ℝ} {t : ℝ} (r : OrderedLifts (x t))
    (c : ∀ i, ContinuousAt (fun u => x u i) t) :
    ∀ᶠ u in 𝓝 t, OrderedLifts (x u) := by
  have mon : ∀ᶠ u in 𝓝 t, StrictMono (x u) := by
    simp only [StrictMono, eventually_all]
    intro i j h
    exact (c i).eventually_lt (c j) (r.mono h)
  have sp : ∀ᶠ u in 𝓝 t, ∀ i j, x u i < x u j + 1 := by
    simp only [eventually_all]
    intro i j
    exact (c i).eventually_lt ((c j).add continuousAt_const) (r.span i j)
  filter_upwards [mon, sp] with u m s
  exact ⟨m, s⟩

open scoped ContDiff

lemma orderedLifts_smoothAt (x : ℝ → Fin n → ℝ)
    (r : ∀ t, OrderedLifts (x t)) {t : ℝ}
    (c : ContinuousAt (fun u => ∑ i, x u i) t)
    (germ : ∀ i, ∃ f : ℝ → ℝ, ContDiffAt ℝ ∞ f t ∧ f t = x t i ∧
      ∀ᶠ u in 𝓝 t, spin (f u) ∈ angleSet (x u)) (i) :
    ContDiffAt ℝ ∞ (fun u => x u i) t := by
  choose f cf eq mem using germ
  let y u i := f i u
  have start : y t = x t := funext eq
  have cv : ContinuousAt (fun u => ∑ i, y u i) t :=
    tendsto_finsetSum _ (fun j _ => (cf j).continuousAt)
  have l : ∀ᶠ u in 𝓝 t, ∑ i, x u i < (∑ i, y u i)+1 :=
    c.eventually_lt (cv.add continuousAt_const) (by simp [start])
  have h : ∀ᶠ u in 𝓝 t, ∑ i, y u i < (∑ i, x u i)+1 :=
    cv.eventually_lt (c.add continuousAt_const) (by simp [start])
  have near : ∀ᶠ u in 𝓝 t, OrderedLifts (y u) :=
    OrderedLifts.near (by rw [start]; exact r _) fun j => (cf j).continuousAt
  apply (cf i).congr_of_eventuallyEq
  filter_upwards [l, h, near, eventually_all.mpr mem] with u lo hi ry inc
  have sets : angleSet (y u) = angleSet (x u) := by
    apply eq_of_subset_of_ncard_le _ _ (finite_range _)
    · rintro _ ⟨j, rfl⟩; exact inc j
    · exact (r u).ncard.le.trans ry.ncard.ge
  have sums : ∑ i, x u i = ∑ i, y u i := by
    apply spins_eq _ hi lo
    rw [← (r u).angleProduct_eq, ← ry.angleProduct_eq, sets]
  exact congrFun ((r u).unique ry sets.symm sums) i

/-- Smooth lifts of smoothly varying angle lists, based at a lift of their total product. -/
lemma orderedLifts_smooth (n : ℕ) (hn : 0 < n) (E : ℝ → Set Circle) (T : ℝ → ℝ)
    (count : ∀ t, (E t).ncard = n)
    (total : ∀ t, angleProduct (E t) = spin (T t))
    (c : Continuous T)
    (loc : ∀ t θ, θ ∈ E t → ∃ f : ℝ → ℝ, ContDiffAt ℝ ∞ f t ∧ spin (f t) = θ ∧
      ∀ᶠ u in 𝓝 t, spin (f u) ∈ E u) :
    ∃ x : ℝ → Fin n → ℝ, (∀ i, ContDiff ℝ ∞ (fun u => x u i)) ∧
      ∀ t, OrderedLifts (x t) ∧ angleSet (x t) = E t ∧ ∑ i, x t i = T t := by
  choose x r eq s using fun t => orderedLifts_exists n hn _ (count t) _ (total t)
  refine ⟨x, ?_, fun t => ⟨r t, eq t, s t⟩⟩
  intro i
  rw [contDiff_iff_contDiffAt]
  intro t
  refine orderedLifts_smoothAt x r ?_ ?_ i
  · rw [show (fun u => ∑ i, x u i) = T from funext s]; exact c.continuousAt
  intro j
  obtain ⟨f, cf, z, locf⟩ := loc t (spin (x t j)) (by rw [← eq]; exact ⟨j, rfl⟩)
  obtain ⟨m, u⟩ := spin_eq.mp z.symm
  refine ⟨fun t => f t + m, cf.add contDiffAt_const, u.symm, ?_⟩
  filter_upwards [locf] with p hp
  rw [eq, show spin (f p + m) = spin (f p) from spin_eq.mpr ⟨m, rfl⟩]
  exact hp

lemma OrderedLifts.interpolate (hx : OrderedLifts x) (hy : OrderedLifts y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    OrderedLifts (fun i => x i + (y i - x i)*t) := by
  constructor
  · intro i j h
    have p := hx.mono h
    have q := hy.mono h
    rcases ht.1.eq_or_lt with e|e
    · rw [← e]; simpa using p
    have l := mul_lt_mul_of_pos_right q e
    have u := mul_le_mul_of_nonneg_right p.le (sub_nonneg.mpr ht.2)
    dsimp only; linarith
  · intro i j
    have p := hx.span i j
    have q := hy.span i j
    rcases ht.1.eq_or_lt with e|e
    · rw [← e]; simpa using p
    have l := mul_lt_mul_of_pos_right q e
    have u := mul_le_mul_of_nonneg_right p.le (sub_nonneg.mpr ht.2)
    linarith

lemma OrderedLifts.velocity (hx : OrderedLifts x) (hy : OrderedLifts y) (j) :
    |y j - x j - ((∑ i, y i) - ∑ i, x i) / n| ≤ 2 := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast Fin.pos j
  rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add]
  constructor
  · apply (div_le_iff₀ pos).mpr
    have p : (∑ i, (y i - x i)) ≤ (∑ _i : Fin n, (y j - x j + 2)) :=
      Finset.sum_le_sum fun i _ => by linarith [hy.span i j,hx.span j i]
    rw [Finset.sum_const, Finset.sum_sub_distrib] at p
    simpa only [nsmul_eq_mul, mul_comm, Finset.card_univ, Fintype.card_fin] using p
  · rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ pos).mpr
    have p : (∑ _i : Fin n, ((y j - x j) - 2)) ≤ ∑ i, (y i - x i) :=
      Finset.sum_le_sum fun i _ => by linarith [hy.span j i,hx.span i j]
    rw [Finset.sum_const, Finset.sum_sub_distrib] at p
    simpa only [nsmul_eq_mul, mul_comm, Finset.card_univ, Fintype.card_fin] using p

/-- Linear interpolation in the cover, with `n` simultaneous strands. -/
structure AngularMotion (n : ℕ) where
  start : Fin n → ℝ
  finish : Fin n → ℝ
  start_ordered : OrderedLifts start
  finish_ordered : OrderedLifts finish

namespace AngularMotion
variable (f : AngularMotion n)

def velocity (i) := f.finish i - f.start i

def displacement := (∑ i, f.finish i) - ∑ i, f.start i

def atTime (t : ℝ) (i) := f.start i + f.velocity i * t

def track (i) (t : ℝ) := spin (f.atTime t i)

def angles (t : ℝ) := angleSet (f.atTime t)

lemma at_zero : f.atTime 0 = f.start := by funext i; simp [atTime]

lemma at_one : f.atTime 1 = f.finish := by funext i; simp [atTime, velocity]

lemma orderedLifts {t} (ht : t ∈ Icc (0 : ℝ) 1) : OrderedLifts (f.atTime t) :=
  f.start_ordered.interpolate f.finish_ordered ht

lemma mem (i t) : f.track i t ∈ f.angles t := ⟨i, rfl⟩

lemma ncard {t} (ht : t ∈ Icc (0 : ℝ) 1) : (f.angles t).ncard = n := (f.orderedLifts ht).ncard

lemma finite (t) : (f.angles t).Finite := finite_range _

lemma unfold_at (i t u) :
    f.track i (t+u) = f.track i t * spin (f.velocity i * u) := by
  unfold track atTime
  rw [← spin_add]
  congr 1
  ring

lemma angleProduct_time {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    angleProduct (f.angles t) = angleProduct (f.angles 0) * spin (f.displacement * t) := by
  unfold angles
  rw [(f.orderedLifts ht).angleProduct_eq, f.at_zero, f.start_ordered.angleProduct_eq, ← spin_add]
  simp only [atTime, displacement, velocity, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib]

lemma near_velocity (i) : |f.velocity i - f.displacement / n| ≤ 2 := f.start_ordered.velocity f.finish_ordered i

/-- Existence for any prescribed admissible total. -/
lemma exists_angularMotion (hn : 0 < n) (P Q : Set Circle)
    (p : P.ncard = n) (q : Q.ncard = n)
    (T : ℝ) (admissible : angleProduct Q = angleProduct P * spin T) :
    ∃ f : AngularMotion n, f.angles 0 = P ∧ f.angles 1 = Q ∧ f.displacement = T := by
  obtain ⟨s, -, e⟩ := spin_bij.surjOn (mem_univ (angleProduct P))
  obtain ⟨x, rx, ex, sx⟩ := orderedLifts_exists _ hn _ p _ e.symm
  obtain ⟨y, ry, ey, sy⟩ := orderedLifts_exists _ hn _ q (s+T) (by rw [spin_add, e, admissible])
  let f : AngularMotion n := ⟨x, y, rx, ry⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [angles, f.at_zero]; exact ex
  · rw [angles, f.at_one]; exact ey
  · change (∑ i, y i) - (∑ i, x i) = T; rw [sx, sy, add_sub_cancel_left]

def shear (k : ℝ) : AngularMotion n where
  start := f.start
  finish i := f.finish i + k
  start_ordered := f.start_ordered
  finish_ordered := ⟨fun _ _ h => add_lt_add_left (f.finish_ordered.mono h) _, fun i j => by
    linarith [f.finish_ordered.span i j]⟩

lemma shear_velocity (k i) : (f.shear k).velocity i = f.velocity i + k := by
  simp only [velocity, shear]
  ring

lemma shear_angles (k t) :
    (f.shear k).angles t = (· * spin (k*t)) '' f.angles t := by
  simp only [angles, angleSet, ← range_comp]
  apply congrArg range
  funext i
  simp only [comp_apply, ← spin_add, atTime, shear_velocity]
  apply congrArg spin
  change f.start i + _ = _
  ring

lemma shear_displacement (k) : (f.shear k).displacement = f.displacement + n*k := by
  simp [displacement, shear, Finset.sum_add_distrib]
  ring

end AngularMotion

/-- Two layers with `2+n` wires, both-end partition of the same set. -/
structure Pairing (L P Q : Set Circle) (red : AngularMotion 2) (blue : AngularMotion n) : Prop where
  start_sub : P ⊆ L
  finish_sub : Q ⊆ L
  red_start : red.angles 0 = P
  red_finish : red.angles 1 = Q
  blue_start : blue.angles 0 = L \ P
  blue_finish : blue.angles 1 = L \ Q

namespace Pairing
variable {L P Q : Set Circle} {red : AngularMotion 2} {blue : AngularMotion n}

lemma inlet_union (h : Pairing L P Q red blue) : red.angles 0 ∪ blue.angles 0 = L := by
  rw [h.red_start, h.blue_start, union_sdiff_self, union_eq_self_of_subset_left h.start_sub]

lemma inlet_disjoint (h : Pairing L P Q red blue) : Disjoint (red.angles 0) (blue.angles 0) := by
  rw [h.red_start, h.blue_start]
  exact disjoint_sdiff_right

lemma outlet_union (h : Pairing L P Q red blue) : red.angles 1 ∪ blue.angles 1 = L := by
  rw [h.red_finish, h.blue_finish, union_sdiff_self, union_eq_self_of_subset_left h.finish_sub]

lemma outlet_disjoint (h : Pairing L P Q red blue) : Disjoint (red.angles 1) (blue.angles 1) := by
  rw [h.red_finish, h.blue_finish]
  exact disjoint_sdiff_right

lemma totalAngleProduct (h : Pairing L P Q red blue) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    angleProduct (red.angles t) * angleProduct (blue.angles t) =
      angleProduct L * spin ((red.displacement + blue.displacement) * t) := by
  rw [red.angleProduct_time ht, blue.angleProduct_time ht, ← h.inlet_union,
    angleProduct_union h.inlet_disjoint (red.finite _) (blue.finite _), add_mul, spin_add]
  ac_rfl

lemma shear (h : Pairing L P Q red blue) {k} (fixed : (· * spin k) '' Q = Q) :
    Pairing L P Q (red.shear k) blue := by
  refine ⟨h.start_sub, h.finish_sub, ?_, ?_, h.blue_start, h.blue_finish⟩
  · rw [red.shear_angles, mul_zero, spin_zero, h.red_start]; simp
  · rw [red.shear_angles, mul_one, h.red_finish, fixed]

end Pairing

private lemma angleProduct_diff {X L : Set Circle} (sub : X ⊆ L) (fin : L.Finite) :
    angleProduct (L \ X) = angleProduct L / angleProduct X := by
  rw [eq_div_iff_mul_eq']
  rw [← angleProduct_union disjoint_sdiff_left fin.sdiff (fin.subset sub)]
  rw [sdiff_union_self, union_eq_self_of_subset_right sub]

lemma exists_pairing (hn : 0 < n) (L P Q : Set Circle)
    (ps : P ⊆ L) (qs : Q ⊆ L) (lc : L.ncard = 2 + n)
    (pc : P.ncard = 2) (qc : Q.ncard = 2) (A : ℝ) :
    ∃ (red : AngularMotion 2) (blue : AngularMotion n), Pairing L P Q red blue ∧
      red.displacement + blue.displacement = 0 ∧
      ∀ i j, A < red.velocity i - blue.velocity j := by
  obtain ⟨t, -, e⟩ := spin_bij.surjOn (mem_univ (angleProduct Q / angleProduct P))
  obtain ⟨a, ha⟩ := exists_int_gt (max 0 (2*(A+4)) - t)
  let T := t + a
  have big : max 0 (2*(A+4)) < T := by unfold T; linarith
  have eq : spin T = angleProduct Q / angleProduct P :=
    (spin_eq.mpr ⟨a, rfl⟩ : spin T = spin t).trans e
  have neg : spin (-T) = angleProduct P / angleProduct Q := by
    apply mul_left_cancel (a := spin T)
    rw [← spin_add, add_neg_cancel, spin_zero, eq, div_mul_div_cancel]
    simp
  obtain ⟨r, rP, rQ, rT⟩ :=
    AngularMotion.exists_angularMotion (by decide) P Q pc qc T (by rw [eq, mul_div_cancel])
  have fin := finite_of_ncard_ne_zero (s := L) (by omega)
  obtain ⟨b, bP, bQ, bT⟩ := AngularMotion.exists_angularMotion hn (L \ P) (L \ Q)
    (by rw [ncard_sdiff ps (fin.subset ps), pc, lc]; omega)
    (by rw [ncard_sdiff qs (fin.subset qs), qc, lc]; omega) (-T) (by
      rw [angleProduct_diff ps fin, angleProduct_diff qs fin, neg, div_mul_div_cancel])
  refine ⟨r, b, ⟨ps, qs, rP, rQ, bP, bQ⟩, by rw [rT, bT, add_neg_cancel], ?_⟩
  intro i j
  have rp := (abs_le.mp (r.near_velocity i)).1
  have bp := (abs_le.mp (b.near_velocity j)).2
  rw [rT] at rp; push_cast at rp; rw [bT] at bp
  have nonpos : -T / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by have := le_max_left (0 : ℝ) (2*(A+4)); linarith)
    (by positivity)
  linarith [le_max_right (0 : ℝ) (2*(A+4))]

lemma lower_bound_crossings (red : AngularMotion 2) (blue : AngularMotion n) (i j) (k : ℕ)
    (excess : k < red.velocity i - blue.velocity j) :
    ∃ t : Fin k → ℝ, Injective t ∧ ∀ h, t h ∈ Ioo (0 : ℝ) 1 ∧
      red.track i (t h) = blue.track j (t h) := by
  let d := red.velocity i - blue.velocity j
  let p := red.start i - blue.start j
  have big : k < d := excess
  have pos : 0 < d := lt_of_le_of_lt (by positivity) big
  let a := ⌊p⌋ + 1
  have lo : p < a := by simp [a]
  have hi : (a : ℝ) ≤ p+1 := by
    unfold a; push_cast
    linarith [Int.floor_le p]
  let t (h : Fin k) := (a + (h.val : ℝ) - p) / d
  refine ⟨t, ?_, ?_⟩
  · intro h l e
    unfold t at e
    have : (h.val : ℝ) = l.val := by
      field_simp at e
      linarith
    exact Fin.ext (by exact_mod_cast this)
  · intro h
    refine ⟨⟨div_pos ?_ pos, (div_lt_iff₀ pos).mpr ?_⟩, ?_⟩
    · linarith [Nat.cast_nonneg (α := ℝ) h.val]
    · have : (h.val:ℝ)+1 ≤ k := by exact_mod_cast h.isLt
      linarith
    apply spin_eq.mpr
    refine ⟨a + h.val, ?_⟩
    have mu : t h * d = a + (h.val : ℝ) - p := div_mul_cancel₀ _ pos.ne'
    unfold d p at mu
    unfold AngularMotion.atTime
    push_cast
    linarith

end Western.Checkerboard

end

end OAI.Geometry.ExoticSphere
