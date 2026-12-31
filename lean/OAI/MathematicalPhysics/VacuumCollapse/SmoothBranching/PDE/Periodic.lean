module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.Algebra.Order.Round

/-!
# Spatial periodicity on a slab

* `PerOn` means periodic in space at each time.
* `reduce` is a representative in the centered unit cube.
* `copies` takes the union of integer translates.
* `IsPeriodicSet` means invariance under integer translates.

The spatial period is always one, in all three directions. For operations
with both spatial and spacetime analogues, we append '4' for the latter
(where the time coordinate is passive, not periodic).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

/-! ## Lattice -/

/-- A spatial period vector. -/
def latt (n : Freq) : V 3 := fun i => n i

def latt4 (n : Freq) : V 4 := tx 0 (latt n)

lemma latt_zero : latt 0 = 0 := funext fun _ => Int.cast_zero

lemma latt_add (m n : Freq) : latt (m + n) = latt m + latt n :=
  funext fun _ => Int.cast_add _ _

lemma latt_neg (n : Freq) : latt (-n) = - latt n :=
  funext fun _ => Int.cast_neg _

lemma latt4_zero : latt4 0 = 0 := by
  rw [latt4, latt_zero]
  exact (txCLE 3).map_zero

lemma latt4_add (m n : Freq) : latt4 (m + n) = latt4 m + latt4 n := by
  have h := (txCLE 3).map_add (0, latt m) (0, latt n)
  rw [Prod.mk_add_mk, add_zero, ← latt_add] at h
  exact h

lemma latt4_neg (n : Freq) : latt4 (-n) = - latt4 n := by
  have h := (txCLE 3).map_neg (0, latt n)
  rw [Prod.neg_mk, neg_zero, ← latt_neg] at h
  exact h

lemma tx_add_latt (t : ℝ) (x : V 3) (n : Freq) :
    tx t (x + latt n) = tx t x + latt4 n := by
  have h := (txCLE 3).map_add (t, x) (0, latt n)
  rw [Prod.mk_add_mk, add_zero] at h
  exact h

@[simp] lemma latt4_time (n : Freq) : latt4 n 0 = 0 := tx_zero _ _

@[simp] lemma sp_latt4 (n : Freq) : sp (latt4 n) = latt n := sp_tx _ _

lemma time_add_latt4 (x : V 4) (n : Freq) : (x + latt4 n) 0 = x 0 := by
  rw [Pi.add_apply, latt4_time, add_zero]

lemma sp_add_latt4 (x : V 4) (n : Freq) : sp (x + latt4 n) = sp x + latt n := by
  change sp x + sp (latt4 n) = _
  rw [sp_latt4]

variable {I J : Set ℝ}

@[simp] lemma add_latt4_mem_slab {x : V 4} (n : Freq) :
    x + latt4 n ∈ slab I ↔ x ∈ slab I := by
  change (x + latt4 n) 0 ∈ I ↔ x 0 ∈ I
  rw [time_add_latt4]

/-! ## Periodic fields -/

variable {E F G : Type*}

lemma IsPeriodic.add_latt {f : V 3 → E} (hf : IsPeriodic f) (x : V 3) (n : Freq) :
    f (x + latt n) = f x := hf x n

lemma IsPeriodic.iteratedFDeriv [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → E} (hf : IsPeriodic f) (k : ℕ) : IsPeriodic (iteratedFDeriv ℝ k f) := by
  intro x n
  have h : (fun y => f (y + latt n)) = f := funext fun y => hf y n
  change _root_.iteratedFDeriv ℝ k f (x + latt n) = _
  rw [← iteratedFDeriv_comp_add_right, h]

/-- Spatial periodicity on a slab. -/
def PerOn (I : Set ℝ) (f : V 4 → E) : Prop :=
  ∀ t ∈ I, IsPeriodic (slice f t)

namespace PerOn

variable {f g : V 4 → E}

lemma add_latt4 (hf : PerOn I f) {x : V 4} (hx : x ∈ slab I) (n : Freq) :
    f (x + latt4 n) = f x := by
  have h : f (tx (x 0) (sp x + latt n)) = f (tx (x 0) (sp x)) := hf _ hx _ n
  rwa [tx_add_latt, tx_sp] at h

lemma mk (h : ∀ x ∈ slab I, ∀ n, f (x + latt4 n) = f x) : PerOn I f := by
  intro t ht x n
  change f (tx t (x + latt n)) = f (tx t x)
  rw [tx_add_latt]
  exact h _ ((tx_mem_slab _ _).2 ht) n

lemma mono (hf : PerOn I f) (h : J ⊆ I) : PerOn J f := fun t ht => hf t (h ht)

lemma congr (hf : PerOn I f) (h : EqOn g f (slab I)) : PerOn I g := by
  refine mk fun x hx n => ?_
  rw [h ((add_latt4_mem_slab n).2 hx), h hx]
  exact hf.add_latt4 hx n

lemma const (e : E) : PerOn I (fun _ => e) := fun _ _ _ _ => rfl

lemma comp (hf : PerOn I f) (h : E → F) : PerOn I (fun x => h (f x)) :=
  fun t ht x n => congrArg h (hf t ht x n)

lemma comp₂ {g : V 4 → F} (hf : PerOn I f) (hg : PerOn I g) (h : E → F → G) :
    PerOn I (fun x => h (f x) (g x)) :=
  fun t ht x n => congrArg₂ h (hf t ht x n) (hg t ht x n)

lemma add [Add E] (hf : PerOn I f) (hg : PerOn I g) :
    PerOn I (fun x => f x + g x) := hf.comp₂ hg (· + ·)

lemma neg [Neg E] (hf : PerOn I f) : PerOn I (fun x => -f x) := hf.comp (- ·)

lemma sub [Sub E] (hf : PerOn I f) (hg : PerOn I g) :
    PerOn I (fun x => f x - g x) := hf.comp₂ hg (· - ·)

lemma mul [Mul E] (hf : PerOn I f) (hg : PerOn I g) :
    PerOn I (fun x => f x * g x) := hf.comp₂ hg (· * ·)

lemma smul [SMul E F] {g : V 4 → F} (hf : PerOn I f) (hg : PerOn I g) :
    PerOn I (fun x => f x • g x) := hf.comp₂ hg (· • ·)

lemma prodMk {g : V 4 → F} (hf : PerOn I f) (hg : PerOn I g) :
    PerOn I (fun x => (f x, g x)) := hf.comp₂ hg Prod.mk

lemma pi {ι : Type*} {A : ι → Type*} {f : ∀ i, V 4 → A i} (hf : ∀ i, PerOn I (f i)) :
    PerOn I (fun x i => f i x) :=
  fun t ht x n => funext fun i => hf i t ht x n

lemma sum [AddCommMonoid E] {ι : Type*} {s : Finset ι} {f : ι → V 4 → E}
    (hf : ∀ i ∈ s, PerOn I (f i)) : PerOn I (fun x => ∑ i ∈ s, f i x) :=
  fun t ht x n => Finset.sum_congr rfl fun i hi => hf i hi t ht x n

lemma eventuallyEq (hf : PerOn I f) (hI : IsOpen I) {x : V 4} (hx : x ∈ slab I) (n : Freq) :
    (fun y => f (y + latt4 n)) =ᶠ[𝓝 x] f :=
  ((isOpen_slab hI).eventually_mem hx).mono fun _ hy => hf.add_latt4 hy n

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fderiv (hf : PerOn I f) (hI : IsOpen I) : PerOn I (fderiv ℝ f) := by
  refine mk fun x hx n => ?_
  rw [← fderiv_comp_add_right]
  exact (hf.eventuallyEq hI hx n).fderiv_eq

lemma pd (hf : PerOn I f) (hI : IsOpen I) (i : Fin 4) : PerOn I (pd i f) :=
  (hf.fderiv hI).comp fun L => L (Pi.single i 1)

lemma pds (hf : PerOn I f) (hI : IsOpen I) (l : List (Fin 4)) : PerOn I (pds l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd hI i

lemma iteratedFDeriv (hf : PerOn I f) (hI : IsOpen I) (k : ℕ) :
    PerOn I (iteratedFDeriv ℝ k f) := by
  refine mk fun x hx n => ?_
  rw [← iteratedFDeriv_comp_add_right]
  exact ((hf.eventuallyEq hI hx n).iteratedFDeriv ℝ k).eq_of_nhds

end PerOn

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {m k : ℕ} {u : V 4 → E} {r : ℝ}

lemma HSlab.perOn (h : HSlab m I u r) : PerOn I u :=
  fun t ht => (h.ball t ht).periodic

lemma HMixed.perOn (h : HMixed m k I u r) : PerOn I u := h.hSlab.perOn

end

/-! ## Representatives -/

def reduce (x : V 3) : V 3 := x - latt (fun i => round (x i))

lemma norm_reduce_le (x : V 3) : ‖reduce x‖ ≤ 1 / 2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => abs_sub_round (x i)

lemma reduce_eq {x : V 3} (hx : ‖x‖ < 1 / 2) : reduce x = x := by
  have h : (fun i => round (x i)) = 0 := by
    funext i
    have h' : |x i| < 1 / 2 := lt_of_le_of_lt (norm_le_pi_norm x i) hx
    exact round_eq_zero_iff.2 ⟨(abs_lt.mp h').1.le, (abs_lt.mp h').2⟩
  rw [reduce, h, latt_zero, sub_zero]

lemma exists_reduce (x : V 3) : ∃ n, reduce x = x + latt n :=
  ⟨-fun i => round (x i), by rw [latt_neg, reduce, sub_eq_add_neg]⟩

@[simp] lemma reduce_add_latt (x : V 3) (n : Freq) : reduce (x + latt n) = reduce x := by
  have h : (fun i => round ((x + latt n) i)) = (fun i => round (x i)) + n :=
    funext fun i => round_add_intCast (x i) (n i)
  rw [reduce, h, latt_add, add_sub_add_right_eq_sub, reduce]

lemma isPeriodic_reduce : IsPeriodic reduce := reduce_add_latt

lemma norm_reduce_le_norm (x : V 3) : ‖reduce x‖ ≤ ‖x‖ := by
  rcases lt_or_ge ‖x‖ (1 / 2) with hx | hx
  · exact le_of_eq (congrArg norm (reduce_eq hx))
  exact (norm_reduce_le x).trans hx

lemma norm_reduce_add_le (x y : V 3) : ‖reduce (x + y)‖ ≤ ‖reduce x‖ + ‖reduce y‖ := by
  obtain ⟨m, hm⟩ := exists_reduce x
  obtain ⟨n, hn⟩ := exists_reduce y
  rw [hm, hn, ← reduce_add_latt (x + y) (m + n), latt_add, add_add_add_comm x y]
  exact (norm_reduce_le_norm _).trans (norm_add_le _ _)

lemma lipschitzWith_norm_reduce : LipschitzWith 1 (fun x => ‖reduce x‖) := by
  have h (x y : V 3) : ‖reduce x‖ - ‖reduce y‖ ≤ dist x y := by
    rw [dist_eq_norm, sub_le_iff_le_add]
    refine (add_le_add_left (norm_reduce_le_norm (x - y)) _).trans' ?_
    simpa only [sub_add_cancel] using norm_reduce_add_le (x - y) y
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_sub_le_iff.2 ⟨h x y, (h y x).trans_eq (dist_comm y x)⟩

lemma continuous_norm_reduce : Continuous (fun x => ‖reduce x‖) :=
  lipschitzWith_norm_reduce.continuous

lemma reduce_eventuallyEq {x : V 3} {n : Freq} (h : ‖x + latt n‖ < 1 / 2) :
    reduce =ᶠ[𝓝 x] (fun y => y + latt n) := by
  have c : Continuous (fun y => ‖y + latt n‖) := (continuous_id.add continuous_const).norm
  exact ((isOpen_lt c continuous_const).eventually_mem h).mono fun y hy =>
    (reduce_add_latt y n).symm.trans (reduce_eq hy)

lemma IsPeriodic.reduce {f : V 3 → E} (hf : IsPeriodic f) (x : V 3) :
    f (reduce x) = f x := by
  obtain ⟨n, hn⟩ := exists_reduce x
  rw [hn, hf.add_latt]

def reduce4 (x : V 4) : V 4 := tx (x 0) (reduce (sp x))

@[simp] lemma reduce4_time (x : V 4) : reduce4 x 0 = x 0 := tx_zero _ _

@[simp] lemma sp_reduce4 (x : V 4) : sp (reduce4 x) = reduce (sp x) := sp_tx _ _

lemma reduce4_eq {x : V 4} (hx : ‖sp x‖ < 1 / 2) : reduce4 x = x := by
  rw [reduce4, reduce_eq hx, tx_sp]

lemma exists_reduce4 (x : V 4) : ∃ n, reduce4 x = x + latt4 n := by
  obtain ⟨n, hn⟩ := exists_reduce (sp x)
  exact ⟨n, by rw [reduce4, hn, tx_add_latt, tx_sp]⟩

@[simp] lemma reduce4_add_latt4 (x : V 4) (n : Freq) :
    reduce4 (x + latt4 n) = reduce4 x := by
  rw [reduce4, time_add_latt4, sp_add_latt4, reduce_add_latt, reduce4]

lemma perOn_reduce4 : PerOn I reduce4 :=
  PerOn.mk fun x _ n => reduce4_add_latt4 x n

lemma reduce4_eventuallyEq {x : V 4} {n : Freq} (h : ‖sp (x + latt4 n)‖ < 1 / 2) :
    reduce4 =ᶠ[𝓝 x] (fun y => y + latt4 n) := by
  have c : Continuous (fun y => ‖sp (y + latt4 n)‖) :=
    ((txCLE 3).symm.continuous.snd.comp (continuous_id.add continuous_const)).norm
  exact ((isOpen_lt c continuous_const).eventually_mem h).mono fun y hy =>
    (reduce4_add_latt4 y n).symm.trans (reduce4_eq hy)

lemma PerOn.reduce4 {f : V 4 → E} (hf : PerOn I f) {x : V 4} (hx : x ∈ slab I) :
    f (reduce4 x) = f x := by
  obtain ⟨n, hn⟩ := exists_reduce4 x
  rw [hn, hf.add_latt4 hx]

/-! ## Periodic sets -/

/-- Invariance under translations. Common definition for `IsPeriodicSet` and
`IsPeriodicSet4`. -/
def PerSet [Add E] (v : Freq → E) (s : Set E) : Prop :=
  ∀ x n, x + v n ∈ s ↔ x ∈ s

abbrev IsPeriodicSet : Set (V 3) → Prop := PerSet latt

abbrev IsPeriodicSet4 : Set (V 4) → Prop := PerSet latt4

namespace PerSet

section
variable [Add E] {v : Freq → E} {s t : Set E}

lemma compl (hs : PerSet v s) : PerSet v sᶜ := fun x n => not_congr (hs x n)

lemma inter (hs : PerSet v s) (ht : PerSet v t) : PerSet v (s ∩ t) :=
  fun x n => and_congr (hs x n) (ht x n)

lemma union (hs : PerSet v s) (ht : PerSet v t) : PerSet v (s ∪ t) :=
  fun x n => or_congr (hs x n) (ht x n)

lemma sdiff (hs : PerSet v s) (ht : PerSet v t) : PerSet v (s \ t) :=
  hs.inter ht.compl

end

section
variable [NormedAddCommGroup E] {v : Freq → E} {s : Set E}

lemma closure (hs : PerSet v s) : PerSet v (closure s) := by
  intro x n
  let e := Homeomorph.addRight (v n)
  have h : e ⁻¹' s = s := Set.ext fun y => hs y n
  change x ∈ e ⁻¹' _root_.closure s ↔ _
  rw [e.preimage_closure, h]

lemma interior (hs : PerSet v s) : PerSet v (interior s) := by
  simpa only [closure_compl, compl_compl] using hs.compl.closure.compl

end

lemma reduce_mem {s : Set (V 3)} (hs : IsPeriodicSet s) {x : V 3} :
    reduce x ∈ s ↔ x ∈ s := by
  obtain ⟨n, hn⟩ := exists_reduce x
  rw [hn, hs x n]

lemma reduce4_mem {s : Set (V 4)} (hs : IsPeriodicSet4 s) {x : V 4} :
    reduce4 x ∈ s ↔ x ∈ s := by
  obtain ⟨n, hn⟩ := exists_reduce4 x
  rw [hn, hs x n]

end PerSet

lemma IsPeriodic.preimage {f : V 3 → E} (hf : IsPeriodic f) (s : Set E) :
    IsPeriodicSet (f ⁻¹' s) := by
  intro x n
  change f (x + latt n) ∈ s ↔ f x ∈ s
  rw [hf.add_latt]

lemma IsPeriodic.support [Zero E] {f : V 3 → E} (hf : IsPeriodic f) :
    IsPeriodicSet (Function.support f) :=
  hf.preimage {e | e ≠ 0}

lemma IsPeriodic.tsupport [Zero E] {f : V 3 → E} (hf : IsPeriodic f) :
    IsPeriodicSet (tsupport f) := hf.support.closure

lemma isPeriodicSet4_slab (I : Set ℝ) : IsPeriodicSet4 (slab I) :=
  fun _ n => add_latt4_mem_slab n

lemma PerOn.preimage {f : V 4 → E} (hf : PerOn univ f) (s : Set E) :
    IsPeriodicSet4 (f ⁻¹' s) := by
  intro x n
  change f (x + latt4 n) ∈ s ↔ f x ∈ s
  rw [hf.add_latt4 (show x ∈ slab univ from trivial)]

/-! ## Periodic copies -/

/-- Union of all lattice translates of a set. -/
def copies (s : Set (V 3)) : Set (V 3) := {x | ∃ n, x + latt n ∈ s}

def copies4 (s : Set (V 4)) : Set (V 4) := {x | ∃ n, x + latt4 n ∈ s}

lemma subset_copies (s : Set (V 3)) : s ⊆ copies s :=
  fun _ hx => ⟨0, by rwa [latt_zero, add_zero]⟩

lemma subset_copies4 (s : Set (V 4)) : s ⊆ copies4 s :=
  fun _ hx => ⟨0, by rwa [latt4_zero, add_zero]⟩

lemma isPeriodicSet_copies (s : Set (V 3)) : IsPeriodicSet (copies s) := by
  intro x n
  constructor <;> rintro ⟨m, hm⟩
  · exact ⟨n + m, by rwa [latt_add, ← add_assoc]⟩
  · exact ⟨-n + m, by rwa [add_assoc, ← latt_add, add_neg_cancel_left]⟩

lemma isPeriodicSet4_copies4 (s : Set (V 4)) : IsPeriodicSet4 (copies4 s) := by
  intro x n
  constructor <;> rintro ⟨m, hm⟩
  · exact ⟨n + m, by rwa [latt4_add, ← add_assoc]⟩
  · exact ⟨-n + m, by rwa [add_assoc, ← latt4_add, add_neg_cancel_left]⟩

lemma mem_copies_iff {s : Set (V 3)} (hs : ∀ x ∈ s, ‖x‖ < 1 / 2) {x : V 3} :
    x ∈ copies s ↔ reduce x ∈ s := by
  constructor
  · rintro ⟨n, hn⟩
    rwa [← reduce_add_latt x n, reduce_eq (hs _ hn)]
  · exact fun hx => (isPeriodicSet_copies s).reduce_mem.mp (subset_copies s hx)

lemma mem_copies4_iff {s : Set (V 4)} (hs : ∀ x ∈ s, ‖sp x‖ < 1 / 2) {x : V 4} :
    x ∈ copies4 s ↔ reduce4 x ∈ s := by
  constructor
  · rintro ⟨n, hn⟩
    rwa [← reduce4_add_latt4 x n, reduce4_eq (hs _ hn)]
  · exact fun hx => (isPeriodicSet4_copies4 s).reduce4_mem.mp (subset_copies4 s hx)

/-! ## Compact spatial representatives -/

/-- Representatives in the centered cube on a slab. -/
def slabReps (I : Set ℝ) : Set (V 4) := slab I ∩ {x | ‖sp x‖ ≤ 1 / 2}

lemma reduce4_mem_slabReps {x : V 4} (hx : x ∈ slab I) : reduce4 x ∈ slabReps I := by
  refine ⟨?_, ?_⟩
  · change reduce4 x 0 ∈ I
    rwa [reduce4_time]
  · change ‖sp (reduce4 x)‖ ≤ _
    rw [sp_reduce4]
    exact norm_reduce_le _

lemma isCompact_slabReps (hI : IsCompact I) : IsCompact (slabReps I) := by
  let s := {y : V 3 | ‖y‖ ≤ 1 / 2}
  have hs : IsCompact s := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : V 3) (1 / 2)
  change IsCompact ((txCLE 3).symm ⁻¹' (I ×ˢ s))
  exact ((txCLE 3).symm.toHomeomorph.isCompact_preimage).mpr (hI.prod hs)

lemma PerOn.image_eq {f : V 4 → E} (hf : PerOn I f) : f '' slab I = f '' slabReps I := by
  refine Subset.antisymm ?_ (image_mono inter_subset_left)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, reduce4_mem_slabReps hx, hf.reduce4 hx⟩

lemma PerOn.isCompact_image [TopologicalSpace E] {f : V 4 → E} (hf : PerOn I f)
    (hI : IsCompact I) (hc : ContinuousOn f (slab I)) : IsCompact (f '' slab I) := by
  rw [hf.image_eq]
  exact (isCompact_slabReps hI).image_of_continuousOn (hc.mono inter_subset_left)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
