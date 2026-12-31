module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTreeCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Opposite pairs

Two coefficient calculations for interaction trees, used in proofs involving
the soft law (F A3) and leading hard payment (D8–10):

* **Exposing co-singletons.** Consider the current at a set L of ≥3 legs. Suppose
  we vary the perturbation fields at all the labels missing just one leg. Then
  the change in the current is *linear* in those variations. In fact there's
  an exact difference formula in terms of two-leg currents: treat the variation
  at each co-singleton as a new wave, and take its stress with the singleton
  at the complementary leg. See `Couple.expose`.
* **Stress at opposite momenta.** A direct calculation for two-leg currents.
  We allow one leg to be in harmonic gauge (not necessarily TT), for use
  with residues of propagators in various gauges. See `Couple.opposite` and
  `Couple.residue`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Couple

set_option autoImplicit false

noncomputable section

open scoped TensorRing.Gen

open scoped Matrix
variable {R σ : Type} [Field R] [CharZero R] [Finite σ]

@[expose] public def waves (g H W : M R) (I : Finset Bool) : M R :=
  if I = ∅ then g else if I = {false} then H else if I = {true} then W else 0

/-- Two-leg current, with singleton perturbations $H$ and $W$. -/
@[expose] public def stress (g : M R) (p q : V R) (H W : M R) : M R :=
  current (fun i => if i then q else p) (waves g H W) {false, true}

/-! ### Squarefree coefficients -/

section

omit [CharZero R]

omit [Finite σ] in
lemma series_mark (Y : Finset σ → M R) (I : Finset σ) (a b) :
    series Y a b (MI.mark I) = Y I a b := by simp [series]

lemma head (Y : Finset σ → M R) :
    Series.head.mapMatrix (series Y) = Y ∅ :=
  Matrix.ext fun a b => by simpa using series_mark Y ∅ a b

lemma det_zero {Y : Finset σ → M R} (hg : EE.IsMetric (Y ∅)) :
    di Y 0 * (series Y).det 0 = 1 := by
  rw [di, Series.C_zero, Series.det_zero, head, inv_mul_cancel₀ hg.isUnit_det.ne_zero]

omit [Finite σ] in
lemma powerset_one [DecidableEq σ] (i : σ) : ({i} : Finset σ).powerset = {∅, {i}} := by ext; simp

lemma mul_basis (x y : Series σ R) (i : σ) :
    (x * y) (MI.basis i) = x 0 * y (MI.basis i) + x (MI.basis i) * y 0 := by
  classical
  rw [← MI.mark_singleton, Series.mul_mark]
  simp [powerset_one]

lemma mul_pair [DecidableEq σ] (x y : Series σ R) {i j : σ} (h : i ≠ j) :
    (x * y) (MI.mark {i, j}) =
      x 0 * y (MI.mark {i, j}) + x (MI.mark {i, j}) * y 0 +
        x (MI.basis i) * y (MI.basis j) + x (MI.basis j) * y (MI.basis i) := by
  rw [Series.mul_mark]
  rw [show ({i, j} : Finset σ).powerset = {∅, {i, j}, {i}, {j}} by
    rw [Finset.powerset_insert, powerset_one]
    ext; simp; tauto]
  have e : ({i, j} : Finset σ) \ {i} = {j} := by rw [Finset.pair_comm]; simp [h.symm]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
  · simp [e, h, add_assoc]
  · simp [h]
  · simp [h]
    rw [Finset.pair_comm]
    simp [h.symm]
  · simpa using (Finset.insert_nonempty i {j}).ne_empty.symm

end

/-! ### Extracting a stress

Fix a label set `L` and one of its legs `i`. For the moment we change
only the perturbation at the label `S = L.erase i` (the "back" wave,
opposite the "front" singleton `{i}`). We prove an exact difference
formula for the current level `L` under this change.

To this end relate *pairs* of series (a series before and after the
change) to a single series on just two legs. Think of these two legs
as representing `{i}` and `S`. In the related series, coefficients
without the second leg should agree with the original pair, and
coefficients containing this leg should give the *difference*
between the two series of the pair (scaled by a fixed factor r).

See `Twin` below. After showing that the relation respects multiplication
we can apply it to the calculation of the current. -/

namespace Extraction

open MI (mark basis)

section

omit [CharZero R]

variable [DecidableEq σ]

def Stable (L : Finset σ) (i : σ) (x y : Series σ R) : Prop :=
  ∀ I, I ⊆ L → ¬ L.erase i ⊆ I → x (mark I) = y (mark I)

variable {L : Finset σ} {i : σ} {x y : Series σ R}

lemma Stable.diff_back (h : Stable L i x y) (z : Series σ R) :
    ((x - y) * z) (mark (L.erase i)) = (x - y) (mark (L.erase i)) * z 0 := by
  rw [Series.mul_mark, Finset.sum_eq_single (L.erase i)]
  · simp
  · intro I hI e
    rw [Finset.mem_powerset] at hI
    rw [Series.sub_apply, h I (hI.trans (Finset.erase_subset ..))
      (fun w => e (hI.antisymm w)), sub_self, zero_mul]
  · simp

lemma Stable.diff_full (h : Stable L i x y) (hi : i ∈ L) (z : Series σ R) :
    ((x - y) * z) (mark L) =
      (x - y) (mark L) * z 0 + (x - y) (mark (L.erase i)) * z (basis i) := by
  have p : L.erase i ∈ L.powerset.erase L :=
    Finset.mem_erase.mpr ⟨(Finset.erase_ssubset hi).ne,
      Finset.mem_powerset.mpr (Finset.erase_subset ..)⟩
  rw [Series.mul_mark, ← Finset.add_sum_erase _ _ (show L ∈ L.powerset from by simp),
    Finset.sum_eq_single_of_mem (L.erase i) p]
  · rw [Finset.sdiff_self, Finset.sdiff_erase_self hi, MI.mark_empty, MI.mark_singleton]
  · intro I hI e
    rw [Finset.mem_erase, Finset.mem_powerset] at hI
    have n : I.card ≤ (L.erase i).card := by
      have lt := Finset.card_lt_card (ssubset_of_subset_of_ne hI.2 hI.1)
      rw [Finset.card_erase_of_mem hi]; omega
    rw [Series.sub_apply, h I hI.2
      (fun hs => e (Finset.eq_of_subset_of_card_le hs n).symm), sub_self, zero_mul]

lemma Stable.mul {v w : Series σ R} (h : Stable L i x y) (k : Stable L i v w) :
    Stable L i (x * v) (y * w) := by
  intro I hI n
  rw [Series.mul_mark, Series.mul_mark]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.mem_powerset] at hJ
  have s : I \ J ⊆ I := Finset.sdiff_subset
  rw [h J (hJ.trans hI) (fun a => n (a.trans hJ)), k _ (s.trans hI) (fun a => n (a.trans s))]

end

variable [DecidableEq σ]

structure Twin (L : Finset σ) (i : σ) (r : R)
    (a : Series Bool R) (x : Bool → Series σ R) : Prop where
  stable : Stable L i (x true) (x false)
  head (t) : a 0 = x t 0
  front (t) : a (basis false) = x t (basis i)
  back : a (basis true) = r * (x true - x false) (mark (L.erase i))
  full : a (mark {false, true}) = r * (x true - x false) (mark L)

namespace Twin

variable {L : Finset σ} {i : σ} {r : R}
  {a b : Series Bool R} {x y : Bool → Series σ R}

section Algebra
omit [CharZero R]

lemma C (c : R) : Twin L i r (Series.C c) (fun _ => Series.C c) where
  stable _ _ _ := rfl
  head _ := by simp
  front _ := by classical simp [Series.C_apply]
  back := by simp [Series.C_apply]
  full := by
    have n : mark {false, true} ≠ 0 := by rw [← MI.mark_empty, Ne, MI.mark_inj]; simp
    simp [Series.C_apply, n]

lemma zero : Twin L i r 0 0 := by
  change Twin L i r 0 (fun _ => 0)
  simpa using C (L := L) (i := i) (r := r) 0

lemma one : Twin L i r 1 1 := by
  change Twin L i r 1 (fun _ => 1)
  simpa using C (L := L) (i := i) (r := r) 1

omit [Finite σ] in
lemma sub (ha : Twin L i r a x) (hb : Twin L i r b y) :
    Twin L i r (a - b) (x - y) where
  stable I h n := congrArg₂ (· - ·) (ha.stable I h n) (hb.stable I h n)
  head t := congrArg₂ (· - ·) (ha.head t) (hb.head t)
  front t := congrArg₂ (· - ·) (ha.front t) (hb.front t)
  back := by
    rw [Series.sub_apply, ha.back, hb.back]
    simp only [Pi.sub_apply, Series.sub_apply]
    ring
  full := by
    rw [Series.sub_apply, ha.full, hb.full]
    simp only [Pi.sub_apply, Series.sub_apply]
    ring

lemma neg (ha : Twin L i r a x) : Twin L i r (-a) (-x) := by simpa using zero.sub ha

lemma add (ha : Twin L i r a x) (hb : Twin L i r b y) :
    Twin L i r (a + b) (x + y) := by simpa using ha.sub hb.neg

lemma mul (hi : i ∈ L) (ha : Twin L i r a x) (hb : Twin L i r b y) :
    Twin L i r (a * b) (x * y) := by
  have e : (x * y) true - (x * y) false =
      (x true - x false) * y true + (y true - y false) * x false := by
    simp only [Pi.mul_apply]
    ring
  refine ⟨ha.stable.mul hb.stable, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [ha.head t, hb.head t]
  · intro t
    rw [Pi.mul_apply, mul_basis, mul_basis, ha.head t, hb.head t, ha.front t, hb.front t]
  · rw [e, Series.add_apply, ha.stable.diff_back, hb.stable.diff_back, mul_basis,
      ha.head false, hb.head true, ha.back, hb.back]
    ring
  · rw [e, Series.add_apply, ha.stable.diff_full hi, hb.stable.diff_full hi,
      mul_pair _ _ (by decide), ha.head false, hb.head true,
      ha.full, hb.full, ha.front false, hb.front true, ha.back, hb.back]
    ring

end Algebra

omit [CharZero R] in
lemma congr (ha : Twin L i r a x)
    (ea : Series.Agree {n | n.size ≤ L.card + 2} a b)
    (ex : ∀ t, Series.Agree {n | n.size ≤ L.card + 2} (x t) (y t)) :
    Twin L i r b y := by
  have em (t) (I : Finset σ) (h : I ⊆ L) : x t (mark I) = y t (mark I) :=
    ex t (show (mark I).size ≤ _ from by
      rw [MI.size_mark]; exact (Finset.card_le_card h).trans (by omega))
  constructor
  · intro I h n
    rw [← em _ I h, ← em _ I h, ha.stable I h n]
  · intro t
    rw [← ea, ← ex t, ha.head t] <;> simp
  · intro t
    rw [← ea, ← ex t, ha.front t] <;> simp
  · rw [← ea, ha.back, Series.sub_apply, Series.sub_apply, em _ _ (Finset.erase_subset ..),
      em _ _ (Finset.erase_subset ..)]
    simp
  · rw [← ea, ha.full, Series.sub_apply, Series.sub_apply, em _ _ Finset.Subset.rfl, em _ _ Finset.Subset.rfl]
    simp

lemma half : Twin L i r EE.half (fun _ => EE.half) := by
  simp only [EE.half, Series.algebraMap_eq]
  exact C _

def rel (hi : i ∈ L) (r : R) : EE.Rel (Series Bool R) (Bool → Series σ R) where
  r _ := Twin L i r
  mono h _ := h
  add := add
  mul := mul hi
  neg := neg
  zero := zero
  one := one
  half := half

section
variable (hi : i ∈ L)
include hi

open Series

omit [CharZero R] in
lemma inv1 (ha : Twin L i r a x) (e : a 0 = 0) :
    Twin L i r a.inv1 (fun t => (x t).inv1) := by
  have it k : Twin L i r (inv1It k a) (fun t => inv1It k (x t)) := by
    induction k with
    | zero =>
        simp only [inv1It_zero]
        exact one
    | succ k ih =>
        simp only [inv1It_succ]
        exact one.sub (mul hi ha ih)
  exact (it _).congr (inv1It_agree e _) fun t =>
    inv1It_agree ((ha.head t).symm.trans e) _

lemma sqrt1 (ha : Twin L i r a x) (e : a 0 = 0) :
    Twin L i r (Series.sqrt1 EE.half a) (fun t => Series.sqrt1 EE.half (x t)) := by
  have tail (k) : Twin L i r (sqrt1Tail k EE.half a)
      (fun t => sqrt1Tail k EE.half (x t)) := by
    induction k with
    | zero =>
        simp only [sqrt1Tail_zero]
        exact zero
    | succ k ih =>
        simp only [sqrt1Tail_succ]
        exact mul hi half (ha.sub (mul hi ih ih))
  have it k : Twin L i r (sqrt1It k EE.half a) (fun t => sqrt1It k EE.half (x t)) :=
    one.add (tail k)
  exact (it _).congr (sqrt1It_agree _ e _) fun t =>
    sqrt1It_agree _ ((ha.head t).symm.trans e) _

end

lemma plane (hi : i ∈ L) (ha : Twin L i r a x)
    (p : σ → V R) (k : Fin 4) :
    Twin L i r (planeD (fun t => if t then mom p (L.erase i) else p i) k a)
      (fun t => planeD p k (x t)) := by
  constructor
  · intro I h n
    rw [planeD_apply, planeD_apply, ha.stable I h n]
  · intro t
    simp [planeD, Series.weightD_apply]
  · intro t
    simp [planeD, Series.weightD_apply, ha.front t]
  · rw [Series.sub_apply, planeD_apply, planeD_apply]
    simp [planeD, Series.weightD_apply, ha.back]
    ring
  · rw [planeD_apply, ha.full, Series.sub_apply, Series.sub_apply, planeD_apply, planeD_apply]
    simp [mom, Finset.add_sum_erase _ (fun j => p j k) hi]
    ring

lemma full_mat {hi : i ∈ L}
    {A : M (Series Bool R)} {X : Bool → M (Series σ R)}
    (h : (rel hi r).mat_pi 0 A X) :
    -Series.mat A (mark {false, true}) =
      r • (-Series.mat (X true) (mark L) - -Series.mat (X false) (mark L)) := by
  ext k l
  exact full (neg (h k l))

lemma current (hi : i ∈ L) (p : σ → V R)
    {A : Finset Bool → M R} {X : Bool → Finset σ → M R}
    (hg : EE.IsMetric (A ∅))
    (hs : (rel hi r).mat_pi 0 (series A) (fun t => series (X t))) :
    current (fun t => if t then mom p (L.erase i) else p i) A {false, true} =
      r • (current p (X true) L - current p (X false) L) := by
  let P := rel hi r
  have hdi : Twin L i r (di A) (fun t => di (X t)) := by
    have eq (t) : X t ∅ = A ∅ := by
      ext k l
      rw [← series_mark (X t), ← series_mark A, MI.mark_empty]
      exact (Twin.head (hs k l) t).symm
    simp only [di, eq]
    exact C _

  have hd : Twin L i r (di A * (series A).det - 1)
      (fun t => di (X t) * (series (X t)).det - 1) :=
    (mul hi hdi (P.det_pi hs)).sub one
  have e : (di A * (series A).det - 1) 0 = 0 := by simp [det_zero hg]
  have hu : P.mat_pi 0 (inv A) (fun t => inv (X t)) :=
    fun k l => mul hi (mul hi hdi (hd.inv1 hi e)) (P.adjugate_pi hs k l)
  have hv : Twin L i r (vol A) (fun t => vol (X t)) := mul hi one (hd.sqrt1 hi e)
  have dm k : P.mat_pi 0 ((planeD (fun t => if t then mom p (L.erase i) else p i)).dm (series A) k)
      (fun t => (planeD p).dm (series (X t)) k) :=
    fun _ _ => plane hi (hs _ _) p k
  have ddm k l : P.mat_pi 0 ((planeD (fun t => if t then mom p (L.erase i) else p i)).ddm (series A) k l)
      (fun t => (planeD p).ddm (series (X t)) k l) :=
    fun _ _ => plane hi (dm l _ _) p k
  have hh := full_mat (P.density_pi (Λ' := fun _ => 0) P.zero hv hs hu dm ddm)
  unfold Tree.current
  exact hh

end Twin

variable {L : Finset σ} {Y Z : Finset σ → M R}

omit [Finite σ] in
lemma singletons_ne (hn : 3 ≤ L.card) {i : σ} (hi : i ∈ L) (j : σ) :
    ({j} : Finset σ) ≠ L.erase i := by
  intro e
  have := congrArg Finset.card e
  rw [Finset.card_singleton, Finset.card_erase_of_mem hi] at this
  omega

omit [Finite σ] in
lemma empty_ne (hn : 3 ≤ L.card) {i : σ} (hi : i ∈ L) :
    ∅ ≠ L.erase i := by
  intro e
  have := congrArg Finset.card e
  rw [Finset.card_empty, Finset.card_erase_of_mem hi] at this
  omega

lemma single (hn : 3 ≤ L.card) {i : σ} (hi : i ∈ L)
    (p : σ → V R) (hg : EE.IsMetric (Y ∅))
    (h : ∀ I, I ⊆ L → I ≠ L.erase i → Y I = Z I) (r : R) :
    r • (current p Y L - current p Z L) =
      stress (Y ∅) (p i) (mom p (L.erase i)) (Y {i})
        (r • (Y (L.erase i) - Z (L.erase i))) := by
  let A := waves (Y ∅) (Y {i}) (r • (Y (L.erase i) - Z (L.erase i)))
  let X := fun t : Bool => if t then Y else Z
  have m : EE.IsMetric (A ∅) := by simpa [A, waves] using hg
  have s : (Twin.rel hi r).mat_pi 0 (series A) (fun t => series (X t)) := by
    intro k l
    change Twin L i r (series A k l) (fun t => series (X t) k l)
    constructor
    · intro I hI e
      rw [series_mark, series_mark]
      have n : I ≠ L.erase i := fun f => e (by rw [f])
      exact congrArg (fun U : M R => U k l) (h I hI n)
    · intro t
      rw [← MI.mark_empty, ← MI.mark_empty, series_mark, series_mark]
      cases t <;> simp [A, X, waves, h ∅ (by simp) (empty_ne hn hi)]
    · intro t
      rw [← MI.mark_singleton, ← MI.mark_singleton, series_mark, series_mark]
      cases t <;> simp [A, X, waves, h {i} (by simpa) (singletons_ne hn hi i)]
    · rw [← MI.mark_singleton, Series.sub_apply, series_mark, series_mark, series_mark]
      simp [A, X, waves]
    · rw [Series.sub_apply, series_mark, series_mark, series_mark]
      simp [A, X, waves, h L Finset.Subset.rfl (Finset.erase_ssubset hi).ne.symm,
        show ({false, true} : Finset Bool) ≠ {false} from by decide]
  simpa only [X, A, stress, Bool.false_eq_true, ↓reduceIte] using (Twin.current hi p m s).symm

-- Telescope over all changes.

lemma many (hn : 3 ≤ L.card) (p : σ → V R) (hg : EE.IsMetric (Y ∅))
    (r : R) {s : Finset σ} (hs : s.Nonempty) (sub : s ⊆ L)
    (h : ∀ I, I ⊆ L → (∀ i ∈ s, I ≠ L.erase i) → Y I = Z I) :
    r • (current p Y L - current p Z L) =
      ∑ i ∈ s, stress (Y ∅) (p i) (mom p (L.erase i)) (Y {i})
        (r • (Y (L.erase i) - Z (L.erase i))) := by
  induction hs using Finset.Nonempty.cons_induction generalizing Z with
  | singleton i =>
      rw [Finset.sum_singleton]
      simp only [Finset.mem_singleton, forall_eq] at h
      exact single hn (sub (Finset.mem_singleton_self i)) p hg h r
  | cons i s his _ ih =>
      have hi : i ∈ L := sub (by simp)
      have hs : s ⊆ L := fun _ e => sub (Finset.mem_cons.mpr (.inr e))
      let W := fun I => if I = L.erase i then Y I else Z I
      have wz I (e : I ≠ L.erase i) : W I = Z I := ite_eq_right e
      have wi : W (L.erase i) = Y (L.erase i) := ite_eq_left rfl
      have yw I (hI : I ⊆ L) (e : ∀ j ∈ s, I ≠ L.erase j) : Y I = W I := by
        by_cases n : I = L.erase i
        · rw [n, wi]
        · rw [wz I n]
          apply h I hI
          intro j hj
          rcases Finset.mem_cons.mp hj with rfl | hj
          · exact n
          · exact e j hj
      have y0 := yw ∅ (by simp) fun _ e => empty_ne hn (hs e)
      have yi := yw {i} (by simpa) fun _ e => singletons_ne hn (hs e) i
      have mw : EE.IsMetric (W ∅) := y0 ▸ hg
      rw [← sub_add_sub_cancel _ (current p W L), smul_add, add_comm, ih hs yw,
        single hn hi p mw (fun I _ => wz I) r, wi, ← y0, ← yi, Finset.sum_cons]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
      rw [wz _ (show L.erase j ≠ L.erase i from
        fun e => his (L.erase_injOn (hs hj) hi e ▸ hj))]

end Extraction

/-- Differencing out all co-singleton changes gives a sum of stresses
(for the singleton against the scaled jump on its complement). -/
public theorem expose [DecidableEq σ] {L : Finset σ} (hn : 3 ≤ L.card)
    (p : σ → V R) {Y Z : Finset σ → M R} (hg : EE.IsMetric (Y ∅))
    (agree : ∀ I, I ⊆ L → I.card + 1 ≠ L.card → Y I = Z I)
    (r : R) :
    r • (current p Y L - current p Z L) =
      ∑ i ∈ L, stress (Y ∅) (p i) (mom p (L.erase i)) (Y {i})
        (r • (Y (L.erase i) - Z (L.erase i))) := by
  apply Extraction.many hn p hg r (Finset.card_pos.mp (by omega)) Finset.Subset.rfl
  intro I hI h
  apply agree I hI
  intro e
  have hs : (L \ I).card = 1 := by rw [Finset.card_sdiff_of_subset hI]; omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs
  apply h i (Finset.sdiff_subset (show i ∈ L \ I from by rw [hi]; simp))
  rw [← Finset.sdiff_singleton_eq_erase, ← hi, sdiff_sdiff_eq_self hI]

/-! ### Stress at opposite momenta

We calculate Ricci at the pair label. The curl term drops out, since
it differentiates at the total momentum (zero). The wedge term only
involves first-order Christoffels; variation of the metric inverse
doesn't enter. As the first-order Ricci coefficients vanish individually,
to get the current it's enough to process this Ricci coefficient with
the *background* metric. -/

namespace Stress

open MI (basis mark)

def conn (u : M R) (k : V R) (H : M R) :=
  EE.christ u (fun a => k a • H)

section Contractions

variable {u H W : M R} {k : V R} (hu : u.IsSymm)
  (hH : H.IsSymm) (hn : k ⬝ᵥ (u *ᵥ k) = 0) (a b : Fin 4)

omit [CharZero R] in
lemma null_flat (hn : k ⬝ᵥ (u *ᵥ k) = 0) :
    ∑ i, ∑ j, k i * u i j * k j = 0 := by
  simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hn

include hu hH hn

lemma curl (hh : EE.gaugeSymbol u k H = 0) :
    ∑ i, (k i * conn u k H i b a - k b * conn u k H i i a) = 0 := by
  have t (c) : ∑ i, ∑ j, H c i * u i j * k j =
      (algebraMap ℚ R 2⁻¹ * ∑ i, ∑ j, u i j * H i j) * k c := by
    simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, EE.half, EE.pair]
      using congrFun (sub_eq_zero.mp hh) c
  simp only [conn, EE.christ, EE.half, Matrix.smul_apply]
  tensor_ring over ℚ [hu.apply, hH.apply, null_flat hn, t]

lemma wedge (ht : H *ᵥ (u *ᵥ k) = 0) (hz : EE.pair u H = 0) (hw : W.IsSymm) :
    (∑ i, ∑ l,
       (conn u k H i i l * conn u (-k) W l b a +
          conn u (-k) W i i l * conn u k H l b a -
        (conn u k H i b l * conn u (-k) W l i a +
          conn u (-k) W i b l * conn u k H l i a))) =
      EE.half * EE.pair (EE.raise u H) W * (k a * k b) := by
  have t (c) : ∑ i, ∑ j, H c i * u i j * k j = 0 := by
    simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using congrFun ht c
  unfold EE.pair at hz
  simp only [conn, EE.christ, EE.half, Matrix.smul_apply, Pi.neg_apply,
    EE.pair, EE.raise, Matrix.mul_apply]
  tensor_ring over ℚ [hu.apply, hH.apply, hw.apply, null_flat hn, t, hz]

end Contractions

/-! #### Series calculation -/

local notation "ι" => Fin 4

def curvature (p : σ → V R) (Γ : ι → ι → ι → Series σ R) (a b : ι) : Series σ R :=
  ∑ c, (planeD p c (Γ c b a) - planeD p b (Γ c c a) +
    ∑ l, (Γ c c l * Γ l b a - Γ c b l * Γ l c a))

section Christoffel

lemma ric_eq {g : M (Series σ R)} (hg : IsUnit g.det)
    (p : σ → V R) (a b : ι) :
    EE.ricci g⁻¹ ((planeD p).dm g) ((planeD p).ddm g) a b =
      curvature p ((planeD p).christ g) a b := by
  simp only [curvature, (planeD p).deriv_christ hg]
  rfl

variable (p : σ → V R) (g : M (Series σ R))

lemma christ_head (a b c) : (planeD p).christ g a b c 0 = 0 := by
  simp [EE.CoordD.christ, EE.christ, EE.CoordD.dm, planeD, Series.weightD_apply]

lemma christ_basis (a b c) (i : σ) :
    (planeD p).christ g a b c (basis i) =
      conn (Series.mat g⁻¹ 0) (p i) (Series.mat g (basis i)) a b c := by
  simp only [EE.CoordD.christ, EE.christ, EE.half, Series.algebraMap_eq,
    Series.C_mul_apply, Series.sum_apply, mul_basis]
  simp [EE.CoordD.dm, planeD, Series.weightD_apply, conn, EE.christ, EE.half]

end Christoffel

variable [DecidableEq σ] {i j : σ}

/-- Ricci (and its contractions) starts at the pair label. -/
structure Top (i j : σ) (x : Series σ R) (r : R) : Prop where
  head : x 0 = 0
  left : x (basis i) = 0
  right : x (basis j) = 0
  coeff : x (mark {i, j}) = r

section Curvature
variable {p : σ → V R} {u H W : M R} {Γ : ι → ι → ι → Series σ R}

omit [DecidableEq σ] in
lemma curvature_single (zc : ∀ a b c, Γ a b c 0 = 0)
    (ci : ∀ a b c, Γ a b c (basis i) = conn u (p i) H a b c)
    (hu : u.IsSymm) (hH : H.IsSymm) (hn : p i ⬝ᵥ (u *ᵥ p i) = 0)
    (hh : EE.gaugeSymbol u (p i) H = 0) (a b : ι) :
    curvature p Γ a b (basis i) = 0 := by
  simpa [curvature, mul_basis, zc, ci, planeD, Series.weightD_apply]
    using curl hu hH hn a b hh

lemma curvature_pair (hne : i ≠ j) (hm : p j = -p i)
    (zc : ∀ a b c, Γ a b c 0 = 0)
    (ci : ∀ a b c, Γ a b c (basis i) = conn u (p i) H a b c)
    (cj : ∀ a b c, Γ a b c (basis j) = conn u (p j) W a b c)
    (hu : u.IsSymm) (hH : H.IsSymm) (hn : p i ⬝ᵥ (u *ᵥ p i) = 0)
    (ht : H *ᵥ (u *ᵥ p i) = 0) (hz : EE.pair u H = 0)
    (hw : W.IsSymm) (hh : EE.gaugeSymbol u (p j) W = 0) (a b : ι) :
    Top i j (curvature p Γ a b)
      (EE.half * EE.pair (EE.raise u H) W * (p i a * p i b)) where
  head := by simp [curvature, zc, planeD, Series.weightD_apply]
  left := curvature_single zc ci hu hH hn (by simp [EE.gaugeSymbol, ht, hz]) a b
  right := curvature_single zc cj hu hw (by simpa [hm, Matrix.mulVec_neg]) hh a b
  coeff := by
    have em : mom p {i, j} = 0 := by simp [mom, hne, hm]
    simpa [curvature, planeD_apply, mul_pair _ _ hne, em, zc, ci, cj, hm]
      using wedge hu hH hn a b ht hz hw

end Curvature

namespace Top

omit [CharZero R]

variable {x y : Series σ R} {a b : R}

omit [Finite σ] in
lemma sub (hx : Top i j x a) (hy : Top i j y b) : Top i j (x - y) (a - b) where
  head := by simp [hx.head, hy.head]
  left := by simp [hx.left, hy.left]
  right := by simp [hx.right, hy.right]
  coeff := by simp [hx.coeff, hy.coeff]

omit [Finite σ] in
lemma sum {f : ι → Series σ R} {r : ι → R} (h : ∀ k, Top i j (f k) (r k)) :
    Top i j (∑ k, f k) (∑ k, r k) where
  head := by simp [(h _).head]
  left := by simp [(h _).left]
  right := by simp [(h _).right]
  coeff := by simp [(h _).coeff]

lemma mul (hne : i ≠ j) (hx : Top i j x a) (hy : y 0 = b) :
    Top i j (x * y) (a * b) where
  head := by simp [hx.head]
  left := by simp [mul_basis, hx.head, hx.left]
  right := by simp [mul_basis, hx.head, hx.right]
  coeff := by simp [mul_pair _ _ hne, hx.head, hx.left, hx.right, hx.coeff, hy]

lemma mul_left (hne : i ≠ j) (hy : y 0 = b) (hx : Top i j x a) :
    Top i j (y * x) (b * a) := by rw [mul_comm, mul_comm b]; exact hx.mul hne hy

end Top

def post (μ : Series σ R) (g u ric : M (Series σ R)) :=
  (2 * μ) • EE.raise u (ric + (0 - EE.half * EE.pair u ric) • g)

lemma post_pair (hne : i ≠ j)
    (μ : Series σ R) (g u ric : M (Series σ R))
    (U : M R) (k : V R) (A : R)
    (hμ : μ 0 = 1) (hu : ∀ a b, u a b 0 = U a b)
    (hs : U.IsSymm) (hn : k ⬝ᵥ (U *ᵥ k) = 0)
    (h : ∀ a b, Top i j (ric a b) (EE.half * A * (k a * k b))) :
    -Series.mat (post μ g u ric) (mark {i, j}) =
      (-A) • Matrix.vecMulVec (U *ᵥ k) (U *ᵥ k) := by
  let r := Matrix.of fun a b => EE.half * A * (k a * k b)
  have tz : EE.pair U r = 0 := by
    simp only [EE.pair, r, Matrix.of_apply]
    tensor_ring [null_flat hn]
  have tr : Top i j (EE.half * EE.pair u ric) 0 := by
    have t : Top i j (EE.pair u ric) (EE.pair U r) := Top.sum fun a =>
      Top.sum fun b => Top.mul_left hne (hu a b) (h a b)
    rw [tz] at t
    simpa only [mul_zero] using t.mul_left hne (y := EE.half) rfl
  have te a b : Top i j ((ric + (0 - EE.half * EE.pair u ric) • g) a b) (r a b) := by
    rw [zero_sub, neg_smul, ← sub_eq_add_neg]
    simpa only [r, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      zero_mul, sub_zero] using (h a b).sub (tr.mul hne (y := g a b) rfl)
  have two : (2 * μ) 0 = 2 := by rw [two_mul]; simp [hμ, one_add_one_eq_two]
  ext a b
  have tp : Top i j (post μ g u ric a b) (2 * EE.raise U r a b) :=
    Top.mul_left hne two (Top.sum fun c => Top.mul hne
      (Top.sum fun d => Top.mul_left hne (hu a d) (te d c)) (hu c b))
  rw [Matrix.neg_apply, Series.mat_apply, tp.coeff]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    EE.raise, Matrix.mul_apply, r, Matrix.of_apply, EE.half]
  tensor_ring over ℚ [hs.apply]

end Stress

open Stress in
/-- Opposite stress (including harmonic representatives on the second leg). -/
public theorem opposite [DecidableEq σ] {p : σ → V R} {Y : Finset σ → M R}
    {i j : σ} (hne : i ≠ j) (hm : p j = -p i)
    (hg : EE.IsMetric (Y ∅)) (hi : Polar (Y ∅) (p i) (Y {i}))
    (hs : (Y {j}).IsSymm) (hj : EE.gaugeSymbol (Y ∅)⁻¹ (p j) (Y {j}) = 0) :
    current p Y {i, j} =
      (-EE.pair (EE.raise (Y ∅)⁻¹ (Y {i})) (Y {j})) •
        Matrix.vecMulVec ((Y ∅)⁻¹ *ᵥ p i) ((Y ∅)⁻¹ *ᵥ p i) := by
  have hg' : IsUnit (series Y).det := by
    rw [Series.isUnit_iff, Series.det_zero, head]
    exact hg.isUnit_det
  have hu : Series.mat (series Y)⁻¹ 0 = (Y ∅)⁻¹ := by
    change (series Y)⁻¹.map Series.head = _
    rw [← EE.inv_map _ hg']
    exact congrArg Inv.inv (head Y)
  have c (t) (a b d) : (planeD p).christ (series Y) a b d (MI.basis t) =
      conn (Y ∅)⁻¹ (p t) (Y {t}) a b d := by
    have eq : Series.mat (series Y) (MI.mark {t}) = Y {t} := Matrix.ext (series_mark Y {t})
    rw [christ_basis, hu, ← MI.mark_singleton, eq]
  have hv := Series.invM_mul (det_zero hg)
  have h_inv : inv Y = (series Y)⁻¹ := (Matrix.inv_eq_left_inv hv).symm
  simp only [current, h_inv]
  apply post_pair hne _ _ _ _ _ _ _ (by simp [vol])
    (fun a b => Matrix.ext_iff.mpr hu a b) hg.inv_isSymm hi.null
  intro a b
  rw [ric_eq hg']
  exact curvature_pair hne hm (christ_head _ _) (c i) (c j) hg.inv_isSymm
    hi.symm hi.null hi.transverse hi.trace hs hj a b

/-! ### Residue with a slice projection -/

lemma gauge_proj {u D : M R} {k : V R} (hu : u.IsSymm) (hd : D.IsSymm)
    (hn : k ⬝ᵥ (u *ᵥ k) = 0) (v : V R) :
    let P := 1 - Matrix.vecMulVec v k
    EE.gaugeSymbol u k (Pᵀ * D * P) = EE.gaugeSymbol u k D := by
  dsimp only
  funext a
  simp only [EE.gaugeSymbol, Matrix.mulVec, dotProduct, Matrix.mul_apply, EE.pair,
    Matrix.transpose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
    Pi.sub_apply, Pi.smul_apply, EE.half]
  tensor_ring over ℚ [hu.apply, hd.apply, Stress.null_flat hn]

lemma pair_proj {A : M R} {k : V R} (hs : A.IsSymm) (ht : A *ᵥ k = 0)
    (v : V R) (D : M R) :
    let P := 1 - Matrix.vecMulVec v k
    EE.pair A (Pᵀ * D * P) = EE.pair A D := by
  dsimp only
  have t (a) : ∑ b, A a b * k b = 0 := congrFun ht a
  simp only [Matrix.mul_apply, EE.pair, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply]
  tensor_ring [hs.apply, t]

lemma stress_eq {g : M R} {p q : V R} {H W : M R}
    (hg : EE.IsMetric g) (he : q = -p) (hi : Polar g p H) (hs : W.IsSymm)
    (hw : EE.gaugeSymbol g⁻¹ q W = 0) :
    stress g p q H W =
      (-EE.pair (EE.raise g⁻¹ H) W) • Matrix.vecMulVec (g⁻¹ *ᵥ p) (g⁻¹ *ᵥ p) := by
  unfold stress
  rw [opposite (by decide) (by simpa)]
  · simp [waves]
  all_goals simpa [waves]

/-- Stress with the second input given by the numerator of the propagator
(up to a scalar), with any slicing vector. -/
public theorem residue {g : M R} {p q : V R} {H J : M R}
    (hg : EE.IsMetric g) (he : q = -p) (hi : Polar g p H)
    (hs : J.IsSymm) (hc : q ᵥ* J = 0) (v : V R) (r : R) :
    let P := 1 - Matrix.vecMulVec v q;
    stress g p q H (r • (Pᵀ * revLower g J * P)) =
      (-(r * EE.pair H J)) • Matrix.vecMulVec (g⁻¹ *ᵥ p) (g⁻¹ *ᵥ p) := by
  intro P
  have sr : (revLower g J).IsSymm :=
    (EE.raise_isSymm hg.isSymm hs).sub (hg.isSymm.smul _)
  have sw : (Pᵀ * revLower g J * P).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, sr.eq,
      Matrix.transpose_transpose, mul_assoc]
  have e : revLower g J = EE.rev g g⁻¹ (EE.raise g J) := by
    rw [EE.rev, EE.pair_raise hg.isSymm, hg.lower_inv]
    rfl
  have n : q ⬝ᵥ (g⁻¹ *ᵥ q) = 0 := by
    rw [he, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    exact hi.null
  have z : J *ᵥ q = 0 := by rw [← hs.eq, Matrix.mulVec_transpose, hc]
  have h : EE.gaugeSymbol g⁻¹ q (r • (Pᵀ * revLower g J * P)) = 0 := by
    rw [(EE.gaugeSymbol_linear ..).map_smul, gauge_proj hg.inv_isSymm sr n,
      hg.gaugeSymbol_rev, e, hg.rev_rev (by simp), EE.raise,
      Matrix.mulVec_mulVec, mul_assoc, hg.mul_inv, mul_one,
      ← Matrix.mulVec_mulVec, z, Matrix.mulVec_zero, smul_zero]
  have t : EE.raise g⁻¹ H *ᵥ q = 0 := by
    rw [EE.raise, he, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hi.transverse, Matrix.mulVec_zero, neg_zero]
  have k : EE.pair (EE.raise g⁻¹ H) (revLower g J) = EE.pair H J := by
    rw [e, EE.rev, EE.pair_sub, EE.pair_smul, EE.pair_raise hg.isSymm, hg.lower_raise,
      EE.pair_comm _ g, hg.pair_raise_self, hi.trace, mul_zero, sub_zero]
  rw [stress_eq hg he hi (sw.smul _) h, EE.pair_smul,
    pair_proj (EE.raise_isSymm hg.inv_isSymm hi.symm) t, k]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Couple
