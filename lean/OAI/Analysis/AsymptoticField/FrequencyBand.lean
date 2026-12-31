module

public import OAI.Analysis.AsymptoticField.FrequencyDefs
public import OAI.Analysis.AsymptoticField.Periodic
public import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Scalar
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Vector
import OAI.Analysis.AsymptoticField.Ultrametric
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Spectral restrictions

Active frequencies of a diagonal split as sums of active slice frequencies
(`Overtone.diag`, via a second transform of the family of parallel diagonals).
Hence bands defined by an additive monoid are stable under diagonals and in
particular products. Other closure lemmas. Then more for standard frequencies
(`StdBand`, e.g. for the probe angle in paper III):
* Inversion with decay gives a sup norm bound by the standard
  Fourier coefficients (no factor lost).
* Evaluation inside a Taylor ball along paths with standard spectrum again
  has standard spectrum (`StdBandR.evaluate`, by uniform approximation).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open scoped FastCol
open Set Filter Function

variable [Scale]

/-! ## Taking a diagonal -/

section
variable {P : 𝓡} {F : 𝓡 → 𝓡 → 𝓒}

theorem pcf_slant (h : NearlyInternal (uncurry F)) (hp : ∀ x, Periodic (F x) P) (k)
    {j} (hj : j ∈ cInt) :
    pcf P (fun t => pcf P (fun x => F x (x + t)) k) j =
      pcf P (fun x => pcf P (F x) j) (k - j) := by
  rw [pcf_swap (F := fun t x => F x (x + t))
    (h.after (NearlyInternalOn.id.snd.prod (NearlyInternalOn.id.snd.add NearlyInternalOn.id.fst))),
    funext (fun x => pcf_translate (f := F x)
      (h.after ((NearlyInternalOn.const _).prod .id)) (hp x) hj x),
    pcf_shift_freq]

/-- Fourier coefficients on the diagonal can be estimated by slicing.
A finite union of inverse-linear profiles suffices to control the sharp price. -/
theorem norm_pcf_diag (hf : NearlyInternal (uncurry F)) (hp : ∀ x, Periodic (F x) P)
    (hP : 0 < P) {A : ℝ} {k} (s : Finset 𝓡)
    (h : ∀ j ∈ cInt, ∃ p ∈ s,
      max 1 ‖j - p‖ * ‖pcf P (fun x => pcf P (F x) j) (k - j)‖ ≤ A) :
    ‖pcf P (fun x => F x x) k‖ ≤ A := by
  let q t := pcf P (fun x => F x (x + t)) k
  have nq : NearlyInternal q := NearlyInternalOn.pcf
    (hf.after (NearlyInternalOn.id.snd.prod (NearlyInternalOn.id.snd.add NearlyInternalOn.id.fst)))
      (.const _)
  have pq : Periodic q P := by
    intro t
    simp only [q, ← add_assoc, hp _ _]
  have hz : ‖q 0‖ ≤ A := by
    refine norm_le_of_pcf_decay nq pq hP s (fun j hj => ?_) _
    simp only [q, pcf_slant hf hp k hj]
    exact h j hj
  simpa only [q, add_zero] using hz

end

/-- Active frequency on the unit circle. -/
structure Overtone (f : 𝓡 → 𝓒) (k : 𝓡) : Prop where
  int : k ∈ cInt
  ne : pcf 1 f k ≠ 0

/-- A frequency of the diagonal splits into two slice frequencies. -/
theorem Overtone.diag {F : 𝓡 → 𝓡 → 𝓒} {k}
    (hk : Overtone (fun x => F x x) k)
    (hf : NearlyInternal (uncurry F)) (hp : ∀ x, Periodic (F x) 1) :
    ∃ i j, i + j = k ∧
      (∃ y, Overtone (fun x => F x y) i) ∧ ∃ x, Overtone (F x) j := by
  obtain ⟨j, hj, hz⟩ : ∃ j ∈ cInt, pcf 1 (fun x => pcf 1 (F x) j) (k - j) ≠ 0 := by
    by_contra! h
    exact hk.ne (norm_le_zero_iff.mp
      (norm_pcf_diag hf hp zero_lt_one {0} (fun j hj => by simp [h j hj])))
  have witness {G : 𝓡 → 𝓡 → 𝓒} {a b} (ha : a ∈ cInt)
      (ne : pcf 1 (fun x => pcf 1 (G x) a) b ≠ 0) :
      ∃ x, Overtone (G x) a := by
    by_contra! h
    have e x : pcf 1 (G x) a = 0 := not_ne_iff.mp fun ne => h x ⟨ha, ne⟩
    exact ne (by rw [funext e]; simp [pcf])
  refine ⟨k - j, j, sub_add_cancel .., ?_, witness hj hz⟩
  rw [pcf_swap hf] at hz
  exact witness (cInt.sub_mem hk.int hj) hz

/-! ## Closure lemmas -/

section
variable {U : AddSubmonoid 𝓡}

namespace ChordBand
variable {f g : 𝓡 → 𝓒}

theorem has (hf : ChordBand U f) {k} (hk : Overtone f k) : k ∈ U := by
  by_contra e
  exact hk.ne (hf.tail hk.int e)

theorem of_has (hn : NearlyInternal f) (hp : Periodic f 1)
    (h : ∀ {k}, Overtone f k → k ∈ U) : ChordBand U f :=
  ⟨hn, hp, fun hk e => not_ne_iff.mp fun ne => e (h ⟨hk, ne⟩)⟩

theorem niOn (h : ChordBand U f) {s : Set 𝓡} : NearlyInternalOn f s := h.ni.mono (subset_univ s)

theorem const (a : 𝓒) : ChordBand U (fun _ => a) where
  ni := NearlyInternalOn.const _
  periodic _ := rfl
  tail hk h := by rw [pcf_const one_ne_zero a hk,
    ite_eq_right (ne_of_mem_of_not_mem U.zero_mem h).symm]

theorem add (hf : ChordBand U f) (hg : ChordBand U g) : ChordBand U (fun x => f x + g x) where
  ni := hf.ni.add hg.ni
  periodic := hf.periodic.add hg.periodic
  tail hk h := by rw [pcf_add hf.niOn hg.niOn, hf.tail hk h, hg.tail hk h, add_zero]

theorem const_mul (hf : ChordBand U f) (c : 𝓒) : ChordBand U (fun x => c * f x) where
  ni := (NearlyInternalOn.const _).mul hf.ni
  periodic x := by simp only [hf.periodic x]
  tail hk h := by rw [pcf_cmul _ hf.niOn, hf.tail hk h, mul_zero]

theorem neg (hf : ChordBand U f) : ChordBand U (fun x => -f x) := by
  simpa using hf.const_mul (-1)

theorem sub (hf : ChordBand U f) (hg : ChordBand U g) : ChordBand U (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem diag {F : 𝓡 → 𝓡 → 𝓒}
    (hn : NearlyInternal (uncurry F))
    (hx : ∀ y, ChordBand U (fun x => F x y)) (hy : ∀ x, ChordBand U (F x)) :
    ChordBand U (fun x => F x x) := by
  refine of_has (hn.after (NearlyInternalOn.id.prod .id))
    (fun x => ((hy _).periodic x).trans ((hx _).periodic x)) ?_
  intro k hk
  obtain ⟨_, _, rfl, ⟨_, hi⟩, _, hj⟩ := hk.diag hn fun x => (hy x).periodic
  exact U.add_mem ((hx _).has hi) ((hy _).has hj)

theorem mul (hf : ChordBand U f) (hg : ChordBand U g) : ChordBand U (fun x => f x * g x) :=
  diag (F := fun x y => f x * g y)
    ((hf.ni.after NearlyInternalOn.id.fst).mul (hg.ni.after NearlyInternalOn.id.snd))
    (fun y => by simpa only [mul_comm] using hf.const_mul (g y)) (fun _ => hg.const_mul _)

theorem ci {F : 𝓡 → 𝓡 → 𝓒} {a b : 𝓡}
    (hF : NearlyInternalOn (uncurry F) (univ ×ˢ uIcc a b))
    (h : ∀ t ∈ uIcc a b, ChordBand U (fun x => F x t)) :
    ChordBand U (fun x => AsymptoticField.intervalIntegral a b (F x)) where
  ni := NearlyInternalOn.intervalIntegral_const hF
  periodic x := intervalIntegral_congr (fun t ht => (h t ht).periodic x)
  tail hk e := by
    rw [pcf_intervalIntegral (hF.mono (prod_mono (subset_univ _) Subset.rfl))]
    exact (intervalIntegral_congr (fun t ht => (h t ht).tail hk e)).trans (by simp)

theorem isum {F : 𝓡 → 𝓡 → 𝓒} {a b : 𝓡}
    (hF : NearlyInternalOn (uncurry F) (univ ×ˢ irange a b))
    (h : ∀ t ∈ irange a b, ChordBand U (fun x => F x t)) :
    ChordBand U (fun x => AsymptoticField.isum a b (F x)) where
  ni := NearlyInternalOn.isum hF
  periodic x := isum_congr (fun t ht => (h t ht).periodic x)
  tail hk e := by
    rw [pcf_isum (hF.mono (prod_mono (subset_univ _) Subset.rfl))]
    exact (isum_congr (fun t ht => (h t ht).tail hk e)).trans (by simp)

theorem closed {f : ℕ → 𝓡 → 𝓒} {g : 𝓡 → 𝓒} (h : ∀ n, ChordBand U (f n))
    (ht : TendstoUniformly f g atTop) : ChordBand U g := by
  have ni := niOn_of_tendstoUniformlyOn (fun n => (h n).ni) ht.tendstoUniformlyOn
  refine ⟨ni, fun x => tendsto_nhds_unique (ht.tendsto_at _) ((ht.tendsto_at x).congr
    fun n => ((h n).periodic x).symm), ?_⟩
  intro k hk e
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp ht ε hε).exists
  have ng := ni.mono (subset_univ (uIcc 0 1))
  rw [← sub_zero (pcf _ _ _), ← (h n).tail hk e, ← pcf_sub ng (h n).niOn]
  exact norm_pcf_le one_ne_zero (ng.sub (h n).niOn)
    (fun x _ => (dist_eq_norm ..).symm.trans_le (hn x).le) k

end ChordBand

namespace ChordBandR
variable {f g : 𝓡 → 𝓡}

theorem of_has (hn : NearlyInternal f) (hp : Periodic f 1)
    (h : ∀ {k}, Overtone (fun x => (f x : 𝓒)) k → k ∈ U) :
    ChordBandR U f :=
  ChordBand.of_has hn.ofReal (fun x => by simp only [hp x]) h

theorem ni_real (h : ChordBandR U f) : NearlyInternal f := by
  simpa only [cre_ofReal] using h.ni.cre

theorem periodic_real (h : ChordBandR U f) : Periodic f 1 :=
  fun x => (algebraMap 𝓡 𝓒).injective (h.periodic x)

theorem const (a : 𝓡) : ChordBandR U (fun _ => a) := ChordBand.const _

theorem add (hf : ChordBandR U f) (hg : ChordBandR U g) :
    ChordBandR U (fun x => f x + g x) := by
  simpa only [ChordBandR, map_add] using ChordBand.add hf hg

theorem sub (hf : ChordBandR U f) (hg : ChordBandR U g) :
    ChordBandR U (fun x => f x - g x) := by
  simpa only [ChordBandR, map_sub] using ChordBand.sub hf hg

theorem mul (hf : ChordBandR U f) (hg : ChordBandR U g) :
    ChordBandR U (fun x => f x * g x) := by
  simpa only [ChordBandR, map_mul] using ChordBand.mul hf hg

theorem diag {F : 𝓡 → 𝓡 → 𝓡}
    (hn : NearlyInternal (uncurry F))
    (hx : ∀ y, ChordBandR U (fun x => F x y)) (hy : ∀ x, ChordBandR U (F x)) :
    ChordBandR U (fun x => F x x) :=
  ChordBand.diag (F := fun x y => (F x y : 𝓒)) hn.ofReal hx hy

theorem closed {f : ℕ → 𝓡 → 𝓡} (h : ∀ n, ChordBandR U (f n))
    (ht : TendstoUniformly f g atTop) : ChordBandR U g :=
  ChordBand.closed h (cOfRealCLM.uniformContinuous.comp_tendstoUniformly ht)

variable {F : 𝓡 → 𝓡 → 𝓡} {a b : 𝓡}

theorem ci (hF : NearlyInternalOn (uncurry F) (univ ×ˢ uIcc a b))
    (h : ∀ t ∈ uIcc a b, ChordBandR U (fun x => F x t)) :
    ChordBandR U (fun x => AsymptoticField.intervalIntegral a b (F x)) := by
  convert ChordBand.ci (F := fun x t => (F x t : 𝓒)) hF.ofReal h using 2
  exact (intervalIntegral_ofReal (hF.holdLeft (mem_univ _))).symm

theorem isum (hF : NearlyInternalOn (uncurry F) (univ ×ˢ irange a b))
    (h : ∀ t ∈ irange a b, ChordBandR U (fun x => F x t)) :
    ChordBandR U (fun x => AsymptoticField.isum a b (F x)) := by
  convert ChordBand.isum (F := fun x t => (F x t : 𝓒)) hF.ofReal h using 2
  exact (isum_linear (hF.holdLeft (mem_univ _))
    (Algebra.linearMap 𝓡 𝓒)).symm

end ChordBandR
end

/-! ## Standard frequencies -/

open scoped Topology

namespace StdBand
variable {f g : 𝓡 → 𝓒}

theorem const (a : 𝓒) : StdBand (fun _ => a) :=
  ChordBand.const a

theorem wave (m : ℤ) : StdBand (cchar 1 m) where
  ni := NearlyInternalOn.cchar _ (NearlyInternalOn.const _) NearlyInternalOn.id
  periodic := cchar_periodic _ (intCast_mem _ _)
  tail {_} hk h := by
    rw [pcf_cchar one_ne_zero (intCast_mem _ _) hk, ite_eq_right (fun e => h ⟨_, e⟩)]

theorem add (hf : StdBand f) (hg : StdBand g) : StdBand (fun x => f x + g x) :=
  ChordBand.add hf hg

theorem sub (hf : StdBand f) (hg : StdBand g) : StdBand (fun x => f x - g x) :=
  ChordBand.sub hf hg

theorem conj (hf : StdBand f) : StdBand (fun x => star (f x)) where
  ni := hf.ni.star
  periodic x := by dsimp only; rw [hf.periodic x]
  tail {_} hk h := by
    rw [pcf_star hf.niOn, hf.tail (neg_mem hk), star_zero]
    rintro ⟨m, e⟩
    exact h ⟨-m, by rw [Int.cast_neg, ← e, neg_neg]⟩

theorem eq_of_pcf (hf : StdBand f) (hg : StdBand g)
    (h : ∀ m : ℤ, pcf 1 f m = pcf 1 g m) : f = g := by
  refine AsymptoticField.eq_of_pcf hf.ni hg.ni hf.periodic hg.periodic one_pos (fun k hk => ?_)
  by_cases hk' : ∃ m : ℤ, k = m
  · obtain ⟨m, rfl⟩ := hk'
    exact h m
  · rw [hf.tail hk hk', hg.tail hk hk']

/-- The sup norm can be tested on the standard frequencies alone. -/
theorem norm_le (hf : StdBand f) {B : ℝ} (h : ∀ m : ℤ, ‖pcf 1 f m‖ ≤ B) (x : 𝓡) :
    ‖f x‖ ≤ B := by
  refine norm_le_of_pcf_decay hf.ni hf.periodic one_pos {0} (fun k hk => ?_) x
  refine ⟨0, Finset.mem_singleton_self _, ?_⟩
  by_cases hk' : ∃ m : ℤ, k = m
  · obtain ⟨m, rfl⟩ := hk'
    rw [sub_zero, max_eq_left (IsUltrametricDist.norm_intCast_le_one 𝓡 m), one_mul]
    exact h m
  rw [hf.tail hk hk', norm_zero, mul_zero]
  exact (norm_nonneg _).trans (h 0)

theorem mul (hf : StdBand f) (hg : StdBand g) : StdBand (fun x => f x * g x) :=
  ChordBand.mul hf hg

theorem ci {F : 𝓡 → 𝓡 → 𝓒} {a b : 𝓡}
    (hF : NearlyInternalOn (fun p : 𝓡 × 𝓡 => F p.1 p.2) (univ ×ˢ uIcc a b))
    (h : ∀ t ∈ uIcc a b, StdBand (fun x => F x t)) :
    StdBand (fun x => intervalIntegral a b (F x)) :=
  ChordBand.ci hF h

theorem cre (hf : StdBand f) : StdBandR (fun x => cre (f x)) := by
  unfold StdBandR
  simp only [cre_eq_half, div_eq_mul_inv]
  exact (hf.add hf.conj).mul (const _)

end StdBand

namespace StdBandR
variable {f g : 𝓡 → 𝓡}

theorem const (a : 𝓡) : StdBandR (fun _ => a) :=
  ChordBandR.const a

theorem add (hf : StdBandR f) (hg : StdBandR g) : StdBandR (fun x => f x + g x) :=
  ChordBandR.add hf hg

theorem mul (hf : StdBandR f) (hg : StdBandR g) : StdBandR (fun x => f x * g x) :=
  ChordBandR.mul hf hg

theorem sub (hf : StdBandR f) (hg : StdBandR g) : StdBandR (fun x => f x - g x) :=
  ChordBandR.sub hf hg

end StdBandR

/-! ## Derivatives under periodic Fourier coefficients -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable [FiniteDimensional 𝓡 X] {S : Set X}

theorem RegularOn.cds_pcf_real {F : X → 𝓡 → 𝓡}
    (hf : RegularOn (fun z : X × 𝓡 => F z.1 z.2) (S ×ˢ univ))
    (hs : IsOpen S) {x} (hx : x ∈ S) (vs : List X) (k : 𝓡) :
    AsymptoticField.cds univ vs (fun y => pcf 1 (fun t => (F y t : 𝓒)) k) x =
      pcf 1 (fun t => ((AsymptoticField.cds univ vs (fun y => F y t) x : 𝓡) : 𝓒)) k := by
  simp only [pcf, inv_one, one_smul]
  refine (RegularOn.cds_intervalIntegral_const_open
    (f := fun y t => AsymptoticField.cchar 1 (-k) t * (F y t : 𝓒))
    (a := 0) (b := 1)
    (.mul (.cchar 1 (.const _) RegularOn.id.snd) (hf.ofReal.mono
      (prod_mono_right (subset_univ _)))) hs hx vs).trans (intervalIntegral_congr fun t _ => ?_)
  have h : RegularOn (fun y => F y t) S := hf.holdRight (mem_univ _)
  exact ((h.ofReal.regAt (hs.mem_nhds hx)).cdr.cds_const_mul _ _).trans
    (congrArg (_ * ·) ((h.regAt (hs.mem_nhds hx)).cdr.cds_ofReal _))

/-- Differentiation preserves the spectral condition, by differentiating `pcf`. -/
theorem StdBandR.diffList {F : X → 𝓡 → 𝓡}
    (hs : IsOpen S)
    (hf : RegularOn (fun z : X × 𝓡 => F z.1 z.2) (S ×ˢ univ))
    (ht : ∀ y ∈ S, StdBandR (F y)) {x} (hx : x ∈ S) (vs : List X) :
    StdBandR (fun t => AsymptoticField.cds univ vs (fun y => F y t) x) where
  ni :=
    ((hf.sliceCds_left_prod hs vs).ni.holdLeft hx).ofReal
  periodic t := by
    have e : (fun y => F y (t + 1)) =ᶠ[𝓝 x] fun y => F y t :=
      mem_of_superset (hs.mem_nhds hx) fun _ hy => ChordBandR.periodic_real (ht _ hy) t
    exact congrArg (algebraMap 𝓡 𝓒) (cds_congr_nhds e vs)
  tail {k} hi hk := by
    rw [← hf.cds_pcf_real hs hx vs k]
    have e : (fun y => pcf 1 (fun t => (F y t : 𝓒)) k) =ᶠ[𝓝 x] fun _ => 0 :=
      mem_of_superset (hs.mem_nhds hx) fun _ hy => (ht _ hy).tail hi hk
    exact cds_zero_near e vs

theorem RegularOn.dirDerivWithin_pcf_real {F : X → 𝓡 → 𝓡}
    (hf : RegularOn (fun z : X × 𝓡 => F z.1 z.2) (S ×ˢ univ))
    (hs : IsOpen S) {x} (hx : x ∈ S) (v : X) (k : 𝓡) :
    AsymptoticField.dirDerivWithin univ v (fun y => pcf 1 (fun t => (F y t : 𝓒)) k) x =
      pcf 1 (fun t => ((AsymptoticField.dirDerivWithin univ v (fun y => F y t) x : 𝓡) : 𝓒)) k :=
  hf.cds_pcf_real hs hx [v] k

theorem StdBandR.cd {F : X → 𝓡 → 𝓡}
    (hs : IsOpen S)
    (hf : RegularOn (fun z : X × 𝓡 => F z.1 z.2) (S ×ˢ univ))
    (ht : ∀ y ∈ S, StdBandR (F y)) {x} (hx : x ∈ S) (v : X) :
    StdBandR (fun t => AsymptoticField.dirDerivWithin univ v (fun y => F y t) x) :=
  StdBandR.diffList hs hf ht hx [v]

end

/-! ## Probe spectrum under composition inside a Taylor ball -/

namespace StdBandR

theorem sum_terms {ι : Type} {f : ι → 𝓡 → 𝓡} (hf : ∀ i, StdBandR (f i)) (s : Finset ι) :
    StdBandR (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using const 0
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i) ih

variable {d : ℕ} {g : (Fin d → 𝓡) → 𝓡} {x : Fin d → 𝓡}

/-- Evaluate a symmetric derivative on a list of band-limited
vectors (here the diagonal case). -/
theorem differential {v : 𝓡 → Fin d → 𝓡}
    (hv : ∀ i, StdBandR (fun t => v t i)) (h : RegularAt g x) (k : ℕ) :
    StdBandR (fun t => cds univ (List.replicate k (v t)) g x) := by
  induction k generalizing g with
  | zero => exact const _
  | succ k ih =>
    have eq (w : Fin d → 𝓡) vs :
        cds univ (w :: vs) g x = ∑ i, w i * cds univ vs
          (AsymptoticField.dirDerivWithin univ (asymptoticUnitVec i) g) x := by
      simp only [cds_cons, h.cds_dirDerivWithin]
      exact dirDerivWithin_eq_sum_asymptoticUnitVec ..
    simp only [List.replicate_succ, eq]
    exact sum_terms (fun i => mul (hv i) (ih (h.cd _))) _

open Metric

/-- Evaluation of a field at a point moving in a Taylor ball.
The probe motion has standard spectrum on output as well. -/
theorem evaluate {r a A : ℝ} (ha : 0 < a) (har : a < r)
    (h : RegularOn g (ball x r))
    (jet : ∀ y ∈ ball x r, JetBound (closedBall 0 r) g y A)
    {v : 𝓡 → Fin d → 𝓡}
    (hv : ∀ i, StdBandR (fun t => v t i)) (near : ∀ t, ‖v t - x‖ ≤ a) :
    StdBandR (fun t => g (v t)) := by
  have hr := ha.trans har
  obtain ⟨z, ez⟩ := exists_norm_col_eq (div_pos ha hr)
  have lt : ‖z‖ < 1 := ez.trans_lt ((div_lt_one hr).mpr har)
  have nz : 0 < ‖z‖ := (div_pos ha hr).trans_eq ez.symm
  let w (t) := z⁻¹ • (v t - x)
  have bw : ∀ i, StdBandR (fun t => w t i) := fun i => mul (const _) (sub (hv i) (const _))
  have dx := h.regAt (ball_mem_nhds _ hr)
  refine ChordBandR.closed (f := fun n t => ∑ k ∈ Finset.range n,
     (z ^ k / k.factorial) • cds univ (List.replicate k (w t)) g x)
    (fun n => sum_terms (fun k => mul (const _) (differential bw dx k)) _) ?_
  have hz : Tendsto (fun n => ‖z‖ ^ n * A) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one nz.le lt).mul_const A
  refine tendstoUniformlyOn_univ.mp (squeeze_uniformlyOn hz ?_)
  intro n t _
  have wt : ‖w t‖ ≤ r := by
    unfold w
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ nz, ez, div_mul_cancel₀ _ hr.ne']
    exact near t
  have step : ∀ s ∈ uIcc 0 z, x + s • w t ∈ ball x r :=
    fun s hs => JetThick.ball x r x (mem_ball_self hr) _ wt s ((dc_norm_step hs).trans_lt lt)
  rw [show v t = x + z • w t by simp [w, smul_inv_smul₀ (norm_pos_iff.mp nz)]]
  refine h.taylor_le_open isOpen_ball n step (fun s hs =>
    (jet _ (step s hs)).bound _ ?_)
  exact fun y hy => (List.mem_replicate.mp hy).2.symm ▸ mem_closedBall_zero_iff.mpr wt

end StdBandR

end AsymptoticField

end

end OAI.Analysis
