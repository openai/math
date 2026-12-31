module

public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscBasic
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import Mathlib.Tactic.FunProp
import OAI.Analysis.AsymptoticField.AnalyticDisc.Basic


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace AnalyticDisc

open Set

variable [Scale]

/-! Basic instances for the scale fields -/

section
variable {K : Type} [RCLike K]

theorem unitNodes_fixed : UnitNodes (fun x : K => fixed x) where
  norm_le := norm_fixed_le
  apart h := by rw [← fixed_sub]; exact norm_fixed (sub_ne_zero.mpr h)

theorem unitNodes_natCast : UnitNodes (fun n : ℕ => (n : Col K)) := by
  simpa [Function.comp_def] using unitNodes_fixed.comp (Nat.cast_injective (R := K))

instance : InfResidue (Col K) := ⟨_, unitNodes_natCast⟩

instance : NormSurj (Col K) where
  exists_eq {r} hr :=
    ⟨cpowN (Real.log r) • (1 : Col K), by simp [norm_smul, norm_cpowN_log hr]⟩

end

/-! Definitions -/

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Analytic disc: Tate on every strictly smaller closed subdisc of the **open** unit
disc. We don't impose boundedness here; in applications this will usually follow
from a bound for the range. -/
@[fun_prop] def Disc (f : 𝓡 → X) : Prop :=
  ∀ r : 𝓡, ‖r‖ < 1 → IsTate (fun z => f (r * z))

/-- Regular on a set: preserves analytic discs contained in the set. -/
@[fun_prop] def RigOn (f : X → Y) (s : Set X) : Prop :=
  ∀ ⦃p : 𝓡 → X⦄, Disc p → (∀ z, ‖z‖ < 1 → p z ∈ s) → Disc (fun z => f (p z))

/-- Disc through `x` varying by at most width `r`.
By Schwarz (in complete ultrametric targets) it varies by at most `‖z‖ * r`. -/
structure WDisc (x : X) (r : ℝ) (p : 𝓡 → X) : Prop where
  center : p 0 = x
  disc : Disc p
  width : ∀ ⦃z⦄, ‖z‖ < 1 → ‖p z - x‖ ≤ r

/-- A submodule over the valuation ring. -/
structure IsDisk (s : Set X) : Prop where
  zero : 0 ∈ s
  add : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x + y ∈ s
  smul : ∀ ⦃a : 𝓡⦄ ⦃x⦄, ‖a‖ ≤ 1 → x ∈ s → a • x ∈ s

/-- Closed bounded disk. The usual domain for the fixed point problem. -/
structure IsBox (s : Set X) : Prop extends IsDisk s where
  isClosed : IsClosed s
  isBounded : Bornology.IsBounded s

/-! ## Disks and boxes -/

section
open scoped Pointwise
variable {s t : Set X} {u : Set Y} {x y : X} {a b : 𝓡}

namespace IsDisk

theorem neg (hs : IsDisk s) (hx : x ∈ s) : -x ∈ s := by
  simpa using hs.smul (a := -1) (by simp) hx

theorem sub (hs : IsDisk s) (hx : x ∈ s) (hy : y ∈ s) : x - y ∈ s := by
  rw [sub_eq_add_neg]
  exact hs.add hx (hs.neg hy)

theorem sum (hs : IsDisk s) {ι : Type*} {a : ι → X} {p : Finset ι}
    (h : ∀ i ∈ p, a i ∈ s) : ∑ i ∈ p, a i ∈ s :=
  Finset.sum_induction a (· ∈ s) (@hs.add) hs.zero h

theorem smul_subset (hs : IsDisk s) (ha : ‖a‖ ≤ 1) : a • s ⊆ s := by
  rintro _ ⟨x, hx, rfl⟩
  exact hs.smul ha hx

theorem smul_mono (hs : IsDisk s) (hab : ‖a‖ ≤ ‖b‖) : a • s ⊆ b • s := by
  obtain rfl | hb := eq_or_ne b 0
  · simp at hab
    exact hab ▸ Subset.rfl
  rw [← mul_div_cancel₀ a hb, mul_smul]
  refine smul_set_mono (hs.smul_subset ?_)
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.mpr hb)).mpr hab

theorem image (hs : IsDisk s) (L : X →L[𝓡] Y) : IsDisk (L '' s) where
  zero := ⟨0, hs.zero, map_zero L⟩
  add := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, hs.add hx hy, map_add ..⟩
  smul := by
    rintro a _ ha ⟨x, hx, rfl⟩
    exact ⟨_, hs.smul ha hx, map_smul ..⟩

theorem preimage (hu : IsDisk u) (L : X →L[𝓡] Y) : IsDisk (L ⁻¹' u) where
  zero := by simpa using hu.zero
  add := fun _ _ hx hy => by simpa using hu.add hx hy
  smul := fun _ _ ha hx => by simpa using hu.smul ha hx

theorem scale (hs : IsDisk s) (a : 𝓡) : IsDisk (a • s) :=
  hs.image (a • .id 𝓡 X)

theorem prod (hs : IsDisk s) (hu : IsDisk u) : IsDisk (s ×ˢ u) where
  zero := ⟨hs.zero, hu.zero⟩
  add _ _ hx hy := ⟨hs.add hx.1 hy.1, hu.add hx.2 hy.2⟩
  smul _ _ ha hx := ⟨hs.smul ha hx.1, hu.smul ha hx.2⟩

theorem inter (hs : IsDisk s) (ht : IsDisk t) : IsDisk (s ∩ t) where
  zero := ⟨hs.zero, ht.zero⟩
  add _ _ hx hy := ⟨hs.add hx.1 hy.1, ht.add hx.2 hy.2⟩
  smul _ _ ha hx := ⟨hs.smul ha hx.1, ht.smul ha hx.2⟩

theorem iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsDisk (s i)) :
    IsDisk (⋂ i, s i) where
  zero := mem_iInter.mpr fun i => (hs i).zero
  add _ _ hx hy := mem_iInter.mpr fun i => (hs i).add (mem_iInter.mp hx i) (mem_iInter.mp hy i)
  smul _ _ ha hx := mem_iInter.mpr fun i => (hs i).smul ha (mem_iInter.mp hx i)

theorem closedBall [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r) :
    IsDisk (Metric.closedBall (0 : X) r) where
  zero := by simpa
  add _ _ hx hy := mem_closedBall_zero_iff.mpr
    (um_add (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy))
  smul := by
    simp only [mem_closedBall_zero_iff, norm_smul]
    exact fun _ _ ha hx => (mul_le_of_le_one_left (norm_nonneg _) ha).trans hx

end IsDisk

namespace IsBox

theorem scale (hs : IsBox s) (a : 𝓡) : IsBox (a • s) :=
  ⟨hs.toIsDisk.scale a, hs.isClosed.smul₀ _, hs.isBounded.smul₀ _⟩

theorem prod (hs : IsBox s) (hu : IsBox u) : IsBox (s ×ˢ u) :=
  ⟨hs.toIsDisk.prod hu.toIsDisk, hs.isClosed.prod hu.isClosed, hs.isBounded.prod hu.isBounded⟩

theorem inter_closed (hs : IsBox s) (ht : IsDisk t) (hc : IsClosed t) : IsBox (s ∩ t) :=
  ⟨hs.toIsDisk.inter ht, hs.isClosed.inter hc, hs.isBounded.subset inter_subset_left⟩

theorem inter (hs : IsBox s) (ht : IsBox t) : IsBox (s ∩ t) :=
  hs.inter_closed ht.toIsDisk ht.isClosed

theorem iInter {ι : Sort*} [Nonempty ι] {s : ι → Set X} (hs : ∀ i, IsBox (s i)) :
    IsBox (⋂ i, s i) :=
  let i := Classical.choice ‹Nonempty ι›
  ⟨IsDisk.iInter fun i => (hs i).toIsDisk,
   isClosed_iInter fun i => (hs i).isClosed,
   (hs i).isBounded.subset (iInter_subset _ i)⟩

theorem closedBall [IsUltrametricDist X] {r : ℝ} (hr : 0 ≤ r) :
    IsBox (Metric.closedBall (0 : X) r) :=
  ⟨.closedBall hr, Metric.isClosed_closedBall, Metric.isBounded_closedBall⟩

end IsBox

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝓡 (E i)]
  {p : ∀ i, Set (E i)}

theorem IsDisk.pi {s : Set ι} (hp : ∀ i ∈ s, IsDisk (p i)) : IsDisk (s.pi p) where
  zero i hi := (hp i hi).zero
  add _ _ hx hy i hi := (hp i hi).add (hx i hi) (hy i hi)
  smul _ _ ha hx i hi := (hp i hi).smul ha (hx i hi)

theorem IsBox.pi (hp : ∀ i, IsBox (p i)) : IsBox (univ.pi p) :=
  ⟨.pi fun i _ => (hp i).toIsDisk,
   isClosed_set_pi fun i _ => (hp i).isClosed,
   Bornology.IsBounded.pi fun i => (hp i).isBounded⟩

theorem IsBox.pi' (hp : ∀ i, IsBox (p i)) : IsBox {x : ∀ i, E i | ∀ i, x i ∈ p i} := by
  convert IsBox.pi hp using 1
  ext
  simp [mem_pi]

end

/-! ## Elementary algebra of discs -/

variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

section Disc

variable {f g : 𝓡 → X}

theorem Disc.differentiableAt [IsUltrametricDist X] [CompleteSpace X]
    (hf : Disc f) {z} (hz : ‖z‖ < 1) : DifferentiableAt 𝓡 f z :=
  BDisc.differentiableAt_of_tate (fun hr => hf _ hr) hz

theorem Disc.congr (hf : Disc f) (h : ∀ z, ‖z‖ < 1 → f z = g z) : Disc g :=
  fun r hr => (hf r hr).congr fun _ hz => h _ (BDisc.norm_rescale hr hz)

@[fun_prop] theorem Disc.const (x : X) : Disc (fun _ => x) :=
  fun _ _ => IsTate.const x

@[fun_prop] theorem Disc.id : Disc (fun z => z) :=
  fun r _ => (IsTate.const r).mul IsTate.id

@[fun_prop] theorem Disc.add (hf : Disc f) (hg : Disc g) : Disc (fun z => f z + g z) :=
  fun r hr => (hf r hr).add (hg r hr)

@[fun_prop] theorem Disc.map (hf : Disc f) (L : X →L[𝓡] Y) : Disc (fun z => L (f z)) :=
  fun r hr => (hf r hr).comp_left L

theorem Disc.bilin (hf : Disc f) {g : 𝓡 → Y} (hg : Disc g)
    (B : X →L[𝓡] Y →L[𝓡] Z) : Disc (fun z => B (f z) (g z)) :=
  fun r hr => (hf r hr).bilin (hg r hr) B

@[fun_prop] theorem Disc.neg (hf : Disc f) : Disc (fun z => -f z) :=
  fun r hr => (hf r hr).neg

@[fun_prop] theorem Disc.sub (hf : Disc f) (hg : Disc g) : Disc (fun z => f z - g z) :=
  fun r hr => (hf r hr).sub (hg r hr)

@[fun_prop] theorem Disc.prodMk (hf : Disc f) {g : 𝓡 → Y} (hg : Disc g) :
    Disc (fun z => (f z, g z)) :=
  fun r hr => (hf r hr).prodMk (hg r hr)

@[fun_prop] theorem Disc.fst {h : 𝓡 → X × Y} (hh : Disc h) : Disc (fun z => (h z).1) :=
  hh.map (.fst 𝓡 X Y)

@[fun_prop] theorem Disc.snd {h : 𝓡 → X × Y} (hh : Disc h) : Disc (fun z => (h z).2) :=
  hh.map (.snd 𝓡 X Y)

@[fun_prop] theorem Disc.clm_apply {L : 𝓡 → X →L[𝓡] Y} (hL : Disc L) (hf : Disc f) :
    Disc (fun z => L z (f z)) :=
  hL.bilin hf (.id _ _)

@[fun_prop] theorem Disc.sum {ι : Type*} (s : Finset ι) {f : ι → 𝓡 → X}
    (hf : ∀ i ∈ s, Disc (f i)) : Disc (fun z => ∑ i ∈ s, f i z) :=
  fun r hr => IsTate.sum (fun i hi => hf i hi r hr)

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝓡 (E i)]

theorem Disc.apply {f : 𝓡 → ∀ i, E i} (hf : Disc f) (i : ι) :
    Disc (fun z => f z i) :=
  hf.map (.proj i)

@[fun_prop] theorem Disc.pi {f : 𝓡 → ∀ i, E i} (hf : ∀ i, Disc (fun z => f z i)) :
    Disc (fun z i => f z i) :=
  fun r hr => IsTate.pi (fun i => hf i r hr)

@[fun_prop] theorem Disc.smul {R : Type*} [NormedRing R] [NormedAlgebra 𝓡 R] [Module R X]
    [IsBoundedSMul R X] [IsScalarTower 𝓡 R X]
    {a : 𝓡 → R} (ha : Disc a) (hf : Disc f) :
    Disc (fun z => a z • f z) :=
  ha.bilin hf (.lsmul 𝓡 R)

@[fun_prop] theorem Disc.mul {R : Type*} [NonUnitalNormedRing R]
    [NormedSpace 𝓡 R] [IsScalarTower 𝓡 R R] [SMulCommClass 𝓡 R R]
    {f g : 𝓡 → R} (hf : Disc f) (hg : Disc g) :
    Disc (fun z => f z * g z) :=
  hf.bilin hg (.mul 𝓡 R)

@[fun_prop] theorem Disc.pow {R : Type*} [NormedRing R] [NormedAlgebra 𝓡 R]
    {f : 𝓡 → R} (hf : Disc f) (n : ℕ) :
    Disc (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using Disc.const (1 : R)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Disc.line (x v : X) : Disc (fun z => x + z • v) :=
  (Disc.const x).add (Disc.id.smul (.const v))

theorem Disc.affine (x v : 𝓡) : Disc (fun z => x + z * v) :=
  Disc.line x v

end Disc

/-! ## API for `RigOn` -/

variable {s : Set X} {f g : X → Y}

@[fun_prop low] theorem RigOn.mono (hf : RigOn f s) {u} (h : u ⊆ s) : RigOn f u :=
  fun _ hp hu => hf hp fun z hz => h (hu z hz)

theorem RigOn.congr (hf : RigOn f s) (h : EqOn f g s) : RigOn g s :=
  fun _ hp hu => (hf hp hu).congr fun z hz => h (hu z hz)

@[fun_prop] theorem RigOn.id : RigOn (fun x => x) s :=
  fun _ hp _ => hp

@[fun_prop] theorem RigOn.const (y : Y) : RigOn (fun _ => y) s :=
  fun _ _ _ => Disc.const y

theorem RigOn.comp {t : Set Y} {g : Y → Z} (hg : RigOn g t)
    (hf : RigOn f s) (hm : MapsTo f s t) : RigOn (g ∘ f) s :=
  fun _ hp hu => hg (hf hp hu) fun z hz => hm (hu z hz)

/-- Composition rule for `fun_prop`. Requires regularity of the outer function only
on the image of the domain. Compare `RigOn.comp`, often useful by hand. -/
@[fun_prop] theorem RigOn.comp_image {g : Y → Z} (hg : RigOn g (f '' s))
    (hf : RigOn f s) : RigOn (fun x => g (f x)) s :=
  hg.comp hf (mapsTo_image ..)

/-- Compose a disc with a regular function. -/
@[fun_prop] theorem Disc.comp_image {p : 𝓡 → X} (hf : RigOn f (p '' {z | ‖z‖ < 1}))
    (hp : Disc p) : Disc (fun z => f (p z)) :=
  hf hp fun z hz => ⟨z, hz, rfl⟩

@[fun_prop] theorem RigOn.add (hf : RigOn f s) (hg : RigOn g s) :
    RigOn (fun x => f x + g x) s :=
  fun _ hp hu => (hf hp hu).add (hg hp hu)

@[fun_prop] theorem RigOn.neg (hf : RigOn f s) : RigOn (fun x => -f x) s :=
  fun _ hp hu => (hf hp hu).neg

@[fun_prop] theorem RigOn.sub (hf : RigOn f s) (hg : RigOn g s) :
    RigOn (fun x => f x - g x) s :=
  fun _ hp hu => (hf hp hu).sub (hg hp hu)

@[fun_prop] theorem RigOn.sum {ι : Type*} (t : Finset ι) {f : ι → X → Y}
    (hf : ∀ i ∈ t, RigOn (f i) s) : RigOn (fun x => ∑ i ∈ t, f i x) s :=
  fun _ hp hu => Disc.sum t fun i hi => hf i hi hp hu

@[fun_prop] theorem RigOn.prodMk (hf : RigOn f s) {g : X → Z} (hg : RigOn g s) :
    RigOn (fun x => (f x, g x)) s :=
  fun _ hp hu => (hf hp hu).prodMk (hg hp hu)

@[fun_prop] theorem RigOn.fst {f : X → Y × Z} (hf : RigOn f s) :
    RigOn (fun x => (f x).1) s :=
  fun _ hp hu => (hf hp hu).fst

@[fun_prop] theorem RigOn.snd {f : X → Y × Z} (hf : RigOn f s) :
    RigOn (fun x => (f x).2) s :=
  fun _ hp hu => (hf hp hu).snd

@[fun_prop] theorem RigOn.clm_apply {L : X → Y →L[𝓡] Z}
    (hL : RigOn L s) (hf : RigOn f s) : RigOn (fun x => L x (f x)) s :=
  fun _ hp hu => (hL hp hu).clm_apply (hf hp hu)

@[fun_prop] theorem rigOn_clm (L : X →L[𝓡] Y) : RigOn (fun x => L x) s :=
  fun _ hp _ => hp.map L

@[fun_prop] theorem RigOn.map (hf : RigOn f s) (L : Y →L[𝓡] Z) :
    RigOn (fun x => L (f x)) s :=
  fun _ hp hu => (hf hp hu).map L

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝓡 (E i)]

@[fun_prop] theorem rigOn_apply {t : Set (∀ i, E i)} (i : ι) :
    RigOn (fun x => x i) t :=
  fun _ hp _ => hp.apply i

theorem RigOn.apply {f : X → ∀ i, E i} (hf : RigOn f s) (i : ι) :
    RigOn (fun x => f x i) s :=
  fun _ hp hu => (hf hp hu).apply i

@[fun_prop] theorem RigOn.pi {f : X → ∀ i, E i} (hf : ∀ i, RigOn (fun x => f x i) s) :
    RigOn (fun x i => f x i) s :=
  fun _ hp hu => Disc.pi fun i => hf i hp hu

@[fun_prop] theorem RigOn.smul {R : Type*} [NormedRing R] [NormedAlgebra 𝓡 R] [Module R Y]
    [IsBoundedSMul R Y] [IsScalarTower 𝓡 R Y]
    {a : X → R} (ha : RigOn a s) (hf : RigOn f s) :
    RigOn (fun x => a x • f x) s :=
  fun _ hp hu => (ha hp hu).smul (hf hp hu)

@[fun_prop] theorem RigOn.mul {R : Type*} [NonUnitalNormedRing R]
    [NormedSpace 𝓡 R] [IsScalarTower 𝓡 R R] [SMulCommClass 𝓡 R R]
    {f g : X → R} (hf : RigOn f s) (hg : RigOn g s) :
    RigOn (fun x => f x * g x) s :=
  fun _ hp hu => (hf hp hu).mul (hg hp hu)

@[fun_prop] theorem RigOn.pow {R : Type*} [NormedRing R] [NormedAlgebra 𝓡 R]
    {f : X → R} (hf : RigOn f s) (n : ℕ) :
    RigOn (fun x => f x ^ n) s :=
  fun _ hp hu => (hf hp hu).pow n

@[fun_prop] theorem RigOn.of_univ (hf : RigOn f univ) : RigOn f s :=
  hf.mono (subset_univ _)

section Complex

variable [NormedSpace 𝓒 X] [NormedSpace 𝓒 Y]
  [IsScalarTower 𝓡 𝓒 X] [IsScalarTower 𝓡 𝓒 Y]

@[fun_prop] theorem Disc.cmap {f : 𝓡 → X} (hf : Disc f) (L : X →L[𝓒] Y) :
    Disc (fun z => L (f z)) :=
  hf.map (L.restrictScalars 𝓡)

@[fun_prop] theorem rigOn_cclm (L : X →L[𝓒] Y) : RigOn (fun x => L x) s :=
  fun _ hp _ => hp.cmap L

@[fun_prop] theorem RigOn.cmap {f : Z → X} {s : Set Z} (hf : RigOn f s) (L : X →L[𝓒] Y) :
    RigOn (fun x => L (f x)) s :=
  fun _ hp hu => (hf hp hu).cmap L

end Complex

-- In use, instance from Col.Scalar.
variable [StarRing 𝓡] [TrivialStar 𝓡]
variable [StarAddMonoid Y] [ContinuousStar Y] [StarModule 𝓡 Y]

@[fun_prop] theorem Disc.star {f : 𝓡 → Y} (hf : Disc f) : Disc (fun z => star (f z)) :=
  hf.map (starL' 𝓡).toContinuousLinearMap

@[fun_prop] theorem RigOn.star (hf : RigOn f s) : RigOn (fun x => star (f x)) s :=
  fun _ hp hu => (hf hp hu).star

end AnalyticDisc

/-! Packing pairs of indices -/

namespace AnalyticDisc

variable [Scale] {ι κ X : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {f : 𝓡 → ι → κ → X}

theorem Disc.apply₂ (hf : Disc f) (i j) : Disc (fun z => f z i j) :=
  (hf.apply i).apply j

theorem Disc.pi₂ (hf : ∀ i j, Disc (fun z => f z i j)) : Disc (fun z i j => f z i j) :=
  Disc.pi fun i => Disc.pi (hf i)

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
