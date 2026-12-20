module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Family
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Map
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Mapping packet fans

Lattice maps transport fans and stable cuts. Injective maps also
reflect stability. Changing units (rescaling depth) has no effect.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L M : Type*} [Lattice L] [Lattice M]
  {lo hi x y z u v : L} {Λ Λ' Λ'' ι κ : Type*}
  {a b : ℝ} {P : Λ → ℝ → L} {Q : Λ' → ℝ → L}
  {s t : Finset Λ} {d e : Λ → ℝ}
  {C : Set ι} {w : ι → ℝ} {F : ι → Λ → ℝ → L}
  {lo' hi' : M} {f : L → M} {P' : Λ → ℝ → M}
  {F' : ι → Λ → ℝ → M}

theorem IsComplOn.map (h : IsComplOn lo hi x y) (hf : LatMapOn lo hi lo' hi' f) :
    IsComplOn lo' hi' (f x) (f y) where
  inf := by rw [← hf.inf h.left h.right, h.inf, hf.lo]
  sup := by rw [← hf.sup h.left h.right, h.sup, hf.hi]

theorem SplitsAt.map (h : SplitsAt x y u) (hf : LatMapOn lo hi lo' hi' f)
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) : SplitsAt (f x) (f y) (f u) := by
  have hu : u ∈ Icc lo hi :=
    ⟨(inf_mem_Icc hx hy).1.trans h.lower,h.upper.trans (sup_mem_Icc hx hy).2⟩
  apply SplitsAt.mk'
  · rw [← hf.inf hx hy]
    exact hf.mono (inf_mem_Icc hx hy) hu h.lower
  · rw [← hf.inf hu hx, ← hf.inf hu hy,
      ← hf.sup (inf_mem_Icc hu hx) (inf_mem_Icc hu hy), h.sup]

theorem SplitsAt.of_map (h : SplitsAt (f x) (f y) (f u))
    (hf : LatMapOn lo hi lo' hi' f) (hinj : InjOn f (Icc lo hi))
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hu : u ∈ Icc lo hi) :
    SplitsAt x y u := by
  apply SplitsAt.mk'
  · rw [← hf.le_iff hinj (inf_mem_Icc hx hy) hu, hf.inf hx hy]
    exact h.lower
  · rw [← hf.le_iff hinj hu
        (sup_mem_Icc (inf_mem_Icc hu hx) (inf_mem_Icc hu hy)),
      hf.sup (inf_mem_Icc hu hx) (inf_mem_Icc hu hy),
      hf.inf hu hx, hf.inf hu hy, h.sup]

namespace IsFan
variable (h : IsFan lo hi a P) (hf : LatMapOn lo hi lo' hi' f)
  (hp : ∀ i t, f (P i t) = P' i t)
include h hf hp

theorem map_packetMeet (s d) :
    f (packetMeet hi P s d) = packetMeet hi' P' s d := by
  rw [packetMeet, hf.fmeet (right_mem_Icc.mpr h.le) (fun _ _ => h.mem ..), hf.hi]
  exact fmeet_congr fun _ _ => hp ..

theorem map_pair_iff {x y : M} :
    FanPair hi' a P' x y ↔ ∃ u v, FanPair hi a P u v ∧ x = f u ∧ y = f v :=
  fanPair_map_iff f (fun _ _ _ _ => (h.map_packetMeet hf hp ..).symm)

theorem map : IsFan lo' hi' a P' where
  le := hf.le h.le
  pos := h.pos
  mem i t := by rw [← hp]; exact hf.mem (h.mem ..)
  anti i _ _ hle := by
    rw [← hp, ← hp]
    exact hf.mono (h.mem ..) (h.mem ..) (h.anti i hle)
  zero i := by rw [← hp, h.zero, hf.hi]
  full i := by rw [← hp, h.full, hf.lo]
  compl q := by
    obtain ⟨_,_,q',rfl,rfl⟩ := (h.map_pair_iff hf hp).mp q
    exact (h.compl q').map hf

theorem map_stable (hu : FanStable lo hi a P u) :
    FanStable lo' hi' a P' (f u) where
  mem := hf.mem hu.mem
  splits q := by
    obtain ⟨_,_,q',rfl,rfl⟩ := (h.map_pair_iff hf hp).mp q
    exact (hu.splits q').map hf (h.compl q').left (h.compl q').right

theorem map_stable_iff (hinj : InjOn f (Icc lo hi)) (hu : u ∈ Icc lo hi) :
    FanStable lo' hi' a P' (f u) ↔ FanStable lo hi a P u :=
  ⟨fun hv => ⟨hu,fun q =>
    (hv.splits ((h.map_pair_iff hf hp).mpr ⟨_,_,q,rfl,rfl⟩)).of_map hf hinj
      (h.compl q).left (h.compl q).right hu⟩,
    h.map_stable hf hp⟩

end IsFan

theorem CompatibleFans.map (h : CompatibleFans lo hi a b P Q)
    (hf : LatMapOn lo hi lo' hi' f) {Q' : Λ' → ℝ → M}
    (hp : ∀ i t, f (P i t) = P' i t) (hq : ∀ i t, f (Q i t) = Q' i t) :
    CompatibleFans lo' hi' a b P' Q' where
  left := h.left.map hf hp
  right := h.right.map hf hq
  stable_left i t := by rw [← hp]; exact h.right.map_stable hf hq (h.stable_left i t)
  stable_right i t := by rw [← hq]; exact h.left.map_stable hf hp (h.stable_right i t)

namespace IsFanFam
variable (h : IsFanFam lo hi C w F) (hf : LatMapOn lo hi lo' hi' f)
  (hp : ∀ i ∈ C, ∀ g t, f (F i g t) = F' i g t)
include h hf hp

theorem map : IsFanFam lo' hi' C w F' where
  le := hf.le h.le
  fan hi := (h.fan hi).map hf (hp _ hi)
  stable hi hj hne := ((h.compat hi hj hne).map hf (hp _ hi) (hp _ hj)).stable_right

theorem map_stable (hu : FamStable lo hi C w F u) :
    FamStable lo' hi' C w F' (f u) :=
  ⟨hf.mem hu.mem,fun hi => (h.fan hi).map_stable hf (hp _ hi) (hu.stable hi)⟩

theorem map_stable_iff (hinj : InjOn f (Icc lo hi)) (hu : u ∈ Icc lo hi) :
    FamStable lo' hi' C w F' (f u) ↔ FamStable lo hi C w F u :=
  ⟨fun hv => ⟨hu,fun hi =>
    ((h.fan hi).map_stable_iff hf (hp _ hi) hinj hu).mp (hv.stable hi)⟩,
    h.map_stable hf hp⟩

theorem map_packetRect {S : Finset ι} (hu : u ∈ Icc lo hi) (hs : ↑S ⊆ C) (g d) :
    f (packetRect u F S g d) = packetRect (f u) F' S g d := by
  rw [packetRect, hf.fjoin hu (fun _ hi => (h.fan (hs hi)).mem ..)]
  exact fjoin_congr fun _ hi => hp _ (hs hi) ..

end IsFanFam

section Rescale

variable {k a' : ℝ} {Q : Λ → ℝ → L}

private theorem fanPair_rescale (hk : 0 < k) (ha : k * a' = a)
    (hp : ∀ i t, P i (k * t) = Q i t)
    (p : FanPair hi a' Q x y) : FanPair hi a P x y := by
  obtain ⟨s,t,d,hdj,hs,ht,htot,rfl,rfl⟩ := fanPair_iff.mp p
  refine fanPair_iff.mpr ⟨s,t,fun i => k * d i,hdj,
    fun i hi => mul_nonneg hk.le (hs i hi),
    fun i hi => mul_nonneg hk.le (ht i hi),
    ?_,fmeet_congr (fun _ _ => hp ..), fmeet_congr (fun _ _ => hp ..)⟩
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, htot, ha]

theorem fanPair_rescale_iff (hk : 0 < k) (ha : k * a' = a)
    (hp : ∀ i t, P i (k * t) = Q i t) :
    FanPair hi a' Q x y ↔ FanPair hi a P x y := by
  refine ⟨fanPair_rescale hk ha hp, fanPair_rescale (inv_pos.mpr hk) ?_ ?_⟩
  · rw [← ha, inv_mul_cancel_left₀ hk.ne']
  · intro i t
    rw [← hp, mul_inv_cancel_left₀ hk.ne']

theorem IsFan.rescale (h : IsFan lo hi a P) (hk : 0 < k) (ha : k * a' = a)
    (hp : ∀ i t, P i (k * t) = Q i t) :
    IsFan lo hi a' Q where
  le := h.le
  pos := pos_of_mul_pos_right (ha.symm ▸ h.pos) hk.le
  mem i t := by rw [← hp]; exact h.mem ..
  anti i _ _ hle := by
    rw [← hp, ← hp]
    exact h.anti i (mul_le_mul_of_nonneg_left hle hk.le)
  zero i := by rw [← hp, mul_zero, h.zero]
  full i := by rw [← hp, ha, h.full]
  compl q := h.compl (fanPair_rescale hk ha hp q)

theorem fanStable_rescale_iff (hk : 0 < k) (ha : k * a' = a)
    (hp : ∀ i t, P i (k * t) = Q i t) :
    FanStable lo hi a' Q u ↔ FanStable lo hi a P u :=
  ⟨fun h => ⟨h.mem,fun q => h.splits ((fanPair_rescale_iff hk ha hp).mpr q)⟩,
    fun h => ⟨h.mem,fun q => h.splits (fanPair_rescale hk ha hp q)⟩⟩

variable {k w' : ι → ℝ} {F' : ι → Λ → ℝ → L}

theorem IsFanFam.rescale (h : IsFanFam lo hi C w F)
    (hk : ∀ i ∈ C, 0 < k i) (hw : ∀ i ∈ C, k i * w' i = w i)
    (hp : ∀ i ∈ C, ∀ g t, F i g (k i * t) = F' i g t) :
    IsFanFam lo hi C w' F' where
  le := h.le
  fan hi := (h.fan hi).rescale (hk _ hi) (hw _ hi) (hp _ hi)
  stable hi hj hne g t := by
    rw [← hp _ hj, fanStable_rescale_iff (hk _ hi) (hw _ hi) (hp _ hi)]
    exact h.stable hi hj hne ..

theorem famStable_rescale_iff
    (hk : ∀ i ∈ C, 0 < k i) (hw : ∀ i ∈ C, k i * w' i = w i)
    (hp : ∀ i ∈ C, ∀ g t, F i g (k i * t) = F' i g t) :
    FamStable lo hi C w' F' u ↔ FamStable lo hi C w F u :=
  ⟨fun h => ⟨h.mem, fun hi =>
    (fanStable_rescale_iff (hk _ hi) (hw _ hi) (hp _ hi)).mp (h.stable hi)⟩,
    fun h => ⟨h.mem, fun hi =>
      (fanStable_rescale_iff (hk _ hi) (hw _ hi) (hp _ hi)).mpr (h.stable hi)⟩⟩

end Rescale
end OAI.NumberTheory.BSD.RADCOM
