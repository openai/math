module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Stable

/-!
# Compatible fans and rectangles

Compatibility passes to a subinterval induced by a simultaneously stable
cut. Rectangles induce correctly too: in particular a simultaneously stable
cut distributes with the join defining a rectangle.

A complement of a rectangle is available: meet the partition complements
on the respective axes.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L M : Type*} [Lattice L] [Lattice M]
  {lo hi x y z u v : L} {Λ Λ' Λ'' ι κ : Type*}
  {a b : ℝ} {P : Λ → ℝ → L} {Q : Λ' → ℝ → L}
  {s t : Finset Λ} {d e : Λ → ℝ}
  {C : Set ι} {w : ι → ℝ} {F : ι → Λ → ℝ → L}
  {i j : ι} {D : Set κ} {S T : Finset ι} {g : ι → Λ} {f : ι → ℝ}

namespace CompatibleFans
variable (h : CompatibleFans lo hi a b P Q)
include h

theorem symm : CompatibleFans lo hi b a Q P :=
  ⟨h.right,h.left,h.stable_right,h.stable_left⟩

theorem comp_left (p : Λ'' → Λ) (hp : Function.Injective p) :
    CompatibleFans lo hi a b (P ∘ p) Q :=
  ⟨h.left.comp p hp, h.right, fun _ => h.stable_left _,
    fun _ _ => (h.stable_right ..).comp p hp⟩

theorem comp_right (p : Λ'' → Λ') (hp : Function.Injective p) :
    CompatibleFans lo hi a b P (Q ∘ p) :=
  (h.symm.comp_left p hp).symm

variable [IsModularLattice L]

theorem stable_meet_left (s d) : FanStable lo hi b Q (packetMeet hi P s d) :=
  h.right.stable_hi.fmeet fun _ _ => h.stable_left ..

theorem stable_meet_right (s d) : FanStable lo hi a P (packetMeet hi Q s d) :=
  h.symm.stable_meet_left s d

theorem lower (hp : FanStable lo hi a P u) (hq : FanStable lo hi b Q u) :
    CompatibleFans lo u a b (fun g t => u ⊓ P g t) (fun g t => u ⊓ Q g t) :=
  ⟨h.left.lower hp, h.right.lower hq,
    fun _ _ => hq.lower_iff.mpr ⟨hq.inf (h.stable_left ..), inf_le_left⟩,
    fun _ _ => hp.lower_iff.mpr ⟨hp.inf (h.stable_right ..), inf_le_left⟩⟩

theorem upper (hp : FanStable lo hi a P u) (hq : FanStable lo hi b Q u) :
    CompatibleFans u hi a b (fun g t => u ⊔ P g t) (fun g t => u ⊔ Q g t) :=
  ⟨h.left.upper hp, h.right.upper hq,
    fun _ _ => (h.right.stable_upper_iff hq).mpr ⟨hq.sup (h.stable_left ..), le_sup_left⟩,
    fun _ _ => (h.left.stable_upper_iff hp).mpr ⟨hp.sup (h.stable_right ..), le_sup_left⟩⟩

end CompatibleFans

@[simp] theorem packetRect_le_iff : packetRect x F S g f ≤ y ↔
    x ≤ y ∧ ∀ i ∈ S, F i (g i) (f i) ≤ y :=
  fjoin_le_iff

theorem packetRect_le (hxy : x ≤ y) (h : ∀ i ∈ S, F i (g i) (f i) ≤ y) :
    packetRect x F S g f ≤ y :=
  fjoin_le hxy h

theorem packetRect_subset (h : S ⊆ T) : packetRect x F S g f ≤ packetRect x F T g f :=
  fjoin_subset h

variable (x F S T g f)

@[simp] theorem self_le_packetRect : x ≤ packetRect x F S g f := self_le_fjoin ..

theorem le_packetRect {S : Finset ι} (hi' : i ∈ S) :
    F i (g i) (f i) ≤ packetRect x F S g f :=
  le_fjoin x (fun i => F i (g i) (f i)) hi'

@[simp] theorem packetRect_empty : packetRect x F ∅ g f = x := rfl

@[simp] theorem packetRect_insert [DecidableEq ι] (i : ι) :
    packetRect x F (insert i S) g f = F i (g i) (f i) ⊔ packetRect x F S g f :=
  fjoin_insert ..

@[simp] theorem packetRect_singleton (i : ι) :
    packetRect x F {i} g f = F i (g i) (f i) ⊔ x :=
  fjoin_singleton ..

theorem packetRect_union [DecidableEq ι] :
    packetRect x F (S ∪ T) g f = packetRect x F S g f ⊔ packetRect x F T g f :=
  fjoin_union ..

variable {x F S T g f}

theorem packetRect_sup (x y : L) :
    packetRect (x ⊔ y) F S g f = x ⊔ packetRect y F S g f :=
  fjoin_sup_left ..

theorem packetRect_base (h : y ≤ x) :
    packetRect x F S g f = x ⊔ packetRect y F S g f := by
  rw [← packetRect_sup, sup_eq_left.mpr h]

theorem packetRect_upper (x y : L) :
    packetRect (x ⊔ y) (fun i g t => x ⊔ F i g t) S g f =
      x ⊔ packetRect y F S g f := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S _ ih =>
    rw [packetRect_insert, packetRect_insert, ih, sup_sup_sup_comm, sup_idem]

namespace FamStable

theorem reindex (h : FamStable lo hi C w F u) (p : κ → ι) (hp : MapsTo p D C) :
    FamStable lo hi D (w ∘ p) (F ∘ p) u :=
  ⟨h.mem, fun hi => h.stable (hp hi)⟩

theorem subset (h : FamStable lo hi C w F u) {C' : Set ι} (hsub : C' ⊆ C) :
    FamStable lo hi C' w F u :=
  h.reindex id hsub

theorem comp (h : FamStable lo hi C w F u) (p : ι → Λ' → Λ)
    (hp : ∀ i ∈ C, Function.Injective (p i)) :
    FamStable lo hi C w (fun i => F i ∘ p i) u :=
  ⟨h.mem, fun hi => (h.stable hi).comp _ (hp _ hi)⟩

theorem sup (h : FamStable lo hi C w F u) (k : FamStable lo hi C w F v) :
    FamStable lo hi C w F (u ⊔ v) :=
  ⟨⟨h.mem.1.trans le_sup_left, sup_le h.mem.2 k.mem.2⟩,
    fun hi => (h.stable hi).sup (k.stable hi)⟩

theorem lower_iff (h : FamStable lo hi C w F u) :
    FamStable lo u C w (fun i g t => u ⊓ F i g t) v ↔ FamStable lo hi C w F v ∧ v ≤ u := by
  constructor
  · intro hv
    exact ⟨⟨⟨hv.mem.1,hv.mem.2.trans h.mem.2⟩,
      fun hi => ((h.stable hi).lower_iff.mp (hv.stable hi)).1⟩, hv.mem.2⟩
  · rintro ⟨hv,hle⟩
    exact ⟨⟨hv.mem.1,hle⟩, fun hi => (h.stable hi).lower_iff.mpr ⟨hv.stable hi,hle⟩⟩

theorem fjoin {S : Finset κ} {f : κ → L}
    (h : FamStable lo hi C w F u) (k : ∀ i ∈ S, FamStable lo hi C w F (f i)) :
    FamStable lo hi C w F (fjoin u S f) :=
  fjoin_mem (fun _ _ => sup) h k

variable [IsModularLattice L]

theorem inf (h : FamStable lo hi C w F u) (k : FamStable lo hi C w F v) :
    FamStable lo hi C w F (u ⊓ v) :=
  ⟨⟨le_inf h.mem.1 k.mem.1, inf_le_left.trans h.mem.2⟩,
    fun hi => (h.stable hi).inf (k.stable hi)⟩

theorem fmeet {S : Finset κ} {f : κ → L}
    (h : FamStable lo hi C w F u) (k : ∀ i ∈ S, FamStable lo hi C w F (f i)) :
    FamStable lo hi C w F (fmeet u S f) :=
  fmeet_mem (fun _ _ => inf) h k

end FamStable

namespace IsFanFam
section
variable (h : IsFanFam lo hi C w F)
include h

theorem compat (hi' : i ∈ C) (hj : j ∈ C) (hne : i ≠ j) :
    CompatibleFans lo hi (w i) (w j) (F i) (F j) :=
  ⟨h.fan hi', h.fan hj, h.stable hj hi' hne.symm, h.stable hi' hj hne⟩

theorem reindex (p : κ → ι) (hp : MapsTo p D C) (hinj : InjOn p D) :
    IsFanFam lo hi D (w ∘ p) (F ∘ p) :=
  ⟨h.le, fun hi => h.fan (hp hi),
    fun hi hj hne => h.stable (hp hi) (hp hj) (fun he => hne (hinj hi hj he))⟩

theorem subset {C' : Set ι} (hsub : C' ⊆ C) : IsFanFam lo hi C' w F :=
  h.reindex id hsub (injOn_id _)

theorem comp (p : ι → Λ' → Λ) (hp : ∀ i ∈ C, Function.Injective (p i)) :
    IsFanFam lo hi C w (fun i => F i ∘ p i) :=
  ⟨h.le, fun hi => (h.fan hi).comp _ (hp _ hi),
    fun hi hj hne _ _ => (h.stable hi hj hne ..).comp _ (hp _ hi)⟩

theorem stable_lo : FamStable lo hi C w F lo :=
  ⟨left_mem_Icc.mpr h.le, fun hi => (h.fan hi).stable_lo⟩

theorem stable_hi : FamStable lo hi C w F hi :=
  ⟨right_mem_Icc.mpr h.le, fun hi => (h.fan hi).stable_hi⟩

theorem packetRect_le_hi (hx : x ≤ hi) (hs : ↑S ⊆ C) (g f) :
    packetRect x F S g f ≤ hi :=
  packetRect_le hx fun _ hi => (h.fan (hs hi)).le_hi ..

theorem packetRect_mem (hx : x ∈ Icc lo hi) (hs : ↑S ⊆ C) (g f) :
    packetRect x F S g f ∈ Icc lo hi :=
  ⟨hx.1.trans (self_le_packetRect ..), h.packetRect_le_hi hx.2 hs ..⟩

theorem packetRect_stable (hi' : i ∈ C) (hu : FanStable lo hi (w i) (F i) u)
    (hs : ↑S ⊆ C) (hne : i ∉ S) (g f) :
    FanStable lo hi (w i) (F i) (packetRect u F S g f) :=
  hu.fjoin fun _ hj => h.stable hi' (hs hj) (ne_of_mem_of_not_mem hj hne).symm ..

theorem packetRect_anti (hs : ↑S ⊆ C) {f' : ι → ℝ} (hle : ∀ i ∈ S, f i ≤ f' i) :
    packetRect x F S g f' ≤ packetRect x F S g f :=
  fjoin_mono le_rfl fun _ hi => (h.fan (hs hi)).anti _ (hle _ hi)

theorem packetRect_clip (hs : ↑S ⊆ C) (x g f) :
    packetRect x F S g (fun i => min (max (f i) 0) (w i)) = packetRect x F S g f :=
  fjoin_congr fun _ hi => (h.fan (hs hi)).clip ..

end

variable [IsModularLattice L] (h : IsFanFam lo hi C w F)
include h

theorem stable_upper_iff (hu : FamStable lo hi C w F u) :
    FamStable u hi C w (fun i g t => u ⊔ F i g t) v ↔ FamStable lo hi C w F v ∧ u ≤ v := by
  constructor
  · intro hv
    exact ⟨⟨⟨hu.mem.1.trans hv.mem.1,hv.mem.2⟩,
      fun hi => (((h.fan hi).stable_upper_iff (hu.stable hi)).mp (hv.stable hi)).1⟩, hv.mem.1⟩
  · rintro ⟨hv,hle⟩
    exact ⟨⟨hle,hv.mem.2⟩, fun hi =>
      ((h.fan hi).stable_upper_iff (hu.stable hi)).mpr ⟨hv.stable hi,hle⟩⟩

theorem lower (hu : FamStable lo hi C w F u) :
    IsFanFam lo u C w (fun i g t => u ⊓ F i g t) :=
  ⟨hu.mem.1, fun hi => (h.fan hi).lower (hu.stable hi), fun hi hj hne =>
    ((h.compat hi hj hne).lower (hu.stable hi) (hu.stable hj)).stable_right⟩

theorem upper (hu : FamStable lo hi C w F u) :
    IsFanFam u hi C w (fun i g t => u ⊔ F i g t) :=
  ⟨hu.mem.2, fun hi => (h.fan hi).upper (hu.stable hi), fun hi hj hne =>
    ((h.compat hi hj hne).upper (hu.stable hi) (hu.stable hj)).stable_right⟩

theorem packetRect_lower [Nontrivial Λ] (hu : FamStable lo hi C w F u)
    (hv : FamStable lo hi C w F v) (hs : ↑S ⊆ C) (g f) :
    packetRect (u ⊓ v) (fun i g t => u ⊓ F i g t) S g f =
      u ⊓ packetRect v F S g f := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S hne ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    have hi := hs.1
    have hstab := h.packetRect_stable hi (hv.stable hi) hs.2 hne g f
    rw [packetRect_insert, packetRect_insert, ih hs.2,
      sup_comm (F ..), (h.fan hi).inf_sup_left (hu.stable hi) hstab, sup_comm]

theorem pair_stable (hi' : i ∈ C) (hj : j ∈ C) (hne : i ≠ j)
    (hp : FanPair hi (w j) (F j) x y) :
    FanStable lo hi (w i) (F i) x := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := hp
  exact (h.compat hi' hj hne).stable_meet_right ..

end IsFanFam

section Fuse
variable [IsModularLattice L]

theorem IsComplOn.fuse (c : IsComplOn lo hi x y) (d : IsComplOn lo hi u v)
    (hu : SplitsAt x y u) (hv : SplitsAt x y v) :
    IsComplOn lo hi (x ⊔ u) (y ⊓ v) := by
  constructor
  · rw [sup_comm, ← inf_assoc, ← hu.symm.inf_eq, inf_right_comm, d.inf,
      inf_eq_left.mpr c.right.1]
  · rw [sup_comm x u, sup_assoc, inf_comm, sup_comm x, ← hv.symm.sup_eq,
      ← sup_assoc, d.sup, sup_eq_left.mpr c.left.2]

theorem SplitsAt.fuse (h : SplitsAt x y z) (k : SplitsAt u v z)
    (hu : SplitsAt x y u) (hv : SplitsAt x y v) :
    SplitsAt (x ⊔ u) (y ⊓ v) z := by
  refine mk' ?_ ?_
  · rw [sup_comm, ← inf_assoc, ← hu.symm.inf_eq, inf_right_comm]
    exact inf_le_left.trans k.lower
  · apply k.le
    · exact (inf_le_inf le_rfl le_sup_right).trans le_sup_left
    apply (h.meet hv).le
    · exact (inf_le_inf inf_le_left le_sup_left).trans le_sup_left
    · rw [inf_assoc, inf_comm v]
      exact le_sup_right

end Fuse

namespace IsFanFam
variable [IsModularLattice L] (h : IsFanFam lo hi C w F)
include h

-- One may start from a simultaneously stable complementary pair,
-- e.g. a partition on some additional axis.
theorem fuse (c : IsComplOn lo hi x y) (hx : FamStable lo hi C w F x)
    (hy : FamStable lo hi C w F y)
    {X Y : ι → L} (hs : ↑S ⊆ C) (hp : ∀ i ∈ S, FanPair hi (w i) (F i) (X i) (Y i)) :
    IsComplOn lo hi (fjoin x S X) (fmeet y S Y) ∧
    ∀ ⦃z⦄, FamStable lo hi C w F z → SplitsAt x y z →
      SplitsAt (fjoin x S X) (fmeet y S Y) z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨c,fun _ _ h => h⟩
  | @insert i S hne ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    rw [Finset.forall_mem_insert] at hp
    have hi' := hs.1
    obtain ⟨d,ih⟩ := ih hs.2 hp.2
    have hu : FanStable lo hi (w i) (F i) (fjoin x S X) :=
      (hx.stable hi').fjoin fun j hj =>
        h.pair_stable hi' (hs.2 hj) (ne_of_mem_of_not_mem hj hne).symm (hp.2 j hj)
    have hv : FanStable lo hi (w i) (F i) (fmeet y S Y) :=
      (hy.stable hi').fmeet fun j hj =>
        h.pair_stable hi' (hs.2 hj) (ne_of_mem_of_not_mem hj hne).symm (hp.2 j hj).symm
    rw [fjoin_insert, fmeet_insert]
    exact ⟨((h.fan hi').compl hp.1).fuse d (hu.splits hp.1) (hv.splits hp.1),
      fun _ hz hsp => ((hz.stable hi').splits hp.1).fuse (ih hz hsp)
        (hu.splits hp.1) (hv.splits hp.1)⟩

theorem compl {X Y : ι → L} (hs : ↑S ⊆ C)
    (hp : ∀ i ∈ S, FanPair hi (w i) (F i) (X i) (Y i)) :
    IsComplOn lo hi (fjoin lo S X) (fmeet hi S Y) :=
  (h.fuse ⟨inf_eq_left.mpr h.le,sup_eq_right.mpr h.le⟩ h.stable_lo h.stable_hi hs hp).1

theorem splits {X Y : ι → L} (hs : ↑S ⊆ C)
    (hp : ∀ i ∈ S, FanPair hi (w i) (F i) (X i) (Y i))
    (hu : FamStable lo hi C w F u) :
    SplitsAt (fjoin lo S X) (fmeet hi S Y) u :=
  (h.fuse ⟨inf_eq_left.mpr h.le,sup_eq_right.mpr h.le⟩ h.stable_lo h.stable_hi hs hp).2
    hu (.of_le_right (inf_le_left.trans hu.mem.1) hu.mem.2)

end IsFanFam
end OAI.NumberTheory.BSD.RADCOM
