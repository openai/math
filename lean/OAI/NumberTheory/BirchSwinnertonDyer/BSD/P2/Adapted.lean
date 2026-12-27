module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

/-! Pole expansions along finite cell partitions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {F : Level} {s : Finset Cell}

/-- A partial partition by cells of one level. -/
structure Cell.Partition (s : Finset Cell) (F : Level) : Prop where
  level : ∀ c ∈ s, c.F = F
  disjoint : (s : Set Cell).PairwiseDisjoint Cell.set

namespace Cell

/-- A step pole taking prescribed values on the cells of a partition. -/
def step (s : Finset Cell) (f : Cell → ℝ) : Pole := ∑ c ∈ s, f c • c.pole

lemma step_outside (f) {x} (h : ∀ c ∈ s, x ∉ c.set) : step s f x = 0 := by
  rw [step, Pole.sum_apply]
  exact Finset.sum_eq_zero (fun c hc => by rw [Pole.smul_apply, pole_apply_notMem _ (h c hc), mul_zero])

lemma step_mono {f g : Cell → ℝ} (h : ∀ c ∈ s, f c ≤ g c) : step s f ≤ step s g :=
  Finset.sum_le_sum fun c hc => smul_le_smul_of_nonneg_right (h c hc) c.pole_nonneg

namespace Partition

variable (hs : Partition s F)

include hs

lemma unique {c d : Cell} (hc : c ∈ s) (hd : d ∈ s) {x} (hx : x ∈ c.set) (hx' : x ∈ d.set) :
    c = d := by
  by_contra hn
  exact Set.disjoint_left.mp (hs.disjoint hc hd hn) hx hx'

lemma step_apply (f) {c} (hc : c ∈ s) {x} (hx : x ∈ c.set) : step s f x = f c := by
  rw [step, Pole.sum_apply, Finset.sum_eq_single_of_mem c hc]
  · simp [hx]
  · intro d hd hn
    have h : x ∉ d.set := fun h => hn (hs.unique hd hc h hx)
    simp [h]

lemma atLevel_step (f) : (step s f).AtLevel F :=
  Pole.AtLevel.sum fun c hc => (hs.level c hc ▸ c.atLevel).smul _

end Partition
end Cell

namespace Pole

variable {p q : Pole}

/-- A pole is adapted to a partial cell partition if zero outside and constant
on each cell. -/
structure Adapted (p : Pole) (s : Finset Cell) : Prop where
  outside : ∀ {x}, (∀ c ∈ s, x ∉ c.set) → p x = 0
  constant : ∀ c ∈ s, ∀ x ∈ c.set, p x = p c.center

namespace Adapted

lemma expand (hp : p.Adapted s) (hs : Cell.Partition s F) :
    p = ∑ c ∈ s, p c.center • c.pole := by
  change p = Cell.step s (fun c => p c.center)
  ext x
  by_cases h : ∃ c ∈ s, x ∈ c.set
  · obtain ⟨c, hc, hx⟩ := h
    rw [hs.step_apply _ hc hx, hp.constant c hc x hx]
  · push Not at h
    rw [Cell.step_outside _ h, hp.outside h]

lemma atLevel (hp : p.Adapted s) (hs : Cell.Partition s F) : p.AtLevel F := by
  rw [hp.expand hs]
  exact hs.atLevel_step (fun c => p c.center)

lemma cover (hp : p.Adapted s) {x} (hx : p x ≠ 0) : ∃ c ∈ s, x ∈ c.set := by
  by_contra! h; exact hx (hp.outside h)

lemma range_subset (hp : p.Adapted s) :
    Set.range p.toFun ⊆ insert 0 ((fun c : Cell => p c.center) '' s) := by
  rintro _ ⟨x, rfl⟩
  by_cases h : p x = 0
  · exact Or.inl h
  obtain ⟨c, hc, hx⟩ := hp.cover h
  exact Or.inr ⟨c, hc, (hp.constant c hc x hx).symm⟩

@[simp] lemma zero (s : Finset Cell) : (0 : Pole).Adapted s :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩

lemma map₂ (hp : p.Adapted s) (hq : q.Adapted s) (f hf) : (p.map₂ f hf q).Adapted s where
  outside h := by rw [map₂_apply, hp.outside h, hq.outside h, hf]
  constant c hc x hx := by
    rw [map₂_apply, map₂_apply, hp.constant c hc x hx, hq.constant c hc x hx]

variable (hp : p.Adapted s) (hq : q.Adapted s)
include hp

lemma map (f : ℝ → ℝ) (hf) : (p.map f hf).Adapted s := hp.map₂ hp _ hf
lemma neg : (-p).Adapted s := hp.map _ neg_zero
lemma smul (a : ℝ) : (a • p).Adapted s := hp.map _ (smul_zero _)

include hq

lemma add : (p + q).Adapted s := hp.map₂ hq _ (add_zero _)
lemma sub : (p - q).Adapted s := hp.map₂ hq _ (sub_zero _)
lemma mul : (p * q).Adapted s := hp.map₂ hq _ (mul_zero _)
lemma inf : (p ⊓ q).Adapted s := hp.map₂ hq _ (min_self _)
lemma sup : (p ⊔ q).Adapted s := hp.map₂ hq _ (max_self _)

omit hp hq

lemma sum {ι : Type*} {t : Finset ι} {f : ι → Pole} (h : ∀ i ∈ t, (f i).Adapted s) :
    (∑ i ∈ t, f i).Adapted s :=
  Finset.sum_induction _ (fun x : Pole => x.Adapted s) (fun _ _ => add) (zero s) h

lemma le_iff (hp : p.Adapted s) (hq : q.Adapted s) :
    p ≤ q ↔ ∀ c ∈ s, p c.center ≤ q c.center := by
  refine ⟨fun h _ _ => h _, ?_⟩
  intro h x
  by_cases hout : ∀ c ∈ s, x ∉ c.set
  · rw [hp.outside hout, hq.outside hout]
  · push Not at hout
    obtain ⟨c,hc,hx⟩ := hout
    rw [hp.constant c hc x hx, hq.constant c hc x hx]
    exact h c hc

lemma nonneg_iff (hp : p.Adapted s) :
    0 ≤ p ↔ ∀ c ∈ s, 0 ≤ p c.center := (zero s).le_iff hp

variable {d : Cell}

lemma disjoint_or_subset (hd : d.pole.Adapted s) {c} (hc : c ∈ s) :
    Disjoint c.set d.set ∨ c.set ⊆ d.set := by
  by_cases h : c.center ∈ d.set
  · right
    intro x hx
    by_contra hn
    simpa [h, hn] using hd.constant c hc x hx
  · left
    exact Set.disjoint_left.mpr (fun x hx hx' => by simpa [h, hx'] using hd.constant c hc x hx)

lemma disjoint_or_refines (hd : d.pole.Adapted s) (hs : Cell.Partition s F)
    (hf : d.F ≤ F) {c} (hc : c ∈ s) :
    Disjoint c.set d.set ∨ c.Refines d :=
  (hd.disjoint_or_subset hc).imp_right (fun h => ⟨by rwa [hs.level c hc], h⟩)

lemma exists_mem_refines (hd : d.pole.Adapted s) (hs : Cell.Partition s F)
    (hf : d.F ≤ F) {x} (hx : x ∈ d.set) : ∃ c ∈ s, c.Refines d ∧ x ∈ c.set := by
  obtain ⟨c, hc, hx'⟩ := hd.cover (show d.pole x ≠ 0 by simp [hx])
  rcases hd.disjoint_or_refines hs hf hc with h|h
  · exact False.elim (Set.disjoint_left.mp h hx' hx)
  · exact ⟨c,hc,h,hx'⟩

open Classical in
lemma sum_refines (hd : d.pole.Adapted s) (hs : Cell.Partition s F) (hf : d.F ≤ F) :
    ∑ c ∈ s with c.Refines d, c.pole = d.pole := by
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl ?_) (hd.expand hs).symm
  intro c hc
  by_cases h : c.Refines d
  · simp [h, h.2 c.center_mem]
  · have hn := (hd.disjoint_or_refines hs hf hc).resolve_right h
    simp [h, Set.disjoint_left.mp hn c.center_mem]

lemma refine (hp : p.Adapted s) {t} (hs : Cell.Partition s F)
    (h : ∀ c ∈ s, c.pole.Adapted t) : p.Adapted t := by
  rw [hp.expand hs]
  exact sum fun c hc => (h c hc).smul _

end Adapted
end Pole

namespace Cell.Partition

lemma adapted_step (hs : Partition s F) (f) : (step s f).Adapted s where
  outside h := step_outside _ h
  constant c hc x hx := by rw [hs.step_apply _ hc hx, hs.step_apply _ hc c.center_mem]

lemma adapted (hs : Partition s F) {c} (hc : c ∈ s) : c.pole.Adapted s where
  outside h := pole_apply_notMem _ (h c hc)
  constant d hd x hx := by
    rcases eq_or_ne d c with rfl | hn
    · simp [hx]
    · have h := Set.disjoint_left.mp (hs.disjoint hd hc hn)
      simp [h hx, h d.center_mem]

lemma mono (hs : Partition s F) {t} (h : t ⊆ s) : Partition t F where
  level c hc := hs.level c (h hc)
  disjoint := fun _ hc _ hd => hs.disjoint (h hc) (h hd)

end Cell.Partition

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
