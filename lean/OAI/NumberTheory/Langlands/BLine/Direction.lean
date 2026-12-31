module

public import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-!
# Directions on the line

Elementary topology for showing boxes are preserved under open-embedding
changes of chart. Directions split the complement of a point into open sets
which are connected even intersected with a box around the point.
A point has at least three directions iff it's a strict disk vertex.
-/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]
variable {x y z : BLine K} {U V : Set (BLine K)} {a b : K}

/-- Direction towards infinity. -/
def upDir (x : BLine K) : Set (BLine K) := {y | ∃ a, x a < y a}

/-- Direction toward the classical point at `a`, when `x a = x.rad > 0`. -/
def downDir (x : BLine K) (a : K) : Set (BLine K) := {y | y a < x.rad}

/-- Component of the complement of `x`. -/
inductive Direction (x : BLine K) : Set (BLine K) → Prop
  | up : Direction x (BLine.upDir x)
  | down (a : K) (ha : x a = x.rad) (hx : 0 < x.rad) : Direction x (BLine.downDir x a)

theorem Direction.isOpen (h : Direction x U) : IsOpen U := by
  cases h with
  | up =>
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨a, ha⟩
    exact ⟨{z | x a < z a}, fun _ hz => ⟨a, hz⟩, isOpen_lt continuous_const (continuous_eval a), ha⟩
  | down a => exact isOpen_lt (continuous_eval a) continuous_const

theorem Direction.notMem (h : Direction x U) : x ∉ U := by
  cases h with
  | up => rintro ⟨_, ha⟩; exact ha.false
  | down a => exact not_lt.mpr (x.rad_le a)

theorem exists_direction (h : y ≠ x) : ∃ U, Direction x U ∧ y ∈ U := by
  by_cases hxy : y ∈ upDir x
  · exact ⟨_, .up, hxy⟩
  have hle (a) : y a ≤ x a := le_of_not_gt fun h => hxy ⟨_, h⟩
  obtain ⟨a, ha⟩ : ∃ a, y a < x a := by
    by_contra! H
    exact h (ext fun _ => le_antisymm (hle _) (H _))
  have ea : x a = x.rad := by
    refine le_antisymm (le_ciInf fun b => ?_) (x.rad_le a)
    by_contra! h'
    exact (y.dist_le b a).not_gt <| (dist_of_lt h').symm ▸
      max_lt ((hle b).trans_lt h') ha
  rw [ea] at ha
  exact ⟨_, .down a ea ((y.nonneg a).trans_lt ha), ha⟩

theorem mem_up (ha : x a = x.rad) : y ∈ upDir x ↔ x.rad < y a := by
  refine ⟨?_, fun h => ⟨a, ha.trans_lt h⟩⟩
  rintro ⟨b, hb⟩
  by_contra! h
  exact hb.not_ge ((y.le_max b a).trans (max_le (h.trans (x.rad_le _))
    ((x.dist_le a b).trans (max_le (ha.trans_le (x.rad_le b)) le_rfl))))

theorem down_eq (h : dist a b < x.rad) : downDir x a = downDir x b :=
  Subset.antisymm
    (fun y hy => (y.le_max b a).trans_lt (max_lt hy h))
    (fun y hy => (y.le_max a b).trans_lt (max_lt hy ((dist_comm b a).trans_lt h)))

theorem Direction.unique (h : Direction x U) (g : Direction x V)
    (hu : y ∈ U) (hv : y ∈ V) : U = V := by
  cases h <;> cases g
  · rfl
  · exact ((mem_up ‹_›).mp hu |>.asymm hv).elim
  · exact ((mem_up ‹_›).mp hv |>.asymm hu).elim
  · exact down_eq ((y.dist_le _ _).trans_lt (max_lt hu hv))

theorem Direction.eventually_notMem (h : Direction x U) (hne : y ≠ x) (hy : y ∉ U) :
    ∀ᶠ z in 𝓝 y, z ∉ U := by
  obtain ⟨V, g, hy'⟩ := exists_direction hne
  filter_upwards [g.isOpen.mem_nhds hy'] with z hz hz'
  exact hy ((g.unique h hz hz') ▸ hy')

/-- An open set locally also closed relative to a preconnected set is all
or nothing on it. -/
theorem preconnected_subset {X : Type*} [TopologicalSpace X] {s u : Set X}
    (hs : IsPreconnected s) (ho : IsOpen u) (hne : (s ∩ u).Nonempty)
    (hc : ∀ x ∈ s, x ∉ u → ∀ᶠ y in 𝓝 x, y ∈ s → y ∉ u) : s ⊆ u := by
  let v := {x | x ∈ s → x ∉ u}
  intro x hx
  by_contra h
  obtain ⟨z, hz, hz', hz''⟩ := hs u (interior v) ho isOpen_interior
    (fun y hy => or_iff_not_imp_left.mpr fun h => mem_interior_iff_mem_nhds.mpr (hc y hy h))
    hne ⟨x, hx, mem_interior_iff_mem_nhds.mpr (hc x hx h)⟩
  exact interior_subset hz'' hz hz'

/-- No return through the vertex. -/
theorem Direction.subset (h : Direction x U) {s : Set (BLine K)} (hs : IsPreconnected s)
    (hne : (s ∩ U).Nonempty) (hx : x ∈ s → ∀ᶠ y in 𝓝 x, y ∈ s → y ∉ U) :
    s ⊆ U := by
  apply preconnected_subset hs h.isOpen hne
  intro y hy hy'
  obtain rfl | ne := eq_or_ne y x
  · exact hx hy
  · exact (h.eventually_notMem ne hy').mono fun _ h _ => h

variable [IsUltrametricDist K]

theorem Direction.frequently (h : Direction x U) : ∃ᶠ y in 𝓝 x, y ∈ U := by
  cases h with
  | up =>
    have ht := (x.continuous_expand.tendsto x.rad).mono_left
      (nhdsWithin_le_nhds (s := Ioi x.rad))
    rw [expand_left le_rfl] at ht
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with r (hr : x.rad < r)
    obtain ⟨a, ha⟩ := exists_eval_lt hr
    exact ⟨a, ha.trans_le (le_max_right _ _)⟩
  | down a ha hx =>
    have ht := ((continuous_gauss a).tendsto x.rad).mono_left
      (nhdsWithin_le_nhds (s := Iio x.rad))
    rw [← eq_gauss le_rfl ha.le] at ht
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < x.rad)
    exact max_lt (by simpa using hx) hr

theorem Direction.isPreconnected (h : Direction x U) {D : Box K} (hx : x ∈ D.set) :
    IsPreconnected (U ∩ D.set) := by
  cases h with
  | up =>
    apply isPreconnected_of_forall D.outer.g
    rintro y ⟨⟨a, ha⟩, hy⟩
    exact ⟨y.expand '' Icc 0 D.outer.r,
      image_subset_iff.mpr (fun _ hr => ⟨⟨a, ha.trans_le (le_max_left _ _)⟩, D.expand_mem hy hr.2⟩),
      ⟨_, right_mem_Icc.mpr D.outer.pos.le, expand_gauss hy.1⟩,
      ⟨_, left_mem_Icc.mpr D.outer.pos.le, y.expand_zero⟩,
      isPreconnected_Icc.image _ y.continuous_expand.continuousOn⟩
  | down a ha _ =>
    have hxD := (x.rad_le _).trans hx.1
    apply isPreconnected_of_forall_pair
    rintro y ⟨hya, hy⟩ z ⟨hza, hz⟩
    let r := max (y a) (z a)
    have hr0 : 0 ≤ r := (y.nonneg _).trans (le_max_left _ _)
    have hr : r < x.rad := max_lt hya hza
    have seg (p : BLine K) (ha : p a ≤ r) (hp : p ∈ D.set) :
        ∃ C ⊆ downDir x a ∩ D.set, p ∈ C ∧ gauss a r ∈ C ∧ IsPreconnected C :=
      ⟨p.expand '' Icc 0 r,
        image_subset_iff.mpr (fun _ ht =>
          ⟨max_lt (ha.trans_lt hr) (ht.2.trans_lt hr), D.expand_mem hp (ht.2.trans (hr.le.trans hxD))⟩),
        ⟨_, left_mem_Icc.mpr hr0, p.expand_zero⟩,
        ⟨_, right_mem_Icc.mpr hr0, expand_gauss ha⟩,
        isPreconnected_Icc.image _ p.continuous_expand.continuousOn⟩
    obtain ⟨A, hA, yA, gA, cA⟩ := seg y (le_max_left _ _) hy
    obtain ⟨B, hB, zB, gB, cB⟩ := seg z (le_max_right _ _) hz
    exact ⟨A ∪ B, union_subset hA hB, Or.inl yA, Or.inr zB, cA.union _ gA gB cB⟩

theorem down_ne_up {a : K} (ha : x a = x.rad) :
    downDir x a ≠ upDir x := by
  obtain ⟨y, hy⟩ := (Direction.up (x := x)).frequently.exists
  intro e
  have hy' : y ∈ downDir x a := by rwa [e]
  exact ((mem_up ha).mp hy).asymm hy'

/-- Three directions characterize strict vertices. -/
theorem three_directions :
    (∃ U V W, Direction x U ∧ Direction x V ∧ Direction x W ∧ U ≠ V ∧ U ≠ W ∧ V ≠ W) ↔
    ∃ d : Disk K, d.g = x := by
  constructor
  · rintro ⟨U, V, W, hu, hv, hw, huv, huw, hvw⟩
    suffices h : ∀ {A B}, Direction x A → Direction x B → A ≠ B →
        A ≠ upDir x → B ≠ upDir x → ∃ d : Disk K, d.g = x by
      by_cases tu : U = upDir x
      · subst U; exact h hv hw hvw huv.symm huw.symm
      by_cases tv : V = upDir x
      · subst V; exact h hu hw huw tu hvw.symm
      exact h hu hv huv tu tv
    intro A B hA hB hAB tA tB
    cases hA with
    | up => exact (tA rfl).elim
    | down a ha hx =>
      cases hB with
      | up => exact (tB rfl).elim
      | down b hb =>
        have hd : dist a b = x.rad :=
          le_antisymm ((x.dist_le a b).trans (max_le ha.le hb.le))
            (le_of_not_gt (fun h => hAB (down_eq h)))
        exact ⟨⟨a, x.rad, hx, a - b, by rwa [← dist_eq_norm]⟩, (eq_gauss le_rfl ha.le).symm⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨z, hz⟩ := d.strict
    let b := d.c - z
    have hd : dist d.c b = d.r := by rw [dist_eq_norm, show d.c - b = z by simp [b], hz]
    have hx : 0 < d.g.rad := d.rad_g.symm ▸ d.pos
    have ha : d.g d.c = d.g.rad := by simp
    have hb : d.g b = d.g.rad := by rw [d.g_apply, hd, max_self, d.rad_g]
    refine ⟨_, _, _, .down _ ha hx, .down _ hb hx, .up, ?_, down_ne_up ha, down_ne_up hb⟩
    intro e
    have h : pt d.c ∈ downDir d.g d.c := show dist d.c d.c < _ by rwa [dist_self]
    rw [e] at h
    exact (hd.trans d.rad_g.symm).not_lt h

theorem Disk.closed_eq (d : Disk K) : d.closed = (upDir d.g)ᶜ := by
  ext y
  change y d.c ≤ _ ↔ y ∉ upDir d.g
  rw [mem_up (a := d.c) (by simp), d.rad_g, not_lt]

theorem Disk.opened_eq (d : Disk K) : d.opened = downDir d.g d.c := by
  rw [downDir, d.rad_g]
  rfl

end OAI.NumberTheory.Langlands.BLine
