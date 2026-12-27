module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Good

/-!
# Affine open induction principles

1. On a fixed affine open, refine by principal binary covers.
2. For the whole space, use finite-cover induction via intersections of affine opens.

Used e.g. with Mayer–Vietoris.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R}

namespace All
open AffChart BSD.Plate

def AffineRegion (U : Set X.All) : Prop := ∃ c : X.AffChart, c.region = U

lemma AffineRegion.isOpen {U : Set X.All} (h : AffineRegion U) : IsOpen U :=
  have ⟨c, e⟩ := h
  e ▸ c.isOpen_region

lemma AffineRegion.inter [IsSeparated X.scheme.hom] {U V : Set X.All}
    (h : AffineRegion U) (k : AffineRegion V) : AffineRegion (U ∩ V) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  obtain ⟨c, hc⟩ := exists_affChart_opens (a.opens ⊓ b.opens)
    ((isAffineHom_diagonal_iff (f := X.scheme.hom)).mp inferInstance
      ⊤ (isAffineOpen_top _) _ (by simp) _ (by simp) a.isAffineOpen b.isAffineOpen)
  exact ⟨c, by ext; rw [Set.mem_inter_iff, mem_region', mem_region', mem_region', hc]; rfl⟩

def PrincipalCover (U V : Set X.All) : Prop :=
  ∃ (c : X.AffChart) (a b : c.S),
    U = (c.away a).region ∧ V = (c.away b).region ∧ U ∪ V = c.region

lemma PrincipalCover.affine {U V : Set X.All} (h : PrincipalCover U V) :
    AffineRegion U ∧ AffineRegion V ∧ AffineRegion (U ∩ V) ∧ AffineRegion (U ∪ V) := by
  obtain ⟨c, a, b, rfl, rfl, h⟩ := h
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, c.region_away_mul a b⟩, ⟨_, h.symm⟩⟩

lemma region_res {c d : X.AffChart} (k : d ≤ c) (a : c.S) :
    (d.away (res k a)).region = (c.away a).region ∩ d.region := by
  ext x
  by_cases hx : x ∈ d.region
  · rw [Set.mem_inter_iff, mem_region_away, mem_region_away, c.value_res k a hx, and_iff_left hx]
  · exact iff_of_false (fun h => hx (region_mono (d.away_le _) h)) (fun h => hx h.2)

lemma principal_add (c : X.AffChart) (a b t : c.S) (k : a + b ∣ t) :
    let U := (c.away (a * t)).region
    let V := (c.away (b * t)).region
    U ∪ V = (c.away t).region ∧ PrincipalCover U V := by
  dsimp
  rw [region_away_mul, region_away_mul]
  refine (fun e => ⟨e, _, _, _,
    (region_res (c.away_le t) a).symm, (region_res (c.away_le t) b).symm, e⟩) ?_
  rw [← Set.union_inter_distrib_right]
  refine Set.inter_eq_right.mpr (fun x hx => ?_)
  rw [Set.mem_union, mem_region_away, mem_region_away]
  by_contra! h
  obtain ⟨s, rfl⟩ := k
  rw [mem_region_away, value_mul, value_add, Pi.mul_apply, Pi.add_apply, h.1, h.2,
    zero_add, zero_mul] at hx
  exact hx rfl

variable [GoodBase R] [Smooth X.scheme.hom]

/-- Affine open induction from local truth, gluing along binary principal covers. -/
lemma AffineRegion.induction {W : Set X.All} (hw : AffineRegion W)
    (P : Set X.All → Prop)
    (hempty : P ∅)
    (hlocal : ∀ x ∈ W, ∃ s ∈ 𝓝 x, ∀ V, AffineRegion V → V ⊆ W → V ⊆ s → P V)
    (hunion : ∀ U V, PrincipalCover U V → U ∪ V ⊆ W →
      P U → P V → P (U ∩ V) → P (U ∪ V)) :
    P W := by
  obtain ⟨c, rfl⟩ := hw
  let Q (a : c.S) := ∀ s, a ∣ s → P (c.away s).region
  suffices h : Q 1 from c.region_away_one ▸ h 1 dvd_rfl
  refine c.one_of_local Q ?_ ?_ ?_ ?_
  · intro s hs
    simpa [zero_dvd_iff.mp hs, region_away]
  · intro a b ha hb t ht
    obtain ⟨e, h⟩ := principal_add c a b t ht
    rw [← e]
    exact hunion _ _ h (e.symm ▸ region_mono (c.away_le t))
      (ha _ (dvd_mul_right _ _)) (hb _ (dvd_mul_right _ _))
      (by rw [← region_away_mul]; exact ha _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  · exact fun a _ hb t ht => hb t ((dvd_mul_left _ a).trans ht)
  · intro x hx
    obtain ⟨s, hs, h⟩ := hlocal x hx
    obtain ⟨a, ha, ha'⟩ := c.exists_away_region hx hs
    refine ⟨a, ?_, (c.mem_region_away _ _).mp ha⟩
    rintro _ ⟨t, rfl⟩
    refine h _ ⟨_, rfl⟩ (region_mono (c.away_le _)) ?_
    rw [region_away_mul]; exact fun y hy => ha' y hy.1

lemma compactSpace [QuasiCompact X.scheme.hom] : CompactSpace X.All := by
  constructor
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  rw [inducing_support.isCompact_iff, Set.image_univ, surjective_support.range_eq]
  exact isCompact_univ

omit [GoodBase R] [Smooth X.scheme.hom] in
/-- For a property respecting two-open union, to hold on a quasi-compact open
it suffices to hold on all affine opens in it, or even all affine opens
locally in this sense. -/
lemma qc_induction [IsSeparated X.scheme.hom] {W : Set X.All}
    (hw : IsOpen W) (hw' : IsCompact W)
    (P : Set X.All → Prop)
    (hempty : P ∅)
    (hlocal : ∀ x ∈ W, ∃ s ∈ 𝓝 x, ∀ V, AffineRegion V → V ⊆ W → V ⊆ s → P V)
    (hunion : ∀ U V, IsOpen U → IsOpen V → U ∪ V ⊆ W →
      P U → P V → P (U ∩ V) → P (U ∪ V)) :
    P W := by
  classical
  have ex (x : W) : ∃ U, x.1 ∈ U ∧ U ⊆ W ∧ AffineRegion U ∧
      ∀ V, AffineRegion V → V ⊆ U → P V := by
    obtain ⟨s, hs, h⟩ := hlocal x x.prop
    obtain ⟨c, hc, hc'⟩ := exists_region (inter_mem (hw.mem_nhds x.prop) hs)
    have hW : c.region ⊆ W := fun y hy => (hc' y hy).1
    exact ⟨_, hc, hW, ⟨_, rfl⟩, fun V hv hle =>
      h V hv (hle.trans hW) fun y hy => (hc' y (hle hy)).2⟩
  choose U hU hUW hUA hUP using ex
  have hop i := (hUA i).isOpen
  obtain ⟨s, hs⟩ := hw'.elim_finite_subcover U hop
    (fun x hx => Set.mem_iUnion.mpr ⟨_, hU ⟨x, hx⟩⟩)
  let F (t : Finset W) := ⋃ i ∈ t, U i
  have hF t : F t ⊆ W := Set.iUnion₂_subset fun i _ => hUW i
  suffices he : ∀ t V, V = Set.univ ∨ AffineRegion V → P (F t ∩ V) by
    simpa only [Set.inter_univ, Set.Subset.antisymm (hF s) hs] using he s _ (.inl rfl)
  intro t
  induction t using Finset.induction_on with
  | empty => intro V _; simpa [F]
  | @insert i t _ ih =>
    intro V hv
    have e : F (insert i t) ∩ V = (F t ∩ V) ∪ (U i ∩ V) := by
      simp only [F, Finset.set_biUnion_insert, ← Set.union_inter_distrib_right, Set.union_comm]
    have ha : AffineRegion (U i ∩ V) := hv.elim
      (fun h => h.symm ▸ (Set.inter_univ (U i)).symm ▸ hUA i)
      ((hUA i).inter)
    have hv' : IsOpen V := hv.elim (fun h => h.symm ▸ isOpen_univ) AffineRegion.isOpen
    rw [e]
    refine hunion _ _ ((isOpen_iUnion fun j => isOpen_iUnion fun _ => hop j).inter hv') ha.isOpen
      (by rw [← e]; exact Set.inter_subset_left.trans (hF _)) (ih _ hv)
      (hUP i _ ha Set.inter_subset_left) ?_
    rw [Set.inter_assoc, Set.inter_eq_right.mpr Set.inter_subset_right]
    exact ih _ (.inr ha)

lemma univ_induction [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]
    (P : Set X.All → Prop)
    (hempty : P ∅)
    (hlocal : ∀ x, ∃ s ∈ 𝓝 x, ∀ V, AffineRegion V → V ⊆ s → P V)
    (hunion : ∀ U V, IsOpen U → IsOpen V →
      P U → P V → P (U ∩ V) → P (U ∪ V)) :
    P Set.univ := by
  have : CompactSpace X.All := compactSpace
  refine qc_induction isOpen_univ isCompact_univ P hempty ?_ (fun _ _ hu hv _ => hunion _ _ hu hv)
  intro x _
  obtain ⟨s, hs, h⟩ := hlocal x
  exact ⟨s, hs, fun V hv _ => h V hv⟩

/-- Validity of raw sections with a regular function action. Sections need only
be determined by their values at interior points in their domain. -/
structure FieldSections (X : Sch R) (E : X.All → Type*)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] where
  inner : Set X.All
  valid : X.All → (∀ x, E x) → Prop
  eventually {x f} : valid x f → ∀ᶠ y in 𝓝 x, valid y f
  congr {x f g} : valid x f → (∀ᶠ y in 𝓝 x, y ∈ inner → f y = g y) → valid x g
  zero (x) : valid x 0
  add {x f g} : valid x f → valid x g → valid x (f + g)
  smul {x f r} : valid x f → AlgAt r x → valid x (r • f)

namespace FieldSections
variable {E : X.All → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  (D : FieldSections X E) {c : X.AffChart} {s : c.S} {x : X.All}

/-- Spanning on a principal open with generators valid at x in that chart. -/
def Expansion (x : X.All) (c : X.AffChart) (s : c.S) (f : ∀ y, E y) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → (c.away s).S) (g : ι → ∀ y, E y),
    (∀ i, D.valid x (g i)) ∧
      ∀ y ∈ (c.away s).region, y ∈ D.inner →
        f y = ∑ i, (c.away s).value (a i) y • g i y

/-- Extension condition: locally on the affine, sections on a principal open
are spanned by generators defined at the point. -/
def LocalExpansion : Prop :=
  ∀ (c : X.AffChart) (s : c.S) (f : ∀ y, E y), (∀ y ∈ (c.away s).region, D.valid y f) →
    ∀ x ∈ c.region, ∃ (d : X.AffChart) (k : d ≤ c),
      x ∈ d.region ∧ D.Expansion x d (res k s) f

omit [GoodBase R] [Smooth X.scheme.hom] in
private lemma scale_term (hx : x ∈ c.region) (a : (c.away s).S)
    (g : ∀ y, E y) (hg : D.valid x g) :
    ∀ᶠ n : ℕ in atTop, D.valid x
      (c.value (s ^ n) • ((c.away s).value a • g)) := by
  obtain ⟨m, b, hb⟩ := c.extend_away s a
  filter_upwards [eventually_gt_atTop m] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  apply D.congr (D.smul hg (c.algAt hx (b * s ^ (k + 1))))
  filter_upwards [c.region_mem hx] with y hy
  intro _
  simp only [Pi.smul_apply', value_mul, Pi.mul_apply, c.value_pow hy, smul_smul]
  rw [pow_add _ m]
  by_cases hz : c.value s y = 0
  · rw [hz]; simp
  rw [← hb y ((c.mem_region_away _ _).mpr hz)]
  ring_nf

omit [GoodBase R] [Smooth X.scheme.hom] in
lemma scale_local (hx : x ∈ c.region) (f) (e : D.Expansion x c s f) :
    ∀ᶠ n : ℕ in atTop, D.valid x (c.value (s ^ n) • f) := by
  obtain ⟨ι, _, a, g, hg, he⟩ := e
  filter_upwards [eventually_all.mpr fun i => D.scale_term hx (a i) (g i) (hg i),
    eventually_gt_atTop 0] with n hn hn'
  let h (i : ι) := c.value (s ^ n) • ((c.away s).value (a i) • g i)
  have hv : D.valid x (∑ i, h i) :=
    Finset.sum_induction _ _ (fun _ _ => D.add) (D.zero _) (fun i _ => hn i)
  apply D.congr hv
  filter_upwards [c.region_mem hx] with y hy
  intro hi
  simp only [Finset.sum_apply, h, Pi.smul_apply', c.value_pow hy, ← Finset.smul_sum]
  by_cases hz : c.value s y = 0
  · rw [hz, zero_pow hn'.ne', zero_smul, zero_smul]
  rw [he y ((c.mem_region_away _ _).mpr hz) hi]

lemma extend_away (h : D.LocalExpansion)
    (f) (hf : ∀ y ∈ (c.away s).region, D.valid y f) :
    ∃ n : ℕ, ∀ y ∈ c.region, D.valid y (c.value (s ^ n) • f) := by
  let U (n : ℕ) := c.region ∩ {y | D.valid y (c.value (s ^ n) • f)}
  have ho n : IsOpen (U n) :=
    c.isOpen_region.inter (isOpen_iff_mem_nhds.mpr fun _ hy => D.eventually hy)
  have hm : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n y hy
    exact ⟨hy.1, by
      rw [pow_succ', value_mul, mul_smul]
      exact D.smul hy.2 (c.algAt hy.1 _)⟩
  have hc : c.region ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨d, k, hd, e⟩ := h c s f hf x hx
    obtain ⟨n, hn⟩ := (D.scale_local hd f e).exists
    refine Set.mem_iUnion.mpr ⟨n, hx, D.congr hn ?_⟩
    filter_upwards [d.region_mem hd] with y hy
    intro _
    rw [Pi.smul_apply', Pi.smul_apply', ← map_pow, c.value_res _ _ hy]
  obtain ⟨n, hn⟩ := c.isCompact_region.elim_directed_cover U ho hc hm.directed_le
  exact ⟨n, fun y hy => (hn hy).2⟩

private lemma extend_half (h : D.LocalExpansion) (a b : c.S) (f)
    (hf : ∀ y ∈ (c.away a).region ∩ (c.away b).region, D.valid y f) :
    ∃ n : ℕ, ∀ y ∈ (c.away b).region, D.valid y (c.value (a ^ n) • f) := by
  rw [← region_res (c.away_le b)] at hf
  obtain ⟨n, hn⟩ := D.extend_away h f hf
  refine ⟨n, fun y hy => D.congr (hn y hy) ?_⟩
  filter_upwards [region_mem _ hy] with z hz
  intro _
  rw [Pi.smul_apply', Pi.smul_apply', ← map_pow, c.value_res _ _ hz]

lemma split (h : D.LocalExpansion) {U V} (hc : PrincipalCover U V)
    (f) (hf : ∀ y ∈ U ∩ V, D.valid y f) :
    ∃ g k, f = g + k ∧ (∀ y ∈ U, D.valid y g) ∧ ∀ y ∈ V, D.valid y k := by
  obtain ⟨c, a, b, rfl, rfl, e⟩ := hc
  obtain ⟨n, hn⟩ := D.extend_half h a b f hf
  obtain ⟨m, hm⟩ := D.extend_half h b a f (by rwa [Set.inter_comm])
  have hp : ∃ r s, 1 = r * a ^ n + s * b ^ m := by
    apply c.one_of_local (fun t => ∃ r s, t = r * a ^ n + s * b ^ m)
    · exact ⟨0, 0, by ring⟩
    · rintro _ _ ⟨r, s, rfl⟩ ⟨r', s', rfl⟩; exact ⟨r + r', s + s', by ring⟩
    · rintro t _ ⟨r, s, rfl⟩; exact ⟨t * r, t * s, by ring⟩
    · intro x hx
      rcases e.symm.subset hx with ha|hb
      · exact ⟨a ^ n, ⟨1, 0, by ring⟩, by
          rw [c.value_pow hx]
          exact pow_ne_zero _ ((c.mem_region_away _ _).mp ha)⟩
      · exact ⟨b ^ m, ⟨0, 1, by ring⟩, by
          rw [c.value_pow hx]
          exact pow_ne_zero _ ((c.mem_region_away _ _).mp hb)⟩
  obtain ⟨r, s, hrs⟩ := hp
  let k := c.value (r * a ^ n) • f
  refine ⟨f - k, k, by abel, ?_, ?_⟩
  · intro y hy
    have hy' := region_mono (c.away_le a) hy
    apply D.congr (D.smul (hm y hy) (c.algAt hy' s))
    filter_upwards [region_mem _ hy'] with z hz
    intro _
    rw [smul_smul, ← value_mul]
    simp only [k, Pi.smul_apply', Pi.sub_apply]
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm, ← add_smul, ← Pi.add_apply, ← value_add, ← hrs, c.value_one hz, one_smul]
  · intro y hy
    unfold k
    rw [value_mul, mul_smul]
    exact D.smul (hn y hy) (c.algAt (region_mono (c.away_le b) hy) r)

end FieldSections

end All

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
