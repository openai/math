module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
import Mathlib.Topology.UnitInterval

/-!
# Filling the windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open P2 SharedCat Guard Real Topology Filter MeasureTheory TopologicalSpace
open scoped SharedCat.Cut
variable {F : Level} {w : FPlace F}

structure Tile (w : FPlace F) (d : ℤ) (f : F.G → ℝ) (c : ℝ) (J : Set ℝ)
    (R : Cut Seam) : Prop where
  compact : R.val.Compact
  level : R.val.AtLevel F
  bound : ∀ x, 0 < R.val.down F x →
    phase w d x.t ∈ J ∧ 0 < f x.g ∧ R.val.down F x ≤ c * f x.g

variable {d d' : ℤ} {f g : F.G → ℝ} {c c' t : ℝ} {J J' : Set ℝ} {R S : Cut Seam}

namespace Tile

lemma mono (h : Tile w d f c J R) (le : J ⊆ J') : Tile w d f c J' R := by
  refine ⟨h.compact, h.level, ?_⟩
  intro x hx
  exact ⟨le (h.bound x hx).1, (h.bound x hx).2⟩

private lemma coe_sum {A : Type} [Fintype A] (r : A → Cut Seam) :
    (∑ i, r i).val = ∑ i, (r i).val :=
  map_sum (⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ : Cut Seam →+ Seam) r _

lemma total {A : Type} [Fintype A] {r : A → Cut Seam} {I : A → Set ℝ}
    (h : ∀ i, Tile w d f c (I i) (r i))
    (le : ∀ i, I i ⊆ J) (dis : Pairwise (Function.onFun Disjoint I)) :
    Tile w d f c J (∑ i, r i) := by
  constructor <;> simp only [coe_sum, Seam.toProfile_sum]
  · exact Profile.Compact.sum (fun i _ => (h i).compact)
  · exact Profile.AtLevel.sum (fun i _ => (h i).level)
  intro x
  rw [Profile.down_sum]
  intro hx
  obtain ⟨i, he⟩ : ∃ i, 0 < (r i).val.down F x := by
    by_contra! hn
    exact (Finset.sum_nonpos (fun i _ => hn i)).not_gt hx
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact ((h i).mono (le i)).bound x he
  · intro j _ hne
    refine le_antisymm (le_of_not_gt (fun hp => ?_)) ((r j).2 _)
    exact Set.disjoint_left.mp (dis hne) ((h j).bound x hp).1 ((h i).bound x he).1

lemma active (h : Tile w d f c J R) (hf : Weight w d f)
    (le : J ⊆ Set.Ioo t (t + span w))
    {x} (hx : 0 < R.val.down F x) : Active w t d x :=
  ⟨hf.mem _ (h.bound x hx).2.1, le (h.bound x hx).1⟩

lemma dry_of_disjoint {b : Cut ℝ}
    (hr : Tile w d f c J R) (hs : Tile w d' g c J' S)
    (hf : Weight w d f) (hg : Weight w d' g)
    (le : J ⊆ Set.Ioo t (t + span w))
    (le' : J' ⊆ Set.Ioo t (t + span w)) (dis : Disjoint J J') :
    Dry (stake w b) R S := by
  refine dry hr.level hs.level hr.compact hs.compact ?_
  intro x y hx hy hs'
  exact Set.disjoint_left.mp dis (hr.bound x hx).1
    (((hr.active hf le hx).sync (hs.active hg le' hy) hs').symm ▸ (hs.bound y hy).1)

lemma boundFull (h : Tile w d f c J R) (x : TimeAxis) (hx : 0 < R.val x) :
    phase w d x.t ∈ J ∧ 0 < f (F.res x.g) ∧ R.val x ≤ c * f (F.res x.g) := by
  simpa [h.level.down_resTime] using h.bound (F.resTime x) (by rwa [h.level.down_resTime])

lemma exists_plateau (hc : 0 < c) (gap : c' < c) (hf : Weight w d f)
    {l u : ℝ} (le : l ≤ u) :
    ∃ R : Cut Seam, Tile w d f c (Set.Ioo l u) R ∧ c' * (u-l) / F.degree ≤ mass R.val := by
  rcases le.eq_or_lt with rfl | lt
  · refine ⟨⟨0, le_rfl⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;> simp
  classical
  let L := l + d * period w
  let U := u + d * period w
  obtain ⟨ε, hε, fit⟩ : ∃ ε > 0, c' * (u-l) ≤ c * (U-ε - (L+ε)) := by
    have large : c' * (u-l) < c * (U - 0 - (L+0)) := by
      simpa [L, U] using mul_lt_mul_of_pos_right gap (sub_pos.mpr lt)
    have cont : ContinuousAt (fun x => c * (U-x - (L+x))) 0 := by fun_prop
    exact ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi 0)).and
      ((cont.mono_left nhdsWithin_le_nhds).eventually (le_mem_nhds large))).exists
  let L' := L+ε
  let U' := U-ε
  refine ⟨⟨∑ σ, (c * f σ) • Seam.colPlateau F σ L L' U' U, ?_⟩, ?_, ?_⟩
  · exact Finset.sum_nonneg fun σ _ => smul_nonneg (mul_nonneg hc.le (hf.nonneg σ))
      (Seam.colPlateau_nonneg _ _ _ _ _ _)
  · constructor <;> simp only [Seam.toProfile_sum, Seam.toProfile_smul]
    · exact Profile.Compact.sum fun _ _ => (Seam.colPlateau_compact ..).smul _
    · exact Profile.AtLevel.sum fun _ _ => (Seam.colPlateau_atLevel ..).smul _
    intro x
    have held : F.res (F.liftTime x).g = x.g :=
      congrArg TimeType.g (F.resTime_liftTime x)
    simp [Profile.down, held]
    intro hp
    obtain ⟨left, right⟩ := trPlateau.support_subset (right_ne_zero_of_mul hp.ne')
    refine ⟨⟨by unfold phase; linarith, by unfold phase; linarith⟩,
      (hf.nonneg x.g).lt_of_ne
        (right_ne_zero_of_mul (left_ne_zero_of_mul hp.ne')).symm, ?_⟩
    exact mul_le_of_le_one_right (mul_nonneg hc.le (hf.nonneg x.g)) (trPlateau.le_one ..)
  · dsimp only
    rw [map_sum]
    simp_rw [Seam.mass_smul, Seam.mass_eq, Seam.colPlateau_mu]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hf.total, mul_one, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (fit.trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (Seam.le_plateau_mu
      (lt_add_of_pos_right _ hε) (sub_lt_self _ hε)) hc.le

end Tile

variable {a b : Cut ℝ} {δ : ℝ}

structure Grid (t H : ℝ) (A : Type) [Fintype A] where
  lo : A → ℝ
  hi : A → ℝ
  le : ∀ i, lo i ≤ hi i
  sub : ∀ i, Set.Ioo (lo i) (hi i) ⊆ Set.Ioo t (t+H)
  total : ∑ i, (hi i - lo i) = H
  dis : Pairwise fun i j => Disjoint (Set.Ioo (lo i) (hi i)) (Set.Ioo (lo j) (hi j))

namespace Grid

abbrev cell {A : Type} [Fintype A] {H : ℝ} (G : Grid t H A) (i : A) :=
  Set.Ioo (G.lo i) (G.hi i)

lemma exists_cover {H : ℝ} (hH : 0 ≤ H) (t : ℝ)
    (U : ℝ → Set ℝ) (hu : ∀ x, U x ∈ 𝓝 x) :
    ∃ (A : Type) (_ : Fintype A) (G : Grid t H A), ∀ i, ∃ x, G.cell i ⊆ U x := by
  let c x := (Subtype.val : Set.Icc t (t+H) → ℝ) ⁻¹' interior (U x)
  obtain ⟨f, left, mono, ⟨n, right⟩, cover⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc (le_add_of_nonneg_right hH) (c := c)
      (fun _ => isOpen_interior.preimage continuous_subtype_val)
      (fun x _ => Set.mem_iUnion.mpr ⟨x.val, mem_interior_iff_mem_nhds.mpr (hu _)⟩)
  refine ⟨Fin n, inferInstance, ⟨fun i => f i, fun i => f (i.val+1),
    fun _ => mono (Nat.le_succ _),
    fun i => Set.Ioo_subset_Ioo (f i).2.1 (f (i.val+1)).2.2, ?_, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun k => (f (k+1)).val - (f k).val) n,
      Finset.sum_range_sub (fun k => (f k).val) n, right n le_rfl, left, add_sub_cancel_left]
  · intro i j h
    refine Set.disjoint_left.mpr fun z hz he => ?_
    rcases lt_or_gt_of_ne h with h|h
    · exact (he.1.trans hz.2).not_ge (mono h)
    · exact (hz.1.trans he.2).not_ge (mono h)
  · intro i
    obtain ⟨x, hx⟩ := cover i
    refine ⟨x, ?_⟩
    intro y hy
    change y ∈ Set.Ioo (f i).val (f (i.val+1)).val at hy
    let z : Set.Icc t (t+H) :=
      ⟨y, (f i).2.1.trans hy.1.le, hy.2.le.trans (f _).2.2⟩
    exact interior_subset (hx (show z ∈ _ from ⟨hy.1.le, hy.2.le⟩))

lemma pave {A : Type} [Fintype A] (G : Grid t (span w) A)
    (large : mass (stake w a).val - δ ≤ c' * span w / F.degree)
    (hc : 0 < c) (gap : c' < c) (late : Late w a b c t d)
    (hf : Weight w d f) :
    ∃ r : A → Cut Seam, (∀ i, Tile w d f c (G.cell i) (r i)) ∧
      Thick (stake w a) (stake w b) δ (∑ i, r i) := by
  choose r hr mass using fun i => Tile.exists_plateau hc gap hf (G.le i)
  have h := Tile.total hr G.sub G.dis
  refine ⟨r, hr, h.compact, ?_, ?_⟩
  · exact guards hc.le hf late h.level h.compact fun y hy =>
      ⟨h.active hf Set.Subset.rfl hy, (h.bound y hy).2.2⟩
  · apply large.trans
    rw [Tile.coe_sum, map_sum]
    apply le_of_eq_of_le _ (Finset.sum_le_sum fun i _ => mass i)
    rw [← Finset.sum_div, ← Finset.mul_sum, G.total]

end Grid

variable {E G : Cut Seam}

def Bridge (E G R S : Cut Seam) : Prop :=
  ∃ Q : Cut Seam, Q.val.Compact ∧
    R.val.Triangle E.val Q.val ∧ (rev S.val).Triangle Q.val G.val

lemma cast_of_bridges (ha : 0 < a.val) (hf : Weight w 0 f) (hg : Weight w d g)
    (h : ∀ c : ℝ, 0 < c → c < quota w a →
      ∀ x : ℝ, ∃ J ∈ 𝓝 x, ∀ R S, Tile w 0 f c J R → Tile w d g c J S → Bridge E G R S) :
    Cast w.p (stake w a) E G := by
  intro u
  obtain ⟨b, hb⟩ := exists_large w u
  refine ⟨stake w b, b, hb, stake_le, fun δ hδ => ?_⟩
  obtain ⟨c', hc', large⟩ : ∃ c' < quota w a,
      mass (stake w a).val - δ ≤ c' * span w / F.degree := by
    have gap : mass (stake w a).val - δ < quota w a * span w / F.degree := by
      rw [← capacity]
      exact sub_lt_self _ hδ
    have cont : ContinuousAt (fun x => x * span w / F.degree) (quota w a) := by fun_prop
    exact ((eventually_mem_nhdsWithin (a := quota w a) (s := Set.Iio _)).and
      ((cont.mono_left nhdsWithin_le_nhds).eventually (le_mem_nhds gap))).exists
  obtain ⟨c, hc, hk⟩ := exists_between (max_lt (quota_pos (w := w) ha) hc')
  obtain ⟨pos, less⟩ := max_lt_iff.mp hc
  obtain ⟨t, ht, ht'⟩ := ((late_eventually hk b 0).and (late_eventually hk b d)).exists
  choose U hu localBridge using h c pos hk
  obtain ⟨A, _, H, cover⟩ := Grid.exists_cover (span_pos w).le t U hu
  obtain ⟨r, hr, thick⟩ := H.pave large pos less ht hf
  obtain ⟨s, hs, thick'⟩ := H.pave large pos less ht' hg
  refine ⟨A, inferInstance, r, s, fun i => (hr i).compact, fun i => (hs i).compact,
    thick, thick', ?_, ?_, ?_, ?_⟩
  · exact fun i j n => (hr i).dry_of_disjoint (hr j) hf hf (H.sub i) (H.sub j) (H.dis n)
  · exact fun i j n => (hs i).dry_of_disjoint (hs j) hg hg (H.sub i) (H.sub j) (H.dis n)
  · exact fun i j n => (hr i).dry_of_disjoint (hs j) hf hg (H.sub i) (H.sub j) (H.dis n)
  · intro i
    obtain ⟨x, e⟩ := cover i
    exact localBridge x _ _ ((hr i).mono e) ((hs i).mono e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
