module
public import OAI.NumberTheory.BSD.C04.First.Detection.Raw
import OAI.NumberTheory.BSD.C04.Down.Limit
import OAI.NumberTheory.BSD.C04.Down.Rep
import OAI.NumberTheory.BSD.C04.Indep

/-!
# Grids and patch volumes

In a box, with an array of points, we use independence at distinct
labels separately on each axis, for prefixes through full total depth.

* This lets us apply the filling lemma off a set of marked axes.
* We are especially interested in the patches used in wall detection,
  cut out by a simplex on one or two marked axes, at all tuples of
  marked labels. Their volume is computed using independence on the
  marked axes.
* Thus we also get volumes in the limit, and continuity by monotonicity
  and continuity of the volume. This lets us detect an entire patch
  exactly, by detecting arbitrarily slightly smaller ones.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

namespace OAI.NumberTheory.BSD.C04.First
open C02 Label

variable {ι : Type}

/-- Fraction of a marked simplex in the axes box
(under `0 < T ≤ a` on the marked axes). -/
def fraction (a : ι → ℝ) (S : Finset ι) (T : ℝ) : ℝ :=
  T ^ S.card / S.card.factorial / ∏ i ∈ S, a i

theorem fraction_continuous (a : ι → ℝ) (S : Finset ι) :
    Continuous (fraction a S) :=
  ((continuous_id'.pow _).div_const _).div_const _

theorem fraction_singleton (a : ι → ℝ) (i : ι) (T : ℝ) :
    fraction a {i} T = T / a i := by simp [fraction]

theorem fraction_pair [DecidableEq ι] (a : ι → ℝ) {i k : ι} (h : i ≠ k) (T : ℝ) :
    fraction a {i, k} T = T ^ 2 / (2 * a i * a k) := by
  rw [fraction, Finset.card_pair h, Finset.prod_pair h, div_div, mul_assoc]
  norm_num [Nat.factorial]

variable [Fintype ι] {a : ι → ℝ}
variable {E : Geo} {C w : ℝ} {B : Box} {z : Tint} {S : Finset ι}

section
variable {s : Scale} {K : NF} {X : Coord s} {G : ι → Finset Pt}
variable (H : Hub C s K) (l : Layout X a)

/-- A prefix at a label. -/
private def pfx (E : Geo) (w : ℝ) (B : Box) (z : Tint) (i : ι) (d : ℝ) (p : Pt) :
    (H.T X w).Cut :=
  (H.vdown E l w B z (fun _ => p)).cut (Age.yPrefix i d)

/-- Patch at one component. -/
def patch [DecidableEq ι] (E : Geo) (w : ℝ) (B : Box) (z : Tint)
    (S : Finset ι) (G : ι → Finset Pt) (j : ℕ) (T : ℝ) :
    (H.T X w).Cut :=
  ⨆ x : Marks S G, (H.vdown E l w B z x.point).cut (patchTest S j T)

theorem patch_mono [DecidableEq ι] (E : Geo) (w : ℝ) (B : Box) (z : Tint)
    (S : Finset ι) (G : ι → Finset Pt) (j : ℕ) :
    Monotone (patch H l E w B z S G j) :=
  fun _ _ h => iSup_mono fun _ => DownRep.cut_mono _ (patchTest_mono S j h)

variable [Hub.VDownAPI]
  (hw : B.m ≤ w) (hz : z.F ≤ K)
include hw hz

private theorem eq_pfx {P} (hP : ∀ i, P i ∈ Defined E K.field)
    {i p} (hp : P i = p) (d : ℝ) :
    (H.vdown E l w B z P).cut (Age.yPrefix i d) = pfx H l E w B z i d p := by
  subst p
  refine H.vdown_congr l hw hz hP (fun _ => hP i) (S := {i}) ?_ ?_
  · exact fun j hj => congrArg P (Set.mem_singleton_iff.mp hj)
  · intro x y _ h
    rw [Age.mem_yPrefix, Age.mem_yPrefix, h i (Set.mem_singleton _)]
    exact id

variable (hg : AllIn G (Defined E K.field))
include hg

private theorem indep_pfx (i : ι) {d : ℝ} (hd : 0 ≤ d) (ha : (G i).card * d ≤ a i) :
    iSupIndep (fun p : G i => pfx H l E w B z i d p) :=
  H.vdown_indep l hw hz (fun p : G i => fun _ => p) (fun _ => d) i
    (fun p _ => hg i p p.property) (fun _ => hd) (by simpa only
      [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]) Subtype.val_injective

variable [DecidableEq ι]

/-- Grid filling: a test insensitive to the free axes is covered by
clipped tests on the grid with forced labels on those axes. -/
theorem grid_fill {P} (hP : ∀ i, P i ∈ Defined E K.field)
    {D} (hD : Age.DependsOn D S)
    {m} (hm : 0 < m) (hf : Fills S m G) (hp : ∀ i ∈ S, P i ∈ G i) :
    (H.vdown E l w B z P).cut D =
      ⨆ x : Free S G, (H.vdown E l w B z (x.point P)).cut (D ⊓ Age.gridClip S a m) := by
  have hx (x : Free S G) (i) : x.point P i ∈ Defined E K.field :=
    hg i _ (x.point_mem hp i)
  refine DownRep.cut_eq_grid (J := fun i => G i) (S : Set ι) m hm l.pos ?_
    (fun x => H.vdown E l w B z (Free.point x P)) hD ?_ ?_
  · intro i
    simpa [Nat.card_eq_fintype_card] using hf i i.property
  · intro x
    exact H.vdown_congr l hw hz (hx x) hP (Free.point_mark x P) hD
  · intro i
    have ha : (G i).card * (a i / m) ≤ a i := by
      rw [hf _ i.property, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
    exact ⟨_, indep_pfx H l hw hz hg i
      (div_nonneg (l.pos _).le (Nat.cast_nonneg _)) ha, fun x =>
        (eq_pfx H l hw hz (hx x) (Free.point_free x P i) _).le⟩

/-- With one marked axis, we recover each single prefix in the array. -/
theorem le_patch_singleton {i p} (hp : p ∈ G i) (j : ℕ) (T : ℝ) :
    (H.vdown E l w B z (fun _ => p)).cut (Age.yPrefix i (T / (L j : ℝ)^2)) ≤
      patch H l E w B z {i} G j T := by
  let x : Marks {i} G := fun k => ⟨p, by rw [Finset.mem_singleton.mp k.property]; exact hp⟩
  refine le_iSup_of_le x ?_
  rw [patchTest_singleton]
  exact (eq_pfx H l hw hz (hg.point x)
    (x.point_eq ⟨i, Finset.mem_singleton_self _⟩) _).ge

theorem patch_le_cell (j : ℕ) (T : ℝ) (S : Finset ι) :
    patch H l E w B z S G j T ≤ H.cell X w B z :=
  iSup_le fun x =>
    le_trans (DownRep.cut_mono _ le_top) (H.vdown_top l hw hz (hg.point x)).le

/-- Independence of all the simplices, as each marked axis alone gives
independent prefixes, and they separate all the tuples. -/
private theorem indep_patch {j : ℕ} (hm : Many S (L j ^ 2) G)
    {T : ℝ} (ht : 0 < T) (ha : ∀ i ∈ S, T ≤ a i) :
    iSupIndep (fun x : Marks S G =>
      (H.vdown E l w B z x.point).cut (patchTest S j T)) := by
  apply iSupIndep_of_separating
  intro x y h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  have ha' : (G i).card * (T / (L j : ℝ)^2) ≤ a i := by
    have hL := zero_lt_one.trans_le (L_one j)
    rw [hm _ i.property, Nat.cast_pow, mul_div_cancel₀ _ (pow_ne_zero _ hL.ne')]
    exact ha _ i.property
  refine ⟨_, fun x => x i, _, hi,
    indep_pfx H l hw hz hg i (div_nonneg ht.le (sq_nonneg _)) ha', fun x => ?_⟩
  refine le_trans ?_ (eq_pfx H l hw hz (hg.point x) (x.point_eq i) _).le
  exact DownRep.cut_le _ (fun _ hb hp => patchTest_prefix hb hp i i.property)

theorem len_patch [Hub.CellAPI] {j : ℕ} (hm : Many S (L j ^ 2) G) (hS : S.card ≤ 2)
    {T : ℝ} (ht : 0 < T) (ha : ∀ i ∈ S, T ≤ a i) :
    len (patch H l E w B z S G j T) = X.mass K B z * fraction a S T := by
  have he (x : Marks S G) :
      len ((H.vdown E l w B z x.point).cut (patchTest S j T)) =
        X.mass K B z * (ageMeasure B.h a).real (patchTest S j T) := by
    rw [DownRep.len_cut, H.vdown_top l hw hz (hg.point x), H.len_cell X hz hw]
  rw [patch, (indep_patch H l hw hz hg hm ht ha).len_iSup]
  simp_rw [he]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hm.card,
    Nat.cast_pow, Nat.cast_pow, mul_left_comm,
    patchTest_volume hS B.pos l.pos j ht ha]
  rfl

end

variable [DecidableEq ι] {I : Type} {u : Ultrafilter I} {s : I → Scale}
  {K : I → NF} {H : ∀ i, Hub C (s i) (K i)} {X : ∀ i, Coord (s i)}
  {M : Type*} [RankLat M] {k : I → ℝ}
  (r : RLim u k (fun i => ((H i).T (X i) w).Cut) M)
  (l : ∀ i, Layout (X i) a)

/-- Patch in a tape limit. -/
def limPatch (E : Geo) (n : I → ℕ) (B : Box) (z : Tint)
    (S : Finset ι) (G : ℕ → ι → Finset Pt) (T : ℝ) : M :=
  r.lim fun i => patch (H i) (l i) E w B z S (G (n i)) (n i) T

theorem limPatch_mono (E : Geo) (n : I → ℕ) (B : Box) (z : Tint)
    (S : Finset ι) (G : ℕ → ι → Finset Pt) :
    Monotone (limPatch r l E n B z S G) :=
  fun _ _ h => r.monotone fun i =>
    patch_mono (H i) (l i) E w B z S _ (n i) h

variable [Hub.VDownAPI] [Hub.CellAPI]
  {n : I → ℕ} (hh : High u K n)
  {G : ℕ → ι → Finset Pt} (hw : B.m ≤ w) (hg : ∀ j, Patched E S j (G j))
include hh hw hg

theorem indep_limPatch (F : NF) (T : ℝ) :
    iSupIndep (fun g => limPatch r l E n B ⟨F,g⟩ S G T) := by
  apply r.indep
  filter_upwards [hh.exhausts.nf F, eventually_allIn hh (fun j => (hg j).alg)]
    with i hf hg
  exact ((H i).color_indep _ hf hw).mono fun _ =>
    patch_le_cell (H i) (l i) hw hf hg (n i) T S

variable (hS : S.card ≤ 2)
  {v : ℝ} (hv : ∀ i, k i * (X i).vol (K i) = v)
  {T : ℝ} (ht : 0 < T) (ha : ∀ i ∈ S, T ≤ a i)
include hS hv ht ha

theorem len_limPatch (z : Tint) :
    len (limPatch r l E n B z S G T) =
      (v * B.m * fraction a S T) / z.F.deg := by
  refine tendsto_nhds_unique (r.tendsto_len _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hh.exhausts.nf z.F, eventually_allIn hh (fun j => (hg j).alg)]
    with i hf hg'
  rw [len_patch (H i) (l i) hw hf hg' (hg _).many hS ht ha, Coord.mass, ← hv i]
  ring

theorem len_limPatch_all (F : NF) :
    len (⨆ g, limPatch r l E n B ⟨F,g⟩ S G T) =
      v * B.m * fraction a S T := by
  rw [(indep_limPatch r l hh hw hg F T).len_iSup]
  simp only [len_limPatch r l hh hw hg hS hv ht ha, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, F.card_gal]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr F.deg_pos.ne')

/-- Containing the entire patch follows from containing smaller patches.
Only the lengths need to approach the endpoint. -/
theorem limPatch_le {U : M}
    (h : ∀ t : ℝ, 0 < t → t < T → limPatch r l E n B z S G t ≤ U) :
    limPatch r l E n B z S G T ≤ U := by
  apply inf_eq_left.mp
  refine eq_of_len inf_le_left ?_
  rw [len_limPatch r l hh hw hg hS hv ht ha z]
  have hc : Continuous fun t => v * B.m * fraction a S t / z.F.deg :=
    (continuous_const.mul (fraction_continuous a S)).div_const _
  refine le_of_tendsto (hc.continuousWithinAt (s := Set.Iio T) (x := T)) ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with t h'
  exact le_trans (len_limPatch r l hh hw hg hS hv h'.1
      (fun i hi => h'.2.le.trans (ha i hi)) z).ge
    (len_mono (le_inf (limPatch_mono r l E n B z S G h'.2.le) (h t h'.1 h'.2)))

end OAI.NumberTheory.BSD.C04.First
