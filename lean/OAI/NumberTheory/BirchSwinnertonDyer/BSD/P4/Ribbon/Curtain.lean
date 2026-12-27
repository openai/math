module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismMeasure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Drape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BandRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Ticks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import Mathlib.MeasureTheory.Integral.Indicator


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open MeasureTheory Filter Topology
variable {C : Context} {X : Ribbon} (hx : X.Valid C) {p : Nat.Primes} (k l : ℝ)

public section

/-- Test on all shrinks into a region. -/
abbrev Test (X : Ribbon) (C : Context) := ∀ Y : Ribbon, Y.Valid C → X.Shrink Y → Prop

/-- Local validity locus, on relative times. -/
@[expose] def safe (P : Test X C) : Set X.LeafTimes :=
  { x | ∃ u, IsOpen u ∧ x ∈ u ∧ ∀ Y hy g, Y.times.Nonempty →
    Y.times ⊆ X.packTime ⁻¹' u → P Y hy g }

lemma safe_open (P : Test X C) : IsOpen (safe P) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨u,o,m,v⟩
  exact ⟨u,fun _ h => ⟨u,o,h,v⟩,o,m⟩

abbrev bWeight (X : Ribbon) (C : Context) (p : Nat.Primes) (k l : ℝ) : ℝ :=
  C.R.rankA.raw (𝟙 ((X.raysBand C p).B k l))

include hx in
lemma bWeight_eq :
    X.bWeight C p k l = X.brightness C k l * X.beams.real Set.univ := by
  rw [beams_univ,hx.brightness_mass]
  exact hx.band_rank (Ranked.all _) _ _ _

/-- Joint band sections on a finite array, on which a test holds. -/
structure Captures (p : Nat.Primes) (k l : ℝ) (P : Test X C) (J : Type) where
  tile : J → Ribbon
  valid : ∀ j, (tile j).Valid C
  shrink : ∀ j, X.Shrink (tile j)
  test : ∀ j, P _ (valid j) (shrink j)
  vote : ∀ j, ((tile j).raysBand C p).B k l ⟶ (X.raysBand C p).B k l
  wins : ∀ j, vote j ≫ hx.bandTrim (valid j) p k l (shrink j) = 𝟙 _
  loses : ∀ i j, i ≠ j → vote i ≫ hx.bandTrim (valid j) p k l (shrink j) = 0

end

namespace Curtain
open Time

private abbrev Index (X : Ribbon) := X.leaves → ℤ

variable (P : Test X C) (g : Ticks)

private abbrev low (z : ℤ) : ℝ := g.atBin z
private abbrev high (z : ℤ) : ℝ := low g z + g.h
private abbrev bin (z : ℤ) : Set ℝ := Set.Ico (low g z) (high g z)

private def pane (j : Index X) : Set X.LeafTimes :=
  Set.univ.pi (fun i => bin g (j i))
private def outline (j : Index X) : Set X.LeafTimes :=
  Set.univ.pi (fun i => Set.Icc (low g (j i)) (high g (j i)))

private lemma in_pane (x) (j : Index X) :
    x ∈ pane g j ↔ (fun i => g.bin (x i)) = j :=
  ⟨fun h => funext (fun i => g.bin_eq.mpr (h i trivial)),
   fun e i _ => g.bin_eq.mp (congrFun e i)⟩

private def good (j : Index X) : Prop :=
  ∃ u, IsOpen u ∧ outline g j ⊆ u ∧ ∀ Y hy f, Y.times.Nonempty →
    Y.times ⊆ X.packTime ⁻¹' u → P Y hy f

private def selected : Set X.LeafTimes := ⋃ j : {j // good P g j}, pane g j

private lemma measurable_pane (j : Index X) : MeasurableSet (pane g j) :=
  .univ_pi (fun _ => measurableSet_Ico)

private lemma measurable_selected : MeasurableSet (selected P g) :=
  .iUnion (fun _ => measurable_pane ..)

private lemma selected_safe : selected P g ⊆ safe P := by
  intro x m
  obtain ⟨⟨j,u,o,s,v⟩,b⟩ := Set.mem_iUnion.mp m
  exact ⟨u,o,s (fun i _ => Set.Ico_subset_Icc_self (b i trivial)),v⟩

private lemma pick {x : X.LeafTimes} (mem : x ∈ safe P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : Ticks, t.h < ε → x ∈ selected P t := by
  obtain ⟨u,o,m,v⟩ := mem
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp o x m
  refine ⟨ε,pos,fun t h => Set.mem_iUnion.mpr ⟨⟨_,u,o,?_,v⟩,(in_pane ..).mpr rfl⟩⟩
  intro y b
  refine sub (lt_of_le_of_lt ((dist_pi_le_iff t.pos.le).mpr (fun i => ?_)) h)
  obtain ⟨lo,hi⟩ : t.round (x i) ≤ y i ∧ y i ≤ t.round (x i) + t.h := b i trivial
  rw [Real.dist_eq]
  exact abs_le.mpr (by constructor <;> linarith [t.round_le (x i),t.lt_round_add (x i)])

private def mesh (n : ℕ) : Ticks := ⟨0,((2:ℝ)⁻¹)^n,by positivity⟩
private lemma fades : Tendsto (fun n => (mesh n).h) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma exhaust :
    Tendsto (fun n => X.beams.real (selected P (mesh n))) atTop
      (𝓝 (X.beams.real (safe P))) := by
  apply (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
  refine tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ _
    (fun n => measurable_selected P (mesh n)) (fun x => ?_)
  by_cases h : x ∈ safe P
  · obtain ⟨ε,o,r⟩ := pick P h
    exact (fades.eventually (gt_mem_nhds o)).mono (fun n hn => iff_of_true (r _ hn) h)
  exact .of_forall (fun _ => iff_of_false (fun b => h (selected_safe _ _ b)) h)

private abbrev Fine := {j // good P g j}

private lemma total :
    Tendsto (fun s : Finset (Fine P g) => ∑ j ∈ s, X.beams.real (pane g j.1))
      atTop (𝓝 (X.beams.real (selected P g))) := by
  have t : HasSum (fun j : Fine P g => X.beams (pane g j.1)) (X.beams (selected P g)) := by
    rw [selected, measure_iUnion _ (fun _ => measurable_pane ..)]
    · exact ENNReal.summable.hasSum
    · exact fun _ _ ne => Set.disjoint_left.mpr (fun _ a b =>
        ne (Subtype.ext (((in_pane ..).mp a).symm.trans ((in_pane ..).mp b))))
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp t).congr (fun s => ?_)
  exact ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)

open P3.Stars P2

variable (n : ℕ)

private def filterPane (z : ℤ) : Window :=
  Window.plateau (low g z + 2 * (mesh n).h)
    (high g z - 2 * (mesh n).h) (mesh n).h

private lemma filter_bin {x z} (h : 0 < filterPane g n z x) : x ∈ bin g z := by
  have pos := (mesh n).pos
  obtain ⟨lo,hi⟩ := (Window.plateau_pos pos).mp h
  exact ⟨by linarith,by linarith⟩

private def shade (i : X.leaves) (z : ℤ) : Side X i where
  w u := X.star.spoke i u * filterPane g n z
  valid := (hx.arithmetic i (X.mem_leaves.mp i.2)).zip (.const (filterPane g n z)) (· * ·)
  le _ _ := mul_le_of_le_one_right (Window.nonneg ..) (Window.plateau_le_one ..)

private lemma shade_bin (i : X.leaves) (z : ℤ) :
    (shade hx g n i z).w.times ⊆ bin g z := by
  rintro x ⟨_,p⟩
  exact filter_bin _ _ (pos_of_mul_pos_right p (Window.nonneg ..))

private lemma shade_apart (i : X.leaves) :
    Pairwise (fun z z' => (shade hx g n i z).Apart (shade hx g n i z')) :=
  fun _ _ ne => Set.disjoint_left.mpr (fun _ a b => ne
    ((g.bin_eq.mpr (shade_bin hx _ _ _ _ a)).symm.trans
      (g.bin_eq.mpr (shade_bin hx _ _ _ _ b))))

private lemma shade_limit (i : X.leaves) (z : ℤ) :
    Tendsto (fun n => (shade hx g n i z).w.mass) atTop
      (𝓝 ((X.star.spoke i).inMass (bin g z))) := by
  have m := TimeType.measurePreserving_t (G:=GQ)
  have w := hx.arithmetic i (X.mem_leaves.mp i.2)
  rw [Spoke.inMass,← integral_indicator (measurableSet_Ico.preimage m.measurable)]
  refine tendsto_integral_of_dominated_convergence
    (F:=fun n z' => (shade hx g n i z).w.profile z') _
    (fun n => (shade hx g n i z).w.profile.integrable.aestronglyMeasurable)
    (X.star.spoke i).profile.integrable (fun n => .of_forall fun y => ?_) ?_
  · rw [Real.norm_of_nonneg (Spoke.profile_nonneg ..), w.apply,
      (shade hx g n i z).valid.apply]
    exact (shade hx g n i z).le _ _
  have a : ∀ᵐ x ∂volume, x ≠ low g z := by simp [ae_iff]
  filter_upwards [m.quasiMeasurePreserving.ae a] with y ne
  refine tendsto_const_nhds.congr' ?_
  by_cases b : y.t ∈ bin g z
  · have lo := b.1.lt_of_ne ne.symm
    have hi := b.2
    filter_upwards [fades.eventually (gt_mem_nhds (show 0 < (y.t-low g z)/2 by linarith)),
      fades.eventually (gt_mem_nhds (show 0 < (high g z-y.t)/2 by linarith))] with n l h
    have one : filterPane g n z y.t = 1 :=
      Window.plateau_one (mesh n).pos ⟨by linarith,by linarith⟩
    rw [Set.indicator_of_mem (Set.mem_preimage.mpr b),w.apply,(shade hx g n i z).valid.apply]
    simp [shade,one]
  refine .of_forall fun n => ?_
  dsimp only
  rw [Set.indicator_of_notMem (show y ∉ TimeType.t ⁻¹' bin g z from b),
    (shade hx g n i z).valid.apply]
  exact le_antisymm (Window.nonneg ..) (le_of_not_gt fun h =>
    b (shade_bin hx g n i z ⟨_,h⟩))

private abbrev day (j : Index X) : Drape X :=
  Drape.select (shade hx g n) j

private lemma day_test (j : Fine P g) (ne : (day hx g n j).view.times.Nonempty) :
    P _ ((day hx g n j).valid hx) ((day hx g n j).shrink) := by
  obtain ⟨_,_,s,v⟩ := j.2
  refine v _ _ _ ne (fun t m => s (fun i _ => Set.Ico_subset_Icc_self ?_))
  apply shade_bin hx g n i
  have h := ((day hx g n j).view.mem_times.mp m) i i.2
  rwa [Drape.spoke] at h

private lemma day_weight (j : Index X) :
    Tendsto (fun n => (day hx g n j).view.bWeight C p k l) atTop
      (𝓝 (X.brightness C k l * X.beams.real (pane g j))) := by
  rw [pane,X.beams_box (fun _ => measurableSet_Ico)]
  refine ((tendsto_finsetProd Finset.univ (fun i _ => shade_limit hx g i (j i))).const_mul _).congr
    (fun n => ?_)
  rw [bWeight_eq ((day hx g n j).valid hx),beams_univ,
    ← (day hx g n j).shrink.brightness,← Finset.prod_attach (day hx g n j).view.leaves]
  exact congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ => by rw [Drape.spoke]))

include hx in
private lemma empty_weight (ne : ¬X.times.Nonempty) : X.bWeight C p k l = 0 := by
  have : ∃ i : X.leaves, X.star.spoke i = 0 := by
    by_contra! h
    choose x m using fun i => Spoke.times_nonempty.mpr (h i)
    refine ne ⟨X.layTime x,X.mem_times.mpr (fun i hi => ?_)⟩
    rw [X.lay_leaf _ ⟨i,hi⟩,lay_root,sub_zero]
    exact m ⟨i,hi⟩
  obtain ⟨i,e⟩ := this
  rw [bWeight_eq hx,beams_univ,Finset.prod_eq_zero i.2 (by simp [e]),mul_zero]

variable {M : ℝ} (hp : X.ShortAt p)
  (h : ∀ (J : Type) [Fintype J] (A : Captures hx p k l P J),
    ∑ j, (A.tile j).bWeight C p k l ≤ M)

include hp h

private lemma finite_day (s : Finset (Fine P g)) :
    ∑ j ∈ s, (day hx g n j.1).view.bWeight C p k l ≤ M := by
  classical
  let r := s.filter (fun j => (day hx g n j.1).view.times.Nonempty)
  choose v w z using Drape.ballots hx hp k l (shade hx g n) (shade_apart hx g n)
    (r.image Subtype.val)
  let A : Captures hx p k l P r := {
    tile j := (day hx g n j.1.1).view
    valid _ := Drape.valid hx _
    shrink _ := Drape.shrink _
    test j := day_test hx P g n j.1 (Finset.mem_filter.mp j.2).2
    vote _ := v _
    wins _ := w _
    loses i j ne := z _ _ (Finset.mem_image_of_mem _ j.2)
      (fun e => ne (Subtype.ext (Subtype.ext e.symm)))
  }
  rw [← Finset.sum_subset (show r ⊆ s from Finset.filter_subset ..) ?_, ← Finset.sum_attach]
  · exact h r A
  · exact fun i m e => empty_weight (Drape.valid hx _) _ _
      (fun b => e (Finset.mem_filter.mpr ⟨m,b⟩))

private lemma mesh_bound :
    X.brightness C k l * X.beams.real (selected P g) ≤ M := by
  refine le_of_tendsto' ((total P g).const_mul _) (fun s => ?_)
  rw [Finset.mul_sum]
  exact le_of_tendsto'
    (tendsto_finsetSum s (fun j _ => day_weight hx (p:=p) k l g j.1))
    (fun n => finite_day hx k l P g n hp h s)

end Curtain

open Curtain

public lemma capture_bound (hp : X.ShortAt p) (P : Test X C) {M : ℝ}
    (h : ∀ (J : Type) [Fintype J] (A : Captures hx p k l P J),
      ∑ j, (A.tile j).bWeight C p k l ≤ M) :
    X.brightness C k l * X.beams.real (safe P) ≤ M :=
  le_of_tendsto' ((exhaust P).const_mul _) (fun _ => mesh_bound hx k l P _ hp h)

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
