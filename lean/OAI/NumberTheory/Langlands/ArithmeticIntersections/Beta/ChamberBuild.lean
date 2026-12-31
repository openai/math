module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Recipe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Recipe.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Recipe.Fan

/-!
# Chamber construction from the fans

See construction after `mixed:blade-theorem`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open BLine Real Filter Topology
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {a : Params p} {ε : ℝ}

namespace Recipe.Choices

open ArithmeticGeometry.Langlands

variable {N : ℕ+} {e : Spark p} (b : Choices a e N) (g : Gap p)

lemma inner (i) : (d b g i).r < rad p i.1 :=
  (b.tiny g i).trans (cut_inner ..)

def outer (a : Params p) : Disk (C p) :=
  ⟨0, pRad p a.d, pRad_pos .., Tilt.scale p a.d, Tilt.norm_scale ..⟩

lemma cross (i j) (hne : i.1 ≠ j.1) :
    dist (b.z i) (b.z j) = max (rad p i.1) (rad p j.1) := by
  have : (pt (0 : C p)) (b.z i) ≠ (pt (0 : C p)) (b.z j) := by
    simpa [pt_apply, b.norm, (rad_anti p).injective.eq_iff] using
      Subtype.val_injective.ne hne
  simpa [pt_apply, b.norm] using dist_of_ne this

lemma sep (i j) (hne : i ≠ j) : (d b g i).r < dist (b.z i) (b.z j) := by
  by_cases hk : i.1 = j.1
  · rcases i with ⟨k,i⟩
    rcases j with ⟨l,j⟩
    change k = l at hk; subst l
    exact (b.tiny g _).trans_le (b.split (by rintro rfl; exact hne rfl))
  rw [b.cross i j hk]
  exact (b.inner g i).trans_le (le_max_left ..)

lemma inside (i) :
    dist (b.z i) (outer a).c < (outer a).r ∧ (d b g i).r < (outer a).r :=
  ⟨by simpa [outer, b.norm] using a.inner' i.1, (b.inner g i).trans (a.inner' _)⟩

open Classical in
def box : Box (C p) where
  outer := outer a
  holes := Finset.univ.image (d b g)
  inside := by
    intro _ h; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(b.inside g i).1.le, (b.inside g i).2.le⟩
  sep := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact (b.sep g i j (ne_of_apply_ne _ h)).le

lemma mem_holes (x) : x ∈ (b.box g).holes ↔ ∃ i, d b g i = x := by simp [box]

lemma hole (i) : d b g i ∈ (b.box g).holes := (b.mem_holes g _).mpr ⟨i, rfl⟩

lemma separated : (b.box g).Sep where
  inside := by
    simp only [b.mem_holes g]
    rintro _ ⟨i,rfl⟩
    exact b.inside g i
  apart := by
    simp only [b.mem_holes g]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact b.sep g i j (ne_of_apply_ne _ h)

lemma dist_center (i) : pt a.center (b.z i) = rad p a.j := by
  have : pt (0 : C p) (b.z i) < pt (0 : C p) a.center := by
    simpa [pt_apply, b.norm, Params.norm_center] using a.inner i.1
  rw [pt_apply, dist_comm, dist_of_lt this, pt_apply, dist_zero_left, Params.norm_center]

lemma center_mem : pt a.center ∈ (b.box g).trunk := by
  refine ⟨?_, ?_⟩
  · simpa [pt_apply, box, outer, Params.norm_center] using a.center_inner
  · simp only [b.mem_holes g]
    rintro _ ⟨i,rfl⟩
    change _ < pt a.center (b.z i)
    rw [b.dist_center]
    exact (b.inner g i).trans (a.inner _)

/-! ## The height -/

def H (z : C p) := h b (pt z)

lemma dist_pos {x} (hx : x ∈ (b.box g).set) (i) : 0 < x (b.z i) :=
  (d b g i).pos.trans_le (hx.2 _ (b.hole g i))

lemma harm : HarmOn (b.box g).set b.H := by
  intro x hx
  unfold H
  simp only [h, mass, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  apply HarmAt.const_mul
  apply HarmAt.sum
  intro k _
  apply HarmAt.sub _ (harmAt_const _)
  apply HarmAt.const_mul
  apply HarmAt.sum
  exact fun j _ ↦ (harmAt_log_dist (b.dist_pos g hx ⟨k,j⟩)).neg

lemma extend_H [IsAlgClosed (C p)] {x} (hx : x ∈ (b.box g).set) : extend b.H x = h b x := by
  apply extend_eq_of_tendsto
  unfold H
  simp only [h, mass, Finset.expect_eq_sum_div_card]
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro k _
  apply Tendsto.sub_const
  apply Tendsto.div_const
  apply tendsto_finsetSum
  exact fun j _ ↦ (tendsto_log_dist (b.dist_pos g hx ⟨k,j⟩)).neg

lemma center_H : b.H a.center = a.centerHeight := by
  simp only [H, h, mass, b.dist_center, minus_log_rad, Finset.expect_const Finset.univ_nonempty,
    Finset.sum_const]
  simp [Params.centerHeight, Params.dval, Params.m,
    mul_assoc]

lemma outer_h : h b (b.box g).outer.g = 0 := by
  have m (i) : -log ((b.box g).outer.g (b.z i)) = a.dval := by
    change -log ((outer a).g _) = _
    rw [Disk.g_apply, dist_comm, max_eq_right (b.inside g i).1.le]
    exact minus_log_pRad ..
  simp only [h, mass, m, Finset.expect_const Finset.univ_nonempty,
    sub_self, Finset.sum_const_zero, mul_zero]

lemma mass_pos (k : a.K) {x} (hx : x ∈ (b.box g).set) (ho : x 0 < pRad p a.d) :
    0 < mass b k x := by
  refine sub_pos.mpr ?_
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Tips a N)) a.dval]
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  apply div_lt_div_of_pos_right _ (by rw [Finset.card_univ]; positivity)
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro j _
  rw [Params.dval, ← minus_log_pRad]
  apply neg_lt_neg
  refine Real.log_lt_log (b.dist_pos g hx _) ((x.le_max _ 0).trans_lt (max_lt ho ?_))
  rw [dist_zero_left, b.norm]
  exact a.inner' k

lemma at_hole (i) : (d b g i).g ∈ (b.box g).set :=
  (b.box g).hole_mem (b.hole g i)

lemma hole_inner (i) : (d b g i).g 0 < pRad p a.d :=
  max_lt (b.inside g i).1 (b.inside g i).2

lemma mass_cross (i : Ix a N) (k : a.K) (hk : i.1 ≠ k) : mass b k (d b g i).g ≤ w p i.1 := by
  refine (sub_le_self _ a.dval_pos.le).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro j _
  rw [← minus_log_rad, Disk.g_apply]
  change -log (max (dist (b.z i) _) _) ≤ _
  rw [b.cross _ _ hk]
  exact neg_le_neg (Real.log_le_log (rad_pos ..) ((le_max_left ..).trans (le_max_left ..)))

def tail (a : Params p) (g : Gap p) (N : ℕ+) :=
  (-log g.r)/(N:ℕ)/(p:ℝ)^L a

lemma mass_bounds (i : Ix a N) :
    mass b i.1 (d b g i).g ∈
      Set.Icc (a.m * w p i.1) (6 * a.m * w p i.1 + tail a g N) := by
  have t : 0 ≤ tail a g N :=
    div_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_neg g.pos g.lt).le) (by positivity))
      (by positivity)
  have A : ((p:ℝ)^L a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (p_one p).le)
  have B : 0 ≤ ((p:ℝ)^L a)⁻¹ := by positivity
  have := b.at_tip g i.1 i.2
  rw [Prod.eta] at this
  change _ = _ * _ + tail a g N - a.dval at this
  rw [this, show (L a:ℝ) = a.m + 1 from Nat.cast_succ ..]
  have v := w_pos p i.1
  constructor
  · have vd : a.dval < w p i.1 := a.dval_lt.trans (w_mono p (a.jump _ i.1.property))
    nlinarith only [vd, v, A, t]
  · nlinarith only [B, v, a.dval_pos, a.one_le_m]

lemma lower (i : Ix a N) :
    a.level i.1 ≤ h b (d b g i).g := by
  rw [h, Params.level, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ a.b_pos.le
  exact (b.mass_bounds g i).1.trans (Finset.single_le_sum
    (fun k _ ↦ (b.mass_pos g k (b.at_hole g i) (b.hole_inner g i)).le) (Finset.mem_univ _))

lemma upper (i : Ix a N) (ht : tail a g N ≤ w p i.1) :
    h b (d b g i).g ≤ 30 * a.level i.1 := by
  have bound : ∑ k, mass b k (d b g i).g ≤ a.m * w p i.1 + 6 * a.m * w p i.1 := by
    calc
      _ ≤ ∑ k : a.K, (w p i.1 + if k = i.1 then 6 * a.m * w p i.1 else 0) := by
        apply Finset.sum_le_sum
        intro k _
        split
        · subst k; exact (b.mass_bounds g i).2.trans (by rw [add_comm]; gcongr)
        · rw [add_zero]; exact b.mass_cross g _ _ (Ne.symm ‹_›)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const]
        simp [Params.m]
  calc
    _ ≤ a.b * _ := mul_le_mul_of_nonneg_left bound a.b_pos.le
    _ = 7 * a.level i.1 := by rw [Params.level]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (a.level_pos _).le

lemma eventual (a : Params p) (g : Gap p) :
    ∀ᶠ N : ℕ+ in atTop, ∀ {e} (b : Choices a e N), Fits b g := by
  have nat : Tendsto (fun N : ℕ+ ↦ ((N:ℕ) : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun n ↦ ?_)
    exact (eventually_ge_atTop (⟨n+1, Nat.succ_pos _⟩ : ℕ+)).mono fun m h ↦
      (Nat.le_succ n).trans h
  have ht : Tendsto (tail a g) atTop (𝓝 0) := by
    unfold tail
    simpa only [zero_div] using
      (tendsto_const_nhds.div_atTop (a := -log g.r) nat).div_const ((p:ℝ)^L a)
  filter_upwards [eventually_all.mpr (fun k : a.K ↦ ht.eventually (ge_mem_nhds (w_pos p k)))]
    with N hn e b i
  exact b.upper g i (hn _)

/-! ## Labeling -/

def label (x : BLine (C p)) : Option (Ix a N) := by
  classical
  exact if h : ∃ i, (d b g i).g = x then some h.choose else none

lemma ne_outer (i) : (d b g i).g ≠ (b.box g).outer.g := by
  intro h
  have hi := b.hole_inner g i
  rw [h] at hi
  exact hi.ne (b.box g).outer.g_c

lemma label_outer : b.label g (b.box g).outer.g = none :=
  dite_eq_right (by rintro ⟨i,h⟩; exact b.ne_outer g i h)

lemma label_hole (i) : b.label g (d b g i).g = some i := by
  have h : ∃ j, (d b g j).g = (d b g i).g := ⟨i, rfl⟩
  rw [label, dite_eq_left h]
  congr 1
  by_contra ne
  exact not_le.mpr (b.sep g _ _ ne) (by
    rw [dist_comm, ← (d b g _).g_c, h.choose_spec]
    exact le_max_left ..)

lemma obtain_hole {x} (hx : x ∈ (b.box g).bd) (hi : x ≠ (b.box g).outer.g) :
    ∃ i, (d b g i).g = x := by
  obtain ⟨_, hd, rfl⟩ := ((b.box g).mem_bd.mp hx).resolve_left hi
  obtain ⟨i, rfl⟩ := (b.mem_holes g _).mp hd
  exact ⟨i, rfl⟩

variable [IsAlgClosed (C p)]

def chamber (fit : Fits b g) (r : Ix a N → ℝ)
    (hr : ∀ i, r i ∈ Set.Ioo (d b g i).r (cut a i.1)) : Chamber a where
  box := b.box g
  H := b.H
  k x := (b.label g x).elim a.j (fun i ↦ i.1)
  sample x := (b.label g x).elim a.center b.z
  r x := (b.label g x).elim 0 r
  outer_c := rfl
  outer_r := rfl
  sep := b.separated g
  center_mem := b.center_mem g
  harm := b.harm g
  pos x hx := by
    have hx' := (b.box g).trunk_subset hx
    rw [b.extend_H g hx']
    exact mul_pos a.b_pos (Finset.sum_pos (fun k _ ↦ b.mass_pos g k hx' hx.1)
      Finset.univ_nonempty)
  center_H := b.center_H
  outer_H := (b.extend_H g (b.box g).outer_mem).trans (b.outer_h g)
  k_outer := by simp [b.label_outer g]
  k_mem _ hv hi := by
    obtain ⟨i, rfl⟩ := b.obtain_hole g hv hi
    rw [b.label_hole g]
    exact i.1.property
  surj k hk := by
    let i : Ix a N := ⟨⟨k,hk⟩, Classical.ofNonempty⟩
    refine ⟨(d b g i).g, (b.box g).mem_bd.mpr (.inr ⟨_, b.hole g i, rfl⟩), ?_⟩
    rw [b.label_hole g]; rfl
  levels _ hv hi := by
    obtain ⟨i, rfl⟩ := b.obtain_hole g hv hi
    rw [b.label_hole g, b.extend_H g (b.at_hole g i)]
    exact ⟨b.lower g i, fit i⟩
  small _ hv hi := by
    obtain ⟨i, rfl⟩ := b.obtain_hole g hv hi
    rw [b.label_hole g]
    exact (d b g i).g_c.trans_lt (hr i).1
  sample_outer := by simp [b.label_outer g]
  sample_disk _ hd := by
    obtain ⟨i, rfl⟩ := (b.mem_holes g _).mp hd
    rw [b.label_hole g]; rfl
  norm_inner _ hv hi := by
    obtain ⟨i, rfl⟩ := b.obtain_hole g hv hi
    rw [b.label_hole g]
    intro z hz
    rw [← dist_zero_right]
    exact (IsUltrametricDist.dist_triangle_max _ (b.z i) _).trans_lt
      (max_lt ((hz.trans (hr i).2).trans ((cut_inner ..).trans (a.inner' _))) (b.inside g i).1)
  hit _ hv hi := by
    obtain ⟨i, rfl⟩ := b.obtain_hole g hv hi
    rw [b.label_hole g]
    intro z hz
    exact contact ((IsUltrametricDist.dist_triangle_max _ (b.z i) _).trans
      (max_le (hz.trans (hr i).2).le (b.near i)))

lemma matching (fit : Fits b g) (fine : Fine a g ε) :
    ∃ D, Matches b g D ∧ ∀ v, D.r v < ε := by
  choose r small less using fun i ↦ exists_between (lt_min (b.tiny g i) (fine i.1))
  refine ⟨b.chamber g fit r
    (fun i ↦ ⟨small i, (less i).trans_le (min_le_left ..)⟩),
    ⟨b.mem_holes g, ?_, fun _ hx ↦ b.extend_H g hx⟩, ?_⟩
  · intro i
    change (b.label g _).elim _ _ = _
    rw [b.label_hole]; rfl
  intro v
  change (b.label g v).elim 0 r < _
  cases b.label g v with
  | none =>
    let k : a.K := Classical.ofNonempty
    exact (mul_pos (cut_pos ..) g.pos).trans (fine k)
  | some i => exact (less i).trans_le (min_le_right ..)

end Recipe.Choices
open Recipe

public theorem recipe_of_closed [IsAlgClosed (C p)] (a : Params p) : Law a where
  spark := ⟨Spark.usual p⟩
  choices := choices a
  fine hε := by
    obtain ⟨x,pos,u⟩ := NormedField.exists_norm_lt (C p) (lt_min zero_lt_one hε)
    exact ⟨⟨_,pos,(lt_min_iff.mp u).1,x,rfl⟩, fine_of_le (lt_min_iff.mp u).2.le⟩
  fits := Choices.eventual a
  matches_fine b := b.matching _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
