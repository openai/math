module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Width.Padding


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped Pointwise ENNReal

namespace BSD.Probe

/-! ### Bin arithmetic -/

section

variable {m n k : ℕ} [NeZero m]

private def endPt (m k i : ℕ) : ℕ := min ((i+1)*(k+1)) m

private def good (m n k : ℕ) : Set (ZMod m) :=
  {y | y.val + n < endPt m k (y.val / (k+1))}

private def offset (k : ℕ) (y : ZMod m) : ZMod m := ↑(y.val % (k+1))

omit [NeZero m] in
private theorem offset_mem (k : ℕ) (y : ZMod m) : offset k y ∈ digits m k :=
  natCast_mem_digits (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))

private theorem offset_add {y x : ZMod m} (hy : y ∈ good m n k) (hx : x ∈ digits m n) :
    offset k (y + x) = offset k y + x := by
  change y.val + n < endPt m k (y.val / (k+1)) at hy
  unfold endPt at hy
  obtain ⟨hy1,hy2⟩ := lt_min_iff.mp hy
  rw [add_mul, one_mul, mul_comm _ (k+1)] at hy1
  rw [mem_digits_iff] at hx
  have e := Nat.mod_add_div y.val (k+1)
  have hl : y.val % (k+1) + x.val < k+1 := by omega
  rw [offset, ZMod.val_add, Nat.mod_eq_of_lt (show y.val+x.val < m by omega),
    ← Nat.mod_add_mod, Nat.mod_eq_of_lt hl, Nat.cast_add, ZMod.natCast_zmod_val]
  rfl

private theorem bad_bound :
    (good m n k)ᶜ.ncard ≤ (m / (k+1) + 1) * n := by
  let A := Set.Iio (m / (k+1) + 1) ×ˢ Set.Iio n
  let f (p : ℕ × ℕ) : ZMod m := ↑(endPt m k p.1 - p.2 - 1)
  have hf : A.Finite := (Set.finite_Iio _).prod (Set.finite_Iio _)
  have h : (good m n k)ᶜ ⊆ f '' A := by
    intro y hy
    let i := y.val / (k+1)
    have hy' : endPt m k i ≤ y.val + n := le_of_not_gt hy
    have hl : y.val < endPt m k i :=
      lt_min ((Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp (Nat.lt_succ_self i)) y.val_lt
    refine ⟨(i,endPt m k i - y.val - 1),
      ⟨Nat.lt_succ_of_le (Nat.div_le_div_right y.val_lt.le), ?_⟩, ?_⟩
    · change endPt m k i - y.val - 1 < n
      omega
    · simp only [f]
      rw [show endPt m k i - (endPt m k i - y.val - 1) - 1 = y.val by omega,
        ZMod.natCast_zmod_val]
  refine le_trans (Set.ncard_le_ncard h) (le_trans (Set.ncard_image_le hf) ?_)
  simp [A, ← Finset.coe_Iio]

private theorem frac_aux (g b m n d : ℝ) (hm : 0 < m) (hd : 0 < d) (hn : 0 ≤ n)
    (eqn : g + b = m) (small : 4*n ≤ d) (bound : b*d ≤ 2*m*n) :
    0 < g ∧ Real.log (m/g) ≤ 4*n/d := by
  have hb : 2*b ≤ m := by
    rw [← mul_le_mul_iff_left₀ hd]
    linarith [mul_le_mul_of_nonneg_left small hm.le]
  have hg : m ≤ 2*g := by linarith
  have hp : 0 < g := by linarith
  refine ⟨hp,(Real.log_le_sub_one_of_pos (div_pos hm hp)).trans ?_⟩
  rw [div_sub_one hp.ne', div_le_div_iff₀ hp hd, show m - g = b by linarith]
  linarith [mul_le_mul_of_nonneg_right hg hn]

private theorem good_bound (large : k+1 ≤ m) (small : 4*n ≤ k+1) :
    (good m n k).Nonempty ∧ Real.log (Nat.card (ZMod m) / ((good m n k).ncard : ℝ))
      ≤ 4*n/(k+1) := by
  have card : Nat.card (ZMod m) = m := by simp [Nat.card_eq_fintype_card, ZMod.card]
  let b := (good m n k)ᶜ.ncard
  have bound : b * (k+1) ≤ 2*m*n := by
    refine le_trans (Nat.mul_le_mul_right _ bad_bound) ?_
    rw [mul_right_comm]
    refine Nat.mul_le_mul_right _ ?_
    rw [add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) large
  rw [card]
  obtain ⟨hp,h⟩ := frac_aux (good m n k).ncard b m n (k+1)
    (Nat.cast_pos.mpr (NeZero.pos m)) (by positivity) (by positivity)
    (by exact_mod_cast ((good m n k).ncard_add_ncard_compl.trans card))
    (by exact_mod_cast small) (by exact_mod_cast bound)
  exact ⟨(Set.ncard_pos).mp (by exact_mod_cast hp),h⟩

end

namespace Stone.Privacy
open RAb

variable {P : Probe.{0}} {B : P.Stone} {S T q : B.Privacy} {m n k : ℕ} [NeZero m]

private theorem recode (hne : (good m n k).Nonempty) (ht : q ≤ T) :
    (⊤ : B.Privacy).mbox q m n ⊓ ((T.group q (ZMod m)).part - S.box q (good m n k)) ≤
      S.mbox q m k + T.mbox q m k := by
  rw [add_comm (S.mbox ..), ← neg_mbox S q m k]
  refine box_inf_le ?_
  intro U x _ hx h
  rw [Part.sub_apply] at h
  apply Part.of_loc
  apply h.bind
  rintro V a ⟨z,y,hz,hy,e⟩
  apply ((box_apply hne y).mp hy).mono
  rintro W b ⟨y',hy',hyg,ey⟩
  rw [Pre.res_comp, ← e, (q.W _).res_sub]
  let x' := B.pull b (B.pull a x)
  have ex : q.cls x' = (q.W _).res b z - q.cls y' := by
    unfold x'
    rw [← res_cls, ← res_cls, ← e, (q.W _).res_sub, ey]
  have ez : T.read (y' + x') := by
    rw [← cls_group_iff ht, map_add, ex, add_sub_cancel]
    exact (T.group _ _).part.res b hz
  have offset_eq : (y'+x').map (offset k) = y'.map (offset k) + x' := by
    ext u; exact offset_add (hyg u) (hx _)
  rw [← ey, ← ex, ← show (y'+x').map (offset k) - y'.map (offset k) = x' by simp [offset_eq],
    map_sub]
  exact Part.mem_sub (q.cls_box (ez.map _) fun _ => offset_mem ..)
    (q.cls_box (hy'.map _) fun _ => offset_mem ..)

private theorem h_split_aux {X : P.RAb} (A Y Y' Z D : X.Part)
    (he : A ⊓ (Z - Y') ≤ D) :
    h (A ⊓ (Z - Y)) D ≤ h Y Y' := by
  refine (h_anti_right _ he).trans ?_
  rw [h_inf_of_le inf_le_left]
  refine (h_mono_left inf_le_right _).trans ?_
  simpa using h_sub_sub_le Z Y Z Y'

theorem Width.split_mbox_small {s : ℝ} (hs : S.Width q s) (ht : q ≤ T)
    (m : ℕ) [NeZero m] (small : 4*n ≤ k+1) :
    h ((⊤ : B.Privacy).mbox q m n ⊓
      ((S.group q (ZMod m)).part + (T.group q (ZMod m)).part))
      (S.mbox q m k + T.mbox q m k) ≤ ENNReal.ofReal (4*s*n/(k+1)) := by
  rcases le_total m (k+1) with hmk | hkm
  · rw [mbox_large S q hmk, mbox_large T q hmk, ← part_group, ← part_group,
      h_eq_zero.mpr inf_le_right]
    exact bot_le
  obtain ⟨hne,h⟩ := good_bound hkm small
  rw [show (S.group q (ZMod m)).part + (T.group q (ZMod m)).part =
     (T.group q (ZMod m)).part - (S.group q (ZMod m)).part by simp [sub_eq_add_neg, add_comm]]
  refine (h_split_aux _ _ _ _ _ (recode hne ht)).trans ((hs.padding_group hne).trans ?_)
  rw [show 4*s*n/(k+1) = s*(4*n/(k+1)) by ring]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h hs.nonneg)

theorem Width.split_mbox {W : B.Privacy} {v : ℝ} (hw : W.Width q v)
    (ht : q ≤ T) (hsw : S ≤ W) (htw : T ≤ W)
    (m n k : ℕ) [NeZero m] :
    h ((⊤ : B.Privacy).mbox q m n ⊓
      ((S.group q (ZMod m)).part + (T.group q (ZMod m)).part))
      (S.mbox q m k + T.mbox q m k) ≤ ENNReal.ofReal (8*v*n/(k+1)) := by
  obtain ⟨s,hs⟩ := hw.exists_of_le hsw
  have hv := hw.nonneg
  have hs' := hs.nonneg
  have hsv := hs.mono hw hsw
  have split (l : ℕ) (hl : 4*l ≤ k+1) (hln : l ≤ n) :
      h ((⊤ : B.Privacy).mbox q m l ⊓
        ((S.group q (ZMod m)).part + (T.group q (ZMod m)).part))
        (S.mbox q m k + T.mbox q m k) ≤ ENNReal.ofReal (4*v*n/(k+1)) := by
    refine (hs.split_mbox_small ht m hl).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  have eq : ENNReal.ofReal (8*v*n/(k+1)) =
      ENNReal.ofReal (4*v*n/(k+1)) + ENNReal.ofReal (4*v*n/(k+1)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [eq]
  by_cases small : 4*n ≤ k+1
  · exact (split n small le_rfl).trans le_self_add
  let l := (k+1)/4
  refine (h_triangle_inf _ (W.mbox q m l) _).trans (add_le_add ?_ ?_)
  · refine le_trans (h_mono_left (B := W.mbox q m n) ?_ _)
      ((hw.shrink_mbox m n l).trans (ENNReal.ofReal_le_ofReal ?_))
    · unfold mbox
      rw [box_eq_inf_group (ht.trans htw) (digits m n)]
      exact inf_le_inf_left _ ((add_le_add (Subobject.part_mono (group_mono hsw))
        (Subobject.part_mono (group_mono htw))).trans (W.group q _).part_add_self.le)
    · rw [show 4*v*n/(k+1) = v*(4*n/(k+1)) by ring]
      refine mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity)).trans ?_) hv
      rw [add_sub_cancel_left, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast (show k+1 ≤ 4*(l+1) by omega)) (by positivity)
  · exact (h_mono_left (le_inf (inf_le_right.trans (box_mono le_top .rfl))
      (inf_le_left.trans inf_le_right)) _).trans (split l (by omega) (by omega))

end Stone.Privacy

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
