module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.RadBasic

/-!
# Digit cuts and kernels
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape C04 OAI.NumberTheory.HeckeWeil.AR

variable (T : First) {d e : Dim T.M} {p q : Nat.Primes} {x y : DI} {s t w u : ℝ}

lemma pcut_kernel (d : Dim T.M) (p) (hu : 0 ≤ u) (hw : u+s = w) :
    T.pcut d p s w = (T.rad d p s w u).ker := by
  rw [pcut, ite_eq_left (show s ≤ w by linarith), show w-s = u by linarith]

variable [Act T]

lemma pcut_zero (d : Dim T.M) (p) (hw : 0 ≤ w) : T.pcut d p 0 w = ⊥ := by
  rw [T.pcut_kernel d p hw (add_zero w), T.rad_zero, T.ker_drop_same]

lemma pcut_top (d : Dim T.M) (p) (h : w ≤ s) : T.pcut d p s w = ⊤ := by
  rcases h.eq_or_lt with rfl|h
  · rw [T.pcut_kernel d p le_rfl (zero_add w)]
    rw [← top_le_iff, ← Pull.map_eq_bot_iff]
    exact (T.subsingleton_L d le_rfl).allEq ..
  · rw [pcut, ite_eq_right h.not_ge]

lemma comap_rad_pcut (d : Dim T.M) (p) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (_hu : 0 ≤ u) (hw : u+s = w) :
    (T.rad d p s w u).comap (T.pcut d p t u) = T.pcut d p (s+t) w := by
  rcases le_total u t with h|h
  · rw [T.pcut_top d p h, T.pcut_top d p (by linarith), Pull.comap_top]
  · have hr : 0 ≤ u-t := sub_nonneg.mpr h
    rw [T.pcut_kernel d p hr (by linarith), T.pcut_kernel d p hr (by linarith)]
    apply eq_of_forall_le_iff
    intro z
    rw [← Pull.map_le_iff, ← Pull.map_eq_bot_iff, ← Pull.map_eq_bot_iff,
      T.rad_add p hs ht hr (show u-t+t ≤ u by linarith)]

lemma pcut_mono (d : Dim T.M) (p) (w) (hs : 0 ≤ s) (hst : s ≤ t) :
    T.pcut d p s w ≤ T.pcut d p t w := by
  rcases le_total w s with h|h
  · rw [T.pcut_top d p (h.trans hst)]
    exact le_top
  · obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hst
    rw [← T.comap_rad_pcut d p hs ha (sub_nonneg.mpr h) (sub_add_cancel ..),
      T.pcut_kernel d p (sub_nonneg.mpr h) (sub_add_cancel ..)]
    exact Pull.ker_le ..

lemma mat_pcut_le {A : IMat d e} (hA : A.Small T.K (w-u)) (hw : u ≤ w)
    (p) (hs : 0 ≤ s) :
    (T.mat A w u).map (T.pcut d p s w) ≤ T.pcut e p s u := by
  rcases le_total u s with h|h
  · rw [T.pcut_top e p h]
    exact le_top
  · rw [T.pcut_kernel d p (sub_nonneg.mpr (h.trans hw)) (sub_add_cancel ..),
      T.pcut_kernel e p (sub_nonneg.mpr h) (sub_add_cancel ..), ← Pull.map_eq_bot_iff,
      T.mat_rad_comm (v := w-s) (hA.mono (by linarith)) p hs (sub_nonneg.mpr h) (by linarith),
      Pull.map_ker, Pull.map_bot]

lemma mat_dcut_le {A : IMat d e} (hA : A.Small T.K (w-u)) (hw : u ≤ w) (hx : 0 ≤ x) :
    (T.mat A w u).map (T.dcut d x w) ≤ T.dcut e x u := by
  rw [dcut, dcut, Pull.map_iSup]
  exact iSup_mono fun p => T.mat_pcut_le hA hw p (hx p)

lemma dcut_zero (d : Dim T.M) (hw : 0 ≤ w) : T.dcut d 0 w = ⊥ := by
  simp [dcut, T.pcut_zero d _ hw]

lemma dcut_single (d : Dim T.M) (p s) (hw : 0 ≤ w) :
    T.dcut d (Finsupp.single p s) w = T.pcut d p s w := by
  apply le_antisymm
  · refine iSup_le fun q => ?_
    by_cases h : p = q
    · simp [h]
    · simp [h, T.pcut_zero d _ hw]
  · exact le_iSup_of_le p (by simp)

lemma dcut_mono (d : Dim T.M) (w) (hx : 0 ≤ x) (hxy : x ≤ y) :
    T.dcut d x w ≤ T.dcut d y w :=
  iSup_mono fun p => T.pcut_mono d p w (hx p) (hxy p)

private lemma dcut_sup' (d : Dim T.M) (w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    T.dcut d (x ⊔ y) w = T.dcut d x w ⊔ T.dcut d y w := by
  apply le_antisymm _ (sup_le (T.dcut_mono d w hx le_sup_left) (T.dcut_mono d w hy le_sup_right))
  refine iSup_le fun p => ?_
  have := max_choice (x p) (y p)
  change (x ⊔ y) p = _ ∨ (x ⊔ y) p = _ at this
  rcases this with h|h <;> rw [h]
  · exact le_sup_of_le_left (le_iSup_of_le p le_rfl)
  · exact le_sup_of_le_right (le_iSup_of_le p le_rfl)

variable [Drawing T]

lemma map_rad_pcut (d : Dim T.M) (p) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hw : u+s = w) :
    (T.rad d p s w u).map (T.pcut d p (s+t) w) = T.pcut d p t u := by
  rw [← T.comap_rad_pcut d p hs ht hu hw, (T.epi_rad d p hs hu hw.le).map_comap]

lemma len_pcut (d : Dim T.M) (p) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    len (T.pcut d p s w) = T.factor d * min s w := by
  rcases le_total w s with h|h
  · rw [T.pcut_top d p h, min_eq_right h, len_top, T.total_L_of_nonneg d hw]
  · rw [T.pcut_kernel d p (sub_nonneg.mpr h) (sub_add_cancel ..),
      (T.epi_rad d p hs (sub_nonneg.mpr h) (sub_add_cancel w s).le).len_ker,
      T.total_L_of_nonneg d hw, T.total_L_of_nonneg d (sub_nonneg.mpr h), min_eq_left h]
    ring

class PCIndependent : Prop where
  disj (d : Dim T.M) {p q : Nat.Primes} (h : p ≠ q)
      {s t w} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : s+t ≤ w) :
    Disjoint (T.pcut d p s w) (T.pcut d q t w)

omit [Act T] [Drawing T] in
instance [RadixLaws T] : PCIndependent T := ⟨T.disjoint_pcut⟩

lemma pcIndependent_of_fill
    (hf : ∀ (d : Dim T.M) {p q : Nat.Primes}, p ≠ q →
      ∀ {w s t}, 0 ≤ s → 0 ≤ t → s+t = w →
        T.pcut d p s w ⊔ T.pcut d q t w = ⊤) : PCIndependent T := by
  constructor
  intro d p q h s t w hs ht hw
  have hsw : s ≤ w := by linarith
  have hw0 := hs.trans hsw
  have hu : 0 ≤ w-s := by linarith
  refine Disjoint.mono_right (T.pcut_mono d q w ht (show t ≤ w-s by linarith)) ?_
  rw [disjoint_iff, ← len_eq_zero]
  have hv := len_val (T.pcut d p s w) (T.pcut d q (w-s) w)
  rw [hf d h hs hu (by ring), len_top, T.total_L_of_nonneg d hw0,
    T.len_pcut d p hs hw0, T.len_pcut d q hu hw0, min_eq_left hsw,
    min_eq_left (sub_le_self _ hs)] at hv
  linear_combination hv

section
variable [PCIndependent T]

lemma map_rad_pcut_ne (d : Dim T.M) (h : p ≠ q) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hw : u+s = w) :
    (T.rad d p s w u).map (T.pcut d q t w) = T.pcut d q t u := by
  -- Inclusion works for all t; lower bound uses min t u.
  have huw : u ≤ w := by linarith
  apply eq_of_len (T.mat_pcut_le ((IMat.small_radix p hs).mono (by linarith)) huw q ht)
  have hm := le_min ht hu
  apply le_trans _ (len_mono (Pull.map_mono _ (T.pcut_mono d q w hm (min_le_left ..))))
  have hd : Disjoint (T.pcut d q (min t u) w) (T.rad d p s w u).ker := by
    rw [← T.pcut_kernel d p hu hw]
    exact PCIndependent.disj d h.symm hm hs (by linarith [min_le_right t u])
  unfold rad at hd
  rw [(Pull.len_map_eq _).mpr hd, T.len_pcut d q ht hu, T.len_pcut d q hm (hu.trans huw),
    min_eq_left ((min_le_right ..).trans huw)]

lemma map_rad_dcut (d : Dim T.M) (p) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hw : u+s = w) :
    (T.rad d p s w u).map (T.dcut d (Finsupp.single p s + x) w) = T.dcut d x u := by
  rw [dcut, dcut, Pull.map_iSup]
  refine iSup_congr fun q => ?_
  by_cases h : p = q
  · subst q
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
    exact T.map_rad_pcut d p hs (hx p) hu hw
  · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h), zero_add]
    exact T.map_rad_pcut_ne d h hs (hx q) hu hw

lemma comap_rad_dcut (d : Dim T.M) (p) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hw : u+s = w) :
    (T.rad d p s w u).comap (T.dcut d x u) = T.dcut d (Finsupp.single p s + x) w := by
  rw [← T.map_rad_dcut d p hs hx hu hw, Pull.comap_map, sup_eq_right,
    ← T.pcut_kernel d p hu hw, ← T.dcut_single d p s (show 0 ≤ w by linarith)]
  exact T.dcut_mono d w (Finsupp.single_nonneg.mpr hs) (le_add_of_nonneg_right hx)

lemma comap_dig_dcut (d : Dim T.M) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hw : u + DI.wt x = w) :
    (T.dig d x w u).comap (T.dcut d y u) = T.dcut d (x+y) w := by
  subst w
  let P (x : DI) := (T.dig d x (u+DI.wt x) u).comap (T.dcut d y u) =
    T.dcut d (x+y) (u+DI.wt x)
  refine di_induct (P := P) hx ?_ ?_
  · unfold P
    rw [T.dig_zero, map_zero, add_zero, zero_add]
    apply eq_of_forall_le_iff
    intro z
    rw [← Pull.map_le_iff, T.map_drop_same]
  · intro p s x hs hx ih
    unfold P at *
    apply eq_of_forall_le_iff
    intro z
    rw [← Pull.map_le_iff,
      T.dig_add (Finsupp.single_nonneg.mpr hs) hx hu le_rfl, T.dig_single,
      Pull.map_le_iff, ih, Pull.map_le_iff,
      T.comap_rad_dcut d p hs (add_nonneg hx hy) (add_nonneg hu (DI.wt_nonneg hx))
        (by rw [map_add, DI.wt_single]; ring),
      add_assoc (Finsupp.single p s) x y]

private lemma dcut_top' (d : Dim T.M) (hx : 0 ≤ x)
    (hw : 0 ≤ w) (h : w ≤ DI.wt x) : T.dcut d x w = ⊤ := by
  rcases hw.eq_or_lt with rfl|hw
  · exact (T.subsingleton_L d le_rfl).allEq ..
  let r := w / DI.wt x
  have hr : 0 ≤ r := div_nonneg hw.le (hw.le.trans h)
  have hr1 : r ≤ 1 := (div_le_one (hw.trans_le h)).mpr h
  let y := r • x
  have hy : 0 ≤ y := fun p => mul_nonneg hr (hx p)
  have hyx : y ≤ x := fun p => mul_le_of_le_one_left (hx p) hr1
  have hw' : 0 + DI.wt y = w := by
    rw [zero_add, show y = r • x from rfl, map_smul]
    exact div_mul_cancel₀ _ (hw.trans_le h).ne'
  rw [← top_le_iff]
  apply le_trans _ (T.dcut_mono d w hy hyx)
  rw [← add_zero y, ← T.comap_dig_dcut d hy le_rfl le_rfl hw',
    (T.subsingleton_L d le_rfl).allEq (T.dcut d 0 0) ⊤, Pull.comap_top]

lemma radixLaws : RadixLaws T where
  disjoint_pcut := PCIndependent.disj
  dcut_kernel d _ hx _ _ hu hw := by
    simpa only [Pull.ker, add_zero, T.dcut_zero d hu] using (T.comap_dig_dcut d hx le_rfl hu hw).symm
  dcut_top d _ hx _ hw h := dcut_top' T d hx hw h
  dcut_sup d _ _ hx hy _ _ := dcut_sup' T d _ hx hy
  map_dcut d _ _ hx hy _ _ hu hw := by
    rw [← T.comap_dig_dcut d hx hy hu hw, (T.epi_dig d hx hu hw.le).map_comap]

end

variable [RadixLaws T]

lemma len_dcut (d : Dim T.M) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    len (T.dcut d x w) = T.factor d * min (DI.wt x) w := by
  rcases le_total w (DI.wt x) with h|h
  · rw [T.dcut_top d hx hw h, min_eq_right h, len_top, T.total_L_of_nonneg d hw]
  · rw [T.dcut_kernel d hx (sub_nonneg.mpr h) (sub_add_cancel ..),
      (T.epi_dig d hx (sub_nonneg.mpr h) (sub_add_cancel w (DI.wt x)).le).len_ker,
      T.total_L_of_nonneg d hw, T.total_L_of_nonneg d (sub_nonneg.mpr h), min_eq_left h]
    ring

omit [Act T] [Drawing T] [RadixLaws T] in
lemma exists_di_compl {w} (hx : 0 ≤ x) (hw : DI.wt x ≤ w) :
    ∃ y, 0 ≤ y ∧ DI.wt x + DI.wt y = w ∧ x ⊔ y = x+y := by
  obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset x.support
  have hy := sub_nonneg.mpr hw
  refine ⟨Finsupp.single p (w-DI.wt x), Finsupp.single_nonneg.mpr hy, by simp, ?_⟩
  ext q
  by_cases h : p = q
  · subst q
    simp [Finsupp.notMem_support_iff.mp hp, hy]
  · have : 0 ≤ x q := hx q
    simp [h, this]

lemma isCompl_dcut (d : Dim T.M) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : DI.wt x + DI.wt y = w) (h : x ⊔ y = x+y) :
    IsCompl (T.dcut d x w) (T.dcut d y w) := by
  have hx' := DI.wt_nonneg hx
  have hy' := DI.wt_nonneg hy
  have hw' : 0 ≤ w := hw ▸ add_nonneg hx' hy'
  have he : T.dcut d x w ⊔ T.dcut d y w = ⊤ := by
    rw [← T.dcut_sup d hx hy hw', h,
      T.dcut_top d (add_nonneg hx hy) hw' (by rw [map_add, hw])]
  refine ⟨?_, codisjoint_iff.mpr he⟩
  rw [disjoint_iff, ← len_eq_zero]
  have hv := len_val (T.dcut d x w) (T.dcut d y w)
  rw [he, len_top, T.total_L_of_nonneg d hw', T.len_dcut d hx hw', T.len_dcut d hy hw',
    min_eq_left (by linarith), min_eq_left (by linarith), ← mul_add, hw] at hv
  simpa using hv

lemma complemented_dcut (d : Dim T.M) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    IsComplemented (T.dcut d x w) := by
  rcases le_total w (DI.wt x) with h|h
  · rw [T.dcut_top d hx hw h]
    exact isComplemented_top
  · obtain ⟨y,hy,he,hs⟩ := exists_di_compl hx h
    exact ⟨_, T.isCompl_dcut d hx hy he hs⟩

lemma complemented_pcut (d : Dim T.M) (p) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    IsComplemented (T.pcut d p s w) := by
  rw [← T.dcut_single d p s hw]
  exact T.complemented_dcut d (Finsupp.single_nonneg.mpr hs) hw

end OAI.NumberTheory.BSD.RADCOM.First
