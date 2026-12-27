module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Realm.Action

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology

universe u

namespace Realm

variable {A : Arith.{u}} {X Y : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

/-!
The rank calculation for the pressure and replacement arguments.
-/

variable {x y z B L U V K : Realm X}

lemma gle_inf {r : ℝ} : GLE x y r ↔ GLE x (x ⊓ y) r := by
  refine ⟨fun h => ?_, fun h => h.mono le_rfl inf_le_right⟩
  simpa using h.inf_left x

lemma gap_eq_inf (x y : Realm X) : gap x y = valn x - valn (x ⊓ y) := by
  rw [gap]; linarith [valn_modular x y]

variable [Bundle X] {s t e : Ray A}

omit [Bundle X] in lemma gle_below (hx : x ≤ B) (hy : y ≤ B) (hw : wt y = wt B) : GLE x y (gap x y) :=
  ⟨le_antisymm ((wt_mono (sup_le hx hy)).trans_eq hw.symm)
    (wt_mono le_sup_right),le_rfl⟩

omit [Bundle X] in
lemma gle_inf_finset {ι : Type*} {S : Finset ι} {Y : ι → Realm X} {r : ι → ℝ}
    (h : ∀ i ∈ S, GLE x (Y i) (r i)) : GLE x (S.inf Y) (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.inf_insert, Finset.sum_insert hi]
    simpa using (h i (by simp)).inf (ih (fun j hj => h j (by simp [hj])))

lemma Closed.valn_cover (cl : Closed L) (hL : L ≤ B) (he : 0 ≤ e) :
    valn B - valn (L ⊔ slide e B) = (wt B - wt L)*cost e := by
  rw [slide,cl.valn_band hL, Ray.step_charge he]; ring

/-- Interval rank bound. -/
lemma rank (he : 0 ≤ e) (hL : L ≤ B) (cl : Closed L) (hU : U ≤ B)
    (hv : V ≤ U) (sh : slide e U ≤ V)
    {r : ℝ} (leak : GLE (L ⊓ U) V r) :
    valn U - valn V ≤ (wt B - wt L)*cost e + r := by
  have y := leak.le
  rw [gap_eq_inf,inf_assoc,inf_eq_right.mpr hv] at y
  suffices z : valn (L ⊔ U) - valn (L ⊔ V) ≤ (wt B - wt L)*cost e by
    linarith only [z,y,valn_modular L U,valn_modular L V]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sub_le_sub (wt_mono (sup_le hL hU)) le_rfl) (cost_nonneg he))
  rw [← cl.valn_cover le_sup_left he]
  apply sub_le_sub le_rfl
  have lo : L ⊔ slide e (L ⊔ U) ≤ L ⊔ V := by
    rw [slide_sup,← sup_assoc,sup_eq_left.mpr (slide_le ..)]
    exact sup_le_sup le_rfl sh
  exact valn_mono lo ((wt_mono lo).antisymm
    ((wt_mono (sup_le_sup le_rfl hv)).trans_eq (wt_band le_sup_left _).symm))

/-- The reduction/cokernel length equals the kernel length.
Here `L` maps into the quotient by `V`; we take the reduction
on the image itself. `U` cuts out the kernel of the upward shift. -/
lemma kernel_cost (he : 0 ≤ e) (hL : L ≤ B) (hU : U ≤ B)
    (hv : V ≤ U) (sh : slide e B ⊓ V = slide e U) (wu : wt U = wt B) :
    gap L (V ⊔ slide e L) = gap (L ⊓ U) V := by
  have wx : wt (L ⊓ U) = wt L := (wt_mono inf_le_left).antisymm (by
    linarith [wt_modular L U,wt_mono (sup_le hL hU)])
  have x : slide e L ⊓ V = slide e (L ⊓ U) := by
    rw [slide_inf, ← sh, ← inf_assoc, inf_eq_left.mpr (slide_mono e hL)]
  have d := valn_modular (slide e L) V
  rw [x, valn_slide he,valn_slide he,wx] at d
  rw [gap_eq_inf (L ⊓ U),inf_assoc,inf_eq_right.mpr hv,gap,sup_comm V,
    ← sup_assoc,sup_eq_left.mpr (slide_le ..)]
  linarith only [d,valn_modular L V]

lemma capture (he : 0 ≤ e) (hL : L ≤ B) (hU : U ≤ B)
    (hv : V ≤ U) (sh : slide e B ⊓ V = slide e U) (wu : wt U = wt B)
    {r : ℝ} (leak : GLE (L ⊓ U) V r)
    (k : K ≤ V) (ck : Closed K) (fills : valn U - valn V = (wt B - wt K)*cost e) :
    GLE L (K ⊔ slide e B) r := by
  have vb := hv.trans hU
  have kb := k.trans vb
  have eq : K ⊔ slide e B = V ⊔ slide e B := by
    have z := kernel_cost he le_rfl hU hv sh wu
    rw [inf_eq_right.mpr hU,gap,sup_eq_left.mpr (sup_le vb (slide_le ..)),
      gap,sup_eq_left.mpr hv,fills, ← ck.valn_cover kb he] at z
    exact eq_of_valn (sup_le_sup k le_rfl) ((wt_band kb _).trans (wt_band vb _).symm)
      (sub_right_injective z).le
  have red : GLE L (V ⊔ slide e L) r := by
    have g := gle_below le_rfl (slide_le e L) (wt_slide e L)
    exact ⟨(g.mono le_rfl le_sup_right).fin,
      (kernel_cost he hL hU hv sh wu).trans_le leak.le⟩
  rw [eq]
  exact red.mono le_rfl (sup_le_sup le_rfl (slide_mono e hL))

structure Window (B : Realm X) where
  K : Realm X
  le : K ≤ B
  cl : Closed K

namespace Window

variable (w : Window B)

def band (s : Ray A) := w.K ⊔ slide s B

lemma kb (s) : w.K ≤ w.band s := le_sup_left

lemma band_le (s) : w.band s ≤ B := sup_le w.le (slide_le ..)

lemma mono (h : s ≤ t) : w.band t ≤ w.band s := sup_le_sup le_rfl (slide_anti _ h)

lemma wt_band (s) : wt (w.band s) = wt B := Realm.wt_band w.le _

lemma wt_inter (hL : L ≤ B) (s) : wt (L ⊓ w.band s) = wt L := by
  have h := wt_modular L (w.band s)
  rw [w.wt_band] at h
  refine le_antisymm (wt_mono inf_le_left) ?_
  linarith [wt_mono (sup_le hL (w.band_le s))]

lemma val (hs : 0 ≤ s) : valn (w.band s) = valn B - (wt B - wt w.K) * cost s := by
  rw [band,slide,w.cl.valn_band w.le, Ray.step_charge hs]

lemma send (hs : 0 ≤ s) (ht : 0 ≤ t) : slide t (w.band s) ≤ w.band (s+t) := by
  rw [band,band,slide_sup, add_comm,add_slide ht hs]
  exact sup_le_sup (slide_le ..) le_rfl

lemma shift_inter (hs : 0 ≤ s) (ht : 0 ≤ t) :
    w.band (s+t) ⊓ slide t B = slide t (w.band s) := by
  rw [band,band,add_comm,add_slide ht hs,slide_sup,sup_comm,
    sup_inf_assoc_of_le _ (slide_mono t (slide_le ..)), w.cl.inf_slide_of_le _ w.le, sup_comm]

def drop (L : Realm X) (s t : Ray A) := valn (L ⊓ w.band s) - valn (L ⊓ w.band t)

lemma leak_iff (hL : L ≤ B) (h : s ≤ t) {r : ℝ} :
    GLE (L ⊓ w.band s) (w.band t) r ↔ w.drop L s t ≤ r := by
  rw [gle_inf,inf_assoc,inf_eq_right.mpr (w.mono h),
    gle_nested (inf_le_inf le_rfl (w.mono h)),w.wt_inter hL,w.wt_inter hL]
  simp [drop]

lemma drop_mono (hL : L ≤ B) (hs : 0 ≤ s) (le : s ≤ t) (he : 0 ≤ e) :
    w.drop L s t ≤ w.drop L (s+e) (t+e) := by
  rw [← w.leak_iff hL le,← gle_slide e]
  have k := ((w.leak_iff hL (add_le_add_left le e)).mpr le_rfl).inf_right (slide e B)
  rw [w.shift_inter (hs.trans le) he] at k
  refine k.mono (le_inf (le_inf ?_ ?_) (slide_mono _ (inf_le_left.trans hL))) le_rfl
  · exact (slide_le ..).trans inf_le_left
  · exact (slide_mono _ inf_le_right).trans (w.send hs he)

lemma drop_nat (hL : L ≤ B) (hs : 0 ≤ s) (he : 0 ≤ e) (n : ℕ) :
    n * w.drop L s (s+e) ≤ w.drop L s (s+n • e) := by
  induction n with
  | zero => simp [drop]
  | succ n ih =>
    have h := w.drop_mono hL hs (le_add_of_nonneg_right he) (nsmul_nonneg he n)
    unfold drop at *
    rw [succ_nsmul',← add_assoc]
    push_cast
    linarith

lemma band_sup (s t) : w.band (s ⊔ t) = w.band s ⊓ w.band t := by
  rw [band,slide,Ray.step_sup]
  exact (w.cl.band_sup w.le _ _).symm

lemma dilute (hL : L ≤ B) (hs : 0 ≤ s) (he : 0 ≤ e)
    {n : ℕ} (hn : 0 < n) (fit : s + n • e ≤ s ⊔ t)
    {r : ℝ} (leak : GLE L (w.band t) (n*r)) :
    GLE (L ⊓ w.band s) (w.band (s+e)) r := by
  rw [w.leak_iff hL (le_add_of_nonneg_right he)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  refine (w.drop_nat hL hs he n).trans ?_
  rw [← w.leak_iff hL (le_add_of_nonneg_right (nsmul_nonneg he n))]
  exact (leak.inf_right _).mono le_rfl (by rw [inf_comm,← w.band_sup]; exact w.mono fit)

end Window

variable {ι : Type*} [Fintype ι]

omit [Bundle X] [Fintype ι] in
private lemma slots (u v : ι → Realm X) (U : Realm X)
    (hu : ∀ i, U ≤ u i) (hv : ∀ i, v i ≤ u i)
    (sep : ∀ i, ∃ r : Realm X, r ≤ U ∧ (∀ j, j ≠ i → r ≤ v j) ∧ u i ≤ v i ⊔ r)
    (S : Finset ι) :
    valn U - valn (U ⊓ S.inf v) = ∑ i ∈ S, (valn (u i)-valn (v i)) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨r,le,low,b⟩ := sep i
    have eq : v i ⊔ (U ⊓ S.inf v) = u i :=
      le_antisymm (sup_le (hv i) (inf_le_left.trans (hu i)))
        (b.trans (sup_le_sup le_rfl (le_inf le
          (Finset.le_inf fun j hj => low j (by rintro rfl; contradiction)))))
    rw [Finset.inf_insert,Finset.sum_insert hi,inf_left_comm U]
    have := valn_modular (v i) (U ⊓ S.inf v)
    rw [eq] at this
    linarith

def Window.Fits (w : ι → Window B) (i : ι) (L : Realm X) (e : Ray A) (r : ℝ) :=
  ∃ s, 0 ≤ s ∧
    (∃ j : Realm X, (∀ k, k ≠ i → j ≤ (w k).K) ∧ slide s B ≤ (w i).K ⊔ j) ∧
    GLE (L ⊓ (w i).band s) ((w i).band (s+e)) r

omit [Fintype ι] in
private lemma refresh (he : 0 ≤ e) (w : ι → Window B)
    (s : ι → Ray A) (pos : ∀ i, 0 ≤ s i) (S : Finset ι) :
    slide e B ⊓ S.inf (fun i => (w i).band (s i+e)) =
      slide e (B ⊓ S.inf (fun i => (w i).band (s i))) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.inf_insert,Finset.inf_insert,inf_left_comm B,slide_inf,← ih,
      ← (w i).shift_inter (pos i) he]
    ac_rfl

/-- Two bounds: on the total interval cost; and on reduced leakage when
the joint kernel has full expected codimension. -/
theorem press (w : ι → Window B) (he : 0 ≤ e) (hL : L ≤ B) (cl : Closed L)
    {r : ι → ℝ} (fits : ∀ i, Window.Fits w i L e (r i)) :
    (∑ i, (wt B - wt (w i).K))*cost e ≤ (wt B - wt L)*cost e + ∑ i, r i ∧
    ∀ K, K ≤ B → Closed K → (∀ i, K ≤ (w i).K) →
      wt B - wt K = ∑ i, (wt B - wt (w i).K) →
      GLE L (K ⊔ slide e B) (∑ i, r i) := by
  choose s pos sep leak using fits
  let u i := (w i).band (s i)
  let v i := (w i).band (s i+e)
  let U := B ⊓ Finset.univ.inf u
  let V := U ⊓ Finset.univ.inf v
  have ub : U ≤ B := inf_le_left
  have vu : V ≤ U := inf_le_left
  have ui (i) : U ≤ u i := inf_le_right.trans (Finset.inf_le (Finset.mem_univ _))
  have vi (i) : v i ≤ u i := (w i).mono (le_add_of_nonneg_right he)
  have ind (i) : ∃ y, y ≤ U ∧ (∀ j, j ≠ i → y ≤ v j) ∧ u i ≤ v i ⊔ y := by
    obtain ⟨z,l,b⟩ := sep i
    let y := z ⊓ u i
    have yi : y ≤ u i := inf_le_right
    have yj (j) (hj : j ≠ i) : y ≤ v j := inf_le_left.trans ((l j hj).trans ((w j).kb _))
    refine ⟨y,le_inf (yi.trans ((w i).band_le _)) (Finset.le_inf ?_),yj,?_⟩
    · intro j _
      by_cases h : j = i
      · rwa [h]
      · exact (yj j h).trans (vi j)
    · unfold y
      rw [←sup_inf_assoc_of_le _ (vi i)]
      exact le_inf ((sup_le le_sup_left b).trans (sup_le_sup ((w i).kb _) le_rfl)) le_rfl
  have eq : valn U - valn V = (∑ i, (wt B - wt (w i).K))*cost e := by
    rw [show V = _ from rfl, slots u v U ui vi ind, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(w i).val (pos i), (w i).val (add_nonneg (pos i) he), map_add]
    ring
  have sh : slide e U ≤ V :=
    le_inf (slide_le ..) (Finset.le_inf fun i _ =>
      (slide_mono _ (ui i)).trans ((w i).send (pos i) he))
  have g : GLE (L ⊓ U) V (∑ i, r i) := by
    have j : GLE (L ⊓ U) (Finset.univ.inf v) (∑ i, r i) :=
      gle_inf_finset (fun i _ => (leak i).mono (inf_le_inf le_rfl (ui i)) le_rfl)
    simpa [inf_left_comm U L] using j.inf_left U
  refine ⟨eq ▸ rank he hL cl ub vu sh g,?_⟩
  intro K k ck ki fills
  apply capture he hL ub vu _ _ g _ ck (by rw [eq,fills])
  · exact le_antisymm ((inf_le_inf le_rfl inf_le_right).trans_eq
      (refresh he w s pos Finset.univ)) (le_inf (slide_mono e ub) sh)
  · have h : GLE B U (∑ i, gap B (u i)) :=
      gle_inf.mp (gle_inf_finset fun i _ =>
        gle_below le_rfl ((w i).band_le _) ((w i).wt_band _))
    exact ((gle_nested ub).mp h).1
  · exact le_inf (le_inf k (Finset.le_inf fun i _ => (ki i).trans ((w i).kb _)))
      (Finset.le_inf fun i _ => (ki i).trans ((w i).kb _))

lemma Window.quantify (w : Window B) (hL : L ≤ B) (hs : 0 ≤ s) (he : 0 ≤ e)
    {R d : ℝ} (hd : 0 < d) (big : 1 ≤ d * R)
    (fit : (2*d*R) • e ≤ (t-s)⁺)
    {r : ℝ} (hr : 0 ≤ r) (leak : GLE L (w.band t) (R*r)) :
    GLE (L ⊓ w.band s) (w.band (s+e)) (r/d) := by
  let n := ⌈d*R⌉₊
  have pos : 0 < d*R := lt_of_lt_of_le zero_lt_one big
  refine w.dilute hL hs he (n := n) (Nat.ceil_pos.mpr pos) (t := t) ?_ (leak.weaken ?_)
  · rw [← Nat.cast_smul_eq_nsmul ℝ]
    rw [sup_comm,←le_sub_iff_add_le']
    rw [sup_sub, sub_self]
    exact (smul_le_smul_of_nonneg_right (by
      linarith [Nat.ceil_lt_add_one pos.le]) he).trans fit
  · rw [←mul_div_assoc, le_div_iff₀ hd, mul_right_comm, mul_comm R]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hr

end Realm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
