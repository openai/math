module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Step
import OAI.NumberTheory.BSD.RADCOM.C04.First.Cut
import OAI.NumberTheory.BSD.RADCOM.C04.First.FeeBasic

/-!
# Koszul cost inequalities

Fit two steps in the two-prime ladder into the complex

  wide → pair of middle → narrow

The rank identities on the distinguished cuts make this exact there.
Cost inequalities use only the determinant axiom on fees; in particular
no bounded-rank or bounded-cost assumptions are needed.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR IMat

section Component
variable (T : First) (d : Dim T.M)
variable (p q : Nat.Primes) (s : ℝ) {w w' w'' : ℝ}

/-- Pair of the middle cuts. -/
private def pair (y : T.L d w') : T.L (d.sum d) w' :=
  (T.mat (inl d d) w' w').map y ⊔ (T.mat (inr d d) w' w').map y

private def pm := fromRows (radixMat d p s) (radixMat d q s)
private def cm := fromCols (-(radixMat d q s)) (radixMat d p s)

private def project (w' w : ℝ) := T.mat (pm T d p q s) w' w
private def column (w'' w' : ℝ) := T.mat (cm T d p q s) w'' w'

private lemma cm_pm : (cm T d p q s).mul (pm T d p q s) = 0 := by
  rw [cm, pm, fromCols_mul_fromRows, IMat.neg_mul, radix_comm q, neg_add_cancel]

private lemma small_cm (hs : 0 ≤ s) : (cm T d p q s).Small T.K s :=
  .fromCols (small_radix q hs).neg (small_radix p hs)

private lemma small_pm (hs : 0 ≤ s) : (pm T d p q s).Small T.K s :=
  .fromRows (small_radix p hs) (small_radix q hs)

variable [Valid T] {d p q s}

private lemma map_pair (hw : 0 ≤ w) (hw' : w + s = w') (y : T.L d w')
    {A B : IMat d d} (hA : A.Small T.K s) (hB : B.Small T.K s) :
    (T.mat (A.fromRows B) w' w).map (pair T d y) =
      (T.mat A w' w).map y ⊔ (T.mat B w' w).map y := by
  have hm := (hA.fromRows hB).mono (show s ≤ w'-w by linarith)
  rw [pair, Pull.map_sup, T.mat_comp small_inl.toIntegral hm hw,
    T.mat_comp small_inr.toIntegral hm hw, inl_mul_fromRows, inr_mul_fromRows]

private lemma mono_column (hpq : p ≠ q) (hs : 0 ≤ s)
    (hw' : s ≤ w') (hw'' : w' + s = w'') :
    (column T d p q s w'' w').Mono := by
  have hw'0 := hs.trans hw'
  have hd := T.disjoint_pcut d hpq hs hs (show s+s ≤ w'' by linarith)
  rw [T.pcut_kernel d p hw'0 hw'', T.pcut_kernel d q hw'0 hw''] at hd
  let k := (column T d p q s w'' w').ker
  have hk : (T.mat (cm T d p q s) w'' w').map k = ⊥ :=
    (column T d p q s w'' w').map_ker
  apply le_bot_iff.mp
  apply hd (x := k)  -- both projections zero
  · rw [← Pull.map_eq_bot_iff, rad]
    have hm := T.mat_comp (small_cm T d p q s hs).toIntegral
      (small_snd.mono (show 0 ≤ w'-w' by simp)) hw'0 k
    rw [hk, Pull.map_bot, cm, fromCols_mul_snd] at hm
    exact hm.symm
  · rw [← Pull.map_eq_bot_iff, rad]
    have hm := T.mat_comp (small_cm T d p q s hs).toIntegral
      (small_fst.mono (show 0 ≤ w'-w' by simp)) hw'0 k
    rw [hk, Pull.map_bot, cm, fromCols_mul_fst, T.mat_neg (small_radix q hs).toIntegral] at hm
    exact hm.symm

variable {x a b : T.L d w} {y : T.L d w'} {z : T.L d w''}

private lemma column_le_pair (hs : 0 ≤ s) (hw' : 0 ≤ w')
    (h : T.TwoStep p q s x y z) :
    (column T d p q s w'' w').map z ≤ pair T d y := by
  have hp := h.pyz.map
  have hq := h.qyz.map
  unfold rad at hp hq
  rw [column, cm, fromCols_split]
  have ip := (small_radix (K := T.K) (d := d) p hs).toIntegral
  have iq := (small_radix (K := T.K) (d := d) q hs).neg.toIntegral
  apply (T.map_add_mat (iq.mul small_inl.toIntegral) (ip.mul small_inr.toIntegral) w' z).trans
  have hz : 0 ≤ w'-w' := by simp
  rw [← T.mat_comp iq (small_inl.mono hz) hw',
    ← T.mat_comp ip (small_inr.mono hz) hw', T.mat_neg (small_radix q hs).toIntegral,
    hp, hq]
  exact le_rfl

private lemma exact_pair (hpq : p ≠ q) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hw' : w+s = w') (hw'' : w'+s = w'')
    (h : T.TwoStep p q s x y z) :
    (project T d p q s w' w).map (pair T d y) = x ∧
      pair T d y ⊓ (project T d p q s w' w).ker = (column T d p q s w'' w').map z := by
  have him : (project T d p q s w' w).map (pair T d y) = x := by
    rw [project, pm, map_pair T hw hw' y (small_radix p hs) (small_radix q hs),
      ← rad, ← rad, h.pxy.map, h.qxy.map, sup_idem]
  refine ⟨him, ?_⟩
  symm
  have hker : (column T d p q s w'' w').map z ≤ (project T d p q s w' w).ker := by
    rw [← Pull.map_eq_bot_iff, column, project,
      T.mat_comp (small_cm T d p q s hs).toIntegral
        ((small_pm T d p q s hs).mono (by linarith)) hw,
      cm_pm, T.map_zero_mat]
  apply eq_of_len (le_inf (column_le_pair T hs (by linarith) h) hker)
  rw [(mono_column T hpq hs (by linarith) hw'').len_map, h.pyz.len]
  have he := (project T d p q s w' w).len_map (pair T d y)
  rw [him, ← h.pxy.len] at he
  have hle : len (pair T d y) ≤ len y + len y :=
    (len_add_sup ..).trans (add_le_add (Pull.len_map_le ..) (Pull.len_map_le ..))
  linarith only [he, hle]

private lemma split_outputs {L L' : Type*} [RankLat L] [RankLat L']
    (r g : Pull L L') {D : L} {a b : L'}
    (hr : r.map D = a ⊔ b) (hg : g.map D ≤ a)
    (h : ∀ S ≤ D, r.map S ≤ g.map S ⊔ b)
    (h' : ∀ S ≤ D, g.map S ≤ r.map S ⊔ b) :
    D ⊓ g.comap (a ⊓ b) = D ⊓ r.comap b ∧ g.map D ⊔ (a ⊓ b) = a := by
  constructor
  · apply le_antisymm
    · refine le_inf inf_le_left (r.map_le_iff.mp ?_)
      apply (h _ inf_le_left).trans
      exact sup_le ((g.map_le_iff.mpr inf_le_right).trans inf_le_right) le_rfl
    · refine le_inf inf_le_left (g.map_le_iff.mp ?_)
      refine le_inf ((g.map_mono inf_le_left).trans hg) ?_
      exact (h' _ inf_le_left).trans (sup_le (r.map_le_iff.mpr inf_le_right) le_rfl)
  · rw [inf_comm, ← sup_inf_assoc_of_le b hg, inf_eq_right]
    exact (show a ≤ r.map D by rw [hr]; exact le_sup_left).trans (h D le_rfl)

private lemma exists_arm (hs : 0 ≤ s) (hw : 0 ≤ w) (hw' : w+s = w')
    (h : (project T d p q s w' w).map (pair T d y) = a ⊔ b)
    (hp : T.Fork p s a b y) (hq : T.Fork q s a b y) :
    ∃ A : IMat (d.sum d) d,
      pair T d y ⊓ (T.mat A w' w).comap (a ⊓ b) =
        pair T d y ⊓ (project T d p q s w' w).comap b ∧
      (T.mat A w' w).map (pair T d y) ⊔ (a ⊓ b) = a := by
  obtain ⟨U,hU,hu,hu'⟩ := hp
  obtain ⟨V,hV,hv,hv'⟩ := hq
  let A := U.fromRows V
  let B := fromRows (radixMat d p s - U) (radixMat d q s - V)
  have hAB : A + B = pm T d p q s := by
    funext i
    apply Matrix.ext
    rintro (j|j) k <;> simp [A, B, fromRows, pm]
  have hia := (hU.fromRows hV).toIntegral
  have hib : B.Integral T.K := by
    rw [show B = pm T d p q s + -A from by rw [← hAB]; abel]
    exact (small_pm T d p q s hs).toIntegral.add hia.neg
  have hB : (T.mat B w' w).map (pair T d y) ≤ b := by
    have h₁ : Small T.K s (radixMat d p s - U) := by
      rw [sub_eq_add_neg]; exact (small_radix p hs).add hU.neg
    have h₂ : Small T.K s (radixMat d q s - V) := by
      rw [sub_eq_add_neg]; exact (small_radix q hs).add hV.neg
    rw [map_pair T hw hw' y h₁ h₂]
    exact sup_le hu' hv'
  refine ⟨A, split_outputs _ _ h ?_ ?_ ?_⟩
  · rw [map_pair T hw hw' y hU hV]
    exact sup_le hu hv
  · intro S hS
    rw [project, ← hAB]
    exact (T.map_add_mat hia hib w S).trans
      (sup_le_sup le_rfl ((Pull.map_mono _ hS).trans hB))
  · intro S hS
    rw [show A = pm T d p q s + -B from by rw [← hAB]; abel]
    apply (T.map_add_mat (small_pm T d p q s hs).toIntegral hib.neg w S).trans
    rw [T.mat_neg hib]
    exact sup_le_sup le_rfl ((Pull.map_mono _ hS).trans hB)

end Component

section Families
variable [AngleAPI.{1,0}] {ι : Type} {U : Ultrafilter ι} {T : ι → First}
variable {d : ∀ i, Dim (T i).M} {p q : Nat.Primes} {s w w' w'' : ℝ}
variable {x a b : ∀ i, (T i).L (d i) w} {y : ∀ i, (T i).L (d i) w'} {z : ∀ i, (T i).L (d i) w''}

private lemma pair_fee (U : Ultrafilter ι) (y : ∀ i, (T i).L (d i) w') :
    fee U T (fun i => pair (T i) (d i) (y i)) ≤ 2 * fee U T y := by
  rw [two_mul]
  exact (fee_sup_le U _ _).trans (add_le_add
    (fee_map_le U (fun i => (T i).mat (inl (d i) (d i)) w' w') y)
    (fee_map_le U (fun i => (T i).mat (inr (d i) (d i)) w' w') y))

variable (hT : ∀ᶠ i in U, (T i).Valid) (hpq : p ≠ q) (hs : 0 ≤ s)
variable (hw : 0 ≤ w) (hw' : w+s = w') (hw'' : w'+s = w'')
variable (hstep : ∀ᶠ i in U, (T i).TwoStep p q s (x i) (y i) (z i))
include hT hpq hs hw hw' hw'' hstep

private lemma partial_fee (hb : ∀ᶠ i in U, b i ≤ x i) :
    fee U T z + fee U T b ≤
      fee U T (fun i => pair (T i) (d i) (y i) ⊓
        (project (T i) (d i) p q s w' w).comap (b i)) := by
  let k := fun i => column (T i) (d i) p q s w'' w'
  have hk : ∀ᶠ i in U, (k i).Mono := by
    filter_upwards [hT] with i hi
    exact mono_column (T i) hpq hs (by linarith) hw''
  rw [← fee_map U k z hk]
  apply le_trans _ (fee_pay_map U (fun i => project (T i) (d i) p q s w' w) _)
  apply add_le_add
  · apply le_of_eq
    apply fee_congr
    filter_upwards [hT,hstep] with i hi h
    rw [inf_assoc, inf_eq_right.mpr ((project (T i) (d i) p q s w' w).ker_le (b i))]
    exact (exact_pair (T i) hpq hs hw hw' hw'' h).2.symm
  · apply le_of_eq
    apply fee_congr
    filter_upwards [hT,hstep,hb] with i hi h hbi
    rw [Pull.map_inf_comap, (exact_pair (T i) hpq hs hw hw' hw'' h).1,
      inf_eq_right.mpr hbi]

private lemma concave_aux :
    fee U T x + fee U T z ≤ 2 * fee U T y := by
  rw [add_comm]
  apply (partial_fee hT hpq hs hw hw' hw'' hstep (b := x) (.of_forall fun _ => le_rfl)).trans
  apply le_trans _ (pair_fee U y)
  apply le_of_eq
  apply fee_congr
  filter_upwards [hT,hstep] with i hi h
  rw [inf_eq_left, ← Pull.map_le_iff]
  exact (exact_pair (T i) hpq hs hw hw' hw'' h).1.le

private lemma split_aux
    (hab : ∀ᶠ i in U, a i ⊔ b i = x i)
    (hp : ∀ᶠ i in U, (T i).Fork p s (a i) (b i) (y i))
    (hq : ∀ᶠ i in U, (T i).Fork q s (a i) (b i) (y i)) :
    fee U T a + fee U T b + fee U T z ≤
      2 * fee U T y + fee U T (fun i => a i ⊓ b i) := by
  let D := fun i => pair (T i) (d i) (y i)
  let E := fun i => D i ⊓ (project (T i) (d i) p q s w' w).comap (b i)
  let m := fun i => a i ⊓ b i
  let P (i) (A : IMat ((d i).sum (d i)) (d i)) :=
    D i ⊓ ((T i).mat A w' w).comap (m i) = E i ∧
    ((T i).mat A w' w).map (D i) ⊔ m i = a i
  let A := fun i => Classical.epsilon (P i)
  have hA : ∀ᶠ i in U, P i (A i) := by
    filter_upwards [hT,hstep,hab,hp,hq] with i hi h hab' hp' hq'
    exact Classical.epsilon_spec (exists_arm (T i) hs hw hw'
      ((exact_pair (T i) hpq hs hw hw' hw'' h).1.trans hab'.symm) hp' hq')
  have hb : ∀ᶠ i in U, b i ≤ x i := hab.mono fun _ hi => le_sup_right.trans hi.le
  calc
    _ = fee U T z + fee U T b + fee U T a := by ac_rfl
    _ ≤ fee U T E + fee U T a :=
      add_le_add (partial_fee hT hpq hs hw hw' hw'' hstep hb) le_rfl
    _ ≤ fee U T D + fee U T m := by
      apply le_trans _ (fee_pay U (fun i => ((T i).mat (A i) w' w).toPaid) D m)
      apply add_le_add
      · exact (fee_congr (hA.mono fun _ hi => hi.1.symm)).le
      · exact (fee_congr (hA.mono fun _ hi => hi.2.symm)).le
    _ ≤ _ := add_le_add (pair_fee U y) le_rfl

end Families

public theorem koszul [AngleAPI.{1,0}] : Koszul where
  concave := by
    intro _ _ _ _ hT _ _ hpq _ hs _ _ _ hw hw' hw'' _ _ _ hstep
    exact concave_aux hT hpq hs hw hw' hw'' hstep
  split := by
    intro _ _ _ _ hT _ _ hpq _ hs _ _ _ hw hw' hw'' _ _ _ hstep _ _ hab hp hq
    exact split_aux hT hpq hs hw hw' hw'' hstep hab hp hq

end OAI.NumberTheory.BSD.RADCOM.First
