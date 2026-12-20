module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Weak
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Cut

/-!
# Matrix followed by digits

Includes component estimates for vanishing-excess arguments.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape C04 OAI.NumberTheory.HeckeWeil.AR

variable {x y : DI} {s w u : ℝ}

section Matrix
variable {M : WeightPlan} {K : NF} {d e : Dim M} {A : IMat d e}

lemma IMat.Small.thenDig (hA : A.Small K s) (hx : 0 ≤ x) :
    (A.thenDig x).Small K (s + DI.wt x) :=
  hA.mul (IMat.small_digits hx)

lemma IMat.Full.thenDig (hA : A.Full) (x : DI) :
    (A.thenDig x).Full :=
  hA.mul (IMat.full_digits x)

lemma Row.image_thenDig (S : Row d) (A : IMat d e) (x : DI) :
    ∀ᶠ i in limFilter, S.image (A.thenDig x) i = S.image A i := by
  rw [IMat.thenDig, Row.image_mul]
  exact Row.image_scalar _ (combined_ne x)

end Matrix

lemma Pull.gap_le_of_map_le {L L' : Type*} [RankLat L] [RankLat L'] (p : Pull L L')
    {a b} (h : p.map a ≤ p.map b) :
    gap a b ≤ len p.ker := by
  rw [p.map_le_iff, p.comap_map] at h
  apply (gap_mono_left h b).trans
  rw [sup_comm, gap_sup']
  exact gap_le_len ..

lemma Pull.dist_le_of_map_eq {L L' : Type*} [RankLat L] [RankLat L'] (p : Pull L L')
    {a b} (h : p.map a = p.map b) :
    dist a b ≤ 2 * len p.ker := by
  rw [dist_eq_d1, d1_eq, two_mul]
  exact add_le_add (p.gap_le_of_map_le h.le) (p.gap_le_of_map_le h.ge)

variable (T : First) {d e : Dim T.M} {A : IMat d e}

/-- Comparing base to expanded matrix image when the base shift has excess s. -/
lemma expand_gap [Act T] [Drawing T]
    (hs : 0 ≤ s) (hu : s ≤ u) (hA : A.Small T.K (w-u+s))
    {w'} (z : T.L d w') :
    dist ((T.mat A w u).map ((T.drop d w' w).map z)) ((T.mat A w' u).map z) ≤
      2 * (T.factor e * s) := by
  have hr := sub_nonneg.mpr hu
  have hur := sub_le_self u hs
  have hk := T.len_ker_drop e hr hur
  rw [sub_sub_cancel] at hk
  rw [← hk]
  apply Pull.dist_le_of_map_eq
  rw [T.mat_drop hA.toIntegral hr hur, T.mat_drop hA.toIntegral hr hur,
    T.drop_mat (hA.mono (by linarith)) hr]

lemma thenDig_dcut_gap [Valid T] (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 ≤ s) (hu : s ≤ u) (hw : u + DI.wt x = w)
    (hA : A.Small T.K s) :
    gap ((T.mat (A.thenDig x) w u).map (T.dcut d (x+y) w)) (T.dcut e y u) ≤
      T.factor e * s := by
  have hu0 := hs.trans hu
  let r := u-s
  have hr : 0 ≤ r := sub_nonneg.mpr hu
  have hur : r ≤ u := sub_le_self u hs
  have hs' : u-r = s := sub_sub_cancel ..
  have hAr : A.Small T.K (u-r) := hs'.symm ▸ hA
  have him : (T.mat (A.thenDig x) w u).map (T.dcut d (x+y) w) ≤
      (T.drop e u r).comap (T.dcut e y r) := by
    rw [← Pull.map_le_iff, T.mat_drop (hA.thenDig hx).toIntegral hr hur]
    rw [IMat.thenDig, ← IMat.digits_comm, ← T.mat_comp (IMat.small_digits hx).toIntegral hAr hr,
      ← dig, T.map_dcut d hx hy hu0 hw]
    exact T.mat_dcut_le hAr hur hy
  have hdrop : T.dcut e y u ≤ (T.drop e u r).comap (T.dcut e y r) :=
    (Pull.map_le_iff _).mp (T.mat_dcut_le (IMat.small_one.mono (sub_nonneg.mpr hur)) hur hy)
  apply (gap_mono_left him _).trans
  rw [gap_of_ge hdrop, (T.epi_drop e hr hur).len_comap, T.len_ker_drop e hr hur, hs',
    T.len_dcut e hy hr, T.len_dcut e hy hu0]
  exact sub_le_iff_le_add.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl hur) (T.factor_nonneg e)))

end OAI.NumberTheory.BSD.RADCOM.First
