module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Reading
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Global
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-!
# Generic literal matrix realization: derived rules

Applies to primitive and global readings with their respective admissibility
conditions. Use dot notation with a Reading, Prim, or Lit.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Reading
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR
open Mold Filter Topology

variable {W : Coh} {ob : Mold → Prop} {adm : {X Y : Mold} → X.Mat Y → Prop}
variable (R : W.Reading ob @adm)
variable {X Y Z T : Mold}

attribute [wt] obj_one obj_add obj_mul map_src map_tgt neutral
attribute [local chase_on map] map_on

@[wt] lemma bundle (x : ob X) : W.Bundle (R.obj X) := (R.neutral x).bundle

variable {A A' : X.Mat Y}

lemma len_eq_rate {t : ℝ} (a : adm A) (h : Tendsto A.rate divFilter (𝓝 t)) :
    len (R.map A) = t :=
  tendsto_nhds_unique (R.rank a) (h.mono_left R.ultra_le)

lemma len_eq_len {B : Z.Mat T} (a : adm A) (b : adm B) (h : X.grade = Z.grade)
    (e : ∀ᶠ D in divFilter, (A D).rank = (B D).rank) :
    len (R.map A) = len (R.map B) := by
  refine tendsto_nhds_unique ((R.rank a).congr' ?_) (R.rank b)
  filter_upwards [e.filter_mono R.ultra_le] with D he
  simp only [Mat.rate, he, h]

lemma map_eq_zero (a : adm A) (h : Tendsto A.rate divFilter (𝓝 0)) :
    R.map A = (W.η.ob (R.obj X)).zero (W.η.ob (R.obj Y)) := by
  simpa only [map_src, map_tgt] using Arr.len_eq_zero.mp (R.len_eq_rate a h)

lemma map_eq_zero_of_same (a : adm A) (e : A ≈ₘ 0) :
    R.map A = (W.η.ob (R.obj X)).zero (W.η.ob (R.obj Y)) := by
  apply R.map_eq_zero a
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [e] with D h
  simp [Mat.rate, h]

variable [Domains ob @adm]

lemma rate_obj (x : ob X) :
    Tendsto X.id.rate R.ultra (𝓝 (W.r (R.obj X))) := by
  simpa only [R.map_id x, Ob.len_id, W.rk_eta] using R.rank (Domains.id x)

lemma r_obj {t : ℝ} (x : ob X) (h : Tendsto X.id.rate divFilter (𝓝 t)) :
    W.r (R.obj X) = t :=
  tendsto_nhds_unique (R.rate_obj x) (h.mono_left R.ultra_le)

lemma map_zero (x : ob X) (y : ob Y) (hd : X.grade = Y.grade) :
    R.map (0 : X.Mat Y) = (W.η.ob (R.obj X)).zero (W.η.ob (R.obj Y)) :=
  R.map_eq_zero_of_same (Domains.zero x y hd) (.refl _)

lemma map_neg (a : adm A) : R.map (-A) = -(R.map A) := by
  have e := R.map_add a (Domains.neg a)
  rw [add_neg_cancel, R.map_zero (Domains.src a) (Domains.tgt a) (Domains.grade a)] at e
  chase

lemma map_sub (a : adm A) (a' : adm A') :
    R.map (A - A') = R.map A - R.map A' := by
  rw [sub_eq_add_neg, R.map_add a (Domains.neg a'), R.map_neg a']
  rfl

lemma map_congr_rate (a : adm A) (a' : adm A')
    (h : Tendsto (A - A').rate divFilter (𝓝 0)) :
    R.map A = R.map A' := by
  have e := R.map_eq_zero (Domains.sub a a') h
  rw [R.map_sub a a'] at e
  chase

lemma map_congr (a : adm A) (e : A ≈ₘ A') : R.map A = R.map A' := by
  apply R.map_congr_rate a (Domains.congr a e)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [e] with D h
  simp [Mat.rate, h]

/-! ## Biproducts -/

section
variable [W.Strict]

lemma map_pair {B : X.Mat Z} (a : adm A) (b : adm B) :
    R.map (A.pair B) = (R.map A).pair (R.map B) := by
  have y := Domains.tgt a
  have z := Domains.tgt b
  have d : Y.grade = Z.grade := (Domains.grade a).symm.trans (Domains.grade b)
  have c := Domains.pair a b
  have l := (R.map_comp (Domains.fst y z d) c).symm
  have r := (R.map_comp (Domains.snd y z d) c).symm
  rwₒ [R.map_fst y z d, Mold.fst_comp_pair,
    R.map_comp (Domains.id y) a, R.map_id y, id_comp] at l
  rwₒ [R.map_snd y z d, Mold.snd_comp_pair,
    R.map_comp (Domains.id z) b, R.map_id z, id_comp] at r
  have on' := R.map_on (A.pair B)
  rw [R.obj_add, W.η.ob_plusT] at on'
  chase

lemma map_inl (x : ob X) (y : ob Y) (hd : X.grade = Y.grade) :
    R.map (X.inl Y) = (W.η.ob (R.obj X)).inl (W.η.ob (R.obj Y)) := by
  rw [Mold.inl, R.map_pair (Domains.id x) (Domains.zero x y hd),
      R.map_id x, R.map_zero x y hd]
  chase

lemma map_inr (x : ob X) (y : ob Y) (hd : X.grade = Y.grade) :
    R.map (X.inr Y) = (W.η.ob (R.obj X)).inr (W.η.ob (R.obj Y)) := by
  rw [Mold.inr, R.map_pair (Domains.zero y x hd.symm) (Domains.id y),
      R.map_id y, R.map_zero y x hd.symm]
  chase

lemma map_copair {B : Z.Mat Y} (a : adm A) (b : adm B) :
    R.map (A.copair B) = (R.map A).copair (R.map B) := by
  have x := Domains.src a
  have z := Domains.src b
  have d : X.grade = Z.grade := (Domains.grade a).trans (Domains.grade b).symm
  have c := Domains.copair a b
  have l := (R.map_comp c (Domains.inl x z d)).symm
  have r := (R.map_comp c (Domains.inr x z d)).symm
  rwₒ [R.map_inl x z d, Mold.copair_comp_inl,
    R.map_comp a (Domains.id x), R.map_id x, comp_id] at l
  rwₒ [R.map_inr x z d, Mold.copair_comp_inr,
    R.map_comp b (Domains.id z), R.map_id z, comp_id] at r
  have on' := R.map_on (A.copair B)
  rw [R.obj_add, W.η.ob_plusT] at on'
  chase

lemma map_both {B : Z.Mat T} (a : adm A) (b : adm B) (hd : X.grade = Z.grade) :
    R.map (A.both B) = R.map A ⊞ R.map B := by
  have zy : adm (0 : Z.Mat Y) :=
    Domains.zero (Domains.src b) (Domains.tgt a) (hd.symm.trans (Domains.grade a))
  have xt : adm (0 : X.Mat T) :=
    Domains.zero (Domains.src a) (Domains.tgt b) (hd.trans (Domains.grade b))
  rw [Mat.both_pair, R.map_pair (Domains.copair a zy) (Domains.copair xt b),
      R.map_copair a zy, R.map_copair xt b,
      R.map_eq_zero_of_same zy (.refl _), R.map_eq_zero_of_same xt (.refl _)]
  chase

end

/-! ## Squares and permutations -/

lemma square {B : Z.Mat T} {L : X.Mat Z} {R' : Y.Mat T}
    (r : adm R') (a : adm A) (b : adm B) (l : adm L)
    (e : R' ⊚ₘ A ≈ₘ B ⊚ₘ L) :
    R.map R' ⊚ R.map A = R.map B ⊚ R.map L := by
  rw [← R.map_comp r a, ← R.map_comp b l]
  exact R.map_congr (Domains.comp r a) e

lemma map_move_natural {B : Z.Mat T}
    (n : Move X Z) (m : Move Y T) (a : adm A) (b : adm B)
    (e : ∀ D i j, B D (m.ix D i) (n.ix D j) = A D i j) :
    R.map m.mat ⊚ R.map A = R.map B ⊚ R.map n.mat :=
  R.square (Domains.move _ (Domains.tgt a) (Domains.tgt b)) a b
    (Domains.move _ (Domains.src a) (Domains.src b))
    (m.natural n (Domains.good a) (Domains.good b) e)

lemma comp_eq_id {B : Y.Mat X} (b : adm B) (a : adm A) (e : B ⊚ₘ A ≈ₘ X.id) :
    R.map B ⊚ R.map A = (W.η.ob (R.obj X)).id := by
  rw [← R.map_comp b a, R.map_congr (Domains.comp b a) e, R.map_id (Domains.src a)]

lemma move_symm_map (m : Move X Y) (x : ob X) (y : ob Y) :
    R.map m.symm.mat ⊚ R.map m.mat = (W.η.ob (R.obj X)).id :=
  R.comp_eq_id (Domains.move _ y x) (Domains.move _ x y)
    (m.symm_mat (Domains.good_ob @adm x) (Domains.good_ob @adm y))

lemma move_map_symm (m : Move X Y) (x : ob X) (y : ob Y) :
    R.map m.mat ⊚ R.map m.symm.mat = (W.η.ob (R.obj Y)).id :=
  R.comp_eq_id (Domains.move _ x y) (Domains.move _ y x)
    (m.mat_symm (Domains.good_ob @adm x) (Domains.good_ob @adm y))

lemma iso_map_move (m : Move X Y) (x : ob X) (y : ob Y) :
    (R.map m.mat).Iso := by
  chase [R.move_symm_map m x y, R.move_map_symm m x y]

/-! ## Scalars -/

variable [W.Strict] [Shapes ob] {x y : ℕ → KB}

omit [Domains ob @adm] [Shapes ob] in
lemma map_num_on (x : ℕ → KB) :
    R.map (num x) :ₒ 1 ⟶ 1 := by
  simpa only [R.obj_one, W.η.ob_one] using R.map_on (num x)

lemma map_smul (h : adm (num x)) (a : adm A) :
    R.map (x • A) = R.map (num x) * R.map A := by
  have e := R.square (Domains.lunit (Domains.tgt a)) (Domains.ten h a)
    (Domains.smul h a) (Domains.lunit (Domains.src a)) (lunit_comp_num (Domains.good a) x)
  rwₒ [R.map_lunit (Domains.tgt a), R.map_lunit (Domains.src a),
       id_comp, comp_id, R.map_ten h a] at e
  exact e.symm

lemma map_smul' (h : adm (num x)) (a : adm A) :
    R.map (x • A) = R.map A * R.map (num x) := by
  have e := R.square (Domains.runit (Domains.tgt a)) (Domains.ten a h)
    (Domains.smul h a) (Domains.runit (Domains.src a)) (runit_comp_num (Domains.good a) x)
  rwₒ [R.map_runit (Domains.tgt a), R.map_runit (Domains.src a),
       id_comp, comp_id, R.map_ten a h] at e
  exact e.symm

lemma map_num_zero :
    R.map (num 0) = (1 : W.G.Ob).zero 1 := by
  rw [Mold.num_zero, R.map_zero Shapes.one Shapes.one rfl,
      R.obj_one, W.η.ob_one]

omit [Domains ob @adm] in
lemma map_num_one :
    R.map (num 1) = (1 : W.G.Ob).id := by
  rw [Mold.num_one, R.map_id Shapes.one, R.obj_one, W.η.ob_one]

omit [W.Strict] [Domains ob @adm] [Shapes ob] in
lemma map_num_add (h : adm (num x)) (k : adm (num y)) :
    R.map (num (x+y)) = R.map (num x) + R.map (num y) :=
  R.map_add h k

omit [W.Strict] [Domains ob @adm] [Shapes ob] in
lemma map_num_mul (h : adm (num x)) (k : adm (num y)) :
    R.map (num (x*y)) = R.map (num x) ⊚ R.map (num y) := by
  rw [Mold.num_mul, R.map_comp h k]

end OAI.NumberTheory.BSD.RADCOM.Coh.Reading
