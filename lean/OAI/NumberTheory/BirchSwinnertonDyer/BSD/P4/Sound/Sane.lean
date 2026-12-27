module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Obj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric

/-!
# Rank-continuous maps between realized depth sequences

Small leakage from fixed suffix to very low prefix,
or from very high suffix to fixed prefix. Such maps are
determined by matrix coefficients, and stable under composition.
-/

public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite BSD.Depth BSD.SharedCat
namespace BSD.P4.Sound

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [LengthInf C]

open Filter Topology
open scoped ERankMetric ENNReal

variable {X Y Z : DSeq C}
variable {f g : tape X ⟶ tape Y}

@[expose] def leak (f : tape X ⟶ tape Y) (k l : ℤ) : ℝ≥0∞ :=
  erk (above X k ≫ f ≫ below Y l)

structure Sane (f : tape X ⟶ tape Y) : Prop where
  low (k : ℤ) (ε : ℝ≥0∞) : 0 < ε → ∃ l, leak f k l ≤ ε
  high (l : ℤ) (ε : ℝ≥0∞) : 0 < ε → ∃ k, leak f k l ≤ ε

lemma leak_comp (f : tape X ⟶ tape Y) (g : tape Y ⟶ tape Z) (k m l : ℤ) :
    leak (f ≫ g) k l ≤ leak f k m + leak g m l := by
  conv_lhs => rw [← Category.id_comp g, ← below_above Y m]
  unfold leak
  rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_add]
  refine (erk_add_le ..).trans (add_le_add ?_ ?_)
  · simpa only [Category.assoc] using
      (erk_comp_le_left (above X k ≫ f ≫ below Y m) (g ≫ below Z l))
  · simpa only [Category.assoc] using
      (erk_comp_le_right (above X k ≫ f) (above Y m ≫ g ≫ below Z l))

lemma Sane.comp (hf : Sane f) {g : tape Y ⟶ tape Z} (hg : Sane g) :
    Sane (f ≫ g) where
  low k ε hε := by
    have ep := ENNReal.half_pos hε.ne'
    obtain ⟨m,hm⟩ := hf.low k _ ep
    obtain ⟨l,hl⟩ := hg.low m _ ep
    exact ⟨l,(leak_comp f g k m l).trans
      ((add_le_add hm hl).trans_eq (ENNReal.add_halves _))⟩
  high l ε hε := by
    have ep := ENNReal.half_pos hε.ne'
    obtain ⟨m,hm⟩ := hg.high l _ ep
    obtain ⟨k,hk⟩ := hf.high m _ ep
    exact ⟨k,(leak_comp f g k m l).trans
      ((add_le_add hk hm).trans_eq (ENNReal.add_halves _))⟩

lemma sane_of_diagonal (h : ∀ k, above X k ≫ f ≫ below Y k = 0) :
    Sane f where
  low k _ _ := ⟨k,by simp [leak,h]⟩
  high k _ _ := ⟨k,by simp [leak,h]⟩

lemma Sane.zero (X Y : DSeq C) : Sane (0 : tape X ⟶ tape Y) :=
  sane_of_diagonal (by simp)

lemma leak_add (f g : tape X ⟶ tape Y) (k l : ℤ) :
    leak (f+g) k l ≤ leak f k l + leak g k l := by
  rw [leak, Preadditive.add_comp, Preadditive.comp_add]
  exact erk_add_le ..

lemma Sane.neg (hf : Sane f) : Sane (-f) where
  low k ε e := by simpa [leak] using hf.low k ε e
  high k ε e := by simpa [leak] using hf.high k ε e

variable [AB5OfSize.{0,0} C]

lemma Sane.id (X : DSeq C) : Sane (𝟙 (tape X)) :=
  sane_of_diagonal fun _ => by rw [Category.id_comp, above_below_zero X le_rfl]

lemma leak_mono (f : tape X ⟶ tape Y) {k k' l' l : ℤ} (hk : k ≤ k') (hl : l' ≤ l) :
    leak f k' l' ≤ leak f k l := by
  have h := (erk_comp_le_right (above X k')
    ((above X k ≫ f ≫ below Y l) ≫ below Y l')).trans (erk_comp_le_left ..)
  simpa only [Category.assoc, above_above_assoc, below_below, leak,
    sup_eq_left.mpr hk, inf_eq_right.mpr hl] using h

lemma Sane.add (hf : Sane f) (hg : Sane g) : Sane (f+g) where
  low k ε hε := by
    obtain ⟨_,a⟩ := hf.low k _ (ENNReal.half_pos hε.ne')
    obtain ⟨_,b⟩ := hg.low k _ (ENNReal.half_pos hε.ne')
    exact ⟨_,(leak_add ..).trans ((add_le_add
      ((leak_mono _ le_rfl inf_le_left).trans a)
      ((leak_mono _ le_rfl inf_le_right).trans b)).trans_eq (ENNReal.add_halves _))⟩
  high l ε hε := by
    obtain ⟨_,a⟩ := hf.high l _ (ENNReal.half_pos hε.ne')
    obtain ⟨_,b⟩ := hg.high l _ (ENNReal.half_pos hε.ne')
    exact ⟨_,(leak_add ..).trans ((add_le_add
      ((leak_mono _ le_sup_left le_rfl).trans a)
      ((leak_mono _ le_sup_right le_rfl).trans b)).trans_eq (ENNReal.add_halves _))⟩

lemma Sane.sub (hf : Sane f) (hg : Sane g) : Sane (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Sane.eq_zero (hf : Sane f)
    (h : ∀ i j, inPin X i ≫ f ≫ outPin Y j = 0) : f = 0 := by
  have z (i) : inPin X i ≫ f = 0 := pin_ext Y fun _ => by simp [h]
  have cut (k m : ℤ) : (above X k ≫ below X m) ≫ f = 0 := by
    rw [above_below_eq, Preadditive.sum_comp]
    simp [z]
  apply above_ext; intro k
  apply below_ext; intro l
  rw [comp_zero, zero_comp, ← erk_eq_zero, Category.assoc]
  apply (le_of_forall_gt_imp_ge_of_dense _).antisymm bot_le
  intro ε hε
  obtain ⟨m,hm⟩ := hf.high l _ hε
  rw [← Category.id_comp f, ← below_above X m, ← Category.assoc, ← Category.assoc,
    Preadditive.comp_add, Preadditive.add_comp, cut, zero_add]
  simp only [Category.assoc]
  exact (erk_comp_le_right ..).trans hm

lemma Sane.ext (hf : Sane f) (hg : Sane g)
    (h : ∀ i j, inPin X i ≫ f ≫ outPin Y j = inPin X i ≫ g ≫ outPin Y j) : f = g :=
  sub_eq_zero.mp ((hf.sub hg).eq_zero fun i j => by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, h, sub_self])

omit [AB5OfSize.{0,0} C] in
/-- Remove far low and far high middle terms at cost of corresponding leaks. -/
lemma edist_window_comp (f : tape X ⟶ tape Y) (g : tape Y ⟶ tape Z)
    (k l a b : ℤ) :
    edist (above X k ≫ f ≫ (above Y a ≫ below Y b) ≫ g ≫ below Z l)
        (above X k ≫ f ≫ g ≫ below Z l) ≤ leak f k a + leak g b l := by
  rw [edist_comm, edist_eq_erk, ← Preadditive.comp_sub, ← Preadditive.comp_sub]
  have e (z : tape Y ⟶ tape Z) :
      z - (above Y a ≫ below Y b) ≫ z =
        below Y a ≫ z + above Y a ≫ above Y b ≫ z := by
    rw [below, below, Preadditive.comp_sub, Category.comp_id, Preadditive.sub_comp,
      Preadditive.sub_comp, Category.id_comp, Category.assoc, sub_sub_eq_add_sub]
    exact add_sub_right_comm ..
  rw [e, Preadditive.comp_add, Preadditive.comp_add]
  refine (erk_add_le ..).trans (add_le_add ?_ ?_)
  · simpa only [Category.assoc, leak] using erk_comp_le_left
      (above X k ≫ f ≫ below Y a) (g ≫ below Z l)
  · simpa only [Category.assoc, leak] using erk_comp_le_right
      (above X k ≫ f ≫ above Y a) (above Y b ≫ g ≫ below Z l)

lemma Sane.tendsto_comp (hf : Sane f) {g : tape Y ⟶ tape Z} (hg : Sane g)
    (k l : ℤ) :
    Tendsto (fun n : ℤ => above X k ≫ f ≫ (above Y (-n) ≫ below Y n) ≫ g ≫ below Z l)
      atTop (𝓝 (above X k ≫ f ≫ g ≫ below Z l)) := by
  rw [EMetric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := exists_between hε
  obtain ⟨a,ha⟩ := hf.low k _ (ENNReal.half_pos hδ.ne')
  obtain ⟨b,hb⟩ := hg.high l _ (ENNReal.half_pos hδ.ne')
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b] with n hn hm
  exact lt_of_le_of_lt ((edist_window_comp ..).trans <| (add_le_add
    ((leak_mono f le_rfl (neg_le.mp hn)).trans ha)
    ((leak_mono g hm le_rfl).trans hb)).trans_eq (ENNReal.add_halves _)) hδε

lemma Sane.tendsto_entry (hf : Sane f) {g : tape Y ⟶ tape Z} (hg : Sane g)
    (i : X.ι) (j : Z.ι) :
    Tendsto (fun n : ℤ => ∑ k ∈ window Y.toShape (-n) n,
      (inPin X i ≫ f ≫ outPin Y k) ≫ (inPin Y k ≫ g ≫ outPin Z j))
      atTop (𝓝 (inPin X i ≫ f ≫ g ≫ outPin Z j)) := by
  have h := hf.tendsto_comp hg (X.d i) (Z.d j + 1)
  have h' := ((ERankMetric.lipschitzWith_pre (inPin X i)).continuous.tendsto _).comp
    (((ERankMetric.lipschitzWith_post (outPin Z j)).continuous.tendsto _).comp h)
  simpa only [Function.comp_def, above_below_eq, Preadditive.sum_comp, Category.assoc,
      pin_above_assoc, _root_.ite_eq_left le_rfl, below_pin,
      _root_.ite_eq_right (show ¬ Z.d j + 1 ≤ Z.d j from by omega), Preadditive.comp_sum] using h'

lemma tendsto_window (S : Shape) :
    Tendsto (fun n : ℤ => window S (-n) n) atTop atTop := by
  rw [tendsto_atTop]
  intro s
  have h (i : S.ι) : ∀ᶠ n : ℤ in atTop, i ∈ window S (-n) n := by
    filter_upwards [eventually_ge_atTop (-S.d i), eventually_gt_atTop (S.d i)]
      with n hn hn'
    exact (mem_window ..).mpr ⟨neg_le.mp hn,hn'⟩
  exact (s.finite_toSet.eventually_all.mpr (fun i _ => h i)).mono (fun n h => h)

lemma Sane.entry_of_hasSum (hf : Sane f) {g : tape Y ⟶ tape Z} (hg : Sane g)
    (i : X.ι) (j : Z.ι) (x : X.obj i ⟶ Z.obj j)
    (h : HasSum (fun k => (inPin X i ≫ f ≫ outPin Y k) ≫
      (inPin Y k ≫ g ≫ outPin Z j)) x) :
    inPin X i ≫ f ≫ g ≫ outPin Z j = x :=
  tendsto_nhds_unique (hf.tendsto_entry hg i j)
    (h.comp (tendsto_window Y.toShape))

end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
