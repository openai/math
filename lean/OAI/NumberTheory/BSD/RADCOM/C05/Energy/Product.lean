module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Perturb
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Central

/-!
# Weighted-product energies

Degree calculus on weighted products. Energy and shadow optimizers
factor. Translation by central scores.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open OAI.NumberTheory.ShaFiniteness.WProd

lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

section Product
variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, RankLat (L i)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (w : ι → {r : ℝ // 0 < r})

section

variable (d : ∀ i, Deg (L i) V)

lemma wprod_charge (x : F (WProd L w)) (a : V) :
    (wprod w d).charge x a = wprod w (fun i => (d i).charge (get x i) a) := by
  ext b
  · rfl
  · simp only [deg_charge, deg_wprod, smul_add, Finset.sum_add_distrib]
    rw [pair_get, Finset.sum_smul]
    simp only [get_indic, mul_smul]

lemma wprod_charges {J : Type*} [Fintype J] (x : J → F (WProd L w)) (a : J → V) :
    (wprod w d).charges x a =
      wprod w (fun i => (d i).charges (fun j => get (x j) i) a) := by
  ext b
  · rfl
  · simp only [deg_charges, deg_wprod, smul_add, Finset.sum_add_distrib,
      pair_get, get_indic, Finset.sum_smul, Finset.smul_sum]
    simp only [mul_smul]
    congr 1
    rw [Finset.sum_comm]

lemma finReg_wprod (x : F (WProd L w)) :
    (wprod w d).FinReg x ↔ ∀ i, (d i).FinReg (get x i) :=
  simpleOn_get_iff x (fun i => {a | (d i).Reg a})

lemma finReg_wprod_join (x : ∀ i, F (L i)) :
    (wprod w d).FinReg (WProd.join x) ↔ ∀ i, (d i).FinReg (x i) := by
  rw [finReg_wprod, get_join]

lemma slab_wprod (x : F (WProd L w)) (t : ℝ) :
    (wprod w d).slab x t = ∑ i, (w i).1 • (d i).slab (get x i) t := by
  simp only [slab, deg_wprod, smul_sub, Finset.sum_sub_distrib, cut_get]
  split
  · rfl
  · simp

variable {w d} {x : F (WProd L w)}

lemma adm_wprod (hx : ∀ i, (d i).Adm (get x i)) : (wprod w d).Adm x where
  ae := by
    filter_upwards [ae_all_iff.mpr (fun i => (hx i).ae)] with t ht i
    simpa only [cut_get] using ht i
  integrable := by
    rw [funext (slab_wprod w d x)]
    exact integrable_finsetSum _ fun i _ => (hx i).integrable.smul _

lemma fd_wprod (hx : ∀ i, (d i).Adm (get x i)) :
    (wprod w d).fd x = ∑ i, (w i).1 • (d i).fd (get x i) := by
  simp_rw [fd, slab_wprod]
  rw [integral_finsetSum]
  · simp_rw [integral_smul]
  · exact fun i _ => (hx i).integrable.smul _

lemma FinReg.translate (hx : (wprod w d).FinReg x) (a : ι → ℝ) :
    (wprod w d).FinReg (WProd.translate a x) := by
  rw [finReg_wprod] at hx ⊢
  intro i
  rw [get_translate]
  exact (hx i).shift _

variable [Preorder V] (h : ∀ i, (d i).EBase)
include h

variable (w) in
lemma eBase_wprod [IsOrderedAddMonoid V] [PosSMulMono ℝ V] :
    (wprod w d).EBase :=
  ⟨law_wprod w (fun i => (h i).toLaw), fun i => (h i).top⟩

lemma FinReg.adm_get (hx : (wprod w d).FinReg x) (i) :
    (d i).Adm (get x i) :=
  ((finReg_wprod ..).mp hx i).adm_of_bot (h i).deg_bot

lemma FinReg.fd_wprod (hx : (wprod w d).FinReg x) :
    (wprod w d).fd x = ∑ i, (w i).1 • (d i).fd (get x i) :=
  Deg.fd_wprod (hx.adm_get h)

variable (w)
lemma finReg_central (a : ι → ℝ) : (wprod w d).FinReg (central a) := by
  rw [finReg_wprod]
  simp only [get_central]
  exact fun i => (h i).finReg_anchor _

variable {w}
omit [NormedSpace ℝ V] in
lemma adm_get_translate (hx : ∀ i, (d i).Adm (get x i)) (a : ι → ℝ) (i) :
    (d i).Adm (get (translate a x) i) := by
  rw [get_translate]
  exact (hx i).shift_of_bot (h i).deg_bot _

lemma adm_translate (hx : ∀ i, (d i).Adm (get x i)) (a : ι → ℝ) :
    (wprod w d).Adm (translate a x) :=
  adm_wprod (adm_get_translate h hx a)

variable [CompleteSpace V]

variable (w) in
lemma fd_central (a : ι → ℝ) :
    (wprod w d).fd (central a) = ∑ i, (w i).1 • (a i • (d i).deg ⊤) := by
  rw [(finReg_central w h a).fd_wprod h]
  exact Finset.sum_congr rfl fun i _ => by rw [get_central, (h i).fd_anchor]

lemma fd_translate (hx : ∀ i, (d i).Adm (get x i)) (a : ι → ℝ) :
    (wprod w d).fd (translate a x) =
      (wprod w d).fd x + (wprod w d).fd (central a) := by
  rw [fd_wprod (adm_get_translate h hx a), fd_wprod hx, fd_central w h,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [get_translate, (hx i).fd_shift_of_bot (h i).deg_bot, smul_add]

lemma FinReg.fd_translate (hx : (wprod w d).FinReg x) (a : ι → ℝ) :
    (wprod w d).fd (WProd.translate a x) =
      (wprod w d).fd x + (wprod w d).fd (central a) :=
  Deg.fd_translate h (hx.adm_get h) a

end

section Scalar

variable {d : ∀ i, Deg (L i) ℝ}

variable {w} in
lemma obj_wprod {x : F (WProd L w)} (hx : ∀ i, (d i).Adm (get x i)) :
    (wprod w d).obj x = ∑ i, (w i).1 * (d i).obj (get x i) := by
  rw [obj, fd_wprod hx, size_sq_get, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, obj]; ring

variable {w} in
lemma FinReg.obj_wprod {x : F (WProd L w)} (hx : (wprod w d).FinReg x)
    (h : ∀ i, (d i).EBase) :
    (wprod w d).obj x = ∑ i, (w i).1 * (d i).obj (get x i) :=
  Deg.obj_wprod (hx.adm_get h)

section
variable (h : ∀ i, (d i).EFin)
include h

private lemma obj_wprod_le (x : F (WProd L w)) (hx : (wprod w d).FinReg x) :
    (wprod w d).obj x ≤ ∑ i, (w i).1 * (d i).s := by
  rw [hx.obj_wprod fun i => (h i).toEBase]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((h i).obj_le_fin ((finReg_wprod ..).mp hx i)) (w i).2.le

lemma eFin_wprod : (wprod w d).EFin :=
  ⟨eBase_wprod w (fun i => (h i).toEBase),
    small_of_le (energy_le_coe_iff.mpr (obj_wprod_le w h))⟩

private lemma opt_wprod_aux :
    (wprod w d).s = ∑ i, (w i).1 * (d i).s ∧
    (wprod w d).opt = WProd.join fun i => (d i).opt := by
  have g := eFin_wprod w h
  choose x hx ht using fun i => (h i).exists_seq
  let y : ℕ → F (WProd L w) := fun n => WProd.join fun i => x i n
  have hy n : (wprod w d).FinReg (y n) := (finReg_wprod_join ..).mpr fun i => hx i n
  have ho : Tendsto (fun n => (wprod w d).obj (y n)) atTop
      (𝓝 (∑ i, (w i).1 * (d i).s)) := by
    simp_rw [(hy _).obj_wprod fun i => (h i).toEBase, y, get_join]
    exact tendsto_finsetSum _ fun i _ => (ht i).const_mul _
  have hs := le_antisymm (g.s_le_iff.mpr (obj_wprod_le w h))
    (le_of_tendsto' ho fun n => g.obj_le_fin (hy n))
  rw [← hs] at ho
  refine ⟨hs, tendsto_nhds_unique
    (g.tendsto_opt (.of_forall fun n => g.adm (hy n)) ho)
    (continuous_join.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i =>
      (h i).tendsto_opt (.of_forall fun n => (h i).adm (hx i n)) (ht i)))⟩

lemma s_wprod : (wprod w d).s = ∑ i, (w i).1 * (d i).s :=
  (opt_wprod_aux w h).1

lemma opt_wprod : (wprod w d).opt = WProd.join fun i => (d i).opt :=
  (opt_wprod_aux w h).2

lemma get_opt_wprod (i) : get (wprod w d).opt i = (d i).opt := by
  rw [opt_wprod w h, get_join]

end

section
variable (h : ∀ i, (d i).EBase)
include h

variable {w} in
lemma eFin_of_wprod (g : (wprod w d).Small) (i) : (d i).EFin := by
  classical
  have k : (wprod w d).EFin := ⟨eBase_wprod w h, g⟩
  refine ⟨h i, small_of_le (r := (wprod w d).s / (w i).1) (energy_le_coe_iff.mpr ?_)⟩
  intro x hx
  have hr : (wprod w d).FinReg (WProd.join (Pi.single i x)) := by
    rw [finReg_wprod_join]
    intro j
    obtain rfl | hji := eq_or_ne j i
    · simpa using hx
    · rw [Pi.single_eq_of_ne hji]
      exact (h j).finReg_zero
  rw [le_div_iff₀' (w i).2]
  apply le_trans _ (k.obj_le_fin hr)
  rw [hr.obj_wprod h, get_join, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, (h j).obj_zero, mul_zero]
  · simp

lemma small_wprod_iff : (wprod w d).Small ↔ ∀ i, (d i).Small :=
  ⟨fun g i => (eFin_of_wprod h g i).small,
   fun g => (eFin_wprod w fun i => ⟨h i, g i⟩).small⟩

lemma energy_wprod :
    (wprod w d).energy = ∑ i, ((w i).1 : EReal) * (d i).energy := by
  by_cases g : (wprod w d).Small
  · have k := eFin_of_wprod h g
    rw [← (eFin_wprod w k).coe_s, s_wprod w k, ereal_coe_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, (k i).coe_s]
  rw [show (wprod w d).energy = ⊤ from not_ne_iff.mp g]
  rw [small_wprod_iff w h, not_forall] at g
  obtain ⟨i, hi⟩ := g
  have hi : (d i).energy = ⊤ := not_ne_iff.mp hi
  refine (top_unique ?_).symm
  apply le_trans _ (Finset.single_le_sum
    (fun j _ => mul_nonneg (EReal.coe_nonneg.mpr (w j).2.le) (h j).energy_nonneg)
    (Finset.mem_univ i))
  rw [hi, EReal.coe_mul_top_of_pos (w i).2]
end

section Central

variable (d) in
lemma charge_central (a : ι → ℝ) :
    (wprod w d).charge (central a) 1 = wprod w (fun i => (d i).shift (a i)) := by
  simp only [wprod_charge, get_central, shift_eq_charge]

lemma s_charge_central (h : ∀ i, (d i).EFin) (a : ι → ℝ) :
    ((wprod w d).charge (central a) 1).s = (wprod w d).s + (wprod w d).fd (central a) +
      size (central a : F (WProd L w)) ^ 2 / 2 := by
  rw [charge_central, s_wprod w fun i => (h i).shift _, s_wprod w h,
    fd_central w fun i => (h i).toEBase, size_central_sq, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(h i).s_shift, smul_eq_mul, smul_eq_mul]; ring

lemma opt_charge_central (h : ∀ i, (d i).EFin) (a : ι → ℝ) :
    ((wprod w d).charge (central a) 1).opt = translate a (wprod w d).opt := by
  rw [charge_central]
  refine get_ext fun i => ?_
  rw [get_opt_wprod w fun i => (h i).shift _, (h i).opt_shift, get_translate, get_opt_wprod w h]

lemma pair_opt_central (h : ∀ i, (d i).EFin) (a : ι → ℝ) :
    pair (wprod w d).opt (central a) = (wprod w d).fd (central a) := by
  rw [pair_central, fd_central w fun i => (h i).toEBase]
  exact Finset.sum_congr rfl fun i _ => by rw [get_opt_wprod w h, (h i).len_opt]; rfl

lemma energy_charge_central (h : ∀ i, (d i).EBase) (a : ι → ℝ) :
    ((wprod w d).charge (central a) 1).energy = (wprod w d).energy +
      (((wprod w d).fd (central a) + size (central a : F (WProd L w)) ^ 2 / 2 : ℝ) : EReal) := by
  by_cases g : (wprod w d).Small
  · have k := eFin_of_wprod h g
    rw [← ((eFin_wprod w k).charge _ zero_le_one).coe_s, ← (eFin_wprod w k).coe_s,
      s_charge_central w k, add_assoc, EReal.coe_add]
  · have gg : ¬ ((wprod w d).charge (central a) 1).Small :=
      mt ((eBase_wprod w h).small_charge_iff _ zero_le_one).mp g
    rw [not_ne_iff.mp g, not_ne_iff.mp gg, EReal.top_add_coe]

end Central
end Scalar
end Product

section Grade

variable {L : Type*} [RankLat L] {c : FChain L}

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Preorder V] [IsOrderedAddMonoid V] {d : Deg L V} (h : d.EBase)
include h

omit [NormedSpace ℝ V] in
lemma EBase.eBase_interval {a b : L} [Fact (a ≤ b)] (ha : d.Reg a) (hb : d.Reg b) :
    (d.interval a b).EBase :=
  ⟨h.interval ha, hb⟩

variable (hc : d.ChainReg c)
include hc

omit [NormedSpace ℝ V] in
lemma EBase.eBase_layerD (i) : (d.layerD c i).EBase :=
  h.eBase_interval (hc.lo i) (hc.hi i)

lemma EBase.eBase_grade [PosSMulMono ℝ V] : (d.grade c).EBase :=
  eBase_wprod _ (h.eBase_layerD hc)

lemma EBase.finReg_center (a : c.ι → ℝ) : (d.grade c).FinReg (c.center a) :=
  finReg_central _ (h.eBase_layerD hc) a

lemma EBase.fd_center [CompleteSpace V] (a : c.ι → ℝ) :
    (d.grade c).fd (c.center a) = ∑ i, a i • (d.deg (c.hi i) - d.deg (c.lo i)) := by
  simpa only [one_smul] using! fd_central (fun _ => ⟨1, one_pos⟩) (h.eBase_layerD hc) a

lemma EBase.fd_center_means [CompleteSpace V] (a : c.ι → ℝ) :
    (d.grade c).fd (c.center a) = ∑ i, c.mass i • (a i • d.means c i) := by
  rw [h.fd_center hc a]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm (c.mass i), mass_smul_means]

end

variable {d : Deg L ℝ}

namespace EBase
variable (h : d.EBase) (hc : d.ChainReg c)
include h hc

lemma energy_grade :
    (d.grade c).energy = ∑ i, (d.layerD c i).energy := by
  simpa only [EReal.coe_one, one_mul] using!
    energy_wprod (fun _ => ⟨1, one_pos⟩) (h.eBase_layerD hc)

lemma small_grade_iff : (d.grade c).Small ↔ ∀ i, (d.layerD c i).Small :=
  small_wprod_iff _ (h.eBase_layerD hc)

variable (g : (d.grade c).Small)
include g

lemma eFin_layerD (i) : (d.layerD c i).EFin :=
  eFin_of_wprod (h.eBase_layerD hc) g i

lemma s_grade :
    (d.grade c).s = ∑ i, (d.layerD c i).s := by
  simpa only [one_mul] using! s_wprod (fun _ => ⟨1, one_pos⟩) (h.eFin_layerD hc g)

lemma opt_grade :
    (d.grade c).opt = WProd.join fun i => (d.layerD c i).opt :=
  opt_wprod _ (h.eFin_layerD hc g)

lemma pair_opt_center (a : c.ι → ℝ) :
    pair (d.grade c).opt (c.center a) = (d.grade c).fd (c.center a) :=
  pair_opt_central _ (h.eFin_layerD hc g) a

end EBase
end Grade

end OAI.NumberTheory.BSD.RADCOM.Deg
