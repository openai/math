module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Wedge.Landing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Fold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Mean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Basic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open Vol ArcCat

variable {S : Probe} [S.Saturated]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Potential Det MeasureTheory Real
open Jensen hiding absSum
open Scalar Wedge
open scoped ENNReal Topology

namespace Settle

public lemma curve {I : Type*} {X : I → ArcCat ⊤ S}
    {p : ∀ i, X i ⟶ X i} (col : ∀ i, NColumn (p i - 𝟙 _)) :
    Curve (X := fun i => (X i).base) (fun i z => (atPt z).map (p i)) := by
  refine ⟨fun i z => ?_, fun i => JImpl.Local.global (col i), fun i a => ?_⟩
  · have := (col i).nuclear_eval z (Set.mem_univ _)
    simpa [Det.Pivot] using! this
  have nc : NColumn ((p i - (ArcCat.const ⊤).map ((atPt a).map (p i - 𝟙 _))) - 𝟙 _) := by
    rw [sub_right_comm]
    exact (col i).sub (.const ((col i).nuclear_eval ..))
  have := JImpl.Local.global nc
  convert this using 1
  funext z
  rw [Functor.map_sub, (atPt a).map_sub, (atPt a).map_id]
  rfl

variable {F : plane S}

private lemma curvature (h : Good (u F)) (hex : ∃ z, total (u F) z < ∞) :
    HasCurvature (Φ F) (μ F) := by
  have piece (P : ℤ → Prop) := (h.restrict P).curvature
    (hex.imp fun _ hz => (total_restrict_le P _).trans_lt hz)
  have e : μ F = Mass.ofMeasure (μ F).pos - Mass.ofMeasure (μ F).neg := by ext <;> simp
  rw [e]
  apply ((piece Odd).sub (piece Even)).congr
  refine aeOn_univ.mpr ?_
  filter_upwards [h.ae hex] with z hz
  exact (mix_eq_sub (Scalar.summable hz)).symm

private lemma regularity (col : ∀ j, NColumn (diff F .p j)) (g : Good (u F))
    (hex : ∃ z, total (u F) z < ∞) : Regularity F := by
  refine ⟨⟨col, g.sub, fun i => hex.imp (fun _ hz => (finite_each hz i).2),
    fun K hK => ?_⟩, ⟨_,g.subharmonic, hex.imp (fun _ => extended_ne_bot.mpr), ?_⟩,
    curvature g hex⟩
  · rw [← Measure.sum_apply _ hK.measurableSet]
    exact g.finite_mass hex hK
  · intro z hz
    have hw := extended_ne_bot.mp hz
    exact ⟨hw,(summable_mix (Scalar.summable hw)).hasSum⟩

public lemma of_area (col : ∀ j, NColumn (diff F .p j))
    (hi : ∀ K, IsCompact K → (∫⁻ z in K, absSum F z) < ∞) :
    Regularity F := by
  obtain ⟨g,hex⟩ := Good.of_area (curve (p := F.blocks.p) col).sub hi
  exact regularity col g hex

public theorem bounds (hyp : Hyp F) : Bounds F := by
  let f : ∀ j, ℂ → ((F.R j).base ⟶ (F.R j).base) :=
    fun j z => (atPt z).map (F.blocks.p j)
  have col (j) := hyp.toRecurrent.nCol .p j
  have hf : Curve f := curve (p := F.blocks.p) col
  have cost (z : ℂ) (t : ℝ) :
      (∑' i, ocost (f i z - 𝟙 _) (-t)) = totalCost F z t := by
    refine tsum_congr fun i => ?_
    change _ = ocost ((atPt z).map (F.blocks.p i - 𝟙 _)) _
    rw [Functor.map_sub, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨c,hc,p,hp⟩ := hyp.decay
  obtain ⟨α,hα,h,s⟩ := sector_wide hc
  let K := smooth p 0
  let L := 7 * K
  have decay (H : ℝ) (hH : 1 ≤ H) :=
    h.area (x := 0) hf hH hα le_rfl (L := L) (by unfold L K; positivity) (by
      intro z hz ht
      rw [zero_add, mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      refine weight_le fun t hl => ?_
      rw [cost]
      refine (hp z (s z ht) t hl).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 < ‖z‖ := (mul_pos h.cp (by linarith)).trans_le hz
      rw [rpow_neg this.le, rpow_ofNat, mul_comm _ (exp _), ← mul_assoc, ← div_eq_mul_inv]
      have hk : 0 ≤ K := by unfold K; positivity
      gcongr
      · simpa using smooth_spec p le_rfl hl
      · linarith)
  have hex : ∃ z, V f z < ∞ := by
    obtain ⟨z,_,hz⟩ := hf.landing 0 h.pos zero_lt_one
    exact ⟨z,(hz.trans (decay 1 le_rfl).2).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨q,hq⟩ := hf.pos_growth (weight_growth (by simp_rw [cost]; exact hyp.growth))
  refine ⟨regularity col (good_of_growth hf.sub hq) hex,
    integral_growth hf.sub hq hex, h.areaC 2 * L, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  simpa only [zero_add, show 1/2 * H = H/2 by ring] using! (decay H hH).1

open Ban

section

variable {k : Type} [RCLike k]

private lemma inv_cost {A : Ban k S} {f : A ⟶ A} [IsIso f] (hf : Det.Pivot f) :
    ocost (inv f - 𝟙 _) 0 ≤ (D f).abs + 40 * omegaCost (f - 𝟙 _) 0 := by
  rw [← ENNReal.ofReal_toReal (hf.inv.nuclear.ocost_ne_top _)]
  refine (ENNReal.ofReal_le_ofReal ((le_neg_add_iff_add_le).mpr
    (abs_le.mp (abs_D_add_omega hf)).2)).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add (ofReal_neg_le_abs _) ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_toReal (hf.nuclear.omegaCost_ne_top _)]

variable {I : Type} [Countable I] {X : I → Ban k S} {f : ∀ i, X i ⟶ X i}

private lemma diagonal (hc : ∑' i, ocost (f i - 𝟙 _) 0 < ∞) :
    ∃ F : bpi X ⟶ bpi X, ∀ i, F ≫ bπ X i = bπ X i ≫ f i :=
  ⟨𝟙 _ + bmapPi _ ((canMapPi_iff _).mpr ⟨_,hc.ne⟩), fun i => by simp⟩

public lemma diag_iso (hp : ∀ i, Det.Pivot (f i)) (hw : ∑' i, omegaCost (f i - 𝟙 _) 0 < ∞)
    (hv : ∑' i, (D (f i)).abs < ∞) :
    ∃ F : bpi X ⟶ bpi X, (∀ i, F ≫ bπ X i = bπ X i ≫ f i) ∧ IsIso F := by
  have hi (i) : IsIso (f i) := by
    rw [← D_ne_bot_iff]
    intro e
    have := ENNReal.lt_top_of_tsum_ne_top hv.ne i
    simp [e] at this
  obtain ⟨F,hF⟩ := diagonal (f := f) ((ENNReal.tsum_le_tsum
    (fun i => by simpa using ocost_le_omegaCost (f i - 𝟙 _) 0)).trans_lt hw)
  obtain ⟨G,hG⟩ := diagonal (f := fun i => inv (f i)) (by
    refine (ENNReal.tsum_le_tsum (fun i => inv_cost (hp i))).trans_lt ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.add_lt_top.mpr ⟨hv, ENNReal.mul_lt_top (by simp) hw⟩)
  refine ⟨F,hF,⟨G,bpi_ext fun i => ?_, bpi_ext fun i => ?_⟩⟩
  · rw [Category.assoc, hG, ← Category.assoc, hF]; simp
  · rw [Category.assoc, hF, ← Category.assoc, hG]; simp

end

end Settle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV
