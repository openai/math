module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Fine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Disjoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space.RankLattice


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Vol.Ban Probe
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S}

open Space

private lemma neutral (hX : X.Finite) (F T : X ⟶ X)
    (ft : F ≫ T = 𝟙 _) (tf : T ≫ F = 𝟙 _) (hf : ocost F 0 = 0)
    (D : X.Space) (fp : D.push F ≤ D) (tp : D.push T ≤ D)
    (eq : rate T ≤ rate (quotMap T tp)) :
    ∃ s : D.obj ⟶ D.obj, s ≫ D.ι = D.ι ≫ F ∧ IsIso s.hom ∧ logDet s.hom = 0 := by
  have h := expansive T F ft tf hf
  have a : restrict F fp ≫ restrict T tp = 𝟙 _ := by
    rw [← cancel_mono D.ι]; simp [restrict_ι, restrict_ι_assoc, ft]
  have b : restrict T tp ≫ restrict F fp = 𝟙 _ := by
    rw [← cancel_mono D.ι]; simp [restrict_ι, restrict_ι_assoc, tf]
  have g := expansive _ _ a b
    (bot_unique ((ocost_restrict ..).trans hf.le))
  have k : Expansive (quotMap T tp) := by
    apply expansive _ (quotMap F fp) _ _ (ocost_quotMap_eq_zero _ _ hf) <;>
      rw [← cancel_epi D.π,π_quotMap_assoc,π_quotMap,← Category.assoc]
    · rw [ft]; simp
    · rw [tf]; simp
  have := h.iso
  have := g.iso
  have := k.iso
  have hD : D.obj.Finite := D.finite hX
  have hQ := D.finite_quot hX
  have ses' : ObjectProperty.SES LC D.ι.hom D.π.hom :=
    ⟨hD.lc,hX.lc,hQ.lc,D.ses.zero,D.ses.shortExact⟩
  have d := ses'.defect_naturality ses' (restrict T tp).hom T.hom (quotMap T tp).hom
    (by rw [← comp_hom,restrict_ι]; rfl)
    (by rw [← comp_hom,← comp_hom,π_quotMap])
  rw [rate_expansive hX h,rate_expansive hQ k] at eq
  have n := rate_nonneg hD (restrict T tp)
  rw [rate_expansive hD g] at n
  have : IsIso (restrict F fp) := ⟨_,a,b⟩
  refine ⟨_,restrict_ι F fp,inferInstance,?_⟩
  have z := hD.lc.logDet_comp (restrict F fp).hom (restrict T tp).hom
  rw [← comp_hom,a,id_hom,hD.lc.logDet_id] at z
  linarith

private lemma pass_quot (hX : X.Finite) (hY : Y.Finite)
    (f : X ⟶ Y) (hf : ocost f 0 = 0) (hd : range f = ⊤)
    (D : X.Space) (dk : D ≤ ker f)
    (T : X ⟶ X) (U : Y ⟶ Y) (tp : D.push T ≤ D) (eq : T ≫ f = f ≫ U) :
    rate U ≤ rate (quotMap T tp) := by
  apply rate_pass (D.finite_quot hX) hY (D.desc f (le_ker_iff.mp dk))
  · rwa [← D.ocost_π_comp_eq_zero_iff,π_desc]
  · rw [range_eq_top_iff]
    refine @epi_of_epi _ _ _ _ _ D.π _ ?_
    rwa [π_desc,← range_eq_top_iff]
  · rw [← cancel_epi D.π,π_quotMap_assoc,π_desc,eq,π_desc_assoc]

open TopologicalSpace ArcCat
variable {U : Opens ℂ} {A B : ArcCat U S}
    {f : A ⟶ B} {P Q : Idx} (r : Reg f P) (s : Reg f Q)

lemma Reg.back_pass (h : Con P Q) :
    r.back 1 ≫ mmove f h.into = mmove f h.into ≫ (Q.relR P • s.back 1) := by
  rw [Linear.comp_smul, ← r.back_move s h, Linear.smul_comp, ← Con.rel_inv,
    inv_smul_smul₀ (P.relR_pos Q).ne']

lemma forward_pass (h : Con P Q) :
    forward P f 1 ≫ mmove f h.into =
      mmove f h.into ≫ (P.relR Q • forward Q f 1) := by
  rw [← cancel_epi (K P f).π]
  simp [π_forward_assoc, π_forward, π_mmove_assoc, π_mmove, h.shift_move_assoc]

/-- The smaller concentric disks indexed by radius. -/
abbrev Radii (P : Idx) := Set.Ioo 0 P.disk.r

abbrev subidx (P : Idx) (a : Radii P) : Idx := resize P a a.2.1

lemma sub_con (a : Radii P) :
    Con P (subidx P a) ∧ P.relR (subidx P a) < 1 := bigger rfl a.2.2

def testKer (P : Idx) (f : A ⟶ B) (a : Radii P) : (M P f).Space :=
  ker (mmove f (sub_con a).1.into)

lemma anti_testKer : Antitone (testKer P f) := by
  intro a b e
  rcases e.eq_or_lt with rfl | g
  · exact le_rfl
  have h : Con (subidx P b) (subidx P a) :=
    (bigger (P := subidx P b) (Q := subidx P a) rfl g).1
  unfold testKer
  rw [le_ker_iff,← mmove_trans f (sub_con b).1.into h.into,ker_ι_comp_assoc,Limits.zero_comp]

namespace Fine

open Potential Metric MeasureTheory
variable {r s} (m : Fine f)
include m

lemma rank_invisible (r : Reg f P) :
    (⨅ a, testKer P f a).rank = 0 := by
  let D := ⨅ a, testKer P f a
  have sub (a) : D ≤ ker (mmove f (sub_con a).1.into) := iInf_le (testKer P f) a
  have stf : D.push (forward P f 1) ≤ D := by
    change _ ≤ ⨅ a, testKer P f a
    refine le_iInf fun a => ?_
    rw [testKer, ← range_ι_comp,range_le_ker_iff]
    rw [Category.assoc, forward_pass (sub_con a).1,← Category.assoc,
      le_ker_iff.mp (sub a),Limits.zero_comp]
  have stb : D.push (r.back 1) ≤ D := by
    change _ ≤ ⨅ a, testKer P f a
    refine le_iInf fun a => ?_
    rw [testKer, ← range_ι_comp,range_le_ker_iff]
    have h := (sub_con a).1
    rw [Category.assoc, r.back_pass (r.smaller h) h,← Category.assoc,
      le_ker_iff.mp (sub a),Limits.zero_comp]
  have high : rate (r.back 1) ≤ rate (quotMap _ stb) := by
    have he : rate (r.back 1) = increment m.d P.disk.c P.disk.r := by
      rw [← m.rate_one r,Reg.G,one_smul]
    rw [he]
    refine le_of_tendsto ((m.mass.continuousAt_increment P.pos r.subset).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio P.disk.r))) ?_
    filter_upwards [Ioo_mem_nhdsLT P.pos] with t ht
    let a : Radii P := ⟨t,ht⟩
    obtain ⟨h,l⟩ := sub_con a
    let s := r.smaller h
    have pass := pass_quot (m.fin r) (m.fin s) _ (h.cost_mmove _) (dense_mmove ..)
      D (sub a) _ _ stb (r.back_pass s h)
    change s.G _ ≤ _ at pass
    rw [m.rate_outer s (rel_opp l).le] at pass
    have hd := dim_nonneg (M (subidx P a) f).obj
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hd (log_nonneg (rel_opp l).le))) pass
  have fin : D.obj.Finite := D.finite (m.fin r)
  obtain ⟨T,ti,iT,dT⟩ := neutral (m.fin r) _ _ (r.forward_back 1) (r.back_forward 1)
    (ocost_forward ..) D stf stb high
  refine disjoint_rank _ D fin ?_
  intro n
  refine ⟨forward P f n,raise T n,π_forward ..,?_⟩
  induction n with
  | zero =>
    rw [raise,id_hom,forward_zero, Category.id_comp,Category.comp_id]
    exact ⟨rfl,inferInstance,fin.lc.logDet_id⟩
  | succ n ih =>
    obtain ⟨h,i,v⟩ := ih
    rw [forward_add,raise,comp_hom,fin.lc.logDet_comp,v,dT]
    exact ⟨by rw [Category.assoc, ti,← Category.assoc,h,Category.assoc],inferInstance,add_zero _⟩

/-- Thus we detect all classes strictly inside. -/
lemma detect (r : Reg f P) : ⨅ a, testKer P f a = ⊥ :=
  (Space.rank_zero_iff _).mp (m.rank_invisible r)

/-- Rank at regular center equals open disk mass. -/
lemma rank_open (r : Reg f P) :
    (M P f).rank = m.w (Metric.ball P.disk.c P.disk.r) := by
  have : Nonempty (Radii P) :=
    ⟨⟨_,half_pos P.pos,half_lt_self P.pos⟩⟩
  apply le_antisymm _ (m.rank_lower_open r)
  rw [← zero_add (m.w _),← m.rank_invisible r,
      Space.rank_iInf (m.fin r) _ anti_testKer.directed_ge, ENNReal.iInf_add]
  refine le_iInf fun a => ?_
  have h := (sub_con a).1
  rw [rank_nullity (m.fin r) (mmove f h.into),Ban.rk,dense_mmove,Space.rank_top]
  exact add_le_add le_rfl ((m.rank_upper_closed (r.smaller h)).trans
    (measure_mono (closedBall_subset_ball a.2.2)))

end Fine
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
