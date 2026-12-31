module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.TripCharge
public import OAI.NumberTheory.Langlands.BlochKato.TP.MixOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Erode
public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Slot pricing for gentle narrow profiles and a focusing flash
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections FundamentalCurve ED TimeGroup Filter
open scoped NNReal _root_.Topology

section

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K]
  {f : Profile K}

lemma narrow_of_le (hf : Narrow f) {g : Profile K} (h : g ≤ f) : Narrow g :=
  let ⟨_,hL,_,he⟩ := hf
  ⟨_,hL,_,fun x hx => he x (hx.trans_le (h x))⟩

variable [BorelSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]

omit [BorelSpace K] [Group K] [IsTopologicalGroup K] in
lemma narrow_box (hf : Narrow f) : ∃ b : Box (1/50), f ≤ b.profile := by
  obtain ⟨L,hL,x,hx⟩ := hf
  obtain ⟨ε,hε,hε'⟩ := exists_between (show 0 < min (1/50-L) (1/50) from lt_min
    (sub_pos.mpr hL) (by norm_num))
  obtain ⟨he,he'⟩ := lt_min_iff.mp hε'
  let I : FBand (1/50) := ⟨x-ε,x-ε+1/50,by linarith,by linarith⟩
  obtain ⟨C,hC⟩ := f.bdd
  refine ⟨⟨I,max 1 C,by positivity⟩, fun z => ?_⟩
  rcases (f.nonneg_apply z).eq_or_lt with e|e
  · exact e ▸ Profile.nonneg _ _
  obtain ⟨hu,hv⟩ := hx z e
  rw [Box.profile_apply,ite_eq_left]
  · exact ((f.norm_apply z).symm.trans_le (hC z)).trans (le_max_right ..)
  · exact show x-ε < _ ∧ _ ≤ x-ε+1/50 from ⟨by linarith,by linarith⟩

variable [SecondCountableTopology K] [T2Space K] {q : LieQuotient K}

lemma narrow_drop (hf : Narrow f) (hl : OnLevel q f) : Narrow (drop q f) := by
  obtain ⟨_,hL,x,hx⟩ := hf
  refine ⟨_,hL,x,fun z => ?_⟩
  obtain ⟨z,rfl⟩ := proj_surj q z
  rw [hl.drop_apply]
  exact hx z

lemma tinyG [HaveEdgeGeometry] {U} (h : U ∈ 𝓝 (1 : TimeGroup q.G)) :
    ∃ f : Profile K, GentleAt q f ∧ Narrow f ∧ 0 < f.mass ∧
      Function.support (drop q f) ⊆ U := by
  let d (z : TimeGroup q.G) := z.1.toAdd
  obtain ⟨f,hg,_,hp,hz⟩ := (HaveEdgeGeometry.geom K).symmetricAt q (inter_mem h
    ((show Continuous d by unfold d; fun_prop).tendsto 1
      (Icc_mem_nhds (a := -(1/200)) (b := -(1/200)+1/100)
        (by norm_num [d]) (by norm_num [d]))))
  refine ⟨f,hg,⟨1/100,by norm_num,-(1/200),fun x hx => (hz x hx).2⟩,hp,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := proj_surj q z
  rw [Function.mem_support,hg.onLevel.drop_apply]
  exact fun hx => (hz x ((f.nonneg_apply x).lt_of_ne' hx)).1

end

namespace Glow

variable [Division] {B : Base} [B.Valid] {T : Tower B}
  [SecondCountableTopology T.K]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}
  {g : Glow q χ w} {R : Rates T.K} {f : Profile T.K}

/-- Energy interface on the base slot apparatus of this parade. -/
structure Prices (g : Glow q χ w) (R : Rates T.K) : Prop where
  ok {f : Profile T.K} : GentleAt q f → Narrow f → g.l.SlotOK 0 (drop q f)
  slot {f : Profile T.K} : GentleAt q f → g.l.slotCost (drop q f) = R.energy f

variable [Stabilizers T.K] [HasContact T.K] [R.Valid] [HaveEdgeGeometry]

lemma Prices.flash (h : g.Prices R) :
    ∃ (ι : Type) (l : Filter ι), l.NeBot ∧ ∃ F, Flash g.l l F := by
  let A := ↥(𝓝 (1 : TimeGroup q.G)).sets
  choose f hf hn hp hs using fun a : A => tinyG a.property
  let l := atBot.bind fun a : A => (𝓝[>] (0 : ℝ≥0)).map (fun t => drop q (t • f a))
  have lim (C : ℝ) : Tendsto (fun t : ℝ≥0 => t * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mul_const C).mono_left nhdsWithin_le_nhds
  have ev {p : Profile q.G → Prop} (hh : ∀ a, ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, p (drop q (t • f a))) :
      ∀ᶠ x in l, p x :=
    eventually_bind.mpr (.of_forall fun a => eventually_map.mpr (hh a))
  have hm (a) (t : ℝ≥0) : (drop q (t • f a)).mass = t * (f a).mass :=
    ((hf a).smul t).onLevel.mass_drop.trans (Profile.mass_smul ..)
  have tt : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, 0 < (t : ℝ) := self_mem_nhdsWithin
  have hl : l.NeBot := by
    have : Nonempty A := ⟨⟨_,univ_mem⟩⟩
    have : IsCodirectedOrder A :=
      ⟨fun a b => ⟨⟨_,inter_mem a.property b.property⟩,Set.inter_subset_left,Set.inter_subset_right⟩⟩
    refine ⟨fun he => ?_⟩
    obtain ⟨a,ha⟩ := (eventually_bind.mp (show ∀ᶠ _ in l, False by rw [he]; simp)).exists
    exact (eventually_map.mp ha).exists.choose_spec
  refine ⟨_,l,inferInstance,id,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ev fun a => .of_forall fun t => h.ok ((hf a).smul t) ((hn a).smul t)
  · exact ev fun a => .of_forall fun t =>
      let g := ((hf a).smul t)
      (g.onLevel.continuous_drop.mpr g.continuous).lowerSemicontinuous
  · exact ev fun a => tt.mono fun t ht =>
      (hm a t).symm ▸ mul_pos ht (hp a)
  · intro U hu
    refine eventually_bind.mpr ((eventually_le_atBot (⟨U,hu⟩ : A)).mono
      fun a ha => eventually_map.mpr (.of_forall fun t => ?_))
    intro x
    rw [id, (hf a).onLevel.drop_smul, Function.mem_support, Profile.smul_apply]
    exact fun hx => ha (hs a (right_ne_zero_of_mul hx))
  · refine fun {c} hc => ev fun a => ?_
    obtain ⟨C,hC⟩ := (drop q (f a)).bdd
    filter_upwards [(lim C).eventually (gt_mem_nhds hc)] with t ht z
    rw [id,(hf a).onLevel.drop_smul, Profile.smul_apply]
    exact (mul_le_mul_of_nonneg_left
      (((drop q (f a)).norm_apply z).symm.trans_le (hC z)) t.coe_nonneg).trans ht.le
  · refine tendsto_iff_forall_eventually_mem.mpr fun U hu => ev fun a => ?_
    simp only [id,hm]
    exact (lim _).eventually hu
  · refine tendsto_iff_forall_eventually_mem.mpr fun U hu => ev fun a => ?_
    filter_upwards [tt,(lim (R.energy (f a) / (f a).mass)).eventually hu] with t ht hc
    rw [id, h.slot ((hf a).smul t), hm, R.energy_smul (hf a).gentle]
    rwa [sq,mul_assoc,mul_div_mul_left _ _ ht.ne',mul_div_assoc]
end Glow

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
