module
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.SplitterTransport
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tail
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

noncomputable section


namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter Topology
variable {T : Tower} {C : Sheet} {F G : Frame T C} {Ω : Set Pos}
  {X : HMat ℕ → C.Cut} {u : HMat ℕ} {U V : C.Cut} {f : C.Arr}

variable {c : Set ℕ} {v w : HMat ℕ} {p q : Finset Pos} {n : ℕ} {t : ℝ}

variable [T.Laws] [Pen.Laws] [C.Ab] [C.Linear KB] [C.Tensor]
  [C.Length] [C.Complete] [Laws T C]

open Label Set
open scoped Classical

/-- One coordinate label. -/
private def reading (F : Frame T C) (c : Set ℕ) (u : HMat ℕ) : Label (F.obj 0).End ℝ :=
  if hf : F.Ready (cloud c) then
    if hu : Good (cloud c) u then
      .ofTail (fun s => ⟨_, (hf.ent_splitter hu s).on⟩)
    else .const _ 0
  else .const _ 0

namespace Ready

variable (hf : F.Ready (cloud c))
include hf

private lemma reading_spec (hu : Good (cloud c) u) :
    (reading F c u).law = (F.slope (cloud c) u).μ ∧
    ∀ t, (reading F c u).proj (Ioi t) = F.splitter (cloud c) u t := by
  let p : ℝ → (F.obj 0).End := fun s => ⟨_, (hf.ent_splitter hu s).on⟩
  rw [reading, dite_eq_left hf, dite_eq_left hu]
  have h := spec_ofTail_of_law p (fun s t => Ob.Hom.ext (hf.splitter_comp hu s t))
    (F.slope (cloud c) u).μ
    (by rw [Ob.Hom.rr_one]; exact hf.slope_mass hu)
    (fun s => by
      rw [Ob.Hom.rr_eq, ← Arr.len_im, hf.slope_tail hu]
      exact congrArg len (hf.projector hu s).im.symm)
  exact ⟨h.1, fun t => congrArg Ob.Hom.arr (h.2 t)⟩

private lemma reading_const (hu : ¬ Good (cloud c) u) :
    F.reading c u = .const _ 0 := by rw [reading, dite_eq_left hf, dite_eq_right hu]

private lemma reading_ent (u) (s) : F.Ent (cloud c) F ((F.reading c u).proj s) := by
  refine event_induction (F.reading c u) gen_Ioi (fun x => F.Ent (cloud c) F x.arr)
    ((Laws.closed_ent hf.valid hf.valid).preimage (by fun_prop))
    .zero (fun _ ha => Ent.id.sub ha) (fun _ _ => Ent.comp) ?_ s
  rintro _ ⟨t,rfl⟩
  change F.Ent _ F ((F.reading c u).proj _)
  by_cases hu : Good (cloud c) u
  · rw [(hf.reading_spec hu).2]
    exact hf.ent_splitter hu t
  · rw [hf.reading_const hu, proj_const _ measurableSet_Ioi]
    split
    · exact .id
    · exact .zero

private lemma reading_intertwines (hg : G.Ready (cloud c)) (h : F.Ent (cloud c) G f) (u) :
    (F.reading c u).Intertwines (G.reading c u) f := by
  refine intertwines_of_generateFrom gen_Ioi h.on ?_
  rintro _ ⟨t,rfl⟩
  by_cases hu : Good (cloud c) u
  · rw [(hf.reading_spec hu).2, (hg.reading_spec hu).2]
    exact h.splitter_comm hf hg hu t

  · rw [hf.reading_const hu, hg.reading_const hu,
      proj_const _ measurableSet_Ioi, proj_const _ measurableSet_Ioi,
      ← h.on.src, ← h.on.tgt]
    split <;> simp

private lemma reading_commutes (u v) : (F.reading c u).Commutes (F.reading c v) :=
  fun s t => Ob.Hom.ext ((hf.reading_intertwines hf (hf.reading_ent u s) v).comm t)

end Ready

private def joint (F : Frame T C) (c : Set ℕ) : Label (F.obj 0).End Sample :=
  Label.pi (fun i => F.reading c i.val)

namespace Ready

variable (hf : F.Ready (cloud c))
include hf

private lemma coord (i) : (F.joint c).coord i = F.reading c i := by
  unfold joint
  rw [coord_pi]
  exact fun {_ _} _ => hf.reading_commutes _ _

private lemma ent_joint (s) : F.Ent (cloud c) F ((F.joint c).proj s) := by
  refine event_induction_pi (F.joint c) (fun x => F.Ent (cloud c) F x.arr)
    ((Laws.closed_ent hf.valid hf.valid).preimage (by fun_prop))
    .zero (fun _ ha => Ent.id.sub ha) (fun _ _ => Ent.comp) ?_ s
  intro i t
  rw [hf.coord]
  exact hf.reading_ent _ _

private lemma intertwines (hg : G.Ready (cloud c)) (h : F.Ent (cloud c) G f) :
    (F.joint c).Intertwines (G.joint c) f := by
  refine intertwines_pi h.on fun i => ?_
  rw [hf.coord, hg.coord]
  exact hf.reading_intertwines hg h _

private lemma eval_joint (u) :
    ((F.joint c).map fun s : Sample => s.v u) = F.reading c u := by
  by_cases hu : u.Allowed
  · simp_rw [Sample.v_of_allowed _ hu]
    exact hf.coord ⟨u,hu⟩
  simp_rw [Sample.v_of_not_allowed _ hu]
  rw [Label.map_const, hf.reading_const (fun h => hu h.allowed)]

private lemma integrable (u) :
    Integrable (fun s : Sample => s.v u) (F.joint c).law := by
  refine (integrable_map_measure (g := id) measurable_id.aestronglyMeasurable
    (Sample.continuous_v u).measurable.aemeasurable).mp ?_
  rw [← law_map _ (Sample.continuous_v u).measurable, hf.eval_joint]
  by_cases hu : Good (cloud c) u
  · rw [(hf.reading_spec hu).1]
    exact SLaw.integrable _
  · rw [hf.reading_const hu, law_const]
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral (u) :
    ∫ s : Sample, s.v u ∂(F.joint c).law = (F.sample (cloud c)).v u := by
  rw [← integral_map (Sample.continuous_v u).measurable.aemeasurable
    (f := fun x => x) measurable_id.aestronglyMeasurable,
    ← law_map _ (Sample.continuous_v u).measurable, hf.eval_joint]
  by_cases hu : Good (cloud c) u
  · rw [(hf.reading_spec hu).1, v_sample _ hu]
    exact hf.slope_moment hu
  · rw [hf.reading_const hu, supported_sample _ _ hu, law_const]
    simp

end Ready

omit [Pen.Laws] [C.Ab] [C.Linear KB] [C.Tensor] in
private lemma same_eval {A B : C.Ob} {L : Label A.End Sample} {M : Label B.End Sample}
    (h : A = B)
    (he : ∀ (w : HMat ℕ) (t : ℝ),
      (L.map fun s : Sample => s.v w).proj (Ioi t) =
      (M.map fun s : Sample => s.v w).proj (Ioi t)) : L.Same M := by
  subst B
  have : L = M := ext_pi fun i => ext_Ioi fun t => Ob.Hom.ext (by
    specialize he i t
    simp_rw [Sample.v_val] at he
    exact he)
  rw [this]

namespace Ready

variable (hf : F.Ready (cloud c))
include hf

private lemma joint_recopy (g : Equiv.Perm ℕ) :
    ((F.recopy g).joint (g ⁻¹' c)).Same ((F.joint c).map fun s : Sample => s.recopy g) := by
  have hm := recopy_cloud g c
  have hg := hf.recopy hm
  refine same_eval (by simp) fun u t => ?_
  rw [hg.eval_joint, Label.map_map _ (Sample.continuous_v u).measurable
    (Sample.continuous_recopy g).measurable]
  simp_rw [Function.comp_def, Sample.v_recopy, hf.eval_joint]
  by_cases hu : Good (cloud (g ⁻¹' c)) u
  · rw [(hg.reading_spec hu).2, (hf.reading_spec (hu.recopy hm)).2,
      hf.splitter_recopy hm hu]
  · rw [hg.reading_const hu,
      hf.reading_const (mt (good_recopy hm (recopy_cloud_symm g c)).mp hu),
      proj_const _ measurableSet_Ioi, proj_const _ measurableSet_Ioi]
    simp

private lemma joint_trim {c' : Set ℕ} (h : c' ⊆ c) :
    F.joint c' = (F.joint c).map fun s : Sample => s.trim (cloud c') := by
  have hg := hf.mono (cloud_mono h)
  refine (same_eval rfl ?_).eq
  intro u t
  rw [hg.eval_joint, Label.map_map _ (Sample.continuous_v u).measurable
    (Sample.continuous_trim _).measurable]
  simp_rw [Function.comp_def, Sample.v_trim]
  by_cases hu : Good (cloud c') u
  · simp_rw [ite_eq_left hu, hf.eval_joint]
    rw [(hg.reading_spec hu).2, (hf.reading_spec (hu.mono (cloud_mono h))).2,
      hf.splitter_mono (cloud_mono h) hu]
  · simp_rw [ite_eq_right hu, Label.map_const, hg.reading_const hu]

private lemma joint_tensor [C.Rectangle] [C.ProductLength] [C.Biexact] (B : C.Ob) :
    (F.tensor B).joint c = (F.joint c).tensorRight B := by
  have hg := hf.tensor B
  refine (same_eval rfl ?_).eq
  intro u t
  change _ = (Label.map ((F.joint c).tensorRight B) (fun s : Sample => s.v u)).proj (Ioi t)
  rw [hg.eval_joint, map_tensorRight _ _ (Sample.continuous_v u).measurable,
    hf.eval_joint, proj_tensorRight]
  by_cases hu : Good (cloud c) u
  · rw [(hg.reading_spec hu).2, (hf.reading_spec hu).2,
      hf.splitter_tensor hu]
  · rw [hg.reading_const hu, hf.reading_const hu,
      proj_const _ measurableSet_Ioi, proj_const _ measurableSet_Ioi]
    split <;> simp [Ob.id_mul]

omit hf in
private lemma mass (F : Frame T C) (c) : (F.joint c).law.real univ = F.r 0 := by
  rw [law_real_univ, Ob.Hom.rr_one]

private lemma band {a b : ℝ}
    (hb : ∀ᵐ s : Sample ∂(F.joint c).law, s.v u ∈ Icc a b) :
    (F.sample (cloud c)).v u ∈ Icc (F.r 0 * a) (F.r 0 * b) := by
  have hlo := integral_mono_ae (integrable_const a) (hf.integrable u) (hb.mono fun _ h => h.1)
  have hhi := integral_mono_ae (hf.integrable u) (integrable_const b) (hb.mono fun _ h => h.2)
  rw [hf.integral, integral_const, mass, smul_eq_mul] at hlo hhi
  exact ⟨hlo,hhi⟩

private lemma ac (hg : G.Ready (cloud c)) (hd : G.Detected (cloud c) F) :
    (G.joint c).law ≪ (F.joint c).law := by
  apply Measure.AbsolutelyContinuous.mk
  intro E he hn
  rw [← cut_eq_bot _ he] at hn ⊢
  apply hd _ (cut_le_full ..)
  intro g h
  have hm := (hg.intertwines hf h).map_cut E
  rw [hn, inf_bot_eq] at hm
  rw [← Arr.comap_bot, ← Arr.map_le_iff_le_comap (by rw [h.on.src]; exact cut_le_full ..)]
  exact hm.le

private lemma fresh_band (hp : (↑p : Set Pos) ⊆ cloud c) (hq : (↑q : Set Pos) ⊆ cloud c)
    (hd : Disjoint p q) (hu : Ok p u) (hv : Ok q v) {a b : ℝ}
    (hb : ∀ᵐ s : Sample ∂(F.joint c).law, s.v v ∈ Icc a b) :
    (F.sample (cloud c)).v (u+v) ∈
      Icc ((F.sample (cloud c)).v u * a) ((F.sample (cloud c)).v u * b) := by
  rw [v_sample F ((hu.add hv hd).good (union_sub hp hq)), v_sample F (hu.good hp)]
  obtain ⟨G,r,hg,hr,hfr,hdet⟩ := Laws.fresh_mono hf hp hu
  have h := hg.band ((hf.ac hg hdet).ae_le hb)
  rw [v_sample G (hv.good hq), hfr hq hd hv, hfr.zero, mul_assoc, mul_assoc] at h
  exact ⟨(mul_le_mul_iff_right₀ hr).mp h.1, (mul_le_mul_iff_right₀ hr).mp h.2⟩

variable [C.Rectangle] [C.ProductLength] [C.Biexact] [C.FullScale]

private lemma focus {E} (he : MeasurableSet E) (hp : 0 < (F.joint c).law E) :
    ∃ G : Frame T C, G.Ready (cloud c) ∧ G.r 0 = 1 ∧ E ∈ ae (G.joint c).law := by
  obtain ⟨H,i,p,hh,hi,hp',hpi,hip⟩ := (hf.ent_joint E).split hf (isProj _ _).idem
  have hi' : i.Mono := .of_comp (g := p) (by rw [hpi]; simp)
  have hepi : p.Epi := .of_comp (f := i) (by rw [hpi]; simp)
  have heq := (hh.intertwines hf hi).law_restrict hi' he (by
    rw [cut, ← hip, hepi.im_comp (by rw [hp'.on.tgt, hi.on.src])])
  have hr : 0 < H.r 0 := by
    rw [← mass H c, heq, Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  obtain ⟨B,hB⟩ := C.exists_rk_eq (inv_pos_of_pos hr).le
  refine ⟨_,hh.tensor B,?_,?_⟩
  · rw [r, tensor_obj, Ob.rk_mul, hB]
    exact mul_inv_cancel₀ hr.ne'
  · rw [hh.joint_tensor]
    refine ae_tensorRight (H.joint c) B ?_
    rw [heq]
    exact ae_restrict_mem he

private lemma realized {s : Sample} (hs : s ∈ (F.joint c).law.support) :
    s.Realized T C (cloud c) := by
  obtain ⟨E,hE,basis⟩ := (nhds_basis_opens s).exists_antitone_subbasis
  choose G hg hone hmem using fun n => hf.focus (hE n).2.measurableSet
    ((Measure.mem_support_iff_forall s).mp hs _ ((hE n).2.mem_nhds (hE n).1))
  have hband (w) {a b} (ha : a < s.v w) (hb : s.v w < b) :
      ∀ᶠ n in atTop, ∀ᵐ z : Sample ∂((G n).joint c).law, z.v w ∈ Icc a b := by
    obtain ⟨m,hm⟩ := basis.mem_iff.mp
      ((Sample.continuous_v w).continuousAt (Icc_mem_nhds ha hb))
    filter_upwards [eventually_ge_atTop m] with n hn
    exact mem_of_superset (hmem n) ((basis.antitone hn).trans hm)
  have ht (w) :
      Tendsto (fun n => ((G n).sample (cloud c)).v w) atTop (𝓝 (s.v w)) := by
    intro U hU
    obtain ⟨a,b,_,hmem,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hU
    have hab : s.v w ∈ Ioo a b := by rw [← interior_Icc]; exact mem_interior_iff_mem_nhds.mpr hmem
    rw [Filter.mem_map]
    filter_upwards [hband w hab.1 hab.2] with n hn
    exact hsub (by simpa [hone] using (hg n).band hn)
  have hone' : s.v 0 = 1 := tendsto_nhds_unique (ht 0)
    (tendsto_const_nhds.congr fun n => by rw [v_sample _ .zero, hone])
  have ht' : Tendsto (fun n => (G n).sample (cloud c)) atTop (𝓝 s) :=
    tendsto_pi_nhds.mpr fun i => by simpa using ht i
  obtain ⟨H,hh,hs'⟩ := (Laws.closed_sample (T := T) (C := C) (cloud c)).mem_of_tendsto ht'
    (.of_forall fun n => ⟨_, hg n, rfl⟩)
  refine ⟨H,⟨hh, by rw [← v_sample _ .zero, hs', hone'], ?_⟩, hs'⟩
  rw [hs']
  intro p q hp hq hd u v hu hv
  have h {a b} (ha : a < s.v v) (hb : s.v v < b) :
      s.v (u+v) ∈ Icc (s.v u * a) (s.v u * b) :=
    ⟨le_of_tendsto_of_tendsto ((ht u).mul_const a) (ht _)
      ((hband v ha hb).mono fun n hn => ((hg n).fresh_band hp hq hd hu hv hn).1),
    le_of_tendsto_of_tendsto (ht _) ((ht u).mul_const b)
      ((hband v ha hb).mono fun n hn => ((hg n).fresh_band hp hq hd hu hv hn).2)⟩
  obtain ⟨a,ha⟩ := exists_lt (s.v v)
  obtain ⟨b,hb⟩ := exists_gt (s.v v)
  exact le_antisymm
    (ge_of_tendsto (x := 𝓝[>] (s.v v)) (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.const_mul _)) (eventually_mem_nhdsWithin.mono fun _ ht => (h ha ht).2))
    (le_of_tendsto (x := 𝓝[<] (s.v v)) (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.const_mul _)) (eventually_mem_nhdsWithin.mono fun _ ht => (h ht hb).1))

end Ready

private lemma joint_pure (h : F.Pure (cloud c)) :
    F.joint c = .const _ (F.sample (cloud c)) := by
  have hf := h.ready
  refine (same_eval rfl ?_).eq
  intro u t
  rw [const_map (Sample.continuous_v u).measurable]
  by_cases hu : Good (cloud c) u
  swap
  · rw [hf.eval_joint, hf.reading_const hu, supported_sample _ _ hu]
  rw [v_sample F hu, ← Label.map_const (F.joint c)]
  congr 1
  apply Label.map_congr
  · exact (Sample.continuous_v u).measurable
  · exact measurable_const
  apply (integral_eq_iff_of_ae_le (hf.integrable u) (integrable_const (F.r u)) ?_).mp
  · rw [hf.integral, v_sample F hu, integral_const, Ready.mass, h.one, one_smul]
  have hh : F.high (cloud c) u (F.r u) = ⊥ := by
    rw [hf.high_bot_iff hu (Ob.rk_nonneg _)]
    refine ⟨1, fun m q w hr => ?_⟩
    rw [mul_one, ← Frame.r]
    apply le_of_eq
    induction hr with
    | zero => exact h.one.trans (pow_zero _).symm
    | cons hr hp hok hd he ih =>
      rw [h.r_add hp hr.sub hd hok hr.ok, he F hf, ih, pow_succ']
  change (F.joint c).law {s : Sample | ¬ s.v u ≤ F.r u} = 0
  simp_rw [not_le]
  change (F.joint c).law ((fun s : Sample => s.v u) ⁻¹' Ioi (F.r u)) = 0
  rw [← Measure.map_apply (Sample.continuous_v u).measurable measurableSet_Ioi,
    ← law_map _ (Sample.continuous_v u).measurable, hf.eval_joint,
    ← cut_eq_bot _ measurableSet_Ioi, cut, (hf.reading_spec hu).2, (hf.projector hu _).im, hh]

private theorem build : JointTheory where
  exists_disintegration _ _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨{
    label := fun c F => F.joint c
    ent := Ready.ent_joint
    intertwines := Ready.intertwines
    integrable := Ready.integrable
    integral hf hu := (hf.integral _).trans (v_sample _ hu)
    realized hf := hf.realized
    pure := joint_pure
    trim hf := hf.joint_trim
    recopy := Ready.joint_recopy
    tensor hf := hf.joint_tensor
    split hf he := he.split hf
  }⟩

end OAI.NumberTheory.BSD.RADCOM.SF.Frame

public theorem OAI.NumberTheory.BSD.RADCOM.SF.jointTheory [OAI.NumberTheory.BSD.RADCOM.Pen.Laws] : OAI.NumberTheory.BSD.RADCOM.SF.JointTheory :=
  OAI.NumberTheory.BSD.RADCOM.SF.Frame.build
