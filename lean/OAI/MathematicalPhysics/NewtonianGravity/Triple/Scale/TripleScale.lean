module

public import OAI.MathematicalPhysics.NewtonianGravity.Canonical
public import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMap
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple

open scoped FastNormed FastBox FastBoxCLM FastCoord

open NC ContinuousLinearMap Split

variable {d d' : ℕ} {u : Scale}

variable {m : M} {c : Option Split} {h t : ℝ} {z : Pt d} {x y : RPt d}

namespace Scale

lemma chart_none (u : Scale) (m : M) (d : ℕ) : u.chart m none = u.pt (d := d) := rfl

lemma chart_some (u : Scale) (m : M) (i : Split) (z : Pt d) :
    u.chart m (some i) z = u.pt z + (sys m d).inj i
      ((u.pos * u.vel ^ 2 - u.pos) • ((sys m d).proj i z).1,
       (u.vel⁻¹ - u.vel) • ((sys m d).proj i z).2) := by
  simp only [chart, add_apply, comp_apply, coe_prodMap', Prod.map, smul_apply, one_apply_eq_self]

lemma chart_mapPt (u : Scale) (m : M) (R : V d →L[ℝ] V d') (c : Option Split) (z : Pt d) :
    u.chart m c (mapPt R z) = mapPt R (u.chart m c z) := by
  cases c with
  | none => exact pt_mapPt ..
  | some i =>
    simp only [chart_some, pt_mapPt, sys, map_add, reg_inj_mapPt, reg_proj_mapPt, map_smul,
      RegSys.q, RegSys.p]

lemma chart_rev (u : Scale) (m : M) (c : Option Split) (z : Pt d) :
    u.chart m c (rev d z) = rev d (u.chart m c z) := by
  cases c with
  | none => exact pt_rev ..
  | some i =>
    simp only [chart_some, pt_rev, sys, map_add, reg_inj_rev, reg_proj_rev, smul_neg,
      RegSys.q, RegSys.p]

lemma rpt_apply (u : Scale) (m : M) (x : RPt d) (c : Option Split) :
    u.rpt m x c = u.factor c • ((x c).1, u.chart m c (x c).2) :=
  rfl

lemma rpt_mapR (u : Scale) (m : M) (R : V d →L[ℝ] V d') (x : RPt d) :
    u.rpt m (mapR R x) = mapR R (u.rpt m x) := by
  funext c
  simp only [rpt_apply, mapR_apply, chart_mapPt, Prod.smul_fst, Prod.smul_snd, map_smul]
  rfl

lemma rpt_revR (u : Scale) (m : M) (x : RPt d) :
    u.rpt m (revR d x) = revR d (u.rpt m x) := by
  funext c
  simp only [rpt_apply, revR_apply, chart_rev, Prod.smul_fst, Prod.smul_snd, map_smul]
  rfl

lemma factor_inverse (u : Scale) (c : Option Split) :
    u.inverse.factor c = (u.factor c)⁻¹ := by
  cases c <;> simp only [factor, pos_inverse, vel_inverse, inv_pow, mul_inv]

lemma Pos.factor (hu : u.Pos) (c : Option Split) : 0 < u.factor c := by
  have hp := hu.pos
  have hv := hu.vel
  cases c <;> unfold Scale.factor <;> positivity

lemma ncAt_factor (hu : u.Pos) (c : Option Split) : NCAt (fun v : Scale => v.factor c) u := by
  cases c <;> simp only [factor] <;> nc [ncAt_pos hu, ncAt_vel hu]

section

variable (m) (hu : u.Pos)
include hu

lemma has_rpt : (u.rpt m x).Has c ↔ x.Has c := by
  simp only [RegPoint.Has, RegPoint.wt, rpt_apply, Prod.smul_fst, smul_eq_mul,
    mul_pos_iff_of_pos_left (hu.factor c)]

lemma ordinary_rpt : (u.rpt m x).Ordinary ↔ x.Ordinary := has_rpt m hu

lemma read_rpt (c : Option Split) (x : RPt d) :
    (u.rpt m x).read c = u.chart m c (x.read c) := by
  simp only [RegPoint.read, RegPoint.wt, rpt_apply, Prod.smul_fst, smul_eq_mul,
    Prod.smul_snd, mul_inv_rev, mul_smul, inv_smul_smul₀ (hu.factor c).ne', map_smul]

end

variable (hm : m.Pos) (hu : u.Pos)
include hm hu

lemma ncAt_chart (d : ℕ) (c : Option Split) :
    NCAt (fun p : Scale × M => p.1.chart p.2 c (d := d)) (u, m) := by
  cases c with
  | none => exact (ncAt_pt hu d).fun_comp (x := (u, m)) NCAt.id.fst
  | some i =>
    simp only [chart, sys, reg_inj, reg_proj]
    nc [ncAt_pt hu d, ncAt_pos hu, ncAt_vel hu, hu.vel.ne',
      A.ncAt_change i hm d, i.ncAt_change A hm d,
      ncConst_binary d, ncConst_binaryInj d]

lemma ncAt_rpt (d : ℕ) :
    NCAt (fun p : Scale × M => p.1.rpt p.2 (d := d)) (u, m) := by
  unfold rpt
  nc [ncAt_chart hm hu d, show NCAt factor u from NCAt.pi (ncAt_factor hu)]

lemma change_chart_some (s : Split) (z : Pt d) :
    A.change s (u.mass • m) (u.chart m (some s) z) =
      let w := A.change s m z
      ((u.pos • w.1.1, (u.pos * u.energy) • w.1.2), (u.vel • w.2.1, u.vel⁻¹ • w.2.2)) := by
  rw [chart_some, map_add, change_pt _ _ _ hu, change_units _ _ _ hu, sys,
    A.change_inj s hm, reg_proj, comp_apply, pt_apply, binaryInj_apply, binary_apply]
  dsimp only
  vector [hu.vel_sq]

lemma inverse_chart_chart (c : Option Split) (z : Pt d) :
    u.inverse.chart (u.mass • m) c (u.chart m c z) = z := by
  cases c with
  | none => exact inverse_pt_pt hu z
  | some i =>
    apply (A.canonical_change i hm d).tensor.bij.injective
    have he := change_chart_some (hu.mass_smul hm) hu.inverse i (u.chart m (some i) z)
    simp only [inverse_mass_smul hu, change_chart_some hm hu, pos_inverse, vel_inverse,
      energy_inverse] at he
    rw [he]
    vector [hu.pos, hu.vel, hu.energy]

lemma inverse_rpt_rpt (x : RPt d) :
    u.inverse.rpt (u.mass • m) (u.rpt m x) = x := by
  funext c
  simp only [rpt_apply, factor_inverse, Prod.smul_fst, Prod.smul_snd, map_smul,
    inverse_chart_chart hm hu]
  change (u.factor c)⁻¹ • (u.factor c • x c) = x c
  rw [inv_smul_smul₀ (hu.factor c).ne']

lemma chart_eq_adjust (c : Option Split) (z : Pt d) :
    u.chart m c z = u.pt ((sys m d).adjust u.vel c z) := by
  cases c with
  | none => rfl
  | some i =>
    apply (A.canonical_change i (hu.mass_smul hm) d).tensor.bij.injective
    rw [change_chart_some hm hu, change_pt _ _ _ hu]
    simp only [RegSys.adjust, RegSys.put, RegSys.rest, RegSys.q, RegSys.p,
      sys, map_add, map_sub, A.change_inj i hm, reg_proj, comp_apply, binaryInj_apply,
      binary_apply, pt_apply]
    vector [hu.vel_sq, hu.vel]

omit hm hu in
private lemma weightFactor_eq (u : Scale) (c : Option Split) :
    RegSys.weightFactor u.pos u.vel c = u.factor c := by
  have h : Fintype.card Split = 3 := by decide
  cases c with
  | none => simp only [RegSys.weightFactor, h, factor]
  | some _ =>
    simp only [RegSys.weightFactor, h, factor]
    vector

private lemma embedding_pt (d : ℕ) :
    (sys m d).RegEmbedding (sys (u.mass • m) d) u.pos u.vel u.pt (u.chart m) (u.rpt m) where
  toMorphism := A.morphism_pt hm hu d
  dom _ := by simp [sys, reg_dom]
  eng z := (A.canonical_pt hm hu d).energy z
  chart := chart_eq_adjust hm hu
  slot _ _ := by rw [weightFactor_eq, rpt_apply]
  chart_inj c := Function.LeftInverse.injective (inverse_chart_chart hm hu c)

lemma chart_mem_chartDom :
    u.chart m c z ∈ (sys (u.mass • m) d).chartDom c ↔ z ∈ (sys m d).chartDom c :=
  (embedding_pt hm hu d).mem

lemma form_chart (c : Option Split) (z w : Pt d) :
    form d (u.chart m c z) (u.chart m c w) = u.action * form d z w := by
  cases c with
  | none => exact form_pt hu z w
  | some i =>
    conv_rhs => rw [← A.form_change i hm]
    rw [← A.form_change i (hu.mass_smul hm)]
    simp only [change_chart_some hm hu, form_apply, pairing_apply]
    vector [hu.vel_sq, hu.vel, hu.pos_mul_vel]

lemma K_chart_some (s : Split) (h : ℝ) (z : Pt d) :
    (sys (u.mass • m) d).K (some s) (u.energy * h) (u.chart m (some s) z) =
      u.pos * u.energy * (sys m d).K (some s) h z := by
  rw [← hu.vel_sq]
  exact (embedding_pt hm hu d).K_some s h z

lemma rpt_write (c : Option Split) (z : Pt d) :
    u.rpt m ((sys m d).write c z) =
      (sys (u.mass • m) d).write c (u.chart m c z) :=
  (embedding_pt hm hu d).write c z

lemma rpt_ord (s : Split) (z : Pt d) :
    u.rpt m (s.ord m z) = s.ord (u.mass • m) (u.pt z) := by
  rw [ord, ord, change_pt _ _ _ hu]
  exact rpt_write hm hu none _

lemma good_rpt :
    (sys (u.mass • m) d).Good (u.energy * h) (u.rpt m x) ↔ (sys m d).Good h x := by
  rw [← hu.vel_sq]
  exact (embedding_pt hm hu d).good

lemma phys_rpt (x : RPt d) :
    (sys (u.mass • m) d).phys (u.rpt m x) = u.pt ((sys m d).phys x) := by
  have e := embedding_pt hm hu d
  apply RegSys.phys_eq_of_read u.pt (fun _ => has_rpt m hu) (read_rpt m hu none x)
  intro i
  obtain ⟨U, _, hU⟩ := e.put i
  simp only [id_eq] at hU
  have hr (z : Pt d) :
      u.pt ((sys m d).rest i z) = (sys (u.mass • m) d).rest i (u.pt z) := by
    simpa only [RegSys.put, map_zero, smul_zero, Prod.mk_zero_zero, add_zero] using hU z 0 0
  rw [read_rpt m hu, e.chart, RegSys.adjust, hU, e.target.rest_put, hr]

lemma regJ_rpt (hx : (sys m d).Good h x) :
    regJ (u.rpt m x) = u.action • regJ x := by
  rw [regJ_eq_phys (hu.mass_smul hm) ((good_rpt hm hu).mpr hx),
    phys_rpt hm hu, J_pt hu, regJ_eq_phys hm hx]

lemma pass_rpt_iff :
    Pass (u.mass • m) (u.energy * h) (u.rpt m x) (u.rpt m y) (u.time * t) ↔
      Pass m h x y t := by
  rw [← hu.vel_sq, ← hu.pos_div_vel]
  exact (embedding_pt hm hu d).pass_iff_full

open scoped Topology in
lemma pull2_rpt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → RPt d} {a : E} (hf : DifferentiableAt ℝ f a)
    (hg : ∀ᶠ b in 𝓝 a, ∃ h, (sys m d).Good h (f b)) :
    Symp.pull2 (regForm d) (fun b => u.rpt m (f b)) a =
      u.action • Symp.pull2 (regForm d) f a := by
  obtain ⟨h, hx⟩ := hg.self_of_nhds
  have hv := sys_valid hm d
  obtain ⟨c, hc⟩ := hx.exists_has hv
  have hd := (RegPoint.analyticAt_read hc).differentiableAt.comp a hf
  change Symp.pull2 _ (u.rpt m ∘ f) a = _
  rw [regForm, ← hv.pull_read (A.compatible m d) hf hg hc,
    ← (sys_valid (hu.mass_smul hm) d).pull_read (A.compatible _ d)
      ((u.rpt m).differentiableAt.comp a hf)
      (hg.mono fun _ ⟨_, hy⟩ => ⟨_, (good_rpt hm hu).mpr hy⟩) ((has_rpt m hu).mpr hc)]
  have he : (fun b => ((u.rpt m ∘ f) b).read c) = u.chart m c ∘ (RegPoint.read c ∘ f) :=
    funext fun b => read_rpt m hu c (f b)
  rw [he, fderiv_comp a (u.chart m c).differentiableAt hd, (u.chart m c).fderiv]
  exact ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => form_chart hm hu c _ _

end Scale

end OAI.MathematicalPhysics.NewtonianGravity.Triple
