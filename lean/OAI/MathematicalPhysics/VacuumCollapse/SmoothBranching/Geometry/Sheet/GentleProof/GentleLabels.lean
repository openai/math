module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof.GentleCompare

/-!
# Gentle labels

The label conclusions from the estimates of `Compare`; proofs of High
and Low transfer for gentle geometry. The subsequent rank, sky and cone
arguments are separate.

For High transfer, we first turn the hypotheses into the rich-window
package used for those estimates. Apply to fixed data to construct labels:

* For an approaching ray there is a linked companion on the graph,
  by matching at infinite terminal age.
* Uniqueness characterizes that companion as the lift of the true label
  by passing to the limit, and characterizes the first derivative limit.
  So we have a C¹ map on a section (start time fixed).
* All relevant limits through one derivative can now be identified,
  giving transfer on sections.
* Joint with varying start time, compose with finite-time dynamics to
  pass through a fixed section.

Weak transfer: the estimates now also identify the model companion,
without requiring high regularity or label derivative convergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open Bichar _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Strong hypotheses give rich windows -/

variable {h : Hy Sheet} {g : Hy Met} {h₀ : Sheet} {g₀ : Met} {U : Set (V 4)}
    {s t τ : Hy ℝ} {P ξ s₀ t₀ : ℝ} {e : Hy Phase} {e₀ : Phase}

lemma to_flow (hb : BaseLimit uf @g g₀ U) (hm : TendsCOn 2 uf @g g₀ U)
    (he : Through g₀ U s₀ e₀ t₀) :
    TendsCAt 1 uf (fun _ => inputs (ray g)) (inputs (ray g₀)) (s₀,e₀,t₀) :=
  (he.lives.tends le_rfl (by simp)
    (fun u hu => hm _ (he.mem u hu)) (fun u hu => hb.eventually_regular _ (he.mem u hu))).1

lemma select_flow {k : ℕ∞ω}
    (hf : TendsCAt k uf (fun _ => inputs (ray (Bichar.shift τ g))) (inputs (ray g₀)) (s₀,e₀,t₀))
    (hs : NearTime τ s₀ s) (ht : NearTime τ t₀ t) :
    TendsCAt k uf (fun _ e => ray g s e t) (fun e => ray g₀ s₀ e t₀) e₀ := by
  simpa only [inputs, ray_shift, sub_add_cancel] using
    ((tendsCAt_const hs.near.tendsto).prodMk
      (tendsCAt_id.prodMk (tendsCAt_const ht.near.tendsto))).andThen hf

lemma On.point (he : On h₀ g₀ s₀ e₀) :
    tx s₀ e₀.1 = h₀.pt s₀ (dir e₀) :=
  congrArg (fun e : Phase => tx s₀ e.1) he.eq

lemma to_rich (A : View h g Corr.unit τ)
    (hm : TendsCOn 2 uf (fun _ => Bichar.shift τ g) A.G A.U)
    (hb : ∀ s x, TendsCAt 3 uf (fun _ => Bichar.shift τ g) A.G (A.H.pt s x)) :
    Rich A where
  full he := select_flow (to_flow A.win.weak.toBaseLimit hm he)
  higher {y} {u} _ hy ht := by
    have he := A.through hy u
    have hh := he.lives.tends (k := 2) (by decide) (by decide) (l := uf)
      (gi := fun _ => Bichar.shift τ g)
      (fun t _ => by
        change TendsCAt _ _ _ _ (tx t (pRay A.G 0 y t).1)
        rw [(hy.push t).point]
        exact hb _ _)
      (fun t ht => A.win.weak.eventually_regular _ (he.mem t ht))
    exact (select_flow hh.1 (.center τ) ht).andThen (cd_normed he.lives.finish.2).tendsCAt

lemma move_metric {k : ℕ∞ω} {L : Hy ℝ} {a : ℝ} (hm : Move L 0 τ a)
    (hp : Ev (Bichar.shift L g = g))
    {z : V 4} (hg : TendsCAt k uf @g g₀ (z + tx a 0)) :
    TendsCAt k uf (fun _ => Bichar.shift τ g) (Bichar.shift a g₀) z := by
  obtain ⟨b,n,hb,hn⟩ := hm
  refine ((tends_translate hb.tendsto k z).andThen hg).congr ?_ EventuallyEq.rfl
  filter_upwards [tendsto_fst.eventually hp, tendsto_fst.eventually hn] with ⟨i,y⟩ hi hn
  rw [hn, add_zero]
  exact congrFun ((regionShift_periodic hi).zsmul (@n i) (@b i)).symm y

lemma high_valid (H : High h g h₀ g₀ ξ U) : Ev (h.Valid g) :=
  H.target.choose_spec.mono (by rintro _ ⟨_, _, _, h⟩; exact h.valid)

lemma high_win (H : High h g h₀ g₀ ξ U) :
    TracksWindow g Corr.unit h 0 g₀ h₀ U where
  valid := H.labeling.choose_spec.valid
  inside := H.inside
  weak := by
    simp only [Corr.shift_zero, Bichar.shift_zero]
    exact (plus_of_tends H.base H.metric).toWeak
  raw := (high_valid H).mono fun hv => hv.raw
  tracks z hz := by
    refine (H.sheet z hz).congr ?_ EventuallyEq.rfl
    filter_upwards [tendsto_fst.eventually (high_valid H)] with x hx
    rw [hx.raw.corrected_unit, shift_zero]

/-- Initial view in a High comparison. -/
def initial (H : High h g h₀ g₀ ξ U) : View h g Corr.unit 0 :=
  ⟨h₀, g₀, U, H.labeling.choose, ξ, high_win H, H.labeling.choose_spec⟩

lemma high_strong [RayAPI] (H : High h g h₀ g₀ ξ U) : Strong (initial H) where
  rich := to_rich _
    (by simp only [Bichar.shift_zero]; exact H.metric)
    (by simp only [Bichar.shift_zero]; exact H.better)
  all τ := by
    obtain ⟨B, hb⟩ := H.target
    obtain ⟨L, hp⟩ := ev_exists.mp hb
    have hr : Ev (Repeat g Corr.unit h L) :=
      hp.mono (by rintro _ ⟨_, _, ha⟩; exact ⟨ha.periodic, rfl⟩)
    have hc : Ev (L ∈ Ioc 0 B) :=
      (hr.mono fun h => h.1.pos).and (hp.mono And.left)
    have hg := hr.mono fun h => h.1.metric
    obtain ⟨a, _, hm⟩ := exists_move hc 0 τ
    obtain ⟨_, hL⟩ := H.labeling
    refine ⟨⟨_, _, _, _, _, (high_win H).move hm hr, shift_labeling hL _⟩, rfl,
      to_rich _ (fun _ hz => move_metric hm hg (H.metric _ hz)) ?_⟩
    intro s x
    apply move_metric hm hg (g₀ := g₀)
    change TendsCAt _ _ _ _ ((h₀.shift a).pt s x + tx a 0)
    rw [shift_pt]
    exact H.better ..

lemma high_low [RayAPI] (H : High h g h₀ g₀ ξ U) : Low h g Corr.unit where
  target := H.target.choose_spec.mono (by
    rintro _ ⟨_, _, _, h⟩; exact ⟨_, _, h, rfl⟩)
  freeze τ := by
    obtain ⟨B, _, _⟩ := (high_strong H).all τ
    exact ⟨_, _, _, ⟨_, _, B.label⟩, B.win.toWindow, B.win.tracks⟩

lemma begin_high [RayAPI] (H : High h g h₀ g₀ ξ U) (ha : RayHere h₀ g₀ U s₀ e₀)
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e) :
    Start (initial H) s s₀ e e₀ :=
  ⟨high_low H, .zero hs, he, ha⟩

lemma high_self (L : h₀.Labeling g₀ P ξ) :
    High h₀ g₀ h₀ g₀ ξ {z | Regular g₀ z} where
  labeling := ⟨_, L⟩
  target := ⟨P, .of_forall ⟨_, le_rfl, _, L⟩⟩
  inside s x _ := (L.valid.lives s x s).start.1
  base := baseLimit_self
    (isOpen_iff_mem_nhds.mpr fun _ hz => Regular.eventually hz)
    (fun _ hz => hz)
  metric _ hz := (Regular.cd hz).tendsCAt
  better s x := (L.cd s x).tendsCAt
  sheet _ hz := (L.valid.raw.reg_one _ hz).tendsCAt

lemma here (ha : h₀.Approaches g₀ s₀ e₀) :
    RayHere h₀ g₀ {z | Regular g₀ z} s₀ e₀ :=
  ⟨ha, fun _ ht => (ha.lives _ ht).finish.1⟩

/-! ## Existence of mated phases and C¹ label in a time section -/

def buddy (h : Sheet) (g : Met) (s : ℝ) (e : Phase) :=
  h.phase s (h.label g s e)

variable [RayAPI] [WedgeAPI] [BasinAPI]

section
variable (L : h₀.Labeling g₀ P ξ) (ha : h₀.Approaches g₀ s₀ e₀)
include L ha

omit [BasinAPI] in
lemma open_basin : ∀ᶠ z in 𝓝 (s₀,e₀), h₀.Approaches g₀ z.1 z.2 :=
  eventually_iff_near.mpr fun _ hz =>
    (begin_high (high_self L) (here ha) hz.fst hz.snd).approaches

omit [BasinAPI] in
lemma open_section : ∀ᶠ e in 𝓝 e₀, h₀.Approaches g₀ s₀ e :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (open_basin L ha)

lemma limit_mate {f₀ : Phase} (hm : Mate h₀ g₀ ξ s₀ e₀ f₀) :
    Tendsto (h₀.project g₀ s₀ e₀) atBot (𝓝 (dir f₀)) := by
  let S := begin_high (high_self L) (here ha) (.const s₀) (.const e₀)
  exact tendsto_iff_near.mpr fun _ ht =>
    S.project_near ((late_bot (.const s₀)).mpr ht) hm

lemma exists_link :
    ∃ D, Link h₀ g₀ ξ s₀ e₀ (buddy h₀ g₀ s₀ e₀) D := by
  obtain ⟨t, ht⟩ := exists_near (atBot : Filter ℝ)
  obtain ⟨f₀, D, hk, _, _⟩ :=
    (begin_high (high_self L) (here ha) (.const s₀) (.const e₀)).guess_link
      (high_strong _) ((late_bot (.const s₀)).mpr ht)
  have hl : h₀.label g₀ s₀ e₀ = dir f₀ := (limit_mate L ha hk.mate).limUnder_eq
  have hb : f₀ = buddy h₀ g₀ s₀ e₀ := by rw [buddy, hl]; exact hk.mate.on.eq
  subst f₀
  exact ⟨_, hk⟩

lemma buddy_mate : Mate h₀ g₀ ξ s₀ e₀ (buddy h₀ g₀ s₀ e₀) :=
  (exists_link L ha).choose_spec.mate

lemma label_eq : h₀.label g₀ s₀ e₀ = dir (buddy h₀ g₀ s₀ e₀) :=
  (limit_mate L ha (buddy_mate L ha)).limUnder_eq

lemma label_rad : rad (h₀.label g₀ s₀ e₀) = 1 := by rw [label_eq L ha, rad_dir]

lemma label_limit :
    Tendsto (h₀.project g₀ s₀ e₀) atBot (𝓝 (h₀.label g₀ s₀ e₀)) := by
  rw [label_eq L ha]
  exact limit_mate L ha (buddy_mate L ha)

end

lemma guess_profile (H : High h g h₀ g₀ ξ U) (ha : RayHere h₀ g₀ U s₀ e₀)
    (ht : Near atBot t) {D : Phase →L[ℝ] Phase}
    (hk : Link h₀ g₀ ξ s₀ e₀ (buddy h₀ g₀ s₀ e₀) D) :
    Profile (fun e => guess h g s₀ e t) e₀ (buddy h₀ g₀ s₀ e₀) D := by
  intro e he
  have S := begin_high H ha (.const s₀) he
  have hl := (late_bot (.const s₀)).mpr ht
  obtain ⟨hv, hd⟩ := S.guess_near (high_strong H) hl hk
  exact ⟨S.regular_guess hl, hv, hd⟩

section
variable (L : h₀.Labeling g₀ P ξ) (ha : h₀.Approaches g₀ s₀ e₀)
include L ha

lemma link :
    ContDiffAt ℝ 1 (buddy h₀ g₀ s₀) e₀ ∧
    Link h₀ g₀ ξ s₀ e₀ (buddy h₀ g₀ s₀ e₀) (fderiv ℝ (buddy h₀ g₀ s₀) e₀) := by
  choose! G hG using fun (e : Phase) (he : h₀.Approaches g₀ s₀ e) => exists_link L he
  obtain ⟨t, ht⟩ := exists_near (atBot : Filter ℝ)
  have he : ∀ᶠ e in 𝓝 e₀,
      Profile (fun f => guess h₀ g₀ s₀ f t) e (buddy h₀ g₀ s₀ e) (G e) :=
    (open_section L ha).mono fun e he =>
      guess_profile (high_self L) (here he) ht (hG e he)
  rw [(Profile.hasD he).fderiv]
  exact ⟨Profile.regular he, hG e₀ ha⟩

lemma diff_angle (v : Phase) :
    fderiv ℝ dir (buddy h₀ g₀ s₀ e₀) (fderiv ℝ (buddy h₀ g₀ s₀) e₀ v) =
      fderiv ℝ (h₀.label g₀ s₀) e₀ v :=
  d_exact ((link L ha).1.differentiableAt one_ne_zero) (diff_dir (buddy_mate L ha).on.ne)
    ((open_section L ha).mono fun _ he => (label_eq L he).symm) v

lemma buddy_kernel {v : Phase} (hv : fderiv ℝ (h₀.label g₀ s₀) e₀ v = 0) :
    fderiv ℝ (buddy h₀ g₀ s₀) e₀ v = 0 :=
  (buddy_mate L ha).on.detect ((link L ha).2.deriv v).horiz ((diff_angle L ha v).trans hv)

lemma quick_zero {v : Phase}
    (hv : Quick (0.001*ξ) (fun u => phaseD (pRay g₀) s₀ e₀ (s₀-u) v)) :
    fderiv ℝ (h₀.label g₀ s₀) e₀ v = 0 := by
  have he := (link L ha).2.deriv v
  have hz := he.unique L (w' := 0) ⟨he.mate, map_zero _, by simpa using hv⟩
  rw [← diff_angle L ha, hz, map_zero]

lemma par_eq {f₀ : Phase} (hf : h₀.Approaches g₀ s₀ f₀)
    (hp : Parallel g₀ ξ s₀ e₀ f₀) :
    h₀.label g₀ s₀ e₀ = h₀.label g₀ s₀ f₀ := by
  have hb := hp.left (buddy_mate L ha).tracks
  have he := (buddy_mate L hf).unique L ⟨(buddy_mate L ha).on, hb⟩
  rw [label_eq L ha, label_eq L hf, he]

end

/-! ## Transfer under High -/

lemma guess_tends (H : High h g h₀ g₀ ξ U) (ha : RayHere h₀ g₀ U s₀ e₀)
    (ht : Near atBot t) :
    TendsCAt 1 uf (fun _ e => guess h g s₀ e t) (buddy h₀ g₀ s₀) e₀ :=
  let ⟨hd, hk⟩ := link H.labeling.choose_spec ha.1
  Profile.tends hd (guess_profile H ha ht hk)

lemma guess_limit (L : h₀.Labeling g₀ P ξ) (ha : h₀.Approaches g₀ s₀ e₀) :
    TendsCAt 1 atBot (fun t e => guess h₀ g₀ s₀ e t) (buddy h₀ g₀ s₀) e₀ :=
  .of_near (link L ha).1 fun _ ht => guess_tends (high_self L) (here ha) ht

lemma residual_tends (H : High h g h₀ g₀ ξ U) (ha : RayHere h₀ g₀ U s₀ e₀)
    (ht : Near atBot t) :
    TendsCAt 1 uf (fun _ => residual g ξ s₀ t (buddy h g s₀)) 0 e₀ := by
  apply Profile.tends contDiffAt_const
  intro e he
  rw [fderiv_fun_const] -- zero
  have S := begin_high H ha (.const s₀) he
  refine via_deep (f := fun u => residual g ξ s₀ t (fun f => guess h g s₀ f u))
    ?_ (S.residual_guess (high_strong H) ht)
  filter_upwards [H.target.choose_spec, S.approaches,
    ((late_bot (.const s₀)).mpr ht).le] with i hL he ht
  obtain ⟨_, _, _, hL⟩ := hL
  exact tends_residual (he.lives _ ht) ((buddy_mate hL he).on.lives _) (guess_limit hL he)

lemma buddy_tends (H : High h g h₀ g₀ ξ U) (ha : RayHere h₀ g₀ U s₀ e₀) :
    TendsCAt 1 uf (fun _ => buddy h g s₀) (buddy h₀ g₀ s₀) e₀ := by
  refine Profile.tends (link H.labeling.choose_spec ha.1).1 (fun e he => ?_)
  refine via_deep (f := fun u f => guess h g s₀ f u) ?_
    ((deep_late s₀).mono fun _ ht =>
      Profile.of_tends (guess_tends H ha ((late_bot (.const s₀)).mp ht)) e he)
  filter_upwards [H.target.choose_spec, (begin_high H ha (.const s₀) he).approaches]
    with i hL he
  obtain ⟨_, _, _, hL⟩ := hL
  exact guess_limit hL he

/-! ### Restarts -/

section
variable {h : Sheet} {g : Met} {s u t : ℝ} {e : Phase}

omit [RayAPI] [WedgeAPI] [BasinAPI] in
lemma raw_trans (hu : Lives g s e u) (ht : Lives g s e t) :
    pRay g u (ray g s e u) t = pRay g s e t := by rw [pRay, hu.comp ht]; rfl

omit [WedgeAPI] [BasinAPI] in
lemma guess_restart (hv : h.Valid g) (hu : Lives g s e u) (ht : Lives g s e t) :
    pRay g s (guess h g s e t) u = guess h g u (ray g s e u) t := by
  rw [guess, guess, project, project, raw_trans hu ht, hv.invariant, hv.raw.step_comp]

omit [RayAPI] [WedgeAPI] [BasinAPI] in
lemma raw_approaches (ha : h.Approaches g s e) (hu : Lives g s e u) :
    h.Approaches g u (ray g s e u) :=
  approaches_normed.mp (approaches_change ha hu)

variable (L : h.Labeling g P ξ) (ha : h.Approaches g s e) (hu : Lives g s e u)
include L ha hu

lemma buddy_restart : pRay g s (buddy h g s e) u = buddy h g u (ray g s e u) := by
  have hb := (buddy_mate L ha).on
  have h₁ := (cd_p (hb.lives u)).continuousAt.tendsto.comp
    ((guess_limit L ha).tendsto_apply tendsto_const_nhds)
  have h₂ := (guess_limit L (raw_approaches ha hu)).tendsto_apply tendsto_const_nhds
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [eventually_le_atBot s] with t ht
  exact (guess_restart L.valid hu (ha.lives _ ht)).symm

lemma label_raw : h.label g u (ray g s e u) = h.labelAt g s e u := by
  rw [label_eq L (raw_approaches ha hu), ← buddy_restart L ha hu,
    labelAt, label_eq L ha, (buddy_mate L ha).on.turn]

lemma read_label : dir (pRay g u (buddy h g u (ray g s e u)) s) = h.label g s e := by
  rw [← buddy_restart L ha hu, (buddy_mate L ha).on.back, label_eq L ha]

omit ha [BasinAPI] [WedgeAPI] in
lemma read_project (ht : Lives g s e t) :
    dir (pRay g u (guess h g u (ray g s e u) t) s) = h.project g s e t := by
  have hon : On h g s (guess h g s e t) := on_phase L.valid ..
  rw [← guess_restart L.valid hu ht, hon.back, dir_guess L.valid]

lemma read_track (ht : Lives g s e t) (b : ℝ) :
    residual g b u t (buddy h g u) (ray g s e u) =
      Real.exp (0.7*b*(-t)) • (pRay g s e t - h.phase t (h.labelAt g s e t)) := by
  have hb := (buddy_mate L ha).on
  rw [residual, raw_trans hu ht, ← buddy_restart L ha hu,
    (hb.lives u).p_comp (hb.lives t), buddy, L.valid.invariant]
  rfl

end

/-! ### Joint convergence -/

def send (g : Met) (u : ℝ) (p : ℝ × Phase) := ray g p.1 p.2 u

def read (g : Met) (u : ℝ) (Y : Phase → Phase) (p : ℝ × Phase) :=
  dir (pRay g u (Y (send g u p)) p.1)

omit [RayAPI] [WedgeAPI] [BasinAPI] in
lemma send_self (g : Met) (u : ℝ) (e : Phase) : send g u (u,e) = e :=
  ray_self ..

section
variable (H : High h g h₀ g₀ ξ U) (ha : RayHere h₀ g₀ U s₀ e₀)
include H ha

omit [RayAPI] [WedgeAPI] [BasinAPI] in
lemma send_tends : TendsCAt 1 uf (fun _ => send g s₀) (send g₀ s₀) (s₀,e₀) :=
  ((tendsCAt_fst (p := (s₀,e₀))).prodMk (tendsCAt_snd.prodMk tendsCAt_fixed)).andThen
    (to_flow H.base H.metric (rayHere_through ha le_rfl))

lemma read_tends {Y : Hy (Phase → Phase)}
    (hy : TendsCAt 1 uf @Y (buddy h₀ g₀ s₀) e₀) :
    TendsCAt 1 uf (fun _ => read g s₀ Y)
      (fun p => h₀.label g₀ p.1 p.2) (s₀,e₀) := by
  have L := H.labeling.choose_spec
  have hs : TendsCAt 1 uf @Y (buddy h₀ g₀ s₀) (send g₀ s₀ (s₀,e₀)) := by rwa [send_self]
  have hb : On h₀ g₀ s₀ (buddy h₀ g₀ s₀ (send g₀ s₀ (s₀,e₀))) := by
    rw [send_self]; exact (buddy_mate L ha.1).on
  have hflow := to_flow H.base H.metric ((initial H).through hb s₀)
  have hp := (tendsCAt_fixed.prodMk
    (((send_tends H ha).andThen hs).prodMk tendsCAt_fst)).andThen hflow
  have hr : TendsCAt 1 uf (fun _ => read g s₀ Y) (read g₀ s₀ (buddy h₀ g₀ s₀)) (s₀,e₀) :=
    hp.andThen (g := fun _ => dir) (g₀ := dir) (by
      apply ContDiffAt.tendsCAt
      apply cd_dir
      exact (hb.push s₀).ne)
  refine hr.congr (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [open_basin L ha.1,
    (continuous_fst.tendsto (s₀,e₀) |>.prodMk_nhds
      ((continuous_snd.tendsto _).prodMk_nhds tendsto_const_nhds)).eventually
        (ha.1.lives _ le_rfl).eventually] with p ha hh
  exact read_label L ha hh

omit [BasinAPI] in
lemma read_joint {F : Hy (ℝ × Phase → Prop)}
    (hf : ∀ p : Hy (ℝ × Phase), Near (𝓝 (s₀,e₀)) p →
      Ev (∃ P ξ, h.Labeling g P ξ ∧ h.Approaches g p.1 p.2 ∧ Lives g p.1 p.2 s₀) → Ev (F p)) :
    ∀ᶠ z in uf ×ˢ 𝓝 (s₀,e₀), @F z.1 z.2 := by
  refine (eventually_prod_near F).mpr (fun p hp => hf p hp ?_)
  have S := begin_high H ha hp.fst hp.snd
  have hh := near_lives (high_win H).toWindow (.zero hp.fst) hp.snd (.zero (.const s₀))
    (rayHere_through ha le_rfl)
  filter_upwards [H.target.choose_spec, S.approaches, hh] with i hL he hh
  obtain ⟨_, _, _, hL⟩ := hL
  exact ⟨_, _, hL, he, hh⟩

lemma label_tends :
    TendsCAt 1 uf (fun _ (p : ℝ × Phase) => h.label g p.1 p.2)
      (fun p => h₀.label g₀ p.1 p.2) (s₀,e₀) := by
  refine (read_tends H ha (buddy_tends H ha)).congr
    (read_joint H ha (F := fun p => read g s₀ (buddy h g s₀) p = h.label g p.1 p.2)
      (fun _ _ hh => ?_)) EventuallyEq.rfl
  exact hh.mono (by rintro _ ⟨_, _, hL, he, hh⟩; exact read_label hL he hh)

lemma project_tends (ht : Near atBot t) :
    TendsCAt 1 uf (fun _ (p : ℝ × Phase) => h.project g p.1 p.2 t)
      (fun p => h₀.label g₀ p.1 p.2) (s₀,e₀) := by
  refine (read_tends H ha (Y := fun e => guess h g s₀ e t) (guess_tends H ha ht)).congr
    (read_joint H ha (F := fun p =>
      read g s₀ (fun e => guess h g s₀ e t) p = h.project g p.1 p.2 t)
      (fun _ hp hh => ?_)) EventuallyEq.rfl
  filter_upwards [hh, ((late_bot hp.fst).mpr ht).le] with i hh hi
  obtain ⟨_, _, hL, he, hh⟩ := hh
  exact read_project hL hh (he.lives _ hi)

def track (h : Sheet) (g : Met) (ξ t : ℝ) (p : ℝ × Phase) :=
  Real.exp (0.7*ξ*(-t)) •
    (pRay g p.1 p.2 t - h.phase t (h.labelAt g p.1 p.2 t))

lemma track_tends (ht : Near atBot t) : TendsCAt 1 uf (fun _ => track h g ξ t) 0 (s₀,e₀) := by
  have hr : TendsCAt 1 uf (fun _ => residual g ξ s₀ t (buddy h g s₀)) 0
      (send g₀ s₀ (s₀,e₀)) := by
    rw [send_self]
    exact residual_tends H ha ht
  refine ((send_tends H ha).andThen hr).congr
    (read_joint H ha (F := fun p =>
      residual g ξ s₀ t (buddy h g s₀) (send g s₀ p) = track h g ξ t p)
      (fun _ hp hh => ?_)) EventuallyEq.rfl
  filter_upwards [hh, ((late_bot hp.fst).mpr ht).le] with i hh hi
  obtain ⟨_, _, hL, he, hh⟩ := hh
  exact read_track hL he hh (he.lives _ hi) _

end

section
variable (H : High h g h₀ g₀ ξ U) (ha : RayHere h₀ g₀ U s₀ e₀)
    (hs : Near (𝓝 s₀) s) (he : Near (𝓝 e₀) e) (ht : Near atBot t)

omit [WedgeAPI] [BasinAPI] in
lemma high_weight (H : High h g h₀ g₀ ξ U) (s : Hy ℝ) :
    Usable (initial H) s (rise (0.001*ξ) s) :=
  (high_strong H).usable _ le_rfl
    (show 0.001*ξ ≤ 0.89*ξ by linarith only [H.labeling.choose_spec.gentle.pos])

include H ha hs he ht

lemma high_slow {v : Hy Phase} {v₀ : Phase} (hv : Near (𝓝 v₀) v)
    (hne : fderiv ℝ (h₀.label g₀ s₀) e₀ v₀ ≠ 0) :
    Near atTop (Real.exp (0.001*ξ*(-t)) * ‖(phaseD (ray g) s e t v).1‖) :=
  let S := begin_high H ha hs he
  from_rise hs (S.grows (S.seed hv) (high_weight H s) ((late_bot hs).mpr ht)
    (fun hq => hne (quick_zero H.labeling.choose_spec ha.1 hq)))

lemma high_sep {f : Hy Phase} {f₀ : Phase} (hb : RayHere h₀ g₀ U s₀ f₀)
    (hf : Near (𝓝 f₀) f) (hne : h₀.label g₀ s₀ e₀ ≠ h₀.label g₀ s₀ f₀) :
    Near atTop (Real.exp (0.001*ξ*(-t)) *
      dist (angle (ray g s e t).1) (angle (ray g s f t).1)) := by
  have S := begin_high H ha hs he
  have Sf := begin_high H hb hs hf
  have hw := high_weight H s
  have hl := (late_bot hs).mpr ht
  rcases S.sep Sf hw hl with h|h
  · exact (hne (par_eq H.labeling.choose_spec ha.1 hb.1 (S.parallel Sf hw hl h))).elim
  · simp only [dist_eq_norm]
    exact from_rise hs h.large

lemma high_tail [Graph.BarrierAPI] [Lor.PathTheory] : HighTail h g h₀ g₀ ξ s₀ e₀ s e t :=
  let S := begin_high H ha hs he
  let hstr := high_strong H
  ⟨S.upper hstr ht, S.lower hstr ht, S.jac hstr ht,
    high_slow H ha hs he ht, S.gap hstr ht⟩

end

theorem highAPI [Graph.BarrierAPI] [Lor.PathTheory] : GentleHighAPI where
  approaches H _ _ ha _ _ hs he := (begin_high H ha hs he).approaches
  label H _ _ ha := label_tends H ha
  project H _ _ ha _ ht := project_tends H ha ht
  track H _ _ ha _ ht := track_tends H ha ht
  tail H _ _ ha _ _ hs he _ ht := high_tail H ha hs he ht
  separates H _ _ _ ha hb hn _ _ _ hs he hf _ ht := high_sep H ha hs he ht hb hf hn

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.GentleProof.highAPI

/-! ## Fixed consequences -/

section
variable {h : Sheet} {g : Met} {s : ℝ} {e : Phase}
    (L : h.Labeling g P ξ) (ha : h.Approaches g s e)
include L ha

lemma label_cd :
    ContDiffAt ℝ 1 (fun p : ℝ × Phase => h.label g p.1 p.2) (s,e) :=
  (label_tends (high_self L) (here ha)).contDiffAt

lemma label_cd_slice : ContDiffAt ℝ 1 (h.label g s) e :=
  (label_cd L ha).comp e (contDiffAt_const.prodMk contDiffAt_id)

lemma label_diff : DifferentiableAt ℝ (h.label g s) e :=
  (label_cd_slice L ha).differentiableAt one_ne_zero

lemma project_limit :
    TendsCAt 1 atBot (fun t (p : ℝ × Phase) => h.project g p.1 p.2 t)
      (fun p => h.label g p.1 p.2) (s,e) :=
  .of_near (label_cd L ha) fun _ => project_tends (high_self L) (here ha)

lemma track_limit :
    TendsCAt 1 atBot (track h g ξ) 0 (s,e) :=
  .of_near contDiffAt_const fun _ => track_tends (high_self L) (here ha)

lemma slow {v : Phase} (hv : fderiv ℝ (h.label g s) e v ≠ 0) :
    Tendsto (fun t => Real.exp (0.001*ξ*(-t)) * ‖(phaseD (ray g) s e t v).1‖) atBot atTop :=
  tendsto_iff_near.mpr fun _ ht =>
    high_slow (high_self L) (here ha) (.const s) (.const e) ht (.const v) hv

omit [BasinAPI] in
lemma freq :
    Tendsto (fun t => Real.exp (0.9*ξ*(-t)) * mult g s e t) atBot (𝓝 0) ∧
    Tendsto (fun t => Real.exp (1.1*ξ*(-t)) * mult g s e t) atBot atTop :=
  let S := begin_high (high_self L) (here ha) (.const s) (.const e)
  let H := high_strong (high_self L)
  ⟨tendsto_iff_near.mpr fun _ => S.upper H, tendsto_iff_near.mpr fun _ => S.lower H⟩

lemma fast {v : Phase} (hv : fderiv ℝ (h.label g s) e v = 0) :
    Tendsto (fun t => Real.exp (0.7*ξ*(-t)) * ‖phaseD (pRay g) s e t v‖) atBot (𝓝 0) := by
  refine tendsto_iff_near.mpr fun t ht => ?_
  have he := Profile.of_tends (residual_tends (high_self L) (here ha) ht) _ (.const e)
  have hd := (he.der.clm_apply (.const v)).norm
  simp only [fderiv_zero, Pi.zero_apply, zero_apply, norm_zero] at hd
  refine hd.congr ?_
  filter_upwards [((late_bot (.const s)).mpr ht).le] with i hi
  rw [residualD (ha.lives _ hi) ((buddy_mate L ha).on.lives _) (link L ha).1,
    buddy_kernel L ha hv, map_zero, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

end

section
omit [RayAPI] [BasinAPI] [WedgeAPI]

lemma label_normed : h₀.label g₀ s₀ (normed e₀) = h₀.label g₀ s₀ e₀ := by
  have h : h₀.project g₀ s₀ (normed e₀) = h₀.project g₀ s₀ e₀ := by funext; simp [project]
  rw [label, label, h]

lemma label_scale {r : ℝ} (hr : 0 < r) :
    h₀.label g₀ s₀ (rescale r e₀) = h₀.label g₀ s₀ e₀ := by
  rw [← label_normed, normed_rescale hr, label_normed]

lemma approaches_scale (ha : h₀.Approaches g₀ s₀ e₀) {r : ℝ} (hr : 0 < r) :
    h₀.Approaches g₀ s₀ (rescale r e₀) := by
  rwa [← approaches_normed, normed_rescale hr, approaches_normed]

end

omit [RayAPI] [BasinAPI] [WedgeAPI] in
lemma label_on (hv : h₀.Valid g₀) (s : ℝ) (x : V 3) :
    h₀.label g₀ s (h₀.phase s x) = angle x := by
  unfold label
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun t => ?_)
  exact (((on_phase hv s x).pull t).trans (hv.angle_phase s x)).symm

lemma label_p (L : h₀.Labeling g₀ P ξ) (ha : h₀.Approaches g₀ s₀ e₀)
    (ht : Lives g₀ s₀ e₀ t₀) :
    h₀.label g₀ t₀ (pRay g₀ s₀ e₀ t₀) = h₀.labelAt g₀ s₀ e₀ t₀ :=
  label_normed.trans (label_raw L ha ht)

/-! ### Agreement -/

section
variable {g' : Met}

omit [RayAPI] [BasinAPI] [WedgeAPI] in
lemma same_p (ha : Through g₀ U s₀ e₀ t₀) (he : ∀ z ∈ U, g' =ᶠ[𝓝 z] g₀) :
    pRay g' s₀ e₀ t₀ = pRay g₀ s₀ e₀ t₀ :=
  congrArg normed (ha.congr he).2

omit [RayAPI] [BasinAPI] [WedgeAPI] in
lemma same_project (hv : h₀.Valid g₀) (hs : ∀ s x, g' =ᶠ[𝓝 (h₀.pt s x)] g₀)
    (ha : Through g₀ U s₀ e₀ t₀) (he : ∀ z ∈ U, g' =ᶠ[𝓝 z] g₀) :
    h₀.project g' s₀ e₀ t₀ = h₀.project g₀ s₀ e₀ t₀ := by
  have hs' (x : V 3) : Through g₀ {z | g' =ᶠ[𝓝 z] g₀} t₀ (h₀.phase t₀ x) s₀ := by
    refine ⟨hv.lives .., fun u _ => ?_⟩
    change tx u (pRay g₀ t₀ (h₀.phase t₀ x) u).1 ∈ _
    rw [((on_phase hv _ _).push u).point]
    exact hs _ _
  rw [project, project, same_p ha he, step, same_p (hs' _) (fun _ h => h)]
  rfl

lemma slice_jet (L : h₀.Labeling g₀ P ξ) (ha : h₀.Approaches g₀ s₀ e₀) :
    Tendsto (fun t => fderiv ℝ (fun e => h₀.project g₀ s₀ e t) e₀) atBot
      (𝓝 (fderiv ℝ (h₀.label g₀ s₀) e₀)) :=
  (((tendsCAt_fixed.prodMk tendsCAt_id).andThen (project_limit L ha)).fderiv_right
    (m := 0) (by simp)).tendsto_apply tendsto_const_nhds

lemma agree {P' ξ' : ℝ} (L : h₀.Labeling g₀ P ξ) (L' : h₀.Labeling g' P' ξ')
    (hs : ∀ s x, g' =ᶠ[𝓝 (h₀.pt s x)] g₀) (ha : h₀.Approaches g₀ s₀ e₀)
    (he : ∀ t ≤ s₀, g' =ᶠ[𝓝 (event g₀ s₀ e₀ t)] g₀) :
    h₀.Approaches g' s₀ e₀ ∧
    h₀.label g' s₀ e₀ = h₀.label g₀ s₀ e₀ ∧
    fderiv ℝ (h₀.label g' s₀) e₀ = fderiv ℝ (h₀.label g₀ s₀) e₀ := by
  have ho : IsOpen {z | g' =ᶠ[𝓝 z] g₀} :=
    isOpen_iff_mem_nhds.mpr fun _ hz => eventually_eventually_nhds.mpr hz
  have ht {t : ℝ} (h : t ≤ s₀) : Through g₀ {z | g' =ᶠ[𝓝 z] g₀} s₀ e₀ t := by
    refine ⟨ha.lives _ h, ?_⟩
    rw [uIcc_of_ge h]
    exact fun _ hu => he _ hu.2
  have ha' : h₀.Approaches g' s₀ e₀ := by
    refine ⟨fun _ h => ((ht h).congr fun _ h => h).1.lives, ha.defect.congr' ?_⟩
    filter_upwards [eventually_le_atBot s₀] with t h using
      congrArg _ (same_p (ht h) (fun _ h => h)).symm
  refine ⟨ha', tendsto_nhds_unique ((label_limit L' ha').congr' ?_) (label_limit L ha),
    tendsto_nhds_unique ((slice_jet L' ha').congr' ?_) (slice_jet L ha)⟩
  · filter_upwards [eventually_le_atBot s₀] with t h using
      same_project L.valid hs (ht h) (fun _ h => h)
  · filter_upwards [eventually_le_atBot s₀] with t h
    apply EventuallyEq.fderiv_eq
    filter_upwards [(tendsto_const_nhds.prodMk_nhds
      (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually ((ht h).eventually ho)] with e he
    exact same_project L.valid hs he (fun _ h => h)

end

/-! ## Weak comparison -/

lemma below (L : h₀.Labeling g₀ P ξ) (ha : h₀.Approaches g₀ s₀ e₀)
    {v : Phase} (hv : fderiv ℝ (h₀.label g₀ s₀) e₀ v = 0) :
    ∀ᶠ t in atBot, tempo h₀ g₀ s₀ t * ‖(phaseD (ray g₀) s₀ e₀ t v).1‖ ≤ 1 := by
  have he := (fast L ha hv).eventually (ge_mem_nhds zero_lt_one)
  have hf := (freq L (on_phase L.valid s₀ (angle 0)).approaches).2
  filter_upwards [he, hf.eventually (eventually_ge_atTop 1),
    eventually_le_atBot s₀, eventually_le_atBot 0] with t he hf ht h0
  have hu : tempo h₀ g₀ s₀ t ≤ Real.exp (0.7*ξ*(-t)) := by
    have hm := L.valid.raw.m_pos s₀ (angle 0) t
    unfold tempo
    rw [inv_le_comm₀ (Real.sqrt_pos_of_pos hm) (Real.exp_pos _),
      Real.le_sqrt (by positivity) hm.le, inv_pow, ← Real.exp_nat_mul,
      inv_eq_one_div, div_le_iff₀' (Real.exp_pos _)]
    apply hf.trans
    apply mul_le_mul_of_nonneg_right _ hm.le
    rw [Real.exp_le_exp, ← mul_assoc]
    gcongr 1
    · exact neg_nonneg.mpr h0
    · push_cast
      linarith only [L.gentle.pos]
  refine le_trans (mul_le_mul hu ?_ (norm_nonneg _) (Real.exp_pos _).le) he
  rw [← (ha.lives _ ht).p_phaseD_fst]
  exact le_max_left ..

variable {c : Hy Corr}

namespace Start
variable {A : View h g c τ} (S : Start A s s₀ e e₀)
include S

lemma weak_project (ht : Late s t) :
    Near (𝓝 (A.H.label A.G s₀ e₀)) (h.project g s e t) := by
  rw [label_eq A.label S.ray.1]
  exact S.project_near ht (buddy_mate A.label S.ray.1)

lemma weak_label :
    Near (𝓝 (A.H.label A.G s₀ e₀)) (h.label g s e) := by
  refine Deep.diag (f := h.project g s e) ((deep_late s).mono fun _ => S.weak_project) ?_
  filter_upwards [S.low.target, S.approaches] with i hL he
  obtain ⟨_, _, hL, _⟩ := hL
  exact label_limit hL he

lemma variation {v₀ : Phase} (hne : fderiv ℝ (A.H.label A.G s₀) e₀ v₀ ≠ 0)
    (v : Hy Phase)
    (hv : Near (𝓝 (fderiv ℝ normed e₀ v₀)) (fderiv ℝ (coat c s) e v)) :
    Ev (fderiv ℝ (h.label g s) e v ≠ 0) ∧
      ∀ t : Hy ℝ, Near atBot (t - τ) → Ev ((phaseD (Bichar.ray g) s e t v).1 ≠ 0) := by
  let z : Hy (ℝ → ℝ) := fun t => tempo h g s t * ‖(phaseD (Bichar.ray g) s e t v).1‖
  have hz {t : Hy ℝ} (ht : Late s t) : Near atTop (z t) :=
    S.grows hv S.usable ht (fun hq => hne (quick_zero A.label S.ray.1 hq))
  constructor
  · obtain ⟨b, hb⟩ := deep_late s
    have he : Ev (∀ t ≤ b, 1 < z t) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht => (hz (hb t ht)).ev (eventually_gt_atTop 1)
    filter_upwards [he, S.low.target, S.approaches] with i he hL ha
    intro hv
    obtain ⟨_, _, hL, _⟩ := hL
    obtain ⟨t, h, h'⟩ := ((eventually_le_atBot b).and (below hL ha hv)).exists
    exact (he t h).not_ge h'
  · intro t ht
    filter_upwards [(hz (S.time.late.mpr ht)).ev (eventually_gt_atTop 0)] with i hi
    intro he
    unfold z at hi
    rw [he, norm_zero, mul_zero] at hi
    exact lt_irrefl _ hi

end Start

section
omit [RayAPI] [WedgeAPI] [BasinAPI]

lemma coat_vert {c : Corr} {s : ℝ} {e : Phase} (hc : c.Regular 1 (tx s e.1))
    (hne : e.2 ≠ 0) (v : V 3) :
    fderiv ℝ (coat c s) e (0,v) =
      fderiv ℝ normed (c.dress s e) (0,fderiv ℝ (c.fwd (tx s e.1)) e.2 v) := by
  have hco : DifferentiableAt ℝ (coat c s) e :=
    ((cd_coat hc hne).comp e (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  obtain ⟨hf, hd⟩ := Filter.Eventually.self_of_nhds hc
  have hd : DifferentiableAt ℝ (c.fwd (tx s e.1)) e.2 :=
    ((hd _ hne).1.comp e.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  exact DFunLike.congr_fun
    ((hco.hasFDerivAt.comp e.2 (f := fun q => (e.1,q))
      ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))).unique
      ((diff_normed (dress_ne hf hne)).hasFDerivAt.comp e.2
        (f := fun q => (e.1,c.fwd (tx s e.1) q))
        ((hasFDerivAt_const ..).prodMk hd.hasFDerivAt))) v

lemma View.vert (A : View h g c τ) (hs : NearTime τ s₀ s) (he : Near (𝓝 e₀) e)
    (hm : tx s₀ e₀.1 ∈ A.U) (hp : e₀.2 ≠ 0)
    {v : Hy (V 3)} {v₀ : V 3} (hv : Near (𝓝 v₀) v) :
    Near (𝓝 (fderiv ℝ normed e₀ (0,v₀))) (fderiv ℝ (coat c s) e (0,v)) := by
  have hn := (((near_tx hs.near he.fst).prodMk he.snd).index_pair.map
    (A.win.weak.corr.vert _ hm _ hp)).clm_apply hv
  simp only [Corr.unit, fderiv_fun_id, ContinuousLinearMap.id_apply,
    Corr.shift, Bichar.shift, tx_shift, sub_add_cancel] at hn
  refine (((A.dress hs he hm hp).map_nhds
    ((cd_normed (n := 1) hp).continuousAt_fderiv one_ne_zero)).clm_apply
      ((Near.const 0).prodMk hn)).congr ?_
  filter_upwards [A.regular hs he.fst hm, he.snd.ev (eventually_ne_nhds hp)] with i hc hne
  exact (coat_vert hc hne _).symm

end

omit [RayAPI] [WedgeAPI] [BasinAPI] in
/-- Transfer of vertical transversality by testing on convergent variations. -/
lemma vert_test {F : Hy (Phase →L[ℝ] V 3)} (he : Near (𝓝 e₀) e)
    (hf : ∀ (v : Hy (V 3)) (v₀ : V 3), Near (𝓝 v₀) v → v₀ ≠ 0 → e₀.2 ⬝ᵥ v₀ = 0 →
      Ev (F (0,v) ≠ 0)) :
    Ev (∀ v, e.2 ⬝ᵥ v = 0 → F (0,v) = 0 → v = 0) := by
  refine ev_forall.mpr (fun v => ev_imp.mpr (fun hp => ev_imp.mpr (fun hv => ?_)))
  by_contra hn
  obtain ⟨v₀, hne, hnear⟩ := extract_unit ((ev_not.mpr hn).mono fun h => norm_pos_iff.mpr h)
  have hh : Near (𝓝 (e₀.2 ⬝ᵥ v₀)) (e.2 ⬝ᵥ (‖v‖⁻¹ • v)) :=
    (he.snd.prodMk hnear).map_nhds (f := fun p => p.1 ⬝ᵥ p.2) (by fun_prop)
  refine ev_not.mp (hf _ _ hnear hne (hh.eq_of_const (hp.mono fun h => by
    rw [dotProduct_smul, h, smul_zero]))) ?_
  filter_upwards [hv] with i hi
  simpa using (F.map_smul ‖v‖⁻¹ (0,v)).trans (by rw [hi, smul_zero])

namespace Start
variable {A : View h g c τ} (S : Start A s s₀ e e₀)
include S

lemma rank (hr : A.H.SkyRank A.G s₀ e₀) : Ev (h.SkyRank g s e) := by
  refine vert_test (F := fderiv ℝ (h.label g s) e) S.phase fun v v₀ hv hn hz =>
    (S.variation (fun h => hn (hr v₀ hz h)) (0,v) ?_).1
  have ht := S.through le_rfl
  exact A.vert S.time S.phase ht.start ht.lives.start.2 hv

lemma angular (ht : Late s t) {x : Hy (V 3)} (hx : Ev (rad x = 1))
    {x₀ : V 3} (hn : Near (𝓝 x₀) x) (hne : x₀ ≠ A.H.label A.G s₀ e₀)
    {ε : ℝ} (hε : 0 < ε) :
    Ev (|h.gap (event g s e t)| < ε * dist (dir (pRay g s e t)) (h.step g s x t)) := by
  have hr := (hn.map_nhds continuous_rad.continuousAt).eq_of_const hx
  have Sf := S.other (near_phase A.win.ordinary S.time hr hn) (on_phase A.valid ..)
  rcases S.sep Sf S.usable ht with hc|hd
  · have he := par_eq A.label S.ray.1 Sf.ray.1 (S.parallel Sf S.usable ht hc)
    rw [label_on A.valid, angle_eq hr] at he
    exact (hne he.symm).elim
  filter_upwards [S.valid, hd.ratio ε hε] with i hv hh
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hh
  rw [event, gap_defect, ← Real.norm_eq_abs]
  refine le_trans ?_ (le_max_left ..)
  change _ ≤ ‖(h.defect t (pRay g s e t)).1 - (h.defect t (pRay g s (h.phase s x) t)).1‖
  rw [hv.invariant, hv.defect_phase, Prod.fst_zero, sub_zero]
  exact le_rfl

lemma tail {R : ℝ} (short : A.H.defect s₀ (normed e₀) ≠ 0 →
    ∀ t : Hy ℝ, Near atTop (t - τ) → ¬ Ev (Through g (shell 0 R) s e t)) :
    Tail R h g c τ A.H A.G s e s₀ e₀ where
  label := S.weak_label
  project _ ht := S.weak_project (S.time.late.mpr ht)
  defect _ ht := S.defect (S.time.late.mpr ht)
  rank := S.rank
  variation := S.variation
  angular _ ht _ hx _ hn hne _ := S.angular (S.time.late.mpr ht) hx hn hne
  short := short

end Start

theorem lowAPI : GentleLowAPI where
  low hw ht := low hw ht
  sticks H _ _ ha hd := sticks H ha hd
  local_tail := by
    intro h g c H τ h₀ g₀ U hw s e s₀ e₀ ha hs he
    obtain ⟨P, ξ, L⟩ := hw.labeling
    let A : View h g c τ := ⟨h₀, g₀, U, P, ξ,
      ⟨hw.window, (low_valid H).mono (fun h => h.raw), hw.tracks⟩, L⟩
    have S : Start A s s₀ e e₀ := ⟨H, hs, he, ha⟩
    refine ⟨S.approaches, S.tail (fun _ _ _ hh => ?_)⟩
    obtain ⟨_, ht⟩ := hh.exists
    exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (ht.start.1.trans ht.start.2)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.GentleProof.lowAPI

lemma rank_open (L : h₀.Labeling g₀ P ξ) :
    IsOpen {p : ℝ × Phase | h₀.Approaches g₀ p.1 p.2 ∧ h₀.SkyRank g₀ p.1 p.2} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  change ∀ᶠ q in 𝓝 p, h₀.Approaches g₀ q.1 q.2 ∧ h₀.SkyRank g₀ q.1 q.2
  refine eventually_iff_near.mpr fun _ hn => ?_
  have S := begin_high (high_self L) (here hp.1) hn.fst hn.snd
  exact S.approaches.and (S.rank hp.2)

/-! ## Arena windows -/

variable {R : ℝ} {A : View h g c τ}

structure Hall (A : View h g c τ) (R : ℝ) : Prop where
  rolls : Rolls R h g c
  arena : A.H.Arena A.G A.P R A.ξ
  subset : shell 0 R ⊆ A.U

section
omit [RayAPI] [WedgeAPI] [BasinAPI]

lemma rolls_low (hr : Rolls R h g c) : Low h g c where
  target := hr.target.mono (by rintro _ ⟨_, _, H, hp⟩; exact ⟨_, _, H.labeling, hp⟩)
  freeze τ := by
    obtain ⟨_, _, hw⟩ := hr.freeze τ
    obtain ⟨_, _, H⟩ := hw.arena
    obtain ⟨_, _, hw'⟩ := hw.window
    exact ⟨_, _, _, ⟨_, _, H.labeling⟩, hw', hw.tracks⟩

lemma open_hall (hr : Rolls R h g c) (hw : ArenaWindow R h g c τ h₀ g₀) :
    ∃ A : View h g c τ, Hall A R ∧ h₀ = A.H ∧ g₀ = A.G := by
  obtain ⟨_, _, H⟩ := hw.arena
  obtain ⟨_, hu, hw'⟩ := renew (low_valid (rolls_low hr)) hw.toShellWindow
  exact ⟨⟨_, _, _, _, _, hw', H.labeling⟩, ⟨hr, H, hu⟩, rfl, rfl⟩

end

namespace Hall
variable (H : Hall A R)
include H

omit [RayAPI] [WedgeAPI] [BasinAPI] in
lemma window : ArenaWindow R h g c τ A.H A.G where
  arena := ⟨_, _, H.arena⟩
  window := ⟨_, H.subset, A.win.toWindow⟩
  tracks := A.win.tracks

variable (hs : NearTime τ s₀ s) (he : Near (𝓝 e₀) e) (hx : rad e₀.1 ≤ R) (hp : e₀.2 ≠ 0)
include hs he hx hp

omit [RayAPI] [WedgeAPI] in
lemma start : Start A s s₀ e e₀ :=
  ⟨rolls_low H.rolls, hs, he, H.arena.approaches _ hx hp,
    fun _ ht => H.subset (H.arena.through_past hx hp _ ht).finish⟩

omit [RayAPI] [WedgeAPI] in
lemma bound_future (hne : A.H.defect s₀ (normed e₀) ≠ 0) :
    ∃ b : ℝ, Ev (∀ t, Through g (shell 0 R) s e t → t - τ ≤ b) := by
  obtain ⟨u, hu, _, _, hn⟩ := H.arena.escape hx hp hne
  obtain ⟨b, hb⟩ := exists_gt u
  have ht := NearTime.global τ b
  have hh := mt (pass_through H.window.toShellWindow hp hs he ht) (hn b hb)
  refine ⟨b, ?_⟩
  filter_upwards [hs.before ht (hu.trans_lt hb), ev_not.mpr hh] with i hs hh t he
  exact sub_le_iff_le_add.mpr (le_of_not_ge
    (fun h => hh (he.sub (Icc_subset_uIcc ⟨hs.le, h⟩))))

lemma tail : Tail R h g c τ A.H A.G s e s₀ e₀ := by
  refine (H.start hs he hx hp).tail (fun hn t ht he' => ?_)
  obtain ⟨b, hb⟩ := H.bound_future hs he hx hp hn
  obtain ⟨_, he, hb, ht⟩ := (he'.and (hb.and (ht.ev (eventually_gt_atTop b)))).exists
  exact ht.not_ge (hb _ he)

end Hall

lemma arena_tail (hr : Rolls R h g c) (hw : ArenaWindow R h g c τ h₀ g₀)
    (hs : NearTime τ s₀ s) (he : Near (𝓝 e₀) e) (hx : Ev (rad e.1 ≤ R)) (hp : e₀.2 ≠ 0) :
    Tail R h g c τ h₀ g₀ s e s₀ e₀ := by
  obtain ⟨_, H, rfl, rfl⟩ := open_hall hr hw
  exact H.tail hs he ((he.fst.map_nhds continuous_rad.continuousAt).le (.const R) hx) hp

omit [WedgeAPI] [BasinAPI] in
theorem arenaWindowAPI : ArenaWindowAPI where
  recenter hw ht := arena_recenter hw ht
  fixed H := by
    have hw := high_win (high_self H.labeling)
    exact { arena := ⟨_, _, H⟩
            window := ⟨_, H.setting.setup.regular, hw.toWindow⟩
            tracks := hw.tracks }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.GentleProof.arenaWindowAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof
