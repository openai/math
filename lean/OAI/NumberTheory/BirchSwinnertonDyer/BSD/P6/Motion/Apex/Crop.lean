module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Body
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space.RankLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-!
Intersection with a fixed subspace; projection to a fixed quotient.
Limit of normalized log volume of sums.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
open Filter _root_.CategoryTheory CategoryTheory P3.Vol Ban Probe RAb P3.Precision
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated] {W X Y : Ban ℝ P}
namespace Body

section Padded
variable {l : ℕ} (S : Fin (l+1) → W.Space)

omit [P.Saturated] in
private lemma desc_image (f : X ⟶ W) (g : Y ⟶ W) :
    ((X.prod Y).ball 1).image (desc f g).hom =
      (X.ball 1).image f.hom + (Y.ball 1).image g.hom := by
  rw [← Part.image_add_prod, ← Part.image_prodMap, ← Part.image_comp]
  rfl

private def core : W.obj.Part := ∑ i, (S i).part ⊓ W.ball 1

private lemma sup_fin {C : Type*} [CompleteLattice C] (s : Fin (l+1) → C) :
    s 0 ⊔ (⨆ i : Fin l, s i.succ) = ⨆ i, s i := by
  refine le_antisymm (sup_le (le_iSup s 0) (iSup_le fun _ => le_iSup s _))
    (iSup_le fun i => ?_)
  cases i using Fin.cases with
  | zero => exact le_sup_left
  | succ i => exact le_sup_of_le_right (le_iSup (fun i : Fin l => s i.succ) i)

private lemma core_rep :
    ∃ X : Ban ℝ P, ∃ f : X ⟶ W,
      range f = ⨆ i, S i ∧ (X.ball 1).image f.hom = core S := by
  induction l with
  | zero =>
    exact ⟨_, (S 0).ι, by simp, by simp [core,Space.image_ball]⟩
  | succ l ih =>
    obtain ⟨X,f,e,b⟩ := ih (fun i => S i.succ)
    refine ⟨_, desc (S 0).ι f, ?_, ?_⟩
    · rw [range_desc, e, Space.range_ι]
      exact sup_fin S
    · rw [desc_image,b,Space.image_ball]
      exact (Fin.sum_univ_succ fun i => (S i).part ⊓ W.ball 1).symm

omit [P.Saturated] in
private lemma heap_core (n) :
    (heap (fun i => padded (S i) n)).part = core S + (l+1) • (tiny W n).part := by
  rw [heap_part]
  change (∑ i, ((S i).part ⊓ W.ball 1 + (tiny W n).part)) = _
  simp [core, Finset.sum_add_distrib]

private lemma strip (fw : W.Finite) (A : W.obj.Part) (B T : Body W)
    (e : B.part = A + (l+1) • T.part)
    (c : h A T.part ≠ ∞) :
    let t := (h A T.part).toReal
    t ≤ B.v - T.v ∧ B.v - T.v ≤ t + W.dim * Real.log (l+2) := by
  dsimp
  constructor
  · have h := fw.lc.pad_sub_volAt W.ballOrigin A T.part
    have le : A - T.part ≤ B.part := by
      rw [sub_eq_add_neg,T.disk.neg,e,succ_nsmul]
      exact add_le_add le_rfl (Part.le_add_r ..)
    rw [le_sub_iff_add_le, ← EReal.coe_le_coe_iff,EReal.coe_add,
      coe_v _ fw,coe_v _ fw,EReal.coe_ennreal_toReal c]
    exact h.trans (volAt_mono _ le)
  · let z := Real.log (l+2)
    have h : B.tax (T.swell z) ≤ (h A T.part).toReal := by
      apply ENNReal.toReal_mono c
      rw [e, T.swell_log (by positivity : 0 < (l+2:ℝ)),
        show (l+2 : ℝ) = (↑((l+1)+1 : ℕ) : ℝ) by push_cast; ring,
        T.disk.dilate_natCast,succ_nsmul' _ (l+1)]
      exact (h_add_add_le ..).trans (by simp)
    linarith only [h,B.padding_left (T.swell z) fw,T.swell_v fw z]

lemma score_pad_limit (fw : W.Finite) :
    Tendsto (fun n => (heap fun i => padded (S i) n).score n) atTop
      (𝓝 (⨆ i, S i).dim) := by
  let c (n : ℕ) := h (core S) (tiny W n).part
  obtain ⟨X,f,r,b⟩ := core_rep S
  have eq (n : ℕ) : c n = ocost f (-n) := by
    rw [ocost_preimage, ← h_image,b]; rfl
  have hf := rk_ne_top' fw f
  have t : Tendsto (fun n => (c n).toReal / n) atTop (𝓝 (⨆ i, S i).dim) := by
    simp_rw [eq, ← r, ← toReal_rk]
    exact (ocost_limit_toReal hf).comp tendsto_natCast_atTop_atTop
  let d := W.dim * Real.log (l+2)
  have t' := t.add (tendsto_const_nhds.div_atTop
    (a := d) (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at t'
  have both (n : ℕ) (hn : 0 < n) :
      let a := (heap fun i => padded (S i) n).score n
      (c n).toReal / n ≤ a ∧ a ≤ (c n).toReal / n + d / n := by
    have cn : c n ≠ ∞ := (eq n).symm ▸ ocost_ne_top_of_rk_ne_top hf _
    have h := strip fw _ _ _ (heap_core S n) cn
    have ev : (tiny W n).v = W.dim * (-n : ℝ) := ball_v fw _
    rw [ev] at h
    have : 0 < (n:ℝ) := by exact_mod_cast hn
    dsimp [score]
    field_simp
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' t t'
    ((eventually_gt_atTop 0).mono fun n hn => (both n hn).1)
    ((eventually_gt_atTop 0).mono fun n hn => (both n hn).2)

end Padded

/-! ## Intersection and projection -/

variable (A B : Body W) (S : W.Space)

def inside : Body S.obj where
  part := A.part.preimage S.ι.hom
  disk := A.disk.preimage _
  lower := by
    obtain ⟨a,ha,h⟩ := A.lower
    exact ⟨a,ha, Part.preimage_mono _ h⟩
  upper := by
    obtain ⟨a,ha,h⟩ := A.upper
    exact ⟨a,ha, Part.preimage_mono _ h⟩

def project : Body S.quot where
  part := A.part.image S.π.hom
  disk := A.disk.image _
  lower := by
    obtain ⟨a,ha,h⟩ := A.lower
    exact ⟨a/2, half_pos ha,
      (S.quot_le_image (half_lt_self ha)).trans (Part.image_mono _ h)⟩
  upper := by
    obtain ⟨a,ha,h⟩ := A.upper
    exact ⟨a,ha, (Part.image_mono _ h).trans (S.image_le_quot _)⟩

lemma inside_tax (fw : W.Finite) : (A.inside S).tax (B.inside S) ≤ A.tax B :=
  ENNReal.toReal_mono (A.fcost B fw) (h_preimage_le ..)

lemma project_tax (fw : W.Finite) : (A.project S).tax (B.project S) ≤ A.tax B :=
  ENNReal.toReal_mono (A.fcost B fw) (h_image_le ..)

variable {A} {n l : ℕ}

omit [P.Saturated] in
lemma Size.inside (h : A.Size n) : (A.inside S).Size n :=
  ⟨Part.preimage_mono _ h.low, Part.preimage_mono _ h.hi⟩

lemma Size.project_low (h : A.Size n) :
    S.quot.ball (Real.exp (-n-1 : ℝ)) ≤ (A.project S).part :=
  (S.quot_le_image (Real.exp_lt_exp.mpr (by linarith))).trans (Part.image_mono _ h.low)

lemma heap_project_frame (f : Fin (l+1) → Body W) (h : ∀ i, (f i).Size n) :
    (heap fun i => (f i).project S).Frame n l :=
  heap_frame _ (fun i => (h i).project_low S)
    (fun i => (Part.image_mono _ (h i).hi).trans (S.image_le_quot _))

omit [P.Saturated] in
private lemma pre_add (M N : W.obj.Part) (h : M ≤ S.part) :
    (M+N).preimage S.ι.hom = M.preimage S.ι.hom + N.preimage S.ι.hom := by
  refine le_antisymm ?_ (Part.image_le_iff_le_preimage.mp ?_)
  · intro U x hx
    refine (Part.add_apply ..).mpr (((Part.add_apply ..).mp hx).mono ?_)
    rintro V b ⟨u,v,hu,hv,e⟩
    obtain ⟨w,rfl⟩ := (S.part_iff _).mp (h hu)
    refine ⟨w, S.obj.obj.res b x - w, hu, ?_, add_sub_cancel ..⟩
    rw [Part.preimage_apply,S.ι.hom.app_sub,← S.ι.hom.natural,← e,add_sub_cancel_left]
    exact hv
  · rw [Part.image_add]
    exact add_le_add (Part.image_le_iff_le_preimage.mpr le_rfl)
      (Part.image_le_iff_le_preimage.mpr le_rfl)

private lemma inside_padded (n) (K : W.Space) (h : K ≤ S) :
    (padded K n).inside S = padded (K.pull S.ι) n := by
  apply Body.ext
  change (pad K n).preimage _ = pad _ n
  rw [pad,pad,pre_add S _ _ (inf_le_left.trans (Space.part_le_part.mpr h)), Space.part_pull]
  rfl

lemma score_inside_limit (fw : W.Finite) (K : Fin (l+1) → W.Space) (h : ∀ i, K i ≤ S) :
    Tendsto (fun n => (heap fun i => (padded (K i) n).inside S).score n) atTop
      (𝓝 (⨆ i, K i).dim) := by
  let L i := (K i).pull S.ι
  have e (i) : (L i).push S.ι = K i := (S.push_pull_ι _).trans (inf_eq_right.mpr (h i))
  have e' : (⨆ i, K i).dim = (⨆ i, L i).dim := by
    have r : (⨆ i, K i) = (⨆ i, L i).push S.ι := by rw [Space.push_iSup]; simp_rw [e]
    rw [r,← Space.toReal_rank, Space.rank_push_ι, Space.toReal_rank]
  simp_rw [fun i n => inside_padded S n (K i) (h i), e']
  exact score_pad_limit L (S.finite fw)

private lemma project_padded (n) (K : W.Space) (h : K ≤ S) :
    ((padded K n).project S).part ≤ (tiny S.quot n).part := by
  have le : (K.part ⊓ W.ball 1).image S.π.hom ≤ ⊥ := by
    rw [Part.image_le_iff_le_preimage, ← part_ker, S.ker_π]
    exact inf_le_left.trans (Space.part_le_part.mpr h)
  change (pad K n).image _ ≤ _
  rw [pad, Part.image_add, bot_unique le, Part.bot_add]
  exact S.image_le_quot _

private lemma score_mono (fw : W.Finite) (h : A.part ≤ B.part) :
    A.score n ≤ B.score n :=
  add_le_add le_rfl (div_le_div_of_nonneg_right (v_le _ _ fw h) (by positivity))

private lemma score_ball (fw : W.Finite) (a : ℝ) :
    Tendsto (fun n : ℕ => (ball W (-n+a)).score (n : ℕ)) atTop (𝓝 0) := by
  refine (tendsto_const_nhds.div_atTop (a := W.dim*a)
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold score
  rw [ball_v fw]
  field_simp
  ring

lemma score_project_limit (fw : W.Finite) (K : Fin (l+1) → W.Space) (h : ∀ i, K i ≤ S) :
    Tendsto (fun n => (heap fun i => (padded (K i) n).project S).score n) atTop (𝓝 0) := by
  have fq := S.finite_quot fw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (score_ball fq (-1)) (score_ball fq l)
    (fun n => score_mono _ fq ?_) (fun n => score_mono _ fq ?_)
  · exact (heap_project_frame S _ (fun _ => padded_size ..)).low
  · rw [ball_part,Real.exp_add,mul_comm]
    exact (heap_hi _ (Real.exp_pos _).le (fun i => project_padded S n _ (h i))).trans
      (S.quot.gauge.ball_mono (mul_le_mul_of_nonneg_right (Real.add_one_le_exp l) (Real.exp_pos _).le))

end Body

/-! ## Limits of tuple scores -/

open Body

abbrev Row := ℕ × ℕ
abbrev season : Filter Row := atTop.curry atTop

lemma precision : Tendsto Prod.snd season atTop := by
  intro s h
  change ∀ᶠ _k : ℕ in atTop, s ∈ atTop
  exact .of_forall fun _ => h

/-- MS condition body-approx for the plain bodies, in tax form. -/
def ModelsBody (S : W.Space) (A : Row → Body W) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ r in season,
    let B := padded S r.2
    (A r).tax B / r.2 ≤ ε ∧ B.tax (A r) / r.2 ≤ ε

omit [P.Saturated] in
lemma models (S : W.Space) (A : Row → Body W)
    (h : Approx S atTop (fun k n => (A (k,n)).part)) : ModelsBody S A := by
  intro ε hε
  have h' : ∀ᶠ r in season,
      Probe.h (pad S r.2) (A r).part / r.2 ≤ ENNReal.ofReal ε ∧
      Probe.h (A r).part (pad S r.2) / r.2 ≤ ENNReal.ofReal ε :=
    h _ (by positivity)
  filter_upwards [h'] with r hr
  have le {a : ℝ≥0∞} (g : a / r.2 ≤ ENNReal.ofReal ε) : a.toReal / r.2 ≤ ε := by
    simpa [ENNReal.toReal_div, ENNReal.toReal_ofReal hε.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top g
  exact ⟨le hr.2, le hr.1⟩

omit [P.Saturated] in
lemma models_tiny : ModelsBody ⊥ (fun r => tiny W r.2) := by
  intro ε hε
  filter_upwards with r
  have e : (padded (⊥ : W.Space) r.2).part = (tiny W r.2).part := pad_bot _
  simp [tax,e,hε.le]

/-- A crop for observation (including no crop at all). -/
structure Crop (W X : Ban ℝ P) where
  act : Body W → Body X
  mild : ∀ A B, (act A).tax (act B) ≤ A.tax B
  frame : ∀ {l n : ℕ} (f : Fin (l+1) → Body W), (∀ i, (f i).Size n) →
    (heap (act ∘ f)).Frame n l

namespace Crop

variable {l n : ℕ}

def plain (W : Ban ℝ P) : Crop W W :=
  ⟨id, fun _ _ => le_rfl, fun f => heap_frame_of_size f⟩

def inside (fw : W.Finite) (S : W.Space) : Crop W S.obj :=
  ⟨fun A => A.inside S, fun A B => A.inside_tax B S fw,
    fun _ h => heap_frame_of_size _ (fun i => (h i).inside S)⟩

def project (fw : W.Finite) (S : W.Space) : Crop W S.quot :=
  ⟨fun A => A.project S, fun A B => A.project_tax B S fw, heap_project_frame S⟩

def score (c : Crop W X) (n : ℕ) (A : Fin (l+1) → Body W) :=
  (heap (c.act ∘ A)).score n

variable (c : Crop W X) (fx : X.Finite)
include fx

lemma score_bound (A : Fin (l+1) → Body W) (h : ∀ i, (A i).Size n) :
    |c.score n A| ≤ X.dim * (2*l+3) :=
  (c.frame A h).score_bound fx

lemma compare (A B : Fin (l+1) → Body W) {δ : ℝ}
    (h : ∀ i, (A i).tax (B i) / n ≤ δ) :
    c.score n A ≤ c.score n B + (l+1)*δ :=
  score_heap_le _ fx _ (fun i => (div_le_div_of_nonneg_right
    (c.mild _ _) (by positivity)).trans (h i))

lemma limit (K : Fin (l+1) → W.Space) (A : Row → Fin (l+1) → Body W)
    (h : ∀ i, ModelsBody (K i) (fun r => A r i)) {x : ℝ}
    (t : Tendsto (fun n => c.score n (fun i => padded (K i) n)) atTop (𝓝 x)) :
    Tendsto (fun r => c.score r.2 (A r)) season (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let δ : ℝ := ε/2 / (l+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have : (l+1) * δ = ε/2 := by unfold δ; field_simp
  filter_upwards [precision.eventually (Metric.tendsto_nhds.mp t _ (half_pos hε)),
    eventually_all.mpr (fun i => h i δ hδ)] with r hr le
  let B i := padded (K i) r.2
  rw [Real.dist_eq,abs_lt] at hr ⊢
  constructor
  · linarith only [hr.1, this, c.compare fx B (A r) (fun i => (le i).2)]
  · linarith only [hr.2, this, c.compare fx (A r) B (fun i => (le i).1)]

end Crop

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex
