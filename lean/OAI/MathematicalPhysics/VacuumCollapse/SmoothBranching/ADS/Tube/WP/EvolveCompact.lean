module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.EvolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Smooth field compactness and Picard iteration on a slab

Representatives are smooth everywhere. To discuss limits or
parameter-continuity of the solutions as smooth fields we use
a canonical smooth extension from the slab. We apply this to formulate
an iteration criterion for smooth convergence under tame estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WP

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Extensions
open scoped RealArith

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {I : Type} {l : Filter I}

open ContinuousLinearMap

lemma cast_inf (k : ℕ) : (k:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤)

def inMap (p : V 3 × ℝ) : V 4 := tx (topTime - p.2) p.1

def outMap (x : V 4) : V 3 × ℝ := (sp x,topTime-x 0)

lemma cd_in : ContDiff ℝ ∞ inMap :=
  (txCLE 3).contDiff.comp ((contDiff_const.sub contDiff_snd).prodMk contDiff_fst)

lemma cd_out : ContDiff ℝ ∞ outMap :=
  (txCLE 3).symm.contDiff.snd.prodMk (contDiff_const.sub (txCLE 3).symm.contDiff.fst)

variable [Setup] [UIdx]

def stage (f : Fld E) : V 3 × ℝ → E :=
  Seeley.extend (trim f ∘ inMap)

/-- Extend a quiet field (first trimmed below) across the top. -/
def canon (f : Fld E) : Fld E :=
  stage f ∘ outMap

variable {f g : Fld E} {u : I → Fld E}

lemma canon_eq (hf : Quiet f) : slab.EqOn (canon f) f := by
  intro x hx
  have he : inMap (outMap x) = x := by simp [inMap,outMap]
  exact (Seeley.extend_nonneg (p := outMap x) (f := trim f ∘ inMap)
    (sub_nonneg.mpr hx.2)).trans (by rw [Function.comp_apply,he,hf.trim_ge hx.1])

lemma canon_congr (he : slab.EqOn f g) : canon f = canon g := by
  refine funext fun x => Seeley.extend_congr fun t ht => ?_
  generalize hy : inMap ((outMap x).1, t) = y
  change trim f _ = trim g _
  rw [hy]
  rcases le_total (y 0) firstTime with hl|hl
  · rw [trim_le hl,trim_le hl]
  · exact congrArg (_ • ·) (he ⟨hl,by rw [← hy]; exact sub_le_self _ (Seeley.nonneg_of_mem ht)⟩)

lemma cd_stage [Seeley.Theory] (hf : Fine f) : ContDiff ℝ ∞ (stage f) :=
  contDiff_iff_contDiffAt.mpr fun _ => Seeley.contDiffAt_extend le_rfl (fun _ _ =>
    (hf.trim.cd.comp cd_in).contDiffAt.contDiffWithinAt)

lemma quiet_canon [Seeley.Theory] (h : Span) (hf : Quiet f) : Quiet (canon f) := by
  refine ⟨⟨(cd_stage hf.toFine).comp cd_out,?_⟩,fun _ hx =>
    (canon_eq hf (h.start_rest.sub hx)).trans (hf.still _ hx)⟩
  intro x n
  have e : (x + lat n) 0 = x 0 := by simp [lat]
  change Seeley.line (fun t => trim f (tx (topTime-t) (sp (x+lat n))))
    (topTime-(x+lat n) 0) = Seeley.line (fun t => trim f (tx (topTime-t) (sp x))) (topTime-x 0)
  rw [e]
  refine Seeley.line_congr fun t _ => ?_
  have eq : tx (topTime-t) (sp (x+lat n)) = tx (topTime-t) (sp x) + lat n := by
    funext i; cases i using Fin.cases <;> simp [lat,sp]
  rw [eq,hf.toFine.trim.periodic]

lemma canon_lim (hc : ∀ x, Tendsto (fun i => u i x) l (𝓝 (f x))) (x : V 4) :
    Tendsto (fun i => canon (u i) x) l (𝓝 (canon f x)) := by
  have hi y : Tendsto (fun i => (trim (u i) ∘ inMap) y) l (𝓝 ((trim f ∘ inMap) y)) :=
    tendsto_const_nhds.smul (hc _)
  simp only [canon, Function.comp_apply, stage]
  rcases lt_or_ge (outMap x).2 0 with h|h
  · simp only [Seeley.extend_neg h]
    exact tendsto_finsetSum _ (fun _ _ => tendsto_const_nhds.smul (hi _))
  · simp only [Seeley.extend_nonneg h]
    exact hi _

lemma canon_smul (a : ℝ) (f : Fld E) : canon (a • f) = a • canon f := by
  let L : E →ₗ[ℝ] E := a • LinearMap.id
  have e : trim (a • f) ∘ inMap = fun p => L ((trim f ∘ inMap) p) :=
    funext fun _ => smul_comm _ _ _
  funext x
  simp only [canon,stage,e,Function.comp_apply,Pi.smul_apply]
  exact Seeley.extend_map L (trim f ∘ inMap) (outMap x)

lemma canon_add (f g : Fld E) : canon (f+g) = canon f + canon g := by
  have e : trim (f+g) ∘ inMap = (trim f ∘ inMap) + trim g ∘ inMap :=
    funext fun _ => smul_add ..
  funext x
  simp only [canon,stage,e,Function.comp_apply,Pi.add_apply]
  exact Seeley.extend_add (trim f ∘ inMap) (trim g ∘ inMap) (outMap x)

lemma canon_zero : canon (0 : Fld E) = 0 := by
  simpa only [zero_smul] using canon_smul 0 (0 : Fld E)

structure TrueCopy (f : Fld E) : Prop extends Quiet f where
  true : canon f = f

lemma true_canon [Seeley.Theory] (h : Span) (hf : Quiet f) : TrueCopy (canon f) :=
  ⟨quiet_canon h hf,canon_congr (canon_eq hf)⟩

lemma TrueCopy.eq (hf : TrueCopy f) (hg : TrueCopy g) (he : slab.EqOn f g) : f = g :=
  hf.true.symm.trans ((canon_congr he).trans hg.true)

lemma TrueCopy.zero : TrueCopy (0 : Fld E) := ⟨.zero, canon_zero⟩

lemma TrueCopy.add (hf : TrueCopy f) (hg : TrueCopy g) : TrueCopy (f+g) :=
  ⟨hf.toQuiet.add hg.toQuiet, by rw [canon_add,hf.true,hg.true]⟩

lemma TrueCopy.smul (hf : TrueCopy f) (a : ℝ) : TrueCopy (a • f) :=
  ⟨hf.toQuiet.lin (a • ContinuousLinearMap.id ℝ E), by rw [canon_smul,hf.true]⟩

lemma pds_trim (hf : Quiet f) (l : Word) : pds l (trim f) = trim (pds l f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [pds_cons,pds_cons,ih,(hf.pds l).trim_pd]

lemma jet_trim (h : Span) (hf : Quiet f) {x : V 4} (hx : x 0 ≤ topTime) (k : ℕ) :
    jnorm k (trim f) x ≤
      max 1 ((Fintype.card (Fin 4) : ℝ)) ^ k * (burdenC * burden (3+k) f) := by
  apply jnorm_le_of_pds ((hf.trim.cd.of_le (cast_inf k)).contDiffAt)
  intro l hl
  rw [pds_trim hf]
  rcases le_total (x 0) firstTime with h₁|h₁
  · rw [trim_le h₁,norm_zero]
    exact mul_nonneg burdenC_nonneg burden.nonneg
  · rw [(hf.pds l).trim_ge h₁]
    exact (burden_embed h (hf.pds l).toFine ⟨h₁,hx⟩).trans
      (mul_le_mul_of_nonneg_left ((burden.diff l).trans (burden.mono (by omega))) burdenC_nonneg)

def liner : (V 3 × ℝ) →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp ((-snd ℝ _ _).prod (fst ℝ _ _))

omit [Setup] [UIdx] in
lemma jet_in (hf : Fine f) (p : V 3 × ℝ) (k : ℕ) :
    jnorm k (f ∘ inMap) p ≤ max 1 ‖liner‖ ^ k * jnorm k f (inMap p) := by
  let a := tx topTime (0 : V 3)
  have he : inMap = fun q => a + liner q := by
    funext q i
    change tx _ _ i = tx _ _ i + tx (-q.2) q.1 i
    cases i using Fin.cases <;> simp [sub_eq_add_neg]
  rw [he, ← jnorm_comp_add_left]
  exact jnorm_comp_clm liner (f := fun x => f (a+x)) (y := p)
    (((hf.cd.of_le (cast_inf k)).comp (contDiff_const.add contDiff_id)).contDiffAt)

lemma stage_bound [Seeley.Theory] (h : Span) (k : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ M, ∀ {f : Fld E}, Quiet f → burden (3+k) f ≤ B → ∀ p, jnorm k (stage f) p ≤ M := by
  let c := max 1 ((Fintype.card (Fin 4) : ℝ)) ^ k
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' := burdenC_nonneg
  refine ⟨Seeley.cost k * (max 1 ‖liner‖ ^ k * (c * (burdenC * B))),
    fun {f} hf hb p => ?_⟩
  have hd := (hf.trim.cd.comp cd_in).of_le (cast_inf k)
  refine Seeley.jnorm_extend_le (fun _ _ => hd.contDiffAt.contDiffWithinAt)
    (by positivity) (fun t ht => ?_)
  have ht' := Seeley.nonneg_of_mem ht
  rw [jnormWithin_eq_jnorm (x := (p.1,t)) (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _))
    ⟨trivial,ht'⟩ hd.contDiffAt]
  refine (jet_in hf.toFine.trim _ k).trans (mul_le_mul_of_nonneg_left ((jet_trim h hf
    (sub_le_self _ ht') k).trans ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hc') hc

structure Approach (l : Filter I) (u : I → Fld E) (f : Fld E) : Prop where
  good : ∀ᶠ i in l, Fine (u i)
  fine : Fine f
  tends (x) : TendsCAt ∞ l u f x

section
omit [Setup] [UIdx]

lemma Approach.point (hu : Approach l u f) (x) :
    Tendsto (fun i => u i x) l (𝓝 (f x)) :=
  (hu.tends x).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)

lemma Approach.of_tends [NeBot l] (hu : ∀ᶠ i in l, Fine (u i))
    (ht : ∀ x, TendsCAt ∞ l u f x) : Approach l u f := by
  have hp x : Tendsto (fun i => u i x) l (𝓝 (f x)) :=
    (ht x).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  exact ⟨hu, ⟨contDiff_iff_contDiffAt.mpr (fun x => (ht x).contDiffAt),
    fun x n => tendsto_nhds_unique (hp _) ((hp x).congr'
      (hu.mono fun _ hi => (hi.periodic x n).symm))⟩, ht⟩

end

lemma compact [Seeley.Theory] [FiniteDimensional ℝ E] (h : Span)
    {l : Ultrafilter I} (hu : ∀ᶠ i in l, TrueCopy (u i))
    (hb : ∀ k, ∃ B, ∀ᶠ i in l, burden k (u i) ≤ B) :
    ∃ f, TrueCopy f ∧ Approach l u f := by
  let g p := limUnder (l : Filter I) (fun i => stage (u i) p)
  have tg p : TendsCAt ∞ l (fun i => stage (u i)) g p := by
    refine .infty (fun k => ?_)
    obtain ⟨B,hB⟩ := hb (3+(k+1))
    obtain ⟨M,hm⟩ := stage_bound (E := E) h (k+1) (max 0 B) (le_max_left ..)
    refine .ascoli (B := M) ?_
    refine (tendsto_fst.eventually (hu.and hB)).mono fun z hz => ⟨?_,
      hm hz.1.toQuiet (le_max_of_le_right hz.2) _⟩
    simpa using ((cd_stage hz.1.toFine).of_le (cast_inf (k+1))).contDiffAt (x := z.2)
  let f := g ∘ outMap
  have tf : Approach l u f :=
    .of_tends (hu.mono fun _ hi => hi.toFine) (fun x =>
      (cd_out.contDiffAt.tendsCAt.andThen (tg _)).congr
        ((tendsto_fst.eventually hu).mono (fun _ hi => congrFun hi.true _)) .rfl)
  exact ⟨f, ⟨⟨tf.fine, fun x hx => tendsto_nhds_unique (tf.point x)
    (tendsto_const_nhds.congr' (hu.mono fun _ hi => (hi.still x hx).symm))⟩,
    funext fun x => tendsto_nhds_unique (canon_lim tf.point x)
      ((tf.point x).congr' (hu.mono fun _ hi => congrFun hi.true.symm _))⟩,tf⟩

namespace Approach

section
omit [Setup] [UIdx]

lemma fixed (hf : Fine f) : Approach l (fun _ => f) f :=
  ⟨.of_forall fun _ => hf,hf,fun _ => hf.cd.contDiffAt.tendsCAt⟩

lemma sub {v : I → Fld E} (hu : Approach l u f) (hv : Approach l v g) :
    Approach l (fun i => u i - v i) (f-g) :=
  ⟨(hu.good.and hv.good).mono fun _ h => h.1.sub h.2,
    hu.fine.sub hv.fine,fun x => (hu.tends x).sub (hv.tends x)⟩

lemma lin (L : E →L[ℝ] F) (hu : Approach l u f) :
    Approach l (fun i x => L (u i x)) (fun x => L (f x)) :=
  ⟨hu.good.mono (fun _ h => h.lin L), hu.fine.lin L,
    fun x => (hu.tends x).post L.contDiff.contDiffAt⟩

protected lemma pd (hu : Approach l u f) (i : Fin 4) :
    Approach l (fun j => pd i (u j)) (pd i f) :=
  ⟨hu.good.mono (fun _ h => h.pd i), hu.fine.pd i,
    fun x => ((hu.tends x).fderiv_right (by simp)).clm_apply tendsCAt_fixed⟩

protected lemma pds (hu : Approach l u f) (w : Word) :
    Approach l (fun j => pds w (u j)) (pds w f) := by
  induction w with
  | nil => exact hu
  | cons i w ih => exact ih.pd i

end

lemma close (hu : Approach l u f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ slab, ‖u i x - f x‖ ≤ ε := by
  have h : TendsCOn ∞ l u f cell := fun x _ => hu.tends x
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp
    ((h.tendsto_jnorm_sub compact_cell (cast_inf 0)).eventually (gt_mem_nhds he))
  filter_upwards [hs,hu.good] with i hi hu' x hx
  obtain ⟨n,hn⟩ := exists_cell hx
  have h0 : jnorm 0 (u i - f) (x + lat n) < ε := hst (a := (i,_))
    ⟨hi,subset_of_mem_nhdsSet ht hn⟩
  rw [jnorm_zero,Pi.sub_apply, hu'.periodic,hu.fine.periodic] at h0
  exact h0.le

lemma tmass (h : Span) (hu : Approach l u f) {Λ : ℝ} (hp : 0 ≤ Λ) :
    Tendsto (fun i => mass Λ (u i)) l (𝓝 (mass Λ f)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hu.good, hu.close (half_pos he)] with i hi he'
  have d := hi.sub hu.fine
  have hs : mass Λ (u i-f) ≤ ε/2 := localMass.of_le h d.cont hp (half_pos he).le he'
  have h₁ := localMass.add (s := slab) (Λ := Λ) d.cont hu.fine.cont
  have h₂ := localMass.sub (s := slab) (Λ := Λ) hi.cont d.cont
  rw [sub_add_cancel] at h₁
  rw [sub_sub_cancel] at h₂
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by rarith [he,hs,h₂],by rarith [he,hs,h₁]⟩

lemma tburden (h : Span) (hu : Approach l u f) (k : ℕ) :
    Tendsto (fun i => burden k (u i)) l (𝓝 (burden k f)) :=
  tendsto_finsetSum _ fun w _ => (hu.pds w).tmass h le_rfl

omit [UIdx] in
lemma family {v : Par → Fld E} (hv : Family v) {p : I → Par}
    {x} (hp : Tendsto p l (𝓝 x)) :
    Approach l (v ∘ p) (v x) :=
  ⟨.of_forall fun _ => hv.fine _,hv.fine _,fun y => (hv.cts x y).reindex hp⟩

omit [Setup] [UIdx] in
lemma smul (hu : Approach l u f) {c : I → ℝ} {a : ℝ} (hc : Tendsto c l (𝓝 a)) :
    Approach l (fun i => c i • u i) (a • f) :=
  ⟨hu.good.mono (fun i hi => hi.lin (c i • ContinuousLinearMap.id ℝ E)),
    hu.fine.lin (a • ContinuousLinearMap.id ℝ E),
    fun x => (tendsCAt_const hc).smul (hu.tends x)⟩

end Approach

/-! ## More on burdens -/

variable {k : ℕ} {Λ : ℝ}

/-- Weighted burden -/
def fuel (k : ℕ) (Λ : ℝ) (f : Fld E) : ℝ :=
  ∑ l ∈ words k, mass Λ (pds l f)

lemma fuel_le (hf : Fine f) (hp : 0 ≤ Λ) :
    fuel k Λ f ≤ burden k f :=
  Finset.sum_le_sum fun _ _ => localMass.anti (hf.pds _).cont hp

lemma fuel_le' (h : Span) (hf : Fine f) (hp : 0 ≤ Λ) :
    burden k f ≤ Real.exp Λ * fuel k Λ f := by
  rw [fuel, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => localMass.exp h (hf.pds _).cont hp

lemma fuel_nonneg : 0 ≤ fuel k Λ f :=
  Finset.sum_nonneg fun _ _ => mass_nonneg

lemma fuel_term {w : Word} (hw : w.length ≤ k) : mass Λ (pds w f) ≤ fuel k Λ f :=
  Finset.single_le_sum (f := fun w => mass Λ (pds w f))
    (fun _ _ => mass_nonneg) (mem_words.mpr hw)

lemma burden_zero : burden k (0 : Fld E) = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [show pds l (0 : Fld E) = 0 from funext fun _ => pds_zero, mass_zero]

lemma burden_lin [FiniteDimensional ℝ E] (L : E →L[ℝ] F) (hf : Fine f) :
    burden k (fun x => L (f x)) ≤ ‖L‖ * burden k f := by
  unfold burden
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [hf.pdsMap (L := L) L.isLinear]
  exact localMass.lin _ (hf.pds _).cont

lemma Approach.small (h : Span) (hu : Approach l u f) (k : ℕ) :
    Tendsto (fun i => burden k (u i - f)) l (𝓝 0) := by
  have t := (hu.sub (.fixed hu.fine)).tburden h k
  rwa [sub_self,burden_zero] at t

private lemma interp_word (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : Span) (hp : 0 ≤ Λ) (k : ℕ) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {f : Fld E}, Fine f → burden (k+1) f ≤ B → mass Λ f ≤ δ →
      ∀ w : Word, w.length ≤ k → mass 0 (pds w f) ≤ ε := by
  induction k generalizing ε with
  | zero =>
    refine ⟨_,div_pos he (Real.exp_pos Λ), fun {f} hf _ hm w hw => ?_⟩
    cases w with
    | nil =>
      refine (localMass.exp h hf.cont hp).trans ?_
      rw [mul_comm]
      exact (le_div_iff₀ (Real.exp_pos _)).mp hm
    | cons => simp at hw
  | succ k ih =>
    obtain ⟨d,hd,h₁,h₂⟩ : ∃ d > 0, d ≤ 1 ∧ d * B ≤ ε/2 := by
      have t : Tendsto (· * B) (𝓝[>] 0) (𝓝 0) := by
        simpa only [id,zero_mul] using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Set.Ioi 0) (a := 0) (tendsto_id.mul_const B))
      exact ((eventually_mem_set.mpr (Ioc_mem_nhdsGT one_pos)).and (t.eventually_le_const (half_pos he))).exists.imp
        (fun _ hz => ⟨hz.1.1,hz.1.2,hz.2⟩)
    obtain ⟨δ,hδ,hsmall⟩ := ih (show 0 < d*ε/320 by positivity)
    refine ⟨δ,hδ,fun {f} hf hb hm w hw => ?_⟩
    have hs := hsmall hf ((burden.mono (by omega)).trans hb) hm
    cases w with
    | nil => exact (hs [] (Nat.zero_le k)).trans (by rarith [he,h₁*he])
    | cons i w =>
      have hm₂ : mass 0 (pd i (pd i (pds w f))) ≤ B :=
        (burden.term (l := i :: i :: w) (Nat.succ_le_succ hw)).trans hb
      rw [pds_cons]
      apply le_of_mul_le_mul_left _ hd
      rarith [mass_pd_interp h (hf.pds w) i hd.le h₁, hs w (Nat.le_of_succ_le_succ hw),
        hd * h₂, hd * hd * hm₂]

lemma interpolate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : Span) (hp : 0 ≤ Λ) (k : ℕ) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {f : Fld E}, Fine f → burden (k+1) f ≤ B → mass Λ f ≤ δ →
      burden k f ≤ ε := by
  have hpos : 0 < ((words k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show (words k).Nonempty from ⟨[], mem_words.mpr (Nat.zero_le k)⟩)
  obtain ⟨δ,hδ,hd⟩ := interp_word E h hp k B (div_pos he hpos)
  refine ⟨δ,hδ,fun {f} hf hb hm => (Finset.sum_le_sum fun _ hw =>
    hd hf hb hm _ (mem_words.mp hw)).trans ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']

/-! ## Iteration criterion

Fix a state type E, data type F. We consider a Picard-type step
`S d f g` from f to g for data d. All are smooth periodic fields;
we use true copies for the states. Estimates below are sufficient
for local continuation by iteration plus compactness (assuming
steps can be made on the appropriate domain).
-/

variable {S : Fld F → Fld E → Fld E → Prop}

/-- The low-order comparison norm has no derivatives.
The second step's output is required to be controlled as well.
In contrast the high order estimate needs no precondition on output. -/
structure Estimates (S : Fld F → Fld E → Fld E → Prop) : Prop where
  span : Span
  data {d f g} : S d f g → Fine d
  start {d f g} : S d f g → TrueCopy f
  stop {d f g} : S d f g → TrueCopy g
  high {k : ℕ} (hk : 12 ≤ k) (M : ℝ) :
    ∃ Λ, 0 ≤ Λ ∧ ∀ {d f g}, S d f g → burden (k+2) d ≤ M → burden k f ≤ M →
      fuel (k+1) Λ g ≤ 1 + fuel (k+1) Λ f / 2
  low (M : ℝ) :
    ∃ Λ, 0 ≤ Λ ∧ ∀ {d f g e u v}, S d f g → S e u v →
      burden 13 d ≤ M → burden 12 f ≤ M →
      burden 13 e ≤ M → burden 12 u ≤ M → burden 12 v ≤ M →
      mass Λ (g-v) ≤ (mass Λ (f-u) + burden 1 (d-e)) / 2

namespace Estimates

variable {d : Fld F} {D : I → Fld F}

/-- If an approximate fixed point sequence converges smoothly,
it is identified with any step for the limiting data that either
(1) starts at the limit or (2) is itself a fixed point. -/
lemma identify (H : Estimates S) [NeBot l]
    {v : I → Fld E} {p : Fld E}
    (hd : Approach l D d) (hu : Approach l u f)
    (hs : ∀ᶠ i in l, S (D i) (u i) (v i))
    (he : Tendsto (fun i => mass 0 (u i - v i)) l (𝓝 0))
    (hf : TrueCopy f)
    (ht : S d p g) (hp : p = f ∨ p = g) : g = f := by
  let M := 1 + max (max (burden 12 f) (burden 13 d)) (max (burden 12 p) (burden 12 g))
  have hm : (burden 12 f < M ∧ burden 13 d < M) ∧ (burden 12 p < M ∧ burden 12 g < M) := by
    rw [← max_lt_iff, ← max_lt_iff, ← max_lt_iff]
    exact lt_one_add _
  obtain ⟨Λ,hl,hL⟩ := H.low M
  have hb : mass Λ (f-g) ≤ 0 + (mass Λ (f-p) + 0)/2 := by
    refine le_of_tendsto_of_tendsto
      ((hu.sub (.fixed (H.stop ht).toFine)).tmass H.span hl)
      (he.add ((((hu.sub (.fixed (H.start ht).toFine)).tmass H.span hl).add
        (hd.small H.span 1)).div_const 2)) ?_
    filter_upwards [hs,(hu.tburden H.span 12).eventually_le_const hm.1.1,
      (hd.tburden H.span 13).eventually_le_const hm.1.2] with i hi hf hd
    have ha := (H.start hi).toFine.sub (H.stop hi).toFine
    have hb := (H.stop hi).toFine.sub (H.stop ht).toFine
    calc
      mass Λ (u i - g) ≤ mass Λ (u i - v i) + mass Λ (v i - g) := by
        simpa only [sub_add_sub_cancel] using localMass.add (Λ := Λ) (s := slab) ha.cont hb.cont
      _ ≤ _ := add_le_add (localMass.anti ha.cont hl)
        (hL hi ht hd hf hm.1.2.le hm.2.1.le hm.2.2.le)
  have h0 : mass Λ (f-g) = 0 := by
    refine le_antisymm ?_ mass_nonneg
    rcases hp with rfl | rfl
    · rw [sub_self,mass_zero] at hb
      rarith [hb]
    · rarith [hb]
  have hz := (mass_eq_zero_iff H.span (hf.toFine.sub (H.stop ht).toFine)).mp h0
  exact (hf.eq (H.stop ht) (fun _ hx => sub_eq_zero.mp (hz hx))).symm

lemma unique (H : Estimates S) (hf : S d f f) (hg : S d g g) : f = g :=
  H.identify (l := (⊤ : Filter Unit)) (.fixed (H.data hg))
    (.fixed (H.start hg).toFine) (v := fun _ => g) (.of_forall fun _ => hg)
    (by simp only [sub_self,mass_zero]; exact tendsto_const_nhds) (H.start hg) hf (.inr rfl)

lemma extract [Seeley.Theory] [FiniteDimensional ℝ E] (H : Estimates S)
    {l : Ultrafilter I} (hd : Approach l D d)
    (hs : ∀ᶠ i in l, S (D i) (u i) (u i))
    (hb : ∃ B, ∀ᶠ i in l, burden 12 (u i) ≤ B) :
    ∃ f, TrueCopy f ∧ Approach l u f ∧ ∀ p g, S d p g → (p = f ∨ p = g) → g = f := by
  have allB (k : ℕ) : ∃ B, ∀ᶠ i in l, burden k (u i) ≤ B := by
    rcases le_total k 12 with h|h
    · obtain ⟨B,hB⟩ := hb
      exact ⟨B,hB.mono fun _ hi => (burden.mono h).trans hi⟩
    induction k,h using Nat.le_induction with
    | base => exact hb
    | succ k hk ih =>
      obtain ⟨B,hB⟩ := ih
      obtain ⟨Λ,hl,hL⟩ := H.high hk (max B (burden (k+2) d + 1))
      refine ⟨Real.exp Λ * 2, ?_⟩
      filter_upwards [hs,hB,(hd.tburden H.span (k+2)).eventually_le_const (lt_add_one _)]
        with i hi hb ha
      refine (fuel_le' H.span (H.start hi).toFine hl).trans ?_
      rarith [Real.exp_pos Λ * hL hi (le_max_of_le_right ha) (le_max_of_le_left hb)]
  obtain ⟨f,hf,hu⟩ := compact H.span (hs.mono fun _ hi => H.start hi) allB
  refine ⟨f,hf,hu,fun _ _ => H.identify hd hu hs ?_ hf⟩
  simp only [sub_self,mass_zero]
  exact tendsto_const_nhds

lemma continuous [Seeley.Theory] [FiniteDimensional ℝ E] (H : Estimates S)
    {v : Par → Fld E} {w : Par → Fld F}
    (hw : Family w) (hs : ∀ i, S (w i) (v i) (v i))
    (hb : ∀ p, ∃ B, ∀ᶠ i in 𝓝 p, burden 12 (v i) ≤ B) :
    Family v := by
  refine ⟨fun p x => TendsCAt.of_ultrafilter (fun l hl => ?_),
    fun p => (H.start (hs p)).periodic⟩
  obtain ⟨B,hB⟩ := hb p
  obtain ⟨f,_,hu,hid⟩ := H.extract (Approach.family hw (tendsto_id'.mpr hl))
    (.of_forall hs) ⟨B,hB.filter_mono hl⟩
  rw [hid _ _ (hs p) (.inr rfl)]
  exact hu.tends x

section
variable {r : ℕ → Fld E} {B : ℝ}

lemma orbitHigh (H : Estimates S) (hs : ∀ n, S d (r n) (r (n+1)))
    (hb : ∀ n, burden 12 (r n) ≤ B) (k : ℕ) :
    ∃ C, ∀ n, burden k (r n) ≤ C := by
  rcases le_total k 12 with h|h
  · exact ⟨B,fun n => (burden.mono h).trans (hb n)⟩
  induction k,h using Nat.le_induction with
  | base => exact ⟨B,hb⟩
  | succ k hk ih =>
    obtain ⟨M,hm⟩ := ih
    obtain ⟨Λ,hl,hL⟩ := H.high hk (max M (burden (k+2) d))
    let N := max (fuel (k+1) Λ (r 0)) 2
    have hw n : fuel (k+1) Λ (r n) ≤ N := by
      induction n with
      | zero => exact le_max_left ..
      | succ n ih =>
        refine (hL (hs n) (le_max_right ..) (le_max_of_le_left (hm n))).trans ?_
        rarith [ih, show 2 ≤ N from le_max_right ..]
    exact ⟨_,fun n => (fuel_le' H.span (H.start (hs n)).toFine hl).trans
      (mul_le_mul_of_nonneg_left (hw n) (Real.exp_pos _).le)⟩

lemma orbitErr (H : Estimates S) (hs : ∀ n, S d (r n) (r (n+1)))
    (hb : ∀ n, burden 12 (r n) ≤ B) :
    Tendsto (fun n => mass 0 (r n - r (n+1))) atTop (𝓝 0) := by
  obtain ⟨Λ,hl,hL⟩ := H.low (max B (burden 13 d))
  have hb' n := (hb n).trans (le_max_left _ (burden 13 d))
  have hd := le_max_right B (burden 13 d)
  let C := mass Λ (r 0 - r 1)
  have hw n : mass Λ (r n - r (n+1)) ≤ (1/2)^n * C := by
    induction n with
    | zero => rw [pow_zero,one_mul]
    | succ n ih =>
      refine (hL (hs n) (hs (n+1)) hd (hb' _) hd (hb' _) (hb' _)).trans ?_
      rw [sub_self,burden_zero,pow_succ]
      rarith [ih]
  have ht : Tendsto (fun n : ℕ => Real.exp Λ * ((1/2)^n * C)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by rarith) (by rarith)
    simpa only [zero_mul,mul_zero] using ((h.mul_const C).const_mul (Real.exp Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => mass_nonneg) (fun n => ?_)
  exact (localMass.exp H.span
    ((H.start (hs n)).cont.sub (H.stop (hs n)).cont) hl).trans
      (mul_le_mul_of_nonneg_left (hw n) (Real.exp_pos _).le)

end

variable {Z : Set (V 4)} {ε : ℝ}

/-- The domain hypothesis for the step in a ball around a solution. -/
def CanStep (S : Fld F → Fld E → Fld E → Prop) (d : Fld F) (Z : Set (V 4))
    (k : ℕ) (f : Fld E) (ε : ℝ) :=
  ∀ x, TrueCopy x → Z.EqOn x 0 → burden k (x-f) ≤ ε →
    ∃ y, S d x y ∧ Z.EqOn y 0

lemma near {x : Fld E} (hx : Fine x) (hf : Fine f) (hb : burden k (x-f) ≤ ε) :
    burden k x ≤ ε + burden k f := by
  have h := burden.add (k := k) (hx.sub hf) hf
  rw [sub_add_cancel] at h; rarith [h,hb]

lemma orbit [Seeley.Theory] [FiniteDimensional ℝ E]
    (H : Estimates S) (hf : Fine f) (hk : 12 ≤ k)
    (hc : CanStep S d Z k f ε)
    (r : ℕ → Fld E)
    (hs : ∀ n, S d (r n) (r (n+1)))
    (hz : ∀ n, Z.EqOn (r n) 0)
    (hb : ∀ n, burden k (r n-f) ≤ ε) :
    ∃ g, S d g g ∧ Z.EqOn g 0 ∧ burden k (g-f) ≤ ε := by
  have hm n := (burden.mono hk).trans (near (H.start (hs n)).toFine hf (hb n))
  obtain ⟨g,hg,hr⟩ := compact H.span (l := Ultrafilter.of atTop)
    (.of_forall fun n => H.start (hs n))
    (fun k => (H.orbitHigh hs hm k).imp fun _ h => .of_forall h)
  have hg₀ : Z.EqOn g 0 := fun x hx =>
    tendsto_nhds_unique (hr.point x)
      (tendsto_const_nhds.congr fun n => (hz n hx).symm)
  have hgb := le_of_tendsto ((hr.sub (.fixed hf)).tburden H.span k) (.of_forall hb)
  obtain ⟨y,hy,-⟩ := hc _ hg hg₀ hgb
  have he := H.identify (.fixed (H.data hy)) hr (.of_forall hs)
    ((H.orbitErr hs hm).mono_left (Ultrafilter.of_le ..)) hg hy (.inl rfl)
  exact ⟨g, he ▸ hy,hg₀,hgb⟩

omit [Setup] [UIdx] in
private lemma iterate {X : Type} (p : X → Prop) (r : X → X → Prop) {x : X} (hx : p x)
    (hr : ∀ y, p y → ∃ z, p z ∧ r y z) :
    ∃ u : ℕ → X, (∀ n, p (u n)) ∧ ∀ n, r (u n) (u (n+1)) := by
  have h (y : Subtype p) : ∃ z : Subtype p, r y z := by
    obtain ⟨z,hz,hr⟩ := hr y y.property
    exact ⟨⟨z,hz⟩,hr⟩
  choose f hf using h
  let u := Nat.rec (motive := fun _ => Subtype p) ⟨x,hx⟩ (fun _ => f)
  exact ⟨fun n => (u n).val, fun n => (u n).property, fun n => hf (u n)⟩

/-- Local continuation, when steps are available locally.
We can arrange a support condition (specified by a zero region Z). -/
lemma continueLocal [Seeley.Theory] [FiniteDimensional ℝ E]
    (H : Estimates S)
    (hs : S d f f) (hz : Z.EqOn f 0)
    (hd : Approach l D d) (hk : 12 ≤ k) (he : 0 < ε)
    (hc : ∀ᶠ i in l, CanStep S (D i) Z k f ε) :
    ∀ᶠ i in l, ∃ g, S (D i) g g ∧ Z.EqOn g 0 ∧ burden k (g-f) ≤ ε := by
  let M := max (burden (k+2) d + 1) (ε + burden k f)
  obtain ⟨Λ,hΛ,hL⟩ := H.low M
  obtain ⟨Γ,hΓ,hG⟩ := H.high hk M
  let B := max 2 (fuel (k+1) Γ f)
  obtain ⟨δ,hδ,hint⟩ := interpolate E H.span hΛ k
    (Real.exp Γ * B + burden (k+1) f) he
  let p (x : Fld E) :=
    TrueCopy x ∧ Z.EqOn x 0 ∧ fuel (k+1) Γ x ≤ B ∧ mass Λ (x-f) ≤ δ
  have hf := H.start hs
  have pf : p f := ⟨hf,hz, le_max_right .., by rw [sub_self,mass_zero]; exact hδ.le⟩
  have small {x} (hx : p x) : burden k (x-f) ≤ ε :=
    hint (hx.1.toFine.sub hf.toFine)
      ((burden.sub hx.1.toFine hf.toFine).trans (add_le_add_left
        ((fuel_le' H.span hx.1.toFine hΓ).trans
          (mul_le_mul_of_nonneg_left hx.2.2.1 (Real.exp_pos _).le)) _)) hx.2.2.2
  have low {x} (hx : p x) : burden k x ≤ M :=
    le_max_of_le_right (near hx.1.toFine hf.toFine (small hx))
  have low' {x} (hx : p x) := (burden.mono hk).trans (low hx)
  have hd₀ : burden (k+2) d < M := lt_max_of_lt_left (lt_add_one _)
  filter_upwards [hc,(hd.small H.span 1).eventually_le_const hδ,
    (hd.tburden H.span (k+2)).eventually_le_const hd₀]
    with i hc hi hiM
  have hr x (hx : p x) : ∃ y, p y ∧ S (D i) x y := by
    obtain ⟨y,hy,hyz⟩ := hc x hx.1 hx.2.1 (small hx)
    refine ⟨y,⟨H.stop hy,hyz,?_,?_⟩,hy⟩
    · exact (hG hy hiM (low hx)).trans
        (by rarith [hx.2.2.1, show 2 ≤ B from le_max_left ..])
    · have hn : 13 ≤ k+2 := by omega
      exact (hL hy hs ((burden.mono hn).trans hiM) (low' hx)
        ((burden.mono hn).trans hd₀.le) (low' pf) (low' pf)).trans
        (by rarith [hi,hx.2.2.2])
  obtain ⟨r,hp,hs⟩ := iterate p _ pf hr
  exact H.orbit hf.toFine hk hc r hs (fun n => (hp n).2.1) (fun n => small (hp n))

end Estimates

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WP
