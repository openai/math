module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim.HomLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomTrans
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Lag.HomTransBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm

/-!
# The retarded homotopy

First, representation of operators on smooth fields by valid lag kernels.
We track also the `edge`, the leading coefficient in the short-lag
term.

Closure properties include reflection, and dressing by local
multipliers; the latter aren't required stationary as long as
the resulting operator is stationary.

Then construct the raw operators (our version of ADS):
`Kit.exists_crafted` (the basic homotopy after dressing and
reflection averaging); compression; gradient recovery.

Finally the assembly (`Prim.exists_primitive`):

* Install each operator using the Lag transmission lemma.
  Its smooth-input action gives the cylinder identities.
  Its edge gives the principal symbol.
* Complete the flat homotopy to the pole operator.
* Bring the cylinder identities back to physical histories,
  with time localization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim

set_option autoImplicit false

noncomputable section

section

open MeasureTheory Set Filter
open CEFE Action Reflection
open scoped ContDiff Topology FastInstances FastInstances.Normed

section

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Pass a field through a constant multiplier. -/
def pass (L : E →ₗ[ℝ] F) : Raw E F := onField (fun _ => L)

/-- Compose with constant multipliers on both sides. -/
def sand (P : G →ₗ[ℝ] H) (U : Raw F G) (Q : E →ₗ[ℝ] F) : Raw E H :=
  pass P ∘ U ∘ pass Q

theorem pass_apply (L : E →ₗ[ℝ] F) (f p) : pass L f p = L (f p) := rfl

theorem pass_eq (L : E →ₗ[ℝ] F) (f) : pass L f = L ∘ f := rfl

theorem pass_lin (L : E →ₗ[ℝ] F) : IsLinearMap ℝ (pass L) :=
  onField_linear _

theorem pass_cm [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] F) {f} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (pass L f) :=
  (Silk.const L).cm hf

theorem sand_apply (P : G →ₗ[ℝ] H) (U : Raw F G) (Q : E →ₗ[ℝ] F) (f) :
    sand P U Q f = pass P (U (pass Q f)) := rfl

theorem Respects.sand [FiniteDimensional ℝ E]
    {A : S3 → E → E} {B : S3 → F → F} {C : S3 → G → G} {D : S3 → H → H}
    {U : Raw F G} {P : G →ₗ[ℝ] H} {Q : E →ₗ[ℝ] F}
    (h : Respects B C U)
    (hp : Interlocks C D (fun _ => P)) (hq : Interlocks A B (fun _ => Q)) :
    Respects A D (sand P U Q) := by
  intro r f hf
  have e : pass Q (r.pull A f) = r.pull B (pass Q f) := hq.on_pull r f
  change pass P (U _) = _
  rw [e, h _ (pass_cm _ hf)]
  exact hp.on_pull _ _

/-- Edge data. -/
abbrev Edge (E F : Type) := S3 → V 3 → E → F

variable {μ ν : S3 → V 3 → ℝ}

/-- Cases of contraction-form edges. -/
def edge₁ (μ : S3 → V 3 → ℝ) : Edge (Frm E) E := fun q v => Icon.i₁ (ray μ q v)

def edge₂ (μ : S3 → V 3 → ℝ) : Edge (Two E) (Frm E) := fun q v => Icon.i₂ (ray μ q v)

def edge₃ (μ : S3 → V 3 → ℝ) : Edge (Tri E) (Two E) := fun q v => Icon.i₃ (ray μ q v)

/-- Represented by a lag kernel, with given edge. -/
def Has (U : Raw E F) (a : Edge E F) : Prop :=
  ∃ L : Lag E F, L.Valid ∧
    (∀ ⦃f⦄, Cm ESU ∞ f → U f = L.act f) ∧
    (∀ q v x, L.near q 0 v x = a q v x)

/-! ## Closure properties -/

/-- A particularly regular case, where the short-lag term vanishes. -/
def Far (U : Raw E F) : Prop :=
  ∃ L : Lag E F, L.Valid ∧ (∀ ⦃f⦄, Cm ESU ∞ f → U f = L.act f) ∧ L.near = 0

theorem Far.has {U : Raw E F} (h : Far U) : Has U 0 := by
  obtain ⟨L, hl, he, hn⟩ := h
  exact ⟨_, hl, he, fun q v x => by rw [hn]; rfl⟩

variable {U U' : Raw E F} {a a' : Edge E F}

theorem Has.congr (h : Has U a) (ha : ∀ q v x, a q v x = a' q v x) : Has U a' := by
  rw [← (show a = a' by funext q v x; exact ha ..)]
  exact h

private theorem tame_cm {f : ESU → E} (hf : Cm ESU ∞ f) : Lag.Tame f :=
  Lag.Tame.of_continuous hf.continuous

theorem Has.add (h : Has U a) (k : Has U' a') : Has (U + U') (a + a') := by
  obtain ⟨L, hl, hul, hal⟩ := h
  obtain ⟨K, hk, huk, hak⟩ := k
  refine ⟨_, hl.plus_ok hk, ?_, ?_⟩
  · intro f hf
    rw [Pi.add_apply, hul hf, huk hf]
    exact funext fun p => (hl.plus_act hk (tame_cm hf) p).symm
  · intro q v x
    exact congrArg₂ (· + ·) (hal q v x) (hak q v x)

theorem Has.quiet (h : Has U a) : Quiet U := by
  obtain ⟨L, -, he, -⟩ := h
  intro f hf t
  rw [he hf, he (hf.comp (ESU.cd_shift t))]
  exact funext fun _ => lag_shift L f t _

theorem has_zero : Has (0 : Raw E F) 0 := by
  have hv : (Lag.ofAmp (0 : S3 → ℝ → Lag.Vels → E →L[ℝ] F)).Valid :=
    Lag.valid_ofAmp (fun _ _ _ => contDiffAt_const) zero_lt_one
      (fun _ _ _ hn => (hn rfl).elim)
  refine ⟨_, hv, ?_, fun _ _ _ => rfl⟩
  intro f hf
  funext p
  rw [hv.act_integral (tame_cm hf)]
  simp [Lag.integrand, Lag.ofAmp_amp]

theorem has_sum {ι : Type} {V : ι → Raw E F} {b : ι → Edge E F}
    (h : ∀ i, Has (V i) (b i)) (s : Finset ι) :
    Has (∑ i ∈ s, V i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact has_zero
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (h i).add ih

/-! ### Dressed multiplication -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ G] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ F] in
private theorem Silk.cd {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {P : ESU → E →ₗ[ℝ] F} (h : Silk P) {p : D → ESU} {x}
    (hp : Lag.StagePlot p x) :
    ContDiffAt ℝ ∞ (fun y => (P (p y)).toContinuousLinearMap) x := by
  exact hp.post (f := fun z => (P z).toContinuousLinearMap) (cmAt_of_apply_CLM fun z => h z _)

section
omit [FiniteDimensional ℝ F]
variable {L : Lag F G} {P : ESU → G →ₗ[ℝ] H} {Q : ESU → E →ₗ[ℝ] F}

/-- Multiply kernels on both sides; output time frozen at zero. -/
private def coat (P : ESU → G →ₗ[ℝ] H) (L : Lag F G) (Q : ESU → E →ₗ[ℝ] F) :
    Lag E H :=
  Lag.ofAmp fun q l v =>
    (P (0, q)).toContinuousLinearMap ∘L L.amp q l v ∘L
      (Q (Lag.look (0, q) l v)).toContinuousLinearMap

omit [FiniteDimensional ℝ H] in
private theorem coat_valid (hp : Silk P) (hq : Silk Q) (hl : L.Valid) :
    (coat P L Q).Valid := by
  obtain ⟨_, hd, hw⟩ := hl.windowed
  refine Lag.valid_ofAmp ?_ hd ?_
  · intro _ _ _ x _ _ _ hr ht hv
    have h := Lag.StagePlot.prod (t := fun _ => 0) contDiffAt_const hr
    exact (hp.cd h).clm_comp ((hl.fine hr ht hv).clm_comp (hq.cd (h.look ht hv)))
  exact fun q l v hn => hw q l v (fun he => hn (by simp [he]))

private theorem coat_act (hp : Silk P) (hq : Silk Q) (hl : L.Valid)
    {f} (hf : Cm ESU ∞ f) (q) :
    P (0, q) (L.act (onField Q f) (0, q)) = (coat P L Q).act f (0, q) := by
  have ht := tame_cm (hq.cm hf)
  rw [hl.act_integral ht, (coat_valid hp hq hl).act_integral (tame_cm hf)]
  change (P (0, q)).toContinuousLinearMap _ = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (hl.integrable ht _)]
  unfold Lag.integrand coat
  rw [Lag.ofAmp_amp]
  rfl

variable {V : Raw F G} {b : Edge F G}

private theorem coat_agree (hl : L.Valid) (hp : Silk P) (hq : Silk Q)
    (he : ∀ ⦃f⦄, Cm ESU ∞ f → V f = L.act f)
    (hs : Quiet (onField P ∘ V ∘ onField Q)) ⦃f⦄ (hf : Cm ESU ∞ f) :
    (onField P ∘ V ∘ onField Q) f = (coat P L Q).act f := by
  funext p
  obtain ⟨t, q, rfl⟩ : ∃ t q, p = ESU.shift t (0, q) :=
    ⟨p.1, p.2, by simp [ESU.shift]⟩
  change ((onField P ∘ V ∘ onField Q) f ∘ ESU.shift t) (0, q) = _
  rw [hs hf, lag_shift]
  have ht := hf.comp (ESU.cd_shift t)
  rw [Function.comp_apply, Function.comp_apply, he (hq.cm ht)]
  exact coat_act hp hq hl ht q

private theorem sample_zero (q v) : Lag.sample q 0 v = q := by
  have h : (sph.stereo true).symm (0 : V 3) = (1 : S3) := by
    apply Subtype.ext
    change sph.param true (0 : V 3) = packQ 0 1
    norm_num [sph.param, sph.factor]
    funext i
    fin_cases i <;> rfl
  rw [Lag.sample, Lag.stereo, neg_zero, zero_smul, smul_zero, h, one_mul]

theorem Has.coat (h : Has V b) (hp : Silk P) (hq : Silk Q)
    (hs : Quiet (onField P ∘ V ∘ onField Q)) :
    Has (onField P ∘ V ∘ onField Q) (fun q v x => P (0, q) (b q v (Q (0, q) x))) := by
  obtain ⟨L, hl, he, ha⟩ := h
  refine ⟨_, coat_valid hp hq hl, coat_agree hl hp hq he hs, fun q v x => ?_⟩
  change P (0, q) (L.near q 0 v (Q (0-0, Lag.sample q 0 v) x)) = _
  rw [sample_zero, sub_zero, ha]

theorem Far.coat (h : Far V) (hp : Silk P) (hq : Silk Q)
    (hs : Quiet (onField P ∘ V ∘ onField Q)) : Far (onField P ∘ V ∘ onField Q) := by
  obtain ⟨L, hl, he, ha⟩ := h
  refine ⟨_, coat_valid hp hq hl, coat_agree hl hp hq he hs, ?_⟩
  funext q l v
  simp [Prim.coat, Lag.ofAmp, Lag.amp, ha]

theorem Has.jacket (h : Has V b)
    {P : S3 → G →ₗ[ℝ] H} {Q : S3 → E →ₗ[ℝ] F}
    (hp : Silk (fun p => P p.2)) (hq : Silk (fun p => Q p.2)) :
    Has (onField (fun p => P p.2) ∘ V ∘ onField (fun p => Q p.2))
      (fun q v x => P q (b q v (Q q x))) := by
  refine h.coat hp hq ?_
  intro f hf t
  funext p
  exact congrArg (P p.2) (congrFun (h.quiet (hq.cm hf) t) p)

theorem Has.sand (h : Has V b) (P : G →ₗ[ℝ] H) (Q : E →ₗ[ℝ] F) :
    Has (sand P V Q) (fun q v x => P (b q v (Q x))) :=
  h.jacket (P := fun _ => P) (Q := fun _ => Q) (.const _) (.const _)

theorem Has.pre (h : Has V b) (Q : E →ₗ[ℝ] F) :
    Has (V ∘ pass Q) (fun q v x => b q v (Q x)) :=
  h.sand LinearMap.id Q

end

theorem Has.smul (h : Has U a) (c : ℝ) : Has (c • U) (c • a) :=
  h.sand (c • (LinearMap.id : F →ₗ[ℝ] F)) LinearMap.id

theorem Has.neg (h : Has U a) : Has (-U) (-a) :=
  h.sand (-LinearMap.id) LinearMap.id

theorem Has.sub (h : Has U a) (k : Has U' a') : Has (U - U') (a - a') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem Has.half (h : Has U a) (k : Has U' a') : Has (half U U') (half a a') :=
  (h.add k).smul _

/-! ### Reflection -/

section
variable [ReflectionAPI]
open Action.ReflectionAPI

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem Has.reflect (h : Has U a) (r : Reflection) :
    Has (fun f => U (f ∘ r.map) ∘ r.map) (fun q v => a (r.space q) (vel q v)) := by
  obtain ⟨L, hl, he, ha⟩ := h
  let K : Lag E F :=
    ⟨fun q l v => L.near (r.space q) l (vel q v),
      fun q l z => L.far (r.space q) l (r.space z)⟩
  refine ⟨K, ?_, ?_, fun q v x => ha ..⟩
  · constructor
    · intro q l v
      have hq := Lag.Plot.decode q contDiffAt_fst (x := (q.1, l, v)) rfl
      exact hl.near_plot (cd_space r hq) contDiffAt_snd.fst (cd_vel hq contDiffAt_snd.snd)
    · intro q l v hn
      have hu := hl.near_supp hn
      exact ⟨hu.1, (slow_vel q v).mp hu.2⟩
    · obtain ⟨_, hd, ht⟩ := hl.transverse
      have heq : |connSign r| = 1 := by cases r <;> simp [connSign]
      refine ⟨_, hd, fun q l v hq ht' hv => ht _ l _ ?_ ht' ?_⟩
      · rwa [space_z, abs_mul, heq, one_mul]
      · rwa [xyz_vel]
    · intro q l z
      exact hl.far_plot (cd_space r (Lag.Plot.decode q contDiffAt_fst rfl))
        contDiffAt_snd.fst (cd_space r (Lag.Plot.decode z contDiffAt_snd.snd rfl))
    · obtain ⟨_, hd, ht⟩ := hl.far_supp
      exact ⟨_, hd, fun hn => ht hn⟩
  · intro f hf
    beta_reduce
    rw [he (hf.comp (map_smooth r))]
    funext p
    unfold Function.comp Lag.act Lag.nearAct Lag.farAct
    refine congrArg₂ (· + ·) (integral_congr_ae (.of_forall fun l => ?_))
      (integral_congr_ae (.of_forall fun l => ?_))
    · beta_reduce
      rw [← integral_vel p.2]
      refine integral_congr_ae (.of_forall fun v => ?_)
      simp only [K, Reflection.map, ← sample_space, space_inv]
    · beta_reduce
      rw [← integral_space r]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [K, Reflection.map, space_inv]

theorem Has.bist {A : S3 → E → E} {B : S3 → F → F} {m n : ℕ}
    (h : Has U a) (ha : Turns A m) (hb : Turns B n) (r : Reflection) :
    Has (bist A B r U) (fun q v x => B q (a (r.space q) (vel q v) (A (r.space q) x))) := by
  let P (q) := (hb.lin q).mk'
  let Q (q) := (ha.lin (r.space q)).mk'
  have hp : Silk (fun p => P p.2) := fun x => (hb.smooth x).comp (cd_snd S3.reg)
  have hq : Silk (fun p => Q p.2) :=
    fun x => ((ha.smooth x).comp (space_smooth r)).comp (cd_snd S3.reg)
  have e (f : ESU → E) :
      r.pull A f = (onField (fun p => Q p.2) f) ∘ r.map := by
    funext p
    change A p.2 (f _) = A (r.space (r.space p.2)) _
    rw [space_inv]
  unfold Prim.bist
  rw [show r.pull A = _ from funext e]
  exact (h.reflect r).jacket (P := P) (Q := Q) hp hq

end

/-! ## Dressed mean -/

variable {φ b : ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem far_mean (h : Lag.Cutoff φ b) :
    Far (fun (f : ESU → E) p => Lag.mean φ f p.1) := by
  let L : Lag E E := ⟨0, fun _ l _ => φ l • ContinuousLinearMap.id ℝ E⟩
  refine ⟨L, ?_, ?_, rfl⟩
  · constructor
    · exact fun _ _ _ => contDiffAt_const
    · exact fun hn => (hn rfl).elim
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ => rfl⟩
    · exact fun _ _ _ =>
        (h.smooth.contDiffAt.comp _ contDiffAt_snd.fst).smul contDiffAt_const
    · exact ⟨_, by norm_num, fun hn => h.supp (fun he => hn (by simp [L, he]))⟩
  · intro f _
    funext p
    simp [Lag.mean, Lag.act, Lag.nearAct, Lag.farAct, L, integral_smul]

theorem far_mean₀ [GeoCart] (h : Lag.Cutoff φ b) : Far (mean₀ φ) :=
  (far_mean h).coat silk_dress₀ silk_bare₀ (fun _ => mean₀_shift φ _)

theorem has_mean₁ [GeoCart] (h : Lag.Cutoff φ b) : Has (mean₁ φ) 0 :=
  ((far_mean₀ h).has.sand timePut timeGet).congr (fun _ _ _ => map_zero timePut)

/-- Any represented operator acts additively on smooth data. -/
theorem Has.tame [LagAnalysis] (h : Has U a) : Tame U := by
  obtain ⟨L, hl, he, -⟩ := h
  obtain ⟨T, _, hp⟩ := hl.analyze (Module.finBasis ℝ E).equivFun
    (Module.finBasis ℝ F).equivFun
  have e {f} (hf : Cm ESU ∞ f) : U f = T f :=
    (he hf).trans (hp.on_smooth hf).symm
  constructor
  · intro f hf
    rw [e hf]
    exact hp.retarded.smooth hf
  · intro f g hf hg
    rw [e hf, e hg, e (f := f + g) (hf.add hg), map_add]

/-! ## Dressed, symmetric homotopy -/

namespace Kit

structure Print (k : Kit) (μ : S3 → V 3 → ℝ) : Prop where
  density : Lag.Density μ
  has₁ : Has k.h₁ (edge₁ μ)
  has₂ : Has k.h₂ (edge₂ μ)
  has₃ : Has k.h₃ (edge₃ μ)

variable {k c : Kit}

theorem Print.calm [LagAnalysis] (h : k.Print μ) : k.Calm :=
  ⟨h.has₁.tame, h.has₂.tame, h.has₃.tame⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem half_edge {i : V 4 → E → F} (h : IsBilinearMap ℝ i) (q v x) :
    half (i (ray μ q v) x) (i (ray ν q v) x) = i (ray (half μ ν) q v) x := by
  rw [ray_half, half, half, h.smul_left, h.add_left]

theorem Print.mix [IconAPI] (h : k.Print μ) (g : c.Print ν) :
    (k.mix c).Print (half μ ν) where
  density := density_half h.density g.density
  has₁ := (h.has₁.half g.has₁).congr (half_edge (Icon.real TAlg).i₁_bil)
  has₂ := (h.has₂.half g.has₂).congr (half_edge (Icon.real TAlg).i₂_bil)
  has₃ := (h.has₃.half g.has₃).congr (half_edge (Icon.real TAlg).i₃_bil)

theorem Print.flip [IconAPI] [ReflectionAPI] (h : k.Print μ) (r : Reflection) :
    (k.flip r).Print (flipμ r μ) where
  density := density_flip r h.density
  has₁ := (h.has₁.bist turns_A₁ turns_A₀ r).congr (i₁_flip turns_A₀ r μ)
  has₂ := (h.has₂.bist turns_A₂ turns_A₁ r).congr (i₂_flip turns_A₀ r μ)
  has₃ := (h.has₃.bist turns_A₃ turns_A₂ r).congr (i₃_flip turns_A₀ r μ)

variable [GeoCart]

open Starting in
theorem starting_print [IconAPI] {s : Lag.Seed TAlg} (h : s.OK) :
    (kit s).Print s.μ where
  density := h.density
  has₁ := by
    have h' : Has s.h₁.act (edge₁ s.μ) :=
      ⟨_, h.valid₁, fun _ _ => rfl, fun q v x => by
        rw [h.edge₁, edge₁, ray, (Icon.real TAlg).i₁_bil.smul_left]⟩
    refine (h'.coat silk_dress₀ silk_bare₁ (quiet₁ h)).congr fun q v x => ?_
    unfold edge₁ bare₁
    rw [← Icon.map_i₁]
    exact dress_bare₀ _ _
  has₂ := by
    have h' : Has s.h₂.act (edge₂ s.μ) :=
      ⟨_, h.valid₂, fun _ _ => rfl, fun q v x => by
        rw [h.edge₂, edge₂, ray, (Icon.real TAlg).i₂_bil.smul_left]⟩
    refine (h'.coat silk_dress₁ silk_bare₂ (quiet₂ h)).congr fun q v x => ?_
    unfold edge₂ bare₂
    rw [← Icon.map_i₂]
    exact dress_bare₁ _ _
  has₃ := by
    have h' : Has s.h₃.act (edge₃ s.μ) :=
      ⟨_, h.valid₃, fun _ _ => rfl, fun q v x => by
        rw [h.edge₃, edge₃, ray, (Icon.real TAlg).i₃_bil.smul_left]⟩
    refine (h'.coat silk_dress₂ silk_bare₁ (quiet₃ h)).congr fun q v x => ?_
    unfold edge₃ bare₁
    rw [← Icon.map_i₃]
    exact dress_bare₂ _ _

variable [StabilizerAPI]

/-- A symmetric retarded homotopy on smooth data, including
its defect and its leading coefficient. -/
structure Crafted (k : Kit) (φ b : ℝ → ℝ) (μ : S3 → V 3 → ℝ) : Prop
    extends Good k φ b, Print k μ where
  fixed (r) : flipμ r μ = μ

variable [IconAPI] [ReflectionAPI] [GeoExterior] [CovarianceAPI] [LagAnalysis]

private theorem step (r : Reflection) (e : k.Equations φ b) (h : k.Print μ) :
    (k.mix (k.flip r)).Equations φ b ∧
    (k.mix (k.flip r)).Print (half μ (flipμ r μ)) :=
  ⟨e.mix (e.flip h.calm r) h.calm (h.flip r).calm, h.mix (h.flip r)⟩

theorem exists_crafted [LagPathAPI] : ∃ k φ b μ, Crafted k φ b μ := by
  obtain ⟨s, hs⟩ := LagPathAPI.seed TAlg
  have h := starting_print hs
  have e := Starting.equations hs h.calm
  obtain ⟨e', h'⟩ := step .wall e h
  obtain ⟨e'', h''⟩ := step .inversion e' h'
  exact ⟨(Starting.kit s).both, _, _, sym flipμ s.μ,
    ⟨e'', h''.calm, hs.cutoff, symmetric_both _⟩, h'', fun r => sym_density_fixed r _⟩

end Kit

end

/-!
## Compression and gradient recovery

Two sets of operators derived from the flat homotopy (`Kit`).

* High connection: compress the homotopy to the Lorentz piece.
  The leakage due to the connection not preserving that piece is
  order zero, between complementary components. Thus in the compressed
  Cartan formula the resulting errors use **off-diagonal** entries
  of the homotopy and have order −2.
* Gradient recovery on one-forms: apply the homotopy columnwise to
  the covariant gradient and correct for the connection on the
  column indices. Upon averaging with a reflection the correction
  has order −2.
-/

/-! ### High connection -/

namespace Kit

def c₁ (a : Kit) := sand out₀ a.h₁ in₁
def c₂ (a : Kit) := sand out₁ a.h₂ in₂
def c₃ (a : Kit) := sand out₂ a.h₃ in₁

def r₁ [GeoCart] (a : Kit) (φ : ℝ → ℝ) :=
  sand back₀ a.h₁ in₁ - sand out₁ a.h₂ spill₁ - sand out₁ (mean₁ φ) in₁

def r₂ (a : Kit) :=
  sand back₁ a.h₂ in₂ - sand out₂ a.h₃ spill₂

variable {a : Kit} {φ b : ℝ → ℝ}

theorem Calm.cm_c₁ (h : a.Calm) {f} (hf : Cm ESU ∞ f) : Cm ESU ∞ (a.c₁ f) :=
  pass_cm _ (h.t₁.cm (pass_cm _ hf))

theorem Calm.cm_c₂ (h : a.Calm) {f} (hf : Cm ESU ∞ f) : Cm ESU ∞ (a.c₂ f) :=
  pass_cm _ (h.t₂.cm (pass_cm _ hf))

private theorem compressed {X : Type} [AddCommGroup X] {a b c f d w : ESU → X}
    (e : a + (b + c) = f - d) : a + w + b = f + (w - c - d) := by
  rw [← eq_sub_iff_add_eq.mp e]
  abel

private theorem compressed' {X : Type} [AddCommGroup X] {a b c f w : ESU → X}
    (e : a + (b + c) = f) : a + w + b = f + (w - c) := by
  rw [← e]
  abel

namespace Good

variable [GeoCart] [GeoExterior] [StabilizerAPI] [IconAPI]
variable (h : a.Good φ b)
include h

theorem high₁ {f} (hf : Cm ESU ∞ f) :
    highDiff₀ (a.c₁ f) + a.c₂ (highDiff f) = f + a.r₁ φ f := by
  have ein : connDiff (pass in₁ f) = pass in₂ (highDiff f) + pass spill₁ f :=
    funext fun p => connDiff_in₁ (hf.of_le (by decide) p)
  have e := h.exact₁ (pass_cm in₁ hf)
  rw [ein, h.t₂.add (pass_cm _ (frozen_highDiff.tame.cm hf)) (pass_cm _ hf)] at e
  replace e := congrArg (pass out₁) e
  rw [(pass_lin _).map_add, (pass_lin _).map_add, IsLinearMap.map_sub (pass_lin out₁)] at e
  have eout : highDiff₀ (a.c₁ f) =
      pass out₁ (connDiff₀ (a.h₁ (pass in₁ f))) + pass back₀ (a.h₁ (pass in₁ f)) := by
    have hu : Cm ESU ∞ (a.h₁ (pass in₁ f)) := h.t₁.cm (pass_cm _ hf)
    rw [c₁, sand_apply, pass_eq]
    funext p
    rw [Pi.add_apply, pass_apply, pass_apply]
    exact highDiff₀_out₀ (hu.of_le (by decide) p)
  rw [eout]
  simp only [c₂, r₁, Pi.sub_apply, sand_apply]
  exact compressed e

theorem high₂ {f} (hf : Cm ESU ∞ f) :
    highDiff (a.c₂ f) + a.c₃ (highDiff₂ f) = f + a.r₂ f := by
  have ein : connDiff₂ (pass in₂ f) = pass in₁ (highDiff₂ f) + pass spill₂ f :=
    funext fun p => connDiff₂_in₂ (hf.of_le (by decide) p)
  have e := h.exact₂ (pass_cm in₂ hf)
  rw [ein, h.t₃.add (pass_cm _ (frozen_highDiff₂.tame.cm hf)) (pass_cm _ hf)] at e
  replace e := congrArg (pass out₂) e
  rw [(pass_lin _).map_add, (pass_lin _).map_add] at e
  have eout : highDiff (a.c₂ f) =
      pass out₂ (connDiff (a.h₂ (pass in₂ f))) + pass back₁ (a.h₂ (pass in₂ f)) := by
    have hu : Cm ESU ∞ (a.h₂ (pass in₂ f)) := h.t₂.cm (pass_cm _ hf)
    rw [c₂, sand_apply, pass_eq]
    funext p
    rw [Pi.add_apply, pass_apply, pass_apply]
    exact highDiff_out₁ (hu.of_le (by decide) p)
  rw [eout]
  simp only [c₃, r₂, Pi.sub_apply, sand_apply]
  exact compressed' e

end Good

theorem Symmetric.c₁ (h : a.Symmetric) : Respects (turnOne turnLor) turnLor a.c₁ :=
  h.h₁.sand inter_out inter_in.one

theorem Symmetric.c₂ (h : a.Symmetric) : Respects (turnTwo turnLor) (turnOne turnLor) a.c₂ :=
  h.h₂.sand inter_out.one inter_in.two

theorem Symmetric.c₃ (h : a.Symmetric) : Respects (turnTri turnLor) (turnTwo turnLor) a.c₃ :=
  h.h₃.sand inter_out.two inter_in.tri

namespace Print

variable {μ : S3 → V 3 → ℝ}

private theorem through₁ (q v x) :
    edge₁ μ q v (in₁ x) = in₀ (edge₁ μ q v x) :=
  (Icon.map_i₁ in₀ _ _).symm

private theorem through₂ (q v x) :
    edge₂ μ q v (in₂ x) = in₁ (edge₂ μ q v x) :=
  (Icon.map_i₂ in₀ _ _).symm

private theorem through₃ (q v x) :
    edge₃ μ q v (in₁ x) = in₂ (edge₃ μ q v x) :=
  (Icon.map_i₃ in₀ _ _).symm

variable (h : a.Print μ)
include h

theorem has_c₁ : Has a.c₁ (edge₁ μ) :=
  (h.has₁.sand out₀ in₁).congr fun _ _ _ => by rw [through₁, out_in₀]

theorem has_c₂ : Has a.c₂ (edge₂ μ) :=
  (h.has₂.sand out₁ in₂).congr fun _ _ _ => by rw [through₂, out_in₁]

theorem has_c₃ : Has a.c₃ (edge₃ μ) :=
  (h.has₃.sand out₂ in₁).congr fun _ _ _ => by rw [through₃, out_in₂]

variable [IconAPI]

theorem has_r₂ : Has a.r₂ 0 := by
  refine ((h.has₂.sand back₁ in₂).sub (h.has₃.sand out₂ spill₂)).congr fun q v x => ?_
  simp only [Pi.sub_apply, Pi.zero_apply]
  rw [through₂, back₁_in]
  rw [edge₃, out₂, Icon.map_i₃, ← out₁, out_spill₂, sub_eq_zero]
  exact (map_zero ((Icon.real LorAlg).i₃_bil.toLinearMap _)).symm

theorem has_r₁ [GeoCart] (hc : Lag.Cutoff φ b) : Has (a.r₁ φ) 0 := by
  refine (((h.has₁.sand back₀ in₁).sub (h.has₂.sand out₁ spill₁)).sub
    ((has_mean₁ hc).sand out₁ in₁)).congr fun q v x => ?_
  simp only [Pi.sub_apply, Pi.zero_apply]
  rw [through₁, back₀_in, map_zero, sub_zero]
  rw [edge₂, out₁, Icon.map_i₂, ← out₂, out_spill₁, sub_eq_zero]
  exact (map_zero ((Icon.real LorAlg).i₂_bil.toLinearMap _)).symm

end Print

open Action.ReflectionAPI

variable [GeoCart] [GeoExterior] [StabilizerAPI] [IconAPI] [ReflectionAPI]

theorem Good.r₁ (h : a.Good φ b) : Respects (turnOne turnLor) (turnOne turnLor) (a.r₁ φ) := by
  intro r f hf
  have t := turns_C₁
  have e := h.high₁ (pull_cm t r hf)
  rw [h.symm.c₁ r hf, respects_highDiff₀ r (h.cm_c₁ hf),
    respects_highDiff r hf, h.symm.c₂ r (frozen_highDiff.tame.cm hf),
    ← (pull_linear t r).map_add, h.high₁ hf, (pull_linear t r).map_add] at e
  exact add_left_cancel e.symm

theorem Good.r₂ (h : a.Good φ b) : Respects (turnTwo turnLor) (turnTwo turnLor) a.r₂ := by
  intro r f hf
  have t := turns_C₂
  have e := h.high₂ (pull_cm t r hf)
  rw [h.symm.c₂ r hf, respects_highDiff r (h.cm_c₂ hf),
    respects_highDiff₂ r hf, h.symm.c₃ r (frozen_highDiff₂.tame.cm hf),
    ← (pull_linear t r).map_add, h.high₂ hf, (pull_linear t r).map_add] at e
  exact add_left_cancel e.symm

end Kit

/-! ### Gradient recovery -/

def coeff (j : Fin 4) : Frm TAlg →ₗ[ℝ] TAlg := LinearMap.proj j

def coeffPut (j : Fin 4) : TAlg →ₗ[ℝ] Frm TAlg := LinearMap.single ℝ (fun _ => TAlg) j

theorem sum_coeff (f : Fin 4 → TAlg) : ∑ j, coeffPut j (f j) = f := by
  funext i
  simp [coeffPut, Pi.single_apply]

def col (j : Fin 4) := lift1 (coeff j)

def gamma : Frm TAlg →ₗ[ℝ] Frm (Frm TAlg) :=
  LinearMap.pi fun i => LinearMap.pi fun j => sum4 fun l => ESU.gamma i j l • coeff l

theorem connGrad_col [GeoExterior] {f} (hf : Cm ESU ∞ f) (j) :
    pass (col j) (connGrad f) + pass (col j) (pass gamma f) =
      connDiff₀ (pass (coeff j) f) := by
  funext p i
  have e := Ed_linear (coeff j).isLinear (hf.of_le (by decide) p)
  change (Ed f p i j - gamma (f p) i j + (ESU.A₀ i).br (f p j)) + gamma (f p) i j =
    Ed (fun x => coeff j (f x)) p i + _
  rw [e, add_right_comm, sub_add_cancel]
  rfl

/-- On a pair of one-form indices (grad input), apply h₁ columnwise. -/
def Kit.colGrad (a : Kit) : Raw (Frm (Frm TAlg)) (Frm TAlg) :=
  fun f p j => a.h₁ (pass (col j) f) p

/-- Apply the degree-zero defect columnwise. -/
def colMean [GeoCart] (φ : ℝ → ℝ) : Raw (Frm TAlg) (Frm TAlg) :=
  fun f p j => mean₀ φ (pass (coeff j) f) p

def Kit.colVal [GeoCart] (a : Kit) (φ : ℝ → ℝ) :=
  a.colGrad ∘ pass gamma + colMean φ

local notation "A₁" => Frm TAlg
local notation "A₁₁" => Frm (Frm TAlg)
local notation "τ" => turnOne turnAlg
local notation "σ" => turnOne (turnOne turnAlg)

def Recovers (U : Raw A₁₁ A₁) (V : Raw A₁ A₁) : Prop :=
  ∀ ⦃f⦄, Cm ESU ∞ f → U (connGrad f) + V f = f

namespace Recovers

variable {U U' : Raw A₁₁ A₁} {V V' : Raw A₁ A₁}

theorem mix (h : Recovers U V) (k : Recovers U' V') :
    Recovers (half U U') (half V V') := by
  intro f hf
  rw [half_apply, half_apply, half_add, h hf, k hf]
  exact half_self _

variable [GeoExterior] [ReflectionAPI]

theorem flip (h : Recovers U V) (r : Reflection) :
    Recovers (bist σ τ r U) (bist τ τ r V) := by
  intro f hf
  simp only [bist, Function.comp_apply]
  rw [← (pull_linear turns_A₁ r).map_add, ← respects_connGrad r hf,
    h (pull_cm turns_A₁ r hf), ReflectionAPI.pull_inv turns_A₁]

theorem both (h : Recovers U V) :
    Recovers (sym (bist σ τ) U) (sym (bist τ τ) V) :=
  let k := h.mix (h.flip .wall)
  k.mix (k.flip .inversion)

end Recovers

namespace Kit

def readGrad (a : Kit) := sym (bist σ τ) a.colGrad

def readVal [GeoCart] (a : Kit) (φ : ℝ → ℝ) := sym (bist τ τ) (a.colVal φ)

theorem respects_grad [ReflectionAPI] (a : Kit) : Respects σ τ a.readGrad :=
  sym_bist (ReflectionAPI.turnOne_turns turns_A₁) turns_A₁ _

variable [GeoCart]

theorem respects_val [ReflectionAPI] (a : Kit) (φ) : Respects τ τ (a.readVal φ) :=
  sym_bist turns_A₁ turns_A₁ _

variable [StabilizerAPI] [GeoExterior] [IconAPI] {a : Kit} {φ b : ℝ → ℝ}

theorem Good.column (h : a.Good φ b) : Recovers a.colGrad (a.colVal φ) := by
  intro f hf
  rw [colVal, Pi.add_apply, ← add_assoc]
  funext p j
  have e : a.h₁ (pass (col j) (connGrad f)) + a.h₁ (pass (col j) (pass gamma f)) +
      mean₀ φ (pass (coeff j) f) = pass (coeff j) f := by
    rw [← h.t₁.add (pass_cm _ (frozen_connGrad.tame.cm hf)) (pass_cm _ (pass_cm _ hf)),
      connGrad_col hf, h.exact₀ (pass_cm _ hf), sub_add_cancel]
  exact congrFun e p

theorem Good.recovers [ReflectionAPI] (h : a.Good φ b) :
    Recovers a.readGrad (a.readVal φ) :=
  h.column.both

end Kit

/-! ### The edge cancellation -/

theorem gamma_apply (x) : gamma x = ESU.gammaTerm x := by
  funext i j
  rfl

theorem gamma_turn [GeoExterior] (q) (x) : gamma (τ q x) = -(σ q (gamma x)) := by
  rw [gamma_apply, gamma_apply, gammaTerm_turnAlg]

private theorem has_columns {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Raw E A₁} {b : Edge E A₁}
    (h : ∀ j, Has (fun f p => U f p j) (fun q v x => b q v x j)) :
    Has U b := by
  let T (j) : Raw E A₁ := fun f p => coeffPut j (U f p j)
  let a (j) : Edge E A₁ := fun q v x => coeffPut j (b q v x j)
  have ht (j) : Has (T j) (a j) := (h j).sand (coeffPut j) LinearMap.id
  have eu : ∑ j, T j = U := by
    funext f p
    rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_coeff _
  have eb : ∑ j, a j = b := by
    funext q v x
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    exact sum_coeff _
  rw [← eu, ← eb]
  exact has_sum ht _

namespace Kit

variable {a : Kit} {μ : S3 → V 3 → ℝ} {φ b : ℝ → ℝ}

theorem Print.has_colGrad (h : a.Print μ) : Has a.colGrad (edge₁ μ) := by
  refine has_columns fun j => (h.has₁.pre (col j)).congr ?_
  exact fun q v x => (Icon.map_i₁ (coeff j) _ x).symm

variable [GeoCart] [StabilizerAPI]

private def tailEdge (μ : S3 → V 3 → ℝ) : Edge A₁ A₁ :=
  fun q v x => edge₁ μ q v (gamma x)

namespace Crafted

variable (h : a.Crafted φ b μ)
include h

private theorem has_colVal : Has (a.colVal φ) (tailEdge μ) := by
  have hm : Has (colMean φ) 0 :=
    has_columns fun j => (far_mean₀ h.cut).has.pre (coeff j)
  exact ((h.has_colGrad.pre gamma).add hm).congr fun _ _ _ => add_zero _

variable [ReflectionAPI] [IconAPI]

private theorem flip_ray (r : Reflection) (q v x) :
    τ q (edge₁ μ (r.space q) (vel q v) (σ (r.space q) x)) = edge₁ μ q v x := by
  simpa only [edge₁, h.fixed] using i₁_flip turns_A₁ r μ q v x

private theorem stepGrad (r : Reflection) {U : Raw A₁₁ A₁} (hu : Has U (edge₁ μ)) :
    Has (half U (bist σ τ r U)) (edge₁ μ) := by
  have hf := hu.bist (ReflectionAPI.turnOne_turns turns_A₁) turns_A₁ r
  simpa only [half_self] using hu.half (hf.congr (h.flip_ray r))

theorem has_grad : Has a.readGrad (edge₁ μ) :=
  h.stepGrad .inversion (h.stepGrad .wall h.has_colGrad)

variable [GeoExterior]

private theorem flip_tail (r : Reflection) (q v x) :
    τ q (tailEdge μ (r.space q) (vel q v) (τ (r.space q) x)) = -(tailEdge μ q v x) := by
  have hn q v (y : A₁₁) : edge₁ μ q v (-y) = -edge₁ μ q v y :=
    map_neg ((Icon.real A₁).i₁_bil.toLinearMap _) y
  unfold tailEdge
  rw [gamma_turn, hn, IsLinearMap.map_neg (turns_A₁.lin q), h.flip_ray]

/-- The order −1 edge in the columnwise recovery formula cancels
upon reflection averaging. -/
theorem has_val : Has (a.readVal φ) 0 := by
  let U := a.colVal φ
  let F := bist τ τ
  let V := half U (F .wall U)
  have hm : Has (F .wall U) (-tailEdge μ) :=
    (h.has_colVal.bist turns_A₁ turns_A₁ .wall).congr (h.flip_tail .wall)
  have hv : Has V 0 := by
    have e : half (tailEdge μ) (-tailEdge μ) = 0 := by rw [half, add_neg_cancel, smul_zero]
    rw [← e]
    exact h.has_colVal.half hm
  have hi : Has (F .inversion V) 0 :=
    (hv.bist turns_A₁ turns_A₁ .inversion).congr fun q _ _ => (turns_A₁.lin q).map_zero
  simpa only [readVal, sym, half_self] using hv.half hi

end Crafted
end Kit
end

/-! ## Assembly: install the retarded operators -/

open Action CEFE Reflection Micro Ultra Set
open scoped ContDiff FastInstances FastInstances.Normed

section

variable {E F I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I] [Fintype J]

set_option genSizeOf false in
set_option genInjectivity false in
/-- Both realizations of U. -/
structure Installed
    (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
    (A : S3 → E → E) (B : S3 → F → F)
    (m : ℝ) (a : FSym I J) (U : Raw E F) where
  T : PhysicalOp E F
  S : PerOp I J
  ret : Retarded T
  spec : RetardedSpec d e A B m a T S
  enacts [Period] : Enacts d e U S

variable {d : E ≃ₗ[ℝ] (I → ℝ)} {e : F ≃ₗ[ℝ] (J → ℝ)}
  {A : S3 → E → E} {B : S3 → F → F} {m : ℝ} {a : FSym I J} {U : Raw E F}

@[elab_without_expected_type]
theorem band [StationAPI] [Period] {T} {S : PerOp I J}
    (h : RetardedSpec d e A B m a T S) (k : Retarded T) :
    Band d e T S :=
  .retarded k h.station.rigid h.cf

@[elab_without_expected_type]
theorem reflects [StationAPI] [BaseAPI] [LocalPWAPI]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {T} {S : PerOp I J}
    (h : RetardedSpec d e A B m a T S) (k : Retarded T)
    {i j} (ha : Turns A i) (hb : Turns B j) :
    Reflects T A B := by
  let : Period := ⟨1, le_rfl⟩
  intro f hf r
  exact (band h k).pull ha hb r (h.reflect r) hf

variable [SymbolAPI]

theorem drop_order {S : PerOp I J} (hs : Station (-1) S)
    (hp : ∀ [HPeriod], Principal .base 1 (-1) S a)
    (h : m = -1 ∨ m = -2 ∧ a = 0) :
    Station m S := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact hs
  refine ⟨hs.coherent, ?_⟩
  intro
  rw [show (-2 : ℝ) = -1 - 1 from by norm_num]
  exact hp.lower Principal.zero.symbol

variable [StationAPI] [LocalPWAPI]

omit [SymbolAPI] in
@[elab_without_expected_type]
theorem raw_enacts [Period] {L : Lag E F} {T : PhysicalOp E F} {S : PerOp I J}
    (hp : L.Pair d e T S)
    (he : ∀ ⦃f⦄, Cm ESU ∞ f → U f = L.act f) :
    Enacts d e U S := by
  refine Enacts.congr (U := T) ?_ fun _ _ h => (hp.on_smooth h).trans (he h).symm
  exact ⟨hp.station.rigid, fun _ => hp.retarded.smooth,
    fun hf h => hp.retarded.per (.of_cm h) hf, fun hf h => hp.cf hf (.of_cm h)⟩

variable [LagAnalysis] [BaseAPI] [Osc.API]
  {i j : ℕ} {μ : S3 → V 3 → ℝ}

theorem install {b : Edge E F} (h : Has U b)
    (hd : Lag.Density μ)
    (ha : Turns A i) (hb : Turns B j) (hr : Respects A B U)
    {M : (Fin 4 → ℂ) → Matrix J I ℂ} (hm : IsLinearMap ℂ M)
    (edge : ∀ q v, Pack.matrix d e (b q v) = M (Icon.cx (ray μ q v)))
    (symb : ∀ p ξ, a p ξ = -Complex.I • M (needle μ p.2 ξ))
    (order : m = -1 ∨ m = -2 ∧ a = 0) :
    Nonempty (Installed d e A B m a U) := by
  obtain ⟨L, hl, he, near⟩ := h
  obtain ⟨T, S, hp⟩ := hl.analyze d e
  have principal [HPeriod] : Principal .base 1 (-1) S a := by
    refine hp.principal.congr (.of_forall rfl) (.of_forall fun p ξ hx => ?_)
    have hξ : ξ ≠ 0 := by rintro rfl; norm_num at hx
    rw [symb]
    have eq (q v) : Pack.matrix d e (L.near q 0 v) = M (Icon.cx (ray μ q v)) :=
      (congrArg _ (funext (near q v))).trans (edge q v)
    ext k l : 2
    rw [Lag.leading, Matrix.of_apply]
    simp_rw [eq]
    exact matrix_needle hd hm _ hξ _ _
  have en [Period] := raw_enacts hp he
  have spec : RetardedSpec d e A B m a T S :=
    ⟨hp.cf, fun hper hf => hp.cf hper (.of_cm hf),
      drop_order hp.station principal order, principal,
      en.bar, fun r => hr.transfer en ha hb r⟩
  exact ⟨⟨T, S, hp.retarded, spec, en⟩⟩

theorem zero_tier (hd : Lag.Density μ) (ha : Turns A i)
    {T} (h : Has T 0) (hr : Respects A A T) :
    Nonempty (Installed d d A A (-2) 0 T) := by
  refine install h hd ha ha hr (M := 0) ?_ ?_ ?_ (.inr ⟨rfl, rfl⟩)
  · constructor <;> simp
  · simp [Pack.matrix]; rfl
  · simp

variable (d A)
variable [ReflectionAPI] [IconAPI] [FiniteDimensional ℝ E]
open Action.ReflectionAPI

abbrev Tier₁ (μ : S3 → V 3 → ℝ) :=
  Installed (Pack.one d) d (turnOne A) A (-1)
    (fun p ξ => -Complex.I • icon₁ (needle μ p.2 ξ))

theorem tier₁ (hd : Lag.Density μ) (ha : Turns A i)
    {T} (h : Has T (edge₁ μ)) (hr : Respects (turnOne A) A T) :
    Nonempty (Tier₁ d A μ T) :=
  install h hd (turnOne_turns ha) ha hr (Icon.mat I).icon₁_lin
    (fun _ _ => (Icon.pack d).i₁_mat _) (fun _ _ => rfl) (.inl rfl)

abbrev Tier₂ (μ : S3 → V 3 → ℝ) :=
  Installed (Pack.two d) (Pack.one d) (turnTwo A) (turnOne A) (-1)
    (fun p ξ => -Complex.I • icon₂ (needle μ p.2 ξ))

theorem tier₂ (hd : Lag.Density μ) (ha : Turns A i)
    {T} (h : Has T (edge₂ μ)) (hr : Respects (turnTwo A) (turnOne A) T) :
    Nonempty (Tier₂ d A μ T) :=
  install h hd (turnTwo_turns ha) (turnOne_turns ha) hr (Icon.mat I).icon₂_lin
    (fun _ _ => (Icon.pack d).i₂_mat _) (fun _ _ => rfl) (.inl rfl)

abbrev Tier₃ (μ : S3 → V 3 → ℝ) :=
  Installed (Pack.one d) (Pack.two d) (turnTri A) (turnTwo A) (-1)
    (fun p ξ => -Complex.I • icon₃ (needle μ p.2 ξ))

theorem tier₃ (hd : Lag.Density μ) (ha : Turns A i)
    {T} (h : Has T (edge₃ μ)) (hr : Respects (turnTri A) (turnTwo A) T) :
    Nonempty (Tier₃ d A μ T) :=
  install h hd (turnTri_turns ha) (turnTwo_turns ha) hr (Icon.mat I).icon₃_lin
    (fun _ _ => (Icon.pack d).i₃_mat _) (fun _ _ => rfl) (.inl rfl)

end

/-! ## Two-sided realizations of the homotopy -/

abbrev TierZero {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : E ≃ₗ[ℝ] (I → ℝ)) (A : S3 → E → E) :=
  Installed d d A A (-2) 0

variable [GeoCart]

set_option genSizeOf false in
set_option genInjectivity false in
structure Deck (k : Kit) (φ : ℝ → ℝ) (μ : S3 → V 3 → ℝ) where
  a₁ : Tier₁ Pack.alg turnAlg μ k.h₁
  a₂ : Tier₂ Pack.alg turnAlg μ k.h₂
  a₃ : Tier₃ Pack.alg turnAlg μ k.h₃
  c₁ : Tier₁ Pack.lor turnLor μ k.c₁
  c₂ : Tier₂ Pack.lor turnLor μ k.c₂
  c₃ : Tier₃ Pack.lor turnLor μ k.c₃
  r₁ : TierZero (Pack.one Pack.lor) (turnOne turnLor) (k.r₁ φ)
  r₂ : TierZero (Pack.two Pack.lor) (turnTwo turnLor) k.r₂
  grad : Tier₁ (Pack.one Pack.alg) (turnOne turnAlg) μ k.readGrad
  val : TierZero (Pack.one Pack.alg) (turnOne turnAlg) (k.readVal φ)

variable {k : Kit} {φ b : ℝ → ℝ} {μ : S3 → V 3 → ℝ}

namespace Deck

variable (x : Deck k φ μ)

abbrev primitive (L : PerOp Ix.Alg Ix.a) : Primitive where
  ha₁ := x.a₁.T
  ha₂ := x.a₂.T
  ha₃ := x.a₃.T
  hc₁ := x.c₁.T
  hc₂ := x.c₂.T
  hc₃ := x.c₃.T
  rc₁ := x.r₁.T
  rc₂ := x.r₂.T
  lrGrad := x.grad.T
  lrVal := x.val.T
  ha₁Op := x.a₁.S
  ha₂Op := x.a₂.S
  ha₃Op := x.a₃.S
  hc₁Op := x.c₁.S
  hc₂Op := x.c₂.S
  hc₃Op := x.c₃.S
  rc₁Op := x.r₁.S
  rc₂Op := x.r₂.S
  lrGradOp := x.grad.S
  lrValOp := x.val.S
  laOp := L
  primitiveSym := needle μ

variable [StabilizerAPI] (h : k.Crafted φ b μ)
include h

theorem exists_deck [StationAPI] [SymbolAPI] [BaseAPI] [LocalPWAPI]
    [LagAnalysis] [Osc.API] [ReflectionAPI] [IconAPI] [GeoExterior] :
    Nonempty (Deck k φ μ) := ⟨{
  a₁ := (tier₁ _ _ h.density turns_A₀ h.has₁ h.symm.h₁).some
  a₂ := (tier₂ _ _ h.density turns_A₀ h.has₂ h.symm.h₂).some
  a₃ := (tier₃ _ _ h.density turns_A₀ h.has₃ h.symm.h₃).some
  c₁ := (tier₁ _ _ h.density turns_C₀ h.has_c₁ h.symm.c₁).some
  c₂ := (tier₂ _ _ h.density turns_C₀ h.has_c₂ h.symm.c₂).some
  c₃ := (tier₃ _ _ h.density turns_C₀ h.has_c₃ h.symm.c₃).some
  r₁ := (zero_tier h.density turns_C₁ (h.has_r₁ h.cut) h.r₁).some
  r₂ := (zero_tier h.density turns_C₂ h.has_r₂ h.r₂).some
  grad := (tier₁ _ _ h.density turns_A₁ h.has_grad k.respects_grad).some
  val := (zero_tier h.density turns_A₁ h.has_val (k.respects_val φ)).some
}⟩

theorem pictures : Pictures k φ b x.a₁.S x.a₂.S x.a₃.S :=
  ⟨h.toGood, x.a₁.enacts, x.a₂.enacts, x.a₃.enacts⟩

variable [StationAPI] [ExtOpAPI] [BaseAPI]

theorem soft [LagAnalysis] [LocalPWAPI] : Softens (defect₀ x.a₁.S) := by
  obtain ⟨K, hk, he, h0⟩ := far_mean₀ h.cut
  obtain ⟨_, D, hd⟩ := hk.analyze Pack.alg Pack.alg
  exact (x.pictures h).softens_defect₀ (D := D) (fun m => hd.far_only m h0)
    (raw_enacts hd he)

variable [IconAPI] [GeoExterior]

section
variable [Period]

theorem high₁ : highDiff₀Op ⊚ x.c₁.S + x.c₂.S ⊚ highDiffOp = 1 + x.r₁.S :=
  ((first_highDiff₀.enacts.comp x.c₁.enacts).add
    (x.c₂.enacts.comp first_highDiff.enacts)).transfer
      ((Enacts.one _).add x.r₁.enacts) (fun _ _ => h.high₁)

theorem high₂ : highDiffOp ⊚ x.c₂.S + x.c₃.S ⊚ highDiff₂Op = 1 + x.r₂.S :=
  ((first_highDiff.enacts.comp x.c₂.enacts).add
    (x.c₃.enacts.comp first_highDiff₂.enacts)).transfer
      ((Enacts.one _).add x.r₂.enacts) (fun _ _ => h.high₂)

theorem lr [ReflectionAPI] : x.grad.S ⊚ connGradOp + x.val.S = 1 :=
  ((x.grad.enacts.comp first_connGrad.enacts).add x.val.enacts).transfer
    (.one _) (fun _ _ hf => h.recovers hf)

end

variable [ReflectionAPI] {L : PerOp Ix.Alg Ix.a}

theorem spectral (p : Pole x.a₁.S x.a₂.S L) : @PrimitiveSpectral (x.primitive L) :=
  letI := x.primitive L
  {
    spec_ha₁ := x.a₁.spec
    spec_ha₂ := x.a₂.spec
    spec_ha₃ := x.a₃.spec
    spec_hc₁ := x.c₁.spec
    spec_hc₂ := x.c₂.spec
    spec_hc₃ := x.c₃.spec
    spec_rc₁ := x.r₁.spec
    spec_rc₂ := x.r₂.spec
    spec_lrGrad := x.grad.spec
    spec_lrVal := x.val.spec
    ha_exact₂_op := (x.pictures h).exact₂
    hc_exact₁_op := x.high₁ h
    hc_exact₂_op := x.high₂ h
    lr_exact_op := x.lr h
    ha₁_project₁ := (x.pictures h).stab₁
    ha₂_project₂ := (x.pictures h).stab₂
    station_la := p.station
    station_la_sub := p.sub
    principal_la := p.principal
    bar_la := p.bar
    reflect_la := p.reflect
    la_project₀ := p.project
    connDiff_la := p.closed
    ha₁_la := p.right
    ha₁_split := p.split
  }

end Deck

theorem physical [StationAPI] [ExtOpAPI] [BaseAPI] [LocalPWAPI]
    [StabilizerAPI] [ReflectionAPI] [GeoExterior]
    [Primitive] [PrimitiveSpectral]
    (q : Pictures k φ b ha₁Op ha₂Op ha₃Op)
    (a₁ : Retarded ha₁)
    (a₂ : Retarded ha₂)
    (a₃ : Retarded ha₃)
    (c₁ : Retarded hc₁)
    (c₂ : Retarded hc₂)
    (c₃ : Retarded hc₃)
    (r₁ : Retarded rc₁)
    (r₂ : Retarded rc₂)
    (grad : Retarded lrGrad)
    (val : Retarded lrVal) :
    PrimitivePhysical :=
  letI : Period := ⟨1, le_rfl⟩
  have ba₁ := band spec_ha₁ a₁
  have ba₂ := band spec_ha₂ a₂
  have ba₃ := band spec_ha₃ a₃
  have bc₁ := band spec_hc₁ c₁
  have bc₂ := band spec_hc₂ c₂
  have bc₃ := band spec_hc₃ c₃
  have br₁ := band spec_rc₁ r₁
  have br₂ := band spec_rc₂ r₂
  have bgrad := band spec_lrGrad grad
  have bval := band spec_lrVal val
  {
    retarded_ha₁ := a₁
    retarded_ha₂ := a₂
    retarded_ha₃ := a₃
    retarded_hc₁ := c₁
    retarded_hc₂ := c₂
    retarded_hc₃ := c₃
    retarded_rc₁ := r₁
    retarded_rc₂ := r₂
    retarded_lrGrad := grad
    retarded_lrVal := val
    reflects_ha₁ := reflects spec_ha₁ a₁ turns_A₁ turns_A₀
    reflects_ha₂ := reflects spec_ha₂ a₂ turns_A₂ turns_A₁
    reflects_ha₃ := reflects spec_ha₃ a₃ turns_A₃ turns_A₂
    reflects_hc₁ := reflects spec_hc₁ c₁ turns_C₁ turns_C₀
    reflects_hc₂ := reflects spec_hc₂ c₂ turns_C₂ turns_C₁
    reflects_hc₃ := reflects spec_hc₃ c₃ turns_C₃ turns_C₂
    reflects_rc₁ := reflects spec_rc₁ r₁ turns_C₁ turns_C₁
    reflects_rc₂ := reflects spec_rc₂ r₂ turns_C₂ turns_C₂
    reflects_lrGrad := reflects spec_lrGrad grad (ReflectionAPI.turnOne_turns turns_A₁) turns_A₁
    reflects_lrVal := reflects spec_lrVal val turns_A₁ turns_A₁
    ha₁_fixes hf p := ba₁.fixes a₁ q.stab₁ hf p
    ha_exact₀ hp _ hm := q.local₀ ba₁ hp hm
    ha_exact₁ hp _ hm := q.local₁ ba₁ ba₂ hp hm
    ha_exact₂ hp _ hm := q.local₂ ba₂ ba₃ hp hm
    hc_exact₁ hp _ hm := local_high₁ bc₁ bc₂ br₁ hc_exact₁_op hp hm
    hc_exact₂ hp _ hm := local_high₂ bc₂ bc₃ br₂ hc_exact₂_op hp hm
    lr_exact hp _ hm := local_lr bgrad bval lr_exact_op hp hm
  }

/-! ## Existence and choice -/

variable [StabilizerAPI] [IconAPI] [GeoExterior] [ReflectionAPI] [CovarianceAPI]
  [LagPathAPI] [LagAnalysis] [Osc.API]
  [ExtOpAPI] [StationAPI] [SymbolAPI] [BaseAPI] [LocalPWAPI]

/-- Existence of the retarded primitive system, including its spectral
and pole properties, from the Lag contracts and background results. -/
public theorem exists_primitive :
    ∃ P : Primitive, @PrimitivePhysical P ∧ @PrimitiveSymbol P ∧ @PrimitiveSpectral P := by
  obtain ⟨k, φ, b, μ, h⟩ := Kit.exists_crafted
  obtain ⟨x⟩ := Deck.exists_deck h
  obtain ⟨L, p⟩ := (x.pictures h).exists_pole x.a₁.spec.station (x.soft h)
  let := x.primitive L
  have := x.spectral h p
  refine ⟨_, ?_, primitiveSymbol_needle h.density rfl, x.spectral h p⟩
  exact physical (x.pictures h)
    x.a₁.ret x.a₂.ret x.a₃.ret x.c₁.ret x.c₂.ret x.c₃.ret
    x.r₁.ret x.r₂.ret x.grad.ret x.val.ret

@[instance_reducible]
public def chosen : Primitive := Classical.choose exists_primitive

public theorem chosen_phys : @PrimitivePhysical chosen :=
  (Classical.choose_spec exists_primitive).1

public theorem chosen_sym : @PrimitiveSymbol chosen :=
  (Classical.choose_spec exists_primitive).2.1

public theorem chosen_spec : @PrimitiveSpectral chosen :=
  (Classical.choose_spec exists_primitive).2.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.RM.Prim.chosen
  SmoothBranching.ADS.RM.Prim.chosen_phys
  SmoothBranching.ADS.RM.Prim.chosen_sym
  SmoothBranching.ADS.RM.Prim.chosen_spec

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim
