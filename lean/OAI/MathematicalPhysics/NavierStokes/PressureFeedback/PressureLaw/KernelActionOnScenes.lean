module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Scene
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.KernelJetAndIntegrationEstimates

/-!
# Kernel action on scenes

Paper III Part N. Proof of `Projection`.

Kernel integrals for families of charts. Pass Plummer regularization
through all parameter derivatives; pay for each by the co-movement
trick + the `Sweep` estimate. Finally specialize to static and
spacetime families.
-/

open OAI.Analysis.AsymptoticField SmoothRepresentative
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

namespace Kernel

variable [Scale]

variable {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    [NormedAddCommGroup P] [NormedSpace 𝓡 P]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {Ω : Set AsymptoticVector3}

section
variable {U : Set P} {s : P → Shot}

/-!
## Regularization arguments
-/

/-- Regularization limit through all derivatives on scene. -/
structure Approaches (U : Set P) (f : 𝓡 → P → E) (g : P → E) : Prop where
  op : IsOpen U
  smooth : ∀ {d}, 0 < d → RegularOn (f d) U
  reg : RegularOn g U
  tends : ∀ {p}, p ∈ U → ∀ vs, Tendsto (fun d => cds univ vs (f d) p)
    (𝓝[>] 0) (𝓝 (cds univ vs g p))

namespace Approaches

variable {f₁ f₂ : 𝓡 → P → E} {g₁ g₂ : P → E}

theorem congr (h : Approaches U f₁ g₁)
    (hf : ∀ {d}, 0 < d → EqOn (f₂ d) (f₁ d) U) (hg : EqOn g₂ g₁ U) :
    Approaches U f₂ g₂ := by
  refine ⟨h.op, fun hd => (h.smooth hd).congr (hf hd), h.reg.congr hg, fun {p} hp vs => ?_⟩
  have hn := h.op.mem_nhds hp
  rw [cds_congr_nhds (hg.eventuallyEq_of_mem hn)]
  refine (h.tends hp vs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (cds_congr_nhds ((hf hd).eventuallyEq_of_mem hn) _).symm

theorem sub [ModelVectorSpace E E₀] (h₁ : Approaches U f₁ g₁) (h₂ : Approaches U f₂ g₂) :
    Approaches U (fun d x => f₁ d x - f₂ d x) (fun x => g₁ x - g₂ x) := by
  refine ⟨h₁.op, fun hd => (h₁.smooth hd).sub (h₂.smooth hd), h₁.reg.sub h₂.reg,
    fun {p} hp vs => ?_⟩
  have hn := h₁.op.mem_nhds hp
  rw [(h₁.reg.regAt hn).cdr.cds_sub (h₂.reg.regAt hn).cdr]
  refine ((h₁.tends hp vs).sub (h₂.tends hp vs)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (((h₁.smooth hd).regAt hn).cdr.cds_sub ((h₂.smooth hd).regAt hn).cdr _).symm

theorem deriv (h : Approaches U f₁ g₁) (v) :
    Approaches U (fun d => dirDerivWithin univ v (f₁ d)) (dirDerivWithin univ v g₁) :=
  ⟨h.op, fun hd => (h.smooth hd).cds_univ h.op [v], h.reg.cds_univ h.op [v],
    fun hp vs => by simpa only [cds_append, cds_singleton] using h.tends hp (vs ++ [v])⟩

theorem tab {b : Box P} (h : Approaches b.U f₁ g₁)
    {A} (ha : 0 ≤ A) (hf : ∀ p ∈ b.U, p ∈ b.test →
      ∀ᶠ d in 𝓝[>] (0 : 𝓡), MixedJet (b.thin p) b.thick b.grade (f₁ d) p A) :
    Tab b g₁ A :=
  ⟨h.reg, ha, fun _ hp ht => MixedJet.of_bound (h.reg.regAt (h.op.mem_nhds hp))
    fun _ _ hu hv hl => le_of_tendsto (h.tends hp _).norm
      ((hf _ hp ht).mono fun _ hd => hd.bound _ _ hu hv hl)⟩

end Approaches

/-!
## Regularization limit in chart coordinates
-/

variable [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P]
  [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

variable {m : ℕ} {T : (AsymptoticVector3 → E) → AsymptoticVector3 → E}
  {K : 𝓡 → AsymptoticVector3 → E → E} {f : P × AsymptoticVector3 → E}

/-- Regularized integrand from emission at observer X. Source f includes
all density factors. -/
abbrev beam (K : 𝓡 → AsymptoticVector3 → E → E) (s : P → Shot) (X : P → AsymptoticVector3)
    (f : P × AsymptoticVector3 → E) (d : 𝓡) (z : P × AsymptoticVector3) : E :=
  K d (X z.1 - yOf s z) (f z)

/-- Kernel convergence in chart, emitting into a parameter-dependent observer.
Physical-value source g; density-valued f. -/
theorem emit_approaches (hs : Scene U Ω s) (hT : MovingDomain.Door m T K)
    {X : P → AsymptoticVector3} (hX : RegularOn X U) (hf : Payload U Ω f)
    (g : P → AsymptoticVector3 → E) (hg : ∀ p ∈ U, ∀ y ∈ Ω, (dOf s (p, y))⁻¹ • f (p, y) = g p y) :
    (∀ d, 0 < d → Payload U Ω (beam K s X f d)) ∧
    Approaches U (fun d => sweep Ω (beam K s X f d))
      (fun p => T ((s p).push Ω (g p)) (X p)) := by
  refine ⟨fun d hd => hf.map ?_
    (fun _ _ e => (congrArg _ e).trans (hT.linear hd _).map_zero), ?_⟩
  · exact RegularOn.comp (g := fun z : AsymptoticVector3 × E => K d z.1 z.2) (hT.reg hd)
      (((hX.comp RegularOn.id.fst (fun _ hp => hp.1)).sub hs.regY).prod hf.reg) (fun _ _ => trivial)
  have hl := hf.lading hs.op hs.openΩ
  have h : Approaches U
      (fun d p => MovingDomain.emitRaw K d (U ×ˢ Ω) (yOf s) f (p, X p))
      (fun p => MovingDomain.emitOp T (U ×ˢ Ω) (yOf s) f (p, X p)) := by
    refine ⟨hs.op.isOpen, fun hd => hT.reg_observeRaw hd hs.travel hl hX,
      (COp.reg_emitOp hT.op hs.travel hl).comp (RegularOn.id.prod hX) (fun _ hp => ⟨hp, trivial⟩),
      fun {p} hp vs => ?_⟩
    exact (hT.tends_observeRaw hs.travel hl hX kSet_singleton
      (singleton_subset_iff.mpr hp) vs).tendsto_at (mem_singleton p)
  refine h.congr (fun _ p hp => ?_) (fun p hp => ?_)
  · unfold MovingDomain.emitRaw
    dsimp only
    rw [MovingDomain.fibre_prod_of_mem hp]
    rfl
  · change _ = T (MovingDomain.denPush (MovingDomain.fibre (U ×ˢ Ω) p)
      (s p).Y (fun y => f (p, y))) (X p)
    rw [MovingDomain.fibre_prod_of_mem hp]
    symm
    have hr := hs.shot_ok _ hp
    refine congrFun (congrArg T (hr.push_congr hs.openΩ (f := fun y =>
      |(jacobianWithin univ (s p).Y y).det|⁻¹ • f (p, y)) (fun y hy => ?_))) _
    dsimp only
    rw [hr.jac y hy, abs_of_pos (hr.spot y hy).det]
    exact hg p hp y hy

/-!
## Action

Introduce the target label as an extra parameter.
-/

/-- Pull back physical operator T to labels. -/
abbrev returnMap (T : (AsymptoticVector3 → E) → AsymptoticVector3 → E)
    (Ω : Set AsymptoticVector3) (s : Shot)
    (f : AsymptoticVector3 → E) (x : AsymptoticVector3) : E :=
  T (s.push Ω f) (s.Y x)

/-- Two-point arguments ((parameter,target),source). -/
abbrev Couple (P : Type) := (P × AsymptoticVector3) × AsymptoticVector3

/-- Read source and parameter. -/
def readSrc : Couple P →L[𝓡] P × AsymptoticVector3 :=
  let a := (ContinuousLinearMap.fst 𝓡 P AsymptoticVector3).comp
    (ContinuousLinearMap.fst 𝓡 (P × AsymptoticVector3) AsymptoticVector3)
  a.prod (ContinuousLinearMap.snd 𝓡 _ _)

/-- Displacement on a scene. -/
def gapOf (s : P → Shot) (z : Couple P) :=
  yOf s z.1 - yOf s (readSrc z)

/-- Source on pairs, including density. -/
def ink (s : P → Shot) (f : P × AsymptoticVector3 → E) (z : Couple P) :=
  dOf s (readSrc z) • f (readSrc z)

/-- Convergence of kernels integrating over second label. -/
theorem pulls (hs : Scene U Ω s) (hT : MovingDomain.Door m T K) (hf : Payload U Ω f) :
    (∀ d, 0 < d → Payload (U ×ˢ Ω) Ω (fun z => K d (gapOf s z) (ink s f z))) ∧
    Approaches (U ×ˢ Ω)
      (fun d => sweep Ω (fun z => K d (gapOf s z) (ink s f z)))
      (onShots s (returnMap T Ω) f) := by
  have atSrc : MapsTo readSrc ((U ×ˢ Ω) ×ˢ Ω) (U ×ˢ Ω) :=
    fun _ hz => ⟨hz.1.1, hz.2⟩
  have hi : Payload (U ×ˢ Ω) Ω (ink s f) := by
    have q := hf.smul_left hs.regDensity
    obtain ⟨_, hk, hk', hi⟩ := q.packed
    exact ⟨q.reg.comp (RegularOn.id.clm _) atSrc, _, hk, hk', fun p hp => hi p.1 hp.1⟩
  have hs' := hs.comp hs.travel.op RegularOn.id.fst (fun _ hp => hp.1)
  exact emit_approaches hs' hT hs.regY hi (fun p y => f (p.1, y))
    (fun _ hp _ hy => inv_smul_smul₀ (hs'.spot ⟨hp, hy⟩).det.ne' _)

theorem sceneAct (hs : Scene U Ω s) (hT : MovingDomain.Door m T K) :
    Act (U ×ˢ Ω) (Payload U Ω) (onShots s (returnMap T Ω)) where
  domain := ⟨Payload.zero, fun hf => hf.add, fun hf c => hf.smul_left (.const c)⟩
  reg hf := (pulls hs hT hf).2.reg
  congr e p hp := congrFun (congrArg T
    ((hs.shot_ok _ hp.1).push_congr hs.openΩ (fun x hx => e (show (p.1, x) ∈ _ from ⟨hp.1, hx⟩)))) _
  linear hf hg c d p hp := by
    have a := hs.shot_ok _ hp.1
    have f := hf.source hp.1
    have g := hg.source hp.1
    have test {w : AsymptoticVector3 → E} (h : Source Ω w) :
      NearlyInternal.Conv.Test ((s p.1).push Ω w) :=
      ⟨a.regular_push hs.openΩ h, a.bounded_push hs.openΩ h⟩
    have scale {w} (hw : Source Ω w) (r : 𝓡) :
        T ((s p.1).push Ω (r • w)) = r • T ((s p.1).push Ω w) :=
      (congrArg T (MovingDomain.put_smul r)).trans (hT.op.smul' r (test hw))
    exact congrFun ((congrArg T MovingDomain.put_add).trans <|
      (hT.op.add' (test (f.smul_left (.const c))) (test (g.smul_left (.const d)))).trans <|
      congrArg₂ (· + ·) (scale f c) (scale g d)) _

/-!
## Co-movement estimate
-/

/-- Co-movement lift. -/
def drift : P × AsymptoticVector3 →L[𝓡] Couple P :=
  (ContinuousLinearMap.id 𝓡 _).prod (ContinuousLinearMap.snd 𝓡 _ _)

section
variable (hs : Scene U Ω s) {test : Set P}
variable {thin : P → Set (P × AsymptoticVector3)} {thick : Set (P × AsymptoticVector3)}
  (hm : Movement Ω test (fun t => thin t ∪ thick) (yOf s))
variable {p : P × AsymptoticVector3} (hp : p ∈ U ×ˢ Ω) (ht : p.1 ∈ test) {y} (hy : y ∈ Ω)
include hs hm hp ht hy

omit [FiniteDimensional 𝓡 E] in
private theorem ink_pass {k a}
    (hf : Tab (sceneBox U Ω test thin thick k) f a) :
    MixedJet (drift '' thin p.1) (drift '' thick) k (ink s f) (p, y) (‖(s p.1).density y‖ * a) := by
  have hq : readSrc (p, y) ∈ U ×ˢ Ω := ⟨hp.1, hy⟩
  have h := (MixedJet.of_cjet (hs.relativeDensity hm hq ht)
    subset_union_left subset_union_right).smul (hf.pass _ hq ht)
  refine h.comp_linear (readSrc (P := P)) (y := (p, y)) ?_ ?_ <;> rintro _ ⟨_, hx, rfl⟩ <;> exact hx

private theorem shape {d} (hd : 0 < d) :
    Shape ((drift '' thin p.1) ∪ (drift '' thick)) (p, y) d (gapOf s)
      (max ‖gapOf s (p, y)‖ ‖d‖) := by
  rw [← image_union]
  refine ⟨hd, rfl, JetBound.mono ?_ (le_max_left ..)⟩
  have hq : readSrc (p, y) ∈ U ×ˢ Ω := ⟨hp.1, hy⟩
  refine JetBound.of_affine (p, y) drift (by simp) ?_ (hm _ ht p.2 hp.2 y hy) Set.Subset.rfl
  exact ((hs.travel.regAt hp).comp RegularAt.id.fst).sub
    ((hs.travel.regAt hq).comp (RegularAt.id.clm _))

end

omit [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P] in
private theorem reg_proj {L : P → Lamp} (h : RegularOn L U) :
    RegularOn (fun z => (L z).proj) U :=
  (RegularOn.const (1 : AsymptoticMatrix3)).sub (h.snd.snd.snd.vecMulVec h.snd.snd.snd)

variable [NearlyInternal.ColKernelTheory]

theorem newt_joint (hs : Scene U Ω s) (j) :
    OfOrderOne U Ω s (onShots s (fun r => r.newt Ω j)) := by
  have hT := MovingDomain.door_cPDNewton j
  refine ⟨sceneAct hs hT, ?_⟩
  intro f a test thin thick k hm hc hf R hR hdiam
  have h₀ := mul_nonneg hR hf.nonneg
  obtain ⟨h, hlim⟩ := pulls hs hT ⟨hf.reg, hc⟩
  refine hlim.tab h₀ (fun p hp ht => ?_)
  filter_upwards [self_mem_nhdsWithin] with d hd
  refine (h d hd).pass_sweep hs.travel.op hs.openΩ (hs.shot_ok _ hp.1)
    hp h₀ (yOf s p) drift (fun _ => rfl) (fun y hy => ?_)
  have hq := shape hs hm hp ht hy hd
  refine ⟨_, (MixedJet.of_cjet (hq.first_jet j) subset_union_left subset_union_right).mul
    (ink_pass hs hm hp ht hy hf), ?_⟩
  have hr : ‖gapOf s (p, y)‖ ≤ R := hdiam _ ⟨ht, hp.1⟩ _ hp.2 _ hy
  change ‖gapOf s (p, y)‖ ^ 3 * _ ≤ _
  trop [hf.nonneg, hr, hq.radius_pos]

theorem leray_joint (hs : Scene U Ω s) :
    Joint U Ω s (onShots s (fun r => r.leray Ω)) := by
  refine ⟨sceneAct hs MovingDomain.door_cLeray, ?_⟩
  intro f a test thin thick k hm hc hf
  obtain ⟨h, hlim⟩ := pulls hs MovingDomain.door_cLeray ⟨hf.reg, hc⟩
  refine hlim.tab hf.nonneg (fun p hp ht => ?_)
  filter_upwards [self_mem_nhdsWithin] with d hd
  refine (h d hd).pass_sweep hs.travel.op hs.openΩ (hs.shot_ok _ hp.1)
    hp hf.nonneg (yOf s p) drift (fun _ => rfl) (fun y hy => ?_)
  have hq := shape hs hm hp ht hy hd
  refine ⟨_, hq.leray_pass (ink_pass hs hm hp ht hy hf), ?_⟩
  change ‖gapOf s (p, y)‖ ^ 3 * _ ≤ _
  trop [hf.nonneg, hq.radius_pos]

open Matrix

theorem tr_joint (hs : Scene U Ω s) :
    Joint U Ω s (onShots s (fun r => r.tr Ω)) := by
  have h := leray_joint hs
  refine ⟨h.toAct.difference (T' := fun f z => (lOf s z).proj *ᵥ f z) ?_, ?_⟩
  · exact ⟨h.domain, fun hf => (reg_proj hs.regL).mulVec hf.reg,
      fun e _ hx => congrArg _ (e hx), fun _ _ _ _ _ _ => by
        simp only [Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul]⟩
  intro f a test thin thick k hm hc hf
  have hp : Tab (sceneBox U Ω test thin thick k) (fun z => (lOf s z).proj) 1 :=
    ⟨reg_proj hs.regL, zero_le_one, fun _ hz ht =>
      MixedJet.of_cjet (hs.projectJet hm hz ht) subset_union_left subset_union_right⟩
  exact ((h.tab hm hc hf).sub (hp.mulVec hf)).mono (by simp)

end

/-!
## Specializations

A constant scene and purely spatial movements give the static estimate.
-/

open Matrix

private theorem scene_drum {b : Board} {s : 𝓡 → Shot} {F}
    (h : Joint b.U b.Ω s F) {m a test time thin thick k}
    (hm : Movement b.Ω test (shifts (thin ∪ thick) time) (yOf s))
    (hc : b.Packed m)
    (hf : Tab ((Drum.temp test time thin thick k).box b) m a) :
    Tab ((Drum.temp test time thin thick k).box b) (F m) a := by
  refine h.tab (thin := shifts thin time) (thick := {0} ×ˢ thick)
    (test := test) (k := k) ?_ hc hf
  intro t ht x hx y hy
  refine JetBound.mono_set (hm t ht x hx y hy) ?_
  rintro v ((h | h) | h)
  · exact .inl ⟨h.1, .inl h.2⟩
  · exact .inr h
  · exact .inl ⟨h.1, .inr h.2⟩

theorem moving {b : Board} {g : Vie} {F} (h : Joint b.U b.Ω g.shot F) :
    Moving g b F := ⟨h.toAct, fun hm => scene_drum h hm⟩

variable {s : Shot}

private theorem freeze {T : (AsymptoticVector3 → AsymptoticVector3) →
    AsymptoticVector3 → AsymptoticVector3}
    (h : Joint (univ : Set 𝓡) Ω (fun _ => s) (onShots (fun _ => s) (fun _ => T)))
    (hadj : ∀ {f g}, Source Ω f → Source Ω g →
      s.vol Ω (fun x => T f x ⬝ᵥ g x) = s.vol Ω (fun x => f x ⬝ᵥ T g x)) :
    Frozen s Ω T := by
  refine ⟨h.static (mem_univ 0), hadj, ?_⟩
  intro f a thin thick k hs hc hf
  have hm : Movement Ω univ (shifts (thin ∪ thick) (fun _ => ∅)) (yOf (fun _ => s)) := by
    intro t _ x hx y hy
    refine JetBound.comp_snd (p := (0 : Event)) (hs _ hx _ hy) ?_
    rintro _ (h | h)
    · exact h.2
    · exact (notMem_empty _ h.1).elim
  let b : Board := ⟨univ, Ω⟩
  let d := Drum.space univ thin thick k
  exact (scene_drum (b := b) (k := k) h hm (hc.static _)
    (Tab.static (d := d) (b := b) hf)).slice (t := 0) trivial trivial

variable [NearlyInternal.ColKernelTheory]

theorem leray_frozen (hs : s.OK Ω) (ho : OpenRep Ω) : Frozen s Ω (s.leray Ω) := by
  refine freeze (s := s) (leray_joint (Scene.const .univ ho hs)) ?_
  exact (hs.pairing ho).adjoint

theorem tr_frozen (hs : s.OK Ω) (ho : OpenRep Ω) : Frozen s Ω (s.tr Ω) := by
  refine freeze (s := s) (tr_joint (Scene.const .univ ho hs)) ?_
  intro f g hf hg
  have l := leray_frozen hs ho
  have hp := reg_proj hs.regL
  simp only [Shot.tr, sub_dotProduct, dotProduct_sub]
  rw [hs.vol_sub ho (hg.dot_left (l.reg hf)) (hg.dot_left (hp.mulVec hf.reg)),
    hs.vol_sub ho (hf.dot_right (l.reg hg)) (hf.dot_right (hp.mulVec hg.reg)),
    l.adjoint hf hg]
  refine congrArg _ (s.vol_congr fun x _ => ?_)
  rw [dotProduct_mulVec, ← mulVec_transpose, Lamp.proj, Lamp.normal]
  simp

end Kernel

theorem projection [NearlyInternal.ColKernelTheory] : Projection where
  leray_shot h ho := Kernel.leray_frozen h ho
  leray_vie h hb := Kernel.moving (Kernel.leray_joint (h.asScene hb))
  leray_scene h := Kernel.leray_joint h
  tr_shot h ho := Kernel.tr_frozen h ho
  tr_vie h hb := Kernel.moving (Kernel.tr_joint (h.asScene hb))
  tr_scene h := Kernel.tr_joint h
  newt_scene h j := Kernel.newt_joint h j

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
