module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Tube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.ShadowBeam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Synthesis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Assembly: optical tests and the pre-box estimate

## Launch estimates

Assemble geometry (`ShadowBeam`) and tester analysis (`Synthesis`) to obtain
the arc and contact conclusions of `API`. Also obtain regularity of the
push by a chart in the vertex case (the change of variables will be done
later). To support the pre-box estimate at the same time, here we also
allow smooth volume forcing, and work with local coefficient bounds on
compacts of the working region.

The main choice of localization is in `Scene.Back.locate`: there we
obtain the fixed domains where both the limited-order estimates and
the internal all-order smoothness estimates are available.

## Vertex density and pre-box estimate

We pull the vertex density back through the launch chart. This completes
`Shard.API`. Then for `Shard.PreAPI` we apply the vertex result also to
smooth solutions with smooth forcing; a spillover argument after normalization
gives the perturbative uniform bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter WJ Ultra Bichar Metric MeasureTheory
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastComplex

sb_fix_matrix

section

/-! ## Two-tier costs -/

variable {k d m : ℕ}

/-- Purchasable with a standard price, and internally at every order. -/
structure Wallet (m : ℕ) (P : Hy (ℕ → ℝ → Prop)) : Prop where
  low : ∃ C : ℝ, Ev (∀ G ≥ C, P m G)
  high : Ev (∀ j, ∀ᶠ G in atTop, P j G)

namespace Wallet

variable {P Q : Hy (ℕ → ℝ → Prop)}

lemma map (h : Wallet m P) (hp : Ev (∀ j C, P j C → Q j C)) : Wallet m Q where
  low := h.low.imp fun _ hg => (hg.and hp).mono fun ⟨g, p⟩ _ le => p _ _ (g _ le)
  high := (h.high.and hp).mono fun ⟨g, p⟩ j => (g j).mono (p j)

lemma pair (p : Wallet m P) (q : Wallet m Q) : Wallet m (fun j C => P j C ∧ Q j C) where
  low :=
    let ⟨C, hC⟩ := p.low
    let ⟨D, hD⟩ := q.low
    ⟨max C D, (hC.and hD).mono fun ⟨c, d⟩ G le =>
      ⟨c G (le_of_max_le_left le), d G (le_of_max_le_right le)⟩⟩
  high := (p.high.and q.high).mono fun ⟨p, q⟩ j => (p j).and (q j)

lemma nonneg : Wallet m (fun _ G => 0 ≤ G) :=
  ⟨⟨0, .of_forall (fun _ h => h)⟩, .of_forall (fun _ => eventually_ge_atTop 0)⟩

end Wallet

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {S U : Set E} {C G : ℝ}

lemma Paid.subset (h : Paid m C S f) (s : U ⊆ S) : Paid m C U f :=
  ⟨fun x hx => h.cd x (s hx), fun x hx => h.bound x (s hx)⟩

lemma Paid.weaken (h : Paid m C S f) (le : C ≤ G) : Paid m G S f :=
  ⟨h.cd, fun x hx => (h.bound x hx).trans le⟩

variable {g : Hy (E → F)}

lemma Tame.subset (h : Tame m S g) (s : U ⊆ S) : Tame m U g :=
  tame_iff.mpr fun _ hx => h.at_fee (hx.mono fun hx => s hx)

lemma Tame.wallet (h : Tame m S g) (hc : IsCompact S) :
    Wallet m (fun j C => Paid j C S g) where
  low :=
    let ⟨C, _, low⟩ := h.paid
    ⟨C, low.mono fun p _ le => p.weaken le⟩
  high := h.cd.mono fun cd j => by
    have cont : ContinuousOn (jnorm j g) S :=
      fun x hx => ((cd x hx).of_le (finite_le _)).continuousAt_jnorm.continuousWithinAt
    obtain ⟨G, b⟩ := (hc.image_of_continuousOn cont).bddAbove
    exact (eventually_ge_atTop G).mono fun _ le =>
      ⟨cd, fun x hx => (b ⟨x, hx, rfl⟩).trans le⟩

lemma Frame.wallet {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (fr : Frame Θ) {f : Hy (Θ × E → F)} {D : Set (Θ × E)}
    (h : Tame m D f) (hc : IsCompact S) (sub : closure fr.P ×ˢ S ⊆ D) :
    Wallet m (fun j C => Paid j C (fr.P ×ˢ S) f) :=
  ((h.subset sub).wallet (fr.cpt.prod hc)).map
    (.of_forall fun _ _ p => p.subset (prod_mono_left subset_closure))

end

/-! ## Background with localized hypotheses -/

variable {Θ I : Type} {n : ℕ}

namespace Scene

abbrev trace (s : Scene Θ I) : Hy (Θ → Trace) :=
  fun θ => ⟨s.lo θ, s.hi θ, s.path θ⟩

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype I]

abbrev forcing (s : Scene Θ I) : Hy (Θ → Functional I) :=
  fun θ => source (sectionAt θ s.p) (s.w θ)

abbrev SmoothOn (s : Scene Θ I) (K : Set (V 4)) : Hy (ℕ → ℝ → Prop) :=
  fun j C => ∀ θ ∈ s.A, VolumeSource j C K (s.forcing θ)

abbrev Forced (s : Scene Θ I) (K : Set (V 4)) : Hy (ℕ → ℝ → Prop) :=
  fun j C => ∀ θ ∈ s.A, VolumeSource j C K (s.forcing θ) ∨
                         ArcSource j C K (s.forcing θ) (s.trace θ)

/-- Background adapted to compact-local assembly, also allowing smooth
volume forcing instead of an arc. -/
structure Back (s : Scene Θ I) (k d : ℕ) : Prop where
  open_Ω : IsOpen s.Ω
  open_T : IsOpen s.T
  launch : s.z ∈ s.Ω
  open_A : IsOpen s.A
  base : s.θ₀ ∈ s.A
  regular : ∀ x ∈ s.Ω, Regular s.g x
  coef : ∀ K, IsCompact K → K ⊆ s.Ω → Tame (loss k d) (s.A ×ˢ K) s.p
  principal : ∀ x ∈ s.Ω, ∃ c : ℝ, 0 < c ∧
    ‖(s.p (s.θ₀, x)).a - c • (s.g x)⁻¹‖ ≺ 1
  linear : Ev (∀ θ ∈ s.A, LinearOn s.Ω (s.w θ))
  crude : ∀ K, IsCompact K → K ⊆ s.Ω →
    ∃ C : ℝ, Ev (Estimate s.A K s.w (k + 1) d C)
  crude_high : ∀ K, IsCompact K → K ⊆ s.Ω →
    Ev (∀ r : ℕ, ∃ d C, Estimate s.A K s.w r d C)
  terminal : Ev (∀ θ ∈ s.A, ∀ f, Test (s.Ω ∩ s.T) f → s.w θ f = 0)
  forcing : ∀ K, IsCompact K → K ⊆ s.Ω → Wallet (depth k d) (s.Forced K)
  path : ∀ θ : Hy Θ, Ev (θ ∈ s.A) →
    Tame 1 (Icc (s.lo θ) (s.hi θ)) (s.path θ)

/-- Locally smooth volume forcing. -/
def Blank (s : Scene Θ I) (k d : ℕ) : Prop :=
  ∃ U, IsOpen U ∧ s.z ∈ U ∧
    ∀ K, IsCompact K → K ⊆ U → Wallet (depth k d) (s.SmoothOn K)

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
lemma smooth_forces {s : Scene Θ I} {K}
    (h : Wallet m (s.SmoothOn K)) : Wallet m (s.Forced K) :=
  h.map (.of_forall fun _ _ p θ hθ => Or.inl (p θ hθ))

variable {s : Scene Θ I}

lemma margin : depth k d + 3 ≤ loss k d := by
  unfold depth loss
  have h : 1 ≤ (k + d + 20)^2 := Nat.one_le_pow _ _ (by omega)
  omega

lemma depth_le : depth k d ≤ loss k d :=
  le_trans (Nat.le_add_right _ _) margin

lemma large {x G : Hy ℝ} (hx : x ≲ 1) (hg : Near atTop G) : Ev (|x| ≤ G) := by
  obtain ⟨C, _, h⟩ := hx
  exact (h.and (hg.ev (eventually_ge_atTop _))).mono fun p => p.1.trans p.2

abbrev Rates (s : Scene Θ I) : Hy (ℕ → ℝ → Prop) :=
  fun j G => ∀ θ ∈ s.A, -G ≤ s.lo θ ∧ s.lo θ ≤ s.hi θ ∧ s.hi θ ≤ G ∧
    Paid j G (Icc (s.lo θ) (s.hi θ)) (s.path θ) ∧
    Paid j G (Icc (s.lo θ) (s.hi θ)) (s.src θ)

lemma Good.low (h : s.Good k d) :
    ∃ C, Ev (∀ G ≥ C, s.Rates (depth k d) G) := by
  have point (G : Hy ℝ) (hg : Near atTop G) : Ev (s.Rates (depth k d) G) := by
    refine ev_forall.mpr fun θ => ev_imp.mpr fun ha => ?_
    obtain ⟨le, lo, hi, path, src⟩ := h.arc θ ha
    obtain ⟨C, _, p⟩ := (path.mono depth_le).paid
    obtain ⟨D, _, q⟩ := (src.mono depth_le).paid
    filter_upwards [le, large lo hg, large hi hg, p, q,
      hg.ev (eventually_ge_atTop C), hg.ev (eventually_ge_atTop D)] with _ le l r p q c d
    exact ⟨(abs_le.mp l).1, le, (abs_le.mp r).2, p.weaken c, q.weaken d⟩
  obtain ⟨S, hs, all⟩ := exists_set_of_near _ point
  obtain ⟨C, hc⟩ := mem_atTop_sets.mp hs
  exact ⟨C, all.mono fun r G le => r G (hc G le)⟩

lemma Good.rates (h : s.Good k d) : Wallet (depth k d) s.Rates where
  low := h.low
  high := by
    obtain ⟨C, low⟩ := h.low
    filter_upwards [low, h.arc_high] with _ low hi
    intro j
    obtain ⟨D, r⟩ := hi j
    filter_upwards [eventually_ge_atTop C, eventually_ge_atTop D] with G c d
    intro θ ha
    obtain ⟨l, le, u, p, q⟩ := low G c θ ha
    exact ⟨l, le, u, ⟨p.cd, fun t ht => (r θ ha t ht).1.trans d⟩,
      q.cd, fun t ht => (r θ ha t ht).2.trans d⟩

lemma Good.back (h : s.Good k d) : s.Back k d where
  open_Ω := h.open_Ω
  open_T := h.open_T
  launch := h.launch
  open_A := h.open_A
  base := h.base
  regular := h.regular
  coef _ _ sub := h.coef.subset (prod_mono_right sub)
  principal := h.principal
  linear := h.linear
  crude := h.crude
  crude_high := h.crude_high
  terminal := h.terminal
  forcing K _ sub := by
    apply h.rates.map
    exact h.eqn.mono fun eq _ _ r θ ha =>
      let ⟨l, le, u, p, q⟩ := r θ ha
      Or.inr ⟨l, le, u, p, s.src θ, q,
        fun f hf => eq θ ha f (hf.mono sub)⟩
  path θ ha := (h.arc θ ha).2.2.2.1.mono (by have := @margin k d; omega)

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
lemma Clear.blank (h : s.Clear) : s.Blank k d := by
  obtain ⟨U, ho, hz, zero⟩ := h
  refine ⟨U, ho, hz, fun K _ sub => Wallet.nonneg.map ?_⟩
  filter_upwards [zero] with _ zero
  intro j C nn θ ha
  refine ⟨0, ⟨fun _ _ => contDiffAt_const, fun x _ => jnorm_zero_fun.le.trans nn⟩,
    fun f hf => (zero θ ha f (hf.mono sub)).trans ?_⟩
  simp

/-! ## Invoking the limiting projection lemmas -/

def Back.stage (h : s.Back k d) : SweepBase where
  g := s.g
  Ω := s.Ω
  T := s.T
  z := s.z
  O := guardSet s.θ₀ s.trace
  open_Ω := h.open_Ω
  open_T := h.open_T
  open_O := guardSet_open _ _
  here := h.launch
  regular := h.regular

lemma stable_lower {w v : Hy (V 4)} {y : V 4} {δ : Hy ℝ}
    (hv : ‖v‖ ≲ 1) (hw : Near (𝓝 y) w) (hd : Near (𝓝 0) δ)
    (h : 1 ≲ y ⬝ᵥ v) :
    Ev (δ ≤ |w ⬝ᵥ v|) := by
  obtain ⟨C, _, bound⟩ := hv
  obtain ⟨x, near⟩ := exists_near_of_norm_le
    (bound.mono fun g => (le_abs_self _).trans g)
  have c : Continuous (fun p : V 4 × V 4 => p.1 ⬝ᵥ p.2) :=
    continuous_fst.dotProduct continuous_snd
  have n : y ⬝ᵥ x ≠ 0 := by
    intro e
    have a : Near (𝓝 (y ⬝ᵥ x)) (y ⬝ᵥ v) :=
      ((Near.const y).prodMk near).map_nhds c.continuousAt
    rw [e] at a
    exact near_zero_iff.mp a h
  exact (hd.ev_lt ((hw.prodMk near).map_nhds c.continuousAt).norm
    (norm_pos_iff.mpr n)).mono fun h => h.le

lemma near_norm {E : Type} [NormedAddCommGroup E] {x : Hy E} {y : E} :
    Near (𝓝 y) x ↔ ‖x - y‖ ≺ 1 := by rw [near_nhds_iff]; simp only [dist_eq_norm]

lemma Back.way (h : s.Back k d) {p t}
    (he : Shard.Exits s.g s.Ω s.T s.z p t) (ht : s.Transverse p t) :
    h.stage.Way p t := by
  refine ⟨he, fun u hu => ?_⟩
  let x := event s.g (s.z 0) (sp s.z, p) u
  let k := carried s.g (s.z 0) (sp s.z, p) u
  change (x, k) ∈ guardSet s.θ₀ s.trace
  refine (eventually_prod_near (fun z : Θ × V 4 × V 4 × ℝ =>
    Crosses (s.trace z.1) z.2.1 z.2.2.1 z.2.2.2)).mpr fun z hz =>
    ev_forall.mpr fun r => ev_imp.mpr fun hr => ev_imp.mpr fun eq => ?_
  have near : Near (𝓝 x) (s.path z.1 r) := hz.snd.fst.congr (eq.mono fun e => e.symm)
  obtain ⟨int, bound⟩ := ht u hu z.1 (near_norm.mp hz.fst) r hr (near_norm.mp near)
  have path := (h.path _ (hz.fst.open h.open_A h.base)).at_fee hr
  exact int.and ((path.cd.mono fun c => c.differentiableAt (by decide)).and
    (stable_lower ((path.fderiv (m := 0)).clm (Fee.std 1)).val
      hz.snd.snd.fst hz.snd.snd.snd bound))

lemma Back.vertex (h : s.Back k d) (v : s.FromVertex) : h.stage.Vertex := by
  intro p hp
  obtain ⟨t, ex, trans, lens⟩ := v p hp
  exact ⟨t, h.way ex trans, lens⟩

/-! ## Local smooth limits -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : E} {S : Set E} {f : Hy (E → F)}

def shadow (f : Hy (E → F)) (x : E) := uf.limUnder (fun i => @f i x)

lemma focus [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Tame (loss k d) S f) (hx : S ∈ 𝓝 x) :
    Focus (depth k d + 2) f (shadow f) x where
  tends := by
    obtain ⟨C, _, low⟩ := (h.mono margin).paid
    refine TendsCAt.ascoli (B := C) ?_
    filter_upwards [tendsto_fst.eventually low, tendsto_snd.eventually
      (eventually_mem_set.mpr hx)] with v p m
    exact ⟨(p.cd _ m).of_le (finite_le _), p.bound _ m⟩
  cd hy := (h.at_fee (hy.mem hx)).cd

lemma local_focus {g : E → F} (h : Focus m f g x) {V' : Set F} (hv : V' ∈ 𝓝 (g x)) :
    ∃ S ∈ 𝓝 x, Tame m S f ∧ Ev (MapsTo f S V') := by
  have b := (h.tends.tendsto_jnorm le_rfl).eventually_le_const (lt_add_one _)
  obtain ⟨S, hs, good⟩ := exists_set_of_near (l := 𝓝 x)
    (fun y => ContDiffAt ℝ ∞ f y ∧ jnorm m f y ≤ jnorm m g x + 1 ∧ f y ∈ V')
    (fun y hy => (h.cd hy).and ((hy.index_pair.ev b).and ((h.val hy).mem hv)))
  refine ⟨S, hs, tame_paid (C := jnorm m g x + 1) ?_,
    good.mono fun g _ hy => (g _ hy).2.2⟩
  exact good.mono fun g => ⟨fun y hy => (g y hy).1, fun y hy => (g y hy).2.1⟩

end

abbrev optics (s : Scene Θ I) (L : Hy (Θ × V 4 → V n)) : Hy (Optics Θ I n) :=
  ⟨s.trace, s.p, L⟩

abbrev limit (s : Scene Θ I) (L : Θ × V 4 → V n) : Optics Θ I n :=
  ⟨fun _ => ⟨0, 0, 0⟩, shadow s.p, L⟩

variable [FiniteDimensional ℝ Θ] {L : Hy (Θ × V 4 → V n)} {L₀ : Θ × V 4 → V n}

lemma Back.coef_focus (h : s.Back k d) (x) (hx : x ∈ s.Ω) :
    Focus (depth k d + 2) s.p (shadow s.p) (s.θ₀, x) := by
  obtain ⟨K, hc, hi, sub⟩ := exists_compact_subset h.open_Ω hx
  exact focus (h.coef K hc sub)
    (prod_mem_nhds (h.open_A.mem_nhds h.base) (mem_interior_iff_mem_nhds.mp hi))

lemma Back.aligned (h : s.Back k d)
    (lab : Focus (depth k d + 2) L L₀ (s.θ₀, s.z)) :
    Aligned (depth k d) h.stage s.θ₀ (s.optics L) (s.limit L₀) where
  coef := h.coef_focus
  principal x hx :=
    let ⟨c, p, n⟩ := h.principal x hx
    ⟨c, p, ((h.coef_focus x hx).val (.const _)).fst.unique (near_norm.mpr n)⟩
  label := lab

lemma Along.painted {L : Hy (Θ × V 4 → V 3)} {L₁}
    (a : s.Along k d L L₁) (h : s.Back k d) :
    Focus (depth k d + 2) L (shadow L) (s.θ₀, s.z) ∧
    shadow L (s.θ₀, s.z) = L₁ s.z ∧
    h.stage.Painted (sectionAt s.θ₀ (shadow L)) (fun ξ => ‖sp ξ‖) (fun ξ => |ξ 0|) := by
  obtain ⟨U, ho, hz, tame, close⟩ := a.local_limit
  have foc x hx := focus tame (prod_mem_nhds (h.open_A.mem_nhds h.base)
    (ho.mem_nhds (x := x) hx))
  have eq : sectionAt s.θ₀ (shadow L) =ᶠ[𝓝 s.z] L₁ :=
    (ho.eventually_mem hz).mono fun x hx =>
      ((foc x hx).val (.const _)).unique (near_norm.mpr (close x hx))
  obtain ⟨_, ex, trans, _, op, reach, phase⟩ := a.optical
  have p : h.stage.Painted L₁ _ _ :=
    SweepBase.optical_painted a.gram op ⟨h.way ex trans, reach, phase⟩
  exact ⟨foc _ hz, eq.eq_of_nhds, p.congr eq.symm⟩

/-! ## Localization with caps -/

abbrev Covers (s : Scene Θ I) (L : Hy (Θ × V 4 → V n)) (e t : V n → ℝ)
    (fr : Frame Θ) : Hy (ℕ → ℝ → Prop) :=
  fun j C => (s.optics L).Caps j C fr.P fr.U fr.K fr.T e t

/-- Domains (working compact, launch, parameter patches) and labels
with geometric cap covers priced at both tiers. -/
structure Localizer (s : Scene Θ I) (k d : ℕ) (L : Hy (Θ × V 4 → V n)) (e t : V n → ℝ)
    (a : V n) (fr : Frame Θ) : Prop where
  same_A : fr.A = s.A
  same_T : fr.T = s.T
  base : s.θ₀ ∈ fr.B
  base_z : s.z ∈ interior fr.U
  inside : fr.K ⊆ s.Ω
  label : Wallet (depth k d) (fun j C => Paid j C (fr.P ×ˢ fr.U) L)
  fits : Ev (FitsCell fr a L)
  caps : ∃ G : ℝ, 0 < G ∧ Ev (s.Covers L e t fr (depth k d) G ∧
    ∀ j, ∃ C : ℝ, 0 < C ∧ s.Covers L e t fr j C)

lemma exhaust {W : Set (V 4)} (ho : IsOpen W) :
    ∃ K : ℕ → Set (V 4), (∀ l, IsCompact (K l) ∧ K l ⊆ W) ∧
      ∀ x ∈ W, ∀ᶠ v in atTop ×ˢ 𝓝 x, v.2 ∈ K v.1 := by
  let := ho.locallyCompactSpace
  let K := CompactExhaustion.choice W
  refine ⟨fun l => Subtype.val '' K l, fun l => ⟨(K.isCompact _).image continuous_subtype_val,
    fun _ ⟨x, _, e⟩ => e ▸ x.2⟩, fun x hx => ?_⟩
  obtain ⟨l, m⟩ := K.exists_mem_nhds ⟨x, hx⟩
  exact ((eventually_ge_atTop l).prod_mk
    (eventually_mem_set.mpr (ho.isOpenMap_subtype_val.image_mem_nhds m))).mono
      fun _ p => image_mono (K.subset p.1) p.2

lemma shrink {X : Type} [PseudoMetricSpace X] {x : X} {S : Set X} (h : S ∈ 𝓝 x) :
    ∀ᶠ l in atTop, closedBall x (lensRad l) ⊆ S := by
  obtain ⟨_, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp h
  exact (lensRad_small.eventually_le_const hr).mono fun _ le =>
    (closedBall_subset_closedBall le).trans sub

variable {e t : V n → ℝ}

/-- Choose domains with arbitrarily small launch and label image. -/
lemma Back.locate (h : s.Back k d)
    (lab : Focus (depth k d + 2) L L₀ (s.θ₀, s.z))
    (ce : Continuous e) (ct : Continuous t)
    (paint : h.stage.Painted (sectionAt s.θ₀ L₀) e t)
    {V' : Set (V 4)} (hv : V' ∈ 𝓝 s.z)
    {W : Set (V n)} (hw : W ∈ 𝓝 (L₀ (s.θ₀, s.z))) :
    ∃ fr, s.Localizer k d L e t (L₀ (s.θ₀, s.z)) fr ∧ fr.U ⊆ V' ∧
      Ev (MapsTo L (fr.P ×ˢ fr.U) W) := by
  obtain ⟨K, kc, exh⟩ := exhaust h.open_Ω
  have caps := (h.aligned lab).caps (Subset.refl _) ce ct paint K exh
  obtain ⟨S, hs, tame, maps⟩ := local_focus (lab.of_le (Nat.le_add_right _ 2))
    (inter_mem hw (closedBall_mem_nhds _ (by norm_num : (0:ℝ) < 1/4)))
  have inside : ∀ᶠ l in atTop, closedBall s.z (lensRad l) ⊆ K l := by
    obtain ⟨_, m, _, hn, sub⟩ := mem_prod_iff.mp (exh _ h.launch)
    filter_upwards [m, shrink hn] with l hl p
    exact fun x hx => @sub (l, x) ⟨hl, p hx⟩
  obtain ⟨l, cap, uk, uv, cpa, sub⟩ := (caps.and (inside.and
    ((shrink hv).and ((shrink (h.open_A.mem_nhds h.base)).and (shrink hs))))).exists
  have r := lensRad_pos l
  let fr : Frame Θ := {
    A := s.A
    P := ball s.θ₀ (lensRad l)
    B := ball s.θ₀ (lensRad l / 2)
    open_A := h.open_A
    open_P := isOpen_ball
    open_B := isOpen_ball
    cpt := (isCompact_closedBall ..).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
    BP := closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self r))
    clPA := closure_ball_subset_closedBall.trans cpa
    U := closedBall s.z (lensRad l)
    K := K l
    T := s.T
    launch := isCompact_closedBall ..
    work := (kc l).1
    UK := uk }
  rw [← closedBall_prod_same] at sub
  have cls : closure fr.P ×ˢ fr.U ⊆ S :=
    (prod_mono_left closure_ball_subset_closedBall).trans sub
  refine ⟨fr, ⟨rfl, rfl, mem_ball_self (half_pos r),
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ r),
    (kc l).2, fr.wallet tame fr.launch cls, ?_, cap⟩, uv, ?_⟩
  · exact maps.mono fun m θ hb x hu =>
      (m (@cls (θ, x) ⟨subset_closure (fr.BP (subset_closure hb)), hu⟩)).2
  · exact maps.mono fun m y hv => (m (@cls y ⟨subset_closure hv.1, hv.2⟩)).1

/-! ## Assembling reserves -/

abbrev data (s : Scene Θ I) (L : Hy (Θ × V 4 → V n)) (χ : Hy (Θ × V 4 → I → ℂ)) :
    Hy (Data Θ I n) :=
  ⟨s.optics L, s.w, χ⟩

structure Cut (s : Scene Θ I) (k d : ℕ) (U : Set (V 4))
    (χ : Hy (Θ × V 4 → I → ℂ)) : Prop where
  tame : Tame (loss k d) (s.A ×ˢ univ) χ
  supp : Ev (∀ θ ∈ s.A, tsupport (sectionAt θ χ) ⊆ U)

variable {a : V n} {fr : Frame Θ} {χ : Hy (Θ × V 4 → I → ℂ)}

omit [Fintype I] [FiniteDimensional ℝ Θ] in
lemma Localizer.in_A (c : s.Localizer k d L e t a fr) : closure fr.P ⊆ s.A :=
  c.same_A ▸ fr.clPA

omit [Fintype I] [FiniteDimensional ℝ Θ] in
lemma Localizer.sub (c : s.Localizer k d L e t a fr) : fr.P ⊆ s.A :=
  subset_closure.trans c.in_A

omit [FiniteDimensional ℝ Θ] in
lemma Estimate.le_cost {A : Set Θ} {K} {w : Θ → Functional I} {C D}
    (h : Estimate A K w k d C) (le : C ≤ D) : Estimate A K w k d D := by
  intro f hf hs hb
  exact (h f hf hs hb).imp_right fun p θ hθ => (p θ hθ).trans le

omit [FiniteDimensional ℝ Θ] in
lemma ready (h : s.Back k d) (c : s.Localizer k d L e t a fr)
    (cut : s.Cut k d (interior fr.U) χ) :
    Wallet (depth k d) (fun j C => ∀ r l, j = depth r l →
      Estimate s.A fr.K s.w (r+1) l C → (s.data L χ).Ready fr r l C) := by
  have wp := fr.wallet ((h.coef _ fr.work c.inside).mono depth_le) fr.work
    (prod_mono_left c.in_A)
  have wc := fr.wallet (cut.tame.mono depth_le) fr.launch (prod_mono c.in_A (subset_univ _))
  apply ((wp.pair c.label).pair (wc.pair (h.forcing _ fr.work c.inside))).map
  have sub := c.sub
  filter_upwards [cut.supp, h.linear, h.terminal] with _ supp lin term
  rintro _ C ⟨⟨p, lab⟩, cutoff, src⟩ r l rfl est
  refine ⟨p, lab, cutoff,
    fun θ hp => (supp θ (sub hp)).trans interior_subset, ?_, ?_, ?_, fun θ hp => src θ (sub hp)⟩
  · rw [c.same_A]
    exact fun θ ha f g hf hg => lin θ ha f g (hf.mono c.inside) (hg.mono c.inside)
  · rw [c.same_A]
    exact est
  · rw [c.same_T]
    exact fun θ hp f hf => term θ (sub hp) f
      (hf.mono (inter_subset_inter_left _ c.inside))

omit [FiniteDimensional ℝ Θ] in
/-- Join `Back`, `Localizer`, cutoff and additional wallet to buy an
analysis reserve. We allow `P` provable from our hypotheses, since the
target will differ based on the local forcing. -/
lemma compile (h : s.Back k d) (c : s.Localizer k d L e t a fr)
    (cut : s.Cut k d (interior fr.U) χ)
    {P : Hy (ℕ → ℕ → ℝ → ℝ → Prop)} {Q : Hy (ℕ → ℝ → Prop)}
    (w : Wallet (depth k d) Q)
    (step : Ev (∀ r l C G, (s.data L χ).Ready fr r l C →
      s.Covers L e t fr (depth r l) G → Q (depth r l) C → P r l C G)) :
    Reserve k d P := by
  obtain ⟨G, pos, cap⟩ := c.caps
  have both := (ready h c cut).pair w
  constructor
  · obtain ⟨C, est⟩ := h.crude _ fr.work c.inside
    obtain ⟨D, low⟩ := both.low
    refine ⟨max C D, G, pos, ?_⟩
    filter_upwards [step, est, low, cap] with _ step est low cap
    obtain ⟨ready, pay⟩ := low _ (le_max_right C D)
    exact step _ _ _ _ (ready _ _ rfl (est.le_cost (le_max_left ..))) cap.1 pay
  · filter_upwards [step, h.crude_high _ fr.work c.inside, both.high, cap]
      with _ step raw high cap
    intro r
    obtain ⟨l, C, est⟩ := raw (r+1)
    obtain ⟨D, le, ready, pay⟩ := ((eventually_ge_atTop C).and (high (depth r l))).exists
    obtain ⟨G, pos, cover⟩ := cap.2 (depth r l)
    exact ⟨l, D, G, pos, step _ _ _ _ (ready _ _ rfl (est.le_cost le)) cover pay⟩

/-! ## Non-contact conclusions -/

/-- Regularity after pushforward (near reference parameter, with
sufficiently localized cutoff). -/
def Disperses (s : Scene Θ I) (k d : ℕ) (L : Hy (Θ × V 4 → V n)) : Prop :=
  ∃ B, IsOpen B ∧ s.θ₀ ∈ B ∧ B ⊆ s.A ∧
  ∃ U, IsOpen U ∧ s.z ∈ U ∧ U ⊆ s.Ω ∧
    ∀ χ : Hy (Θ × V 4 → I → ℂ),
    Tame (loss k d) (s.A ×ˢ univ) χ →
    Ev (∀ θ ∈ s.A, tsupport (fun x => χ (θ, x)) ⊆ U) →
    ∃ F : Hy (Θ × V n → ℂ),
      Ev ((s.data L χ).Carries B F) ∧ Tame k (B ×ˢ univ) F

omit [Fintype I] [FiniteDimensional ℝ Θ] in
lemma Localizer.BA (c : s.Localizer k d L e t a fr) : fr.B ⊆ s.A :=
  subset_closure.trans (fr.BP.trans c.sub)

omit [Fintype I] [FiniteDimensional ℝ Θ] in
lemma Localizer.launch (c : s.Localizer k d L e t a fr) : interior fr.U ⊆ s.Ω :=
  interior_subset.trans (fr.UK.trans c.inside)

lemma Back.disperse (h : s.Back k d) (blank : s.Blank k d)
    (lab : Focus (depth k d + 2) L L₀ (s.θ₀, s.z))
    (paint : h.stage.Painted (sectionAt s.θ₀ L₀) (fun _ => 1) (fun _ => 1))
    (hn : n < 8) :
    s.Disperses k d L := by
  obtain ⟨V', ho, hz, clear⟩ := blank
  obtain ⟨fr, c, sub, -⟩ := h.locate lab continuous_const continuous_const paint
    (ho.mem_nhds hz) univ_mem
  refine ⟨fr.B, fr.open_B, c.base, c.BA, interior fr.U, isOpen_interior, c.base_z, c.launch,
    fun χ tame supp => ?_⟩
  have res : Reserve k d ((s.data L χ).Plain fr) :=
    compile h c ⟨tame, supp⟩ (clear _ fr.launch sub)
      (.of_forall fun _ _ _ _ ready cap smooth =>
        ⟨ready, fun θ hp => smooth θ (c.sub hp), cap⟩)
  obtain ⟨F, tame, eq⟩ := plain_density hn res c.fits
  exact ⟨F, eq, tame⟩

theorem vertex_disperse (h : s.Back k d) (blank : s.Blank k d)
    (v : s.FromVertex) :
    ∃ L : V 4 → V 4, ContDiff ℝ ∞ L ∧ fderiv ℝ L s.z = ContinuousLinearMap.id ℝ (V 4) ∧
      s.Disperses k d (fun p => L p.2) := by
  obtain ⟨L, cd, eq, paint⟩ := SweepBase.vertex_painted (h.vertex v)
  exact ⟨L, cd, eq, h.disperse blank (Focus.fixed (cd.comp contDiff_snd)) paint (by decide)⟩

variable {label : Hy (Θ × V 4 → V 3)} {L₁ : V 4 → V 3}

theorem arc_disperse (h : s.Good k d) (a : s.Along k d label L₁)
    (clear : s.Clear) :
    s.Disperses k d label := by
  obtain ⟨f, _, p⟩ := a.painted h.back
  exact h.back.disperse clear.blank f p.plain (by decide)

/-! ## Contact estimate -/

theorem at_contact (h : s.Good k d) (a : s.Along k d label L₁)
    {J : Set ℝ} {edge : Hy (Θ × ℝ → V 4)} {b : Hy (Θ × ℝ → I → ℂ)}
    (touch : s.Touch k d label L₁ J edge b) :
    ∃ B, IsOpen B ∧ s.θ₀ ∈ B ∧ B ⊆ s.A ∧
    ∃ U, IsOpen U ∧ s.z ∈ U ∧ U ⊆ s.Ω ∧
      ∀ (χ : Hy (Θ × V 4 → I → ℂ)),
      Tame (loss k d) (s.A ×ˢ univ) χ →
      Ev (∀ θ ∈ s.A, tsupport (fun x => χ (θ, x)) ⊆ U) →
      ∃ F : Hy (Θ × V 3 → ℂ), s.IsDensity label B χ F ∧
        Ev (ContDiffOn ℝ ∞ F (B ×ˢ {y | sp y ≠ 0})) ∧
        ∀ (θ : Hy Θ), Ev (θ ∈ B) → ∀ (y : Hy (V 3)),
          Ev (sp y ≠ 0 ∧ y 0 ∈ J) → ‖y‖ ≲ 1 →
          ∀ j ≤ k,
            ‖sp y‖ ^ j * jnorm j (Scene.rem edge b χ F) (θ, y) ≲ 1 ∧
            (0 < j → ‖sp y‖ ≺ 1 →
              ‖sp y‖ ^ j * jnorm j (Scene.rem edge b χ F) (θ, y) ≺ 1) := by
  obtain ⟨foc, hz, paint⟩ := a.painted h.back
  obtain ⟨V₁, ho₁, hz₁, straight⟩ := touch.straight
  obtain ⟨V₂, ho₂, hz₂, eqn⟩ := touch.eqn
  obtain ⟨j, compact, jint, jsub⟩ := exists_compact_subset
    (touch.open_J.inter isOpen_ball)
    ⟨touch.mem, mem_ball_self (by norm_num : (0 : ℝ) < 1/4)⟩
  let w : Window := ⟨J, j, touch.open_J, compact, fun _ hr => (jsub hr).1⟩
  have small : w.Small (shadow label (s.θ₀, s.z)) := by
    rw [hz]
    exact ⟨touch.center, fun _ hr => ball_subset_closedBall (jsub hr).2⟩
  have near : {v : V 3 | v 0 ∈ j} ∈ 𝓝 (shadow label (s.θ₀, s.z)) := by
    rw [hz]
    exact (continuous_apply 0).continuousAt (mem_interior_iff_mem_nhds.mp jint)
  obtain ⟨fr, c, sub, maps⟩ := h.back.locate foc
    (contDiff_sp (m := 0)).continuous.norm (continuous_apply 0).abs paint
    (inter_mem (ho₁.mem_nhds hz₁) (ho₂.mem_nhds hz₂)) near
  refine ⟨fr.B, fr.open_B, c.base, c.BA, interior fr.U, isOpen_interior,
    c.base_z, c.launch, fun χ tame supp => ?_⟩
  let mark : Hy (Mark Θ I) := ⟨s.data label χ, edge, b⟩
  refine Mark.density (s := mark) (k := k) (d := d) small ?_ c.fits
  have dj := prod_mono c.in_A w.subset
  have we := fr.wallet (touch.edge_tame.mono depth_le) w.compact dj
  have wb := fr.wallet (touch.b_tame.mono depth_le) w.compact dj
  apply compile h.back c ⟨tame, supp⟩ (we.pair wb)
  filter_upwards [straight, eqn, maps] with _ str eq maps
  intro _ _ _ _ ready caps pay
  refine ⟨ready, pay.1, pay.2, ?_, ?_, caps⟩
  · intro θ hp r hr x hx
    obtain ⟨e, g⟩ := str θ (c.sub hp) r hr (sub hx).1
    have m : label (θ, edge (θ, r)) 0 ∈ j := @maps (θ, edge (θ, r)) ⟨hp, hx⟩
    rw [e] at m
    exact ⟨by simpa using m, e, g⟩
  · exact fun θ hp f hf => eq θ (c.sub hp) f
      (hf.mono fun _ hx => (sub hx).2)

end Scene

end

variable {Θ I : Type} {k d : ℕ}

/-! ## Local chart -/

namespace Chart

abbrev Home := OpenPartialHomeomorph (V 4) (V 4)

def jac (L : V 4 → V 4) (x : V 4) := (fderiv ℝ L x).det

lemma jac_cd {L : V 4 → V 4} (h : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (jac L) := by
  suffices jac L = fun x => (jacmat L x).det by
    rw [this]
    exact contDiff_iff_contDiffAt.mpr fun x =>
      (h.contDiffAt.jacmat (by simp)).matrix_det
  funext x
  rw [jac, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1

lemma home {L : V 4 → V 4} {z} (h : ContDiff ℝ ∞ L)
    (he : fderiv ℝ L z = ContinuousLinearMap.id ℝ _) :
    ∃ e : Home, L = e ∧ z ∈ e.source ∧ 0 < jac L z := by
  have d : HasFDerivAt L (ContinuousLinearEquiv.refl ℝ (V 4) : V 4 →L[ℝ] V 4) z :=
    (h.differentiable (by decide) z).hasFDerivAt.congr_fderiv he
  refine ⟨_, ?_, h.contDiffAt.mem_toOpenPartialHomeomorph_source d (by decide), ?_⟩
  · rfl
  · rw [jac, he]
    change (0 : ℝ) < LinearMap.det (LinearMap.id : V 4 →ₗ[ℝ] V 4)
    rw [LinearMap.det_id]; exact one_pos

variable {e : Home} {U : Set (V 4)}

/-- Lift a test to the label domain, with the substitution formula. -/
lemma lift (h : ContDiff ℝ ∞ (e : V 4 → V 4)) (sub : U ⊆ e.source)
    (pos : ∀ x ∈ U, 0 < jac e x) {f : V 4 → ℂ} (hf : Test U f) :
    ∃ φ : V 4 → ℂ, Test univ φ ∧
      (∀ x ∈ e.source, φ (e x) = f x) ∧
      ∀ F : V 4 → ℂ, (∫ y, F y * φ y) = ∫ x, (jac e x • F (e x)) * f x := by
  classical
  let φ := e.target.indicator fun y => f (e.symm y)
  have eq x (hx : x ∈ e.source) : φ (e x) = f x := by
    simp only [φ, indicator_of_mem (e.mapsTo hx), e.left_inv hx]
  have d x := (h.differentiable (by decide) x).hasFDerivAt
  refine ⟨φ, ?_, eq, fun F => ?_⟩
  · refine (test_of_compact (hf.compact.image h.continuous) ?_ ?_).univ
    · rintro _ ⟨x, hx, rfl⟩
      have hy := e.mapsTo (sub (hf.supp hx))
      let D := (LinearMap.equivOfDetNeZero _ (pos x (hf.supp hx)).ne').toContinuousLinearEquiv
      have c := e.contDiffAt_symm (f₀' := D) hy (by
        rw [e.left_inv (sub (hf.supp hx))]; exact d x) h.contDiffAt
      exact (hf.cd.comp_contDiffAt _ c).congr_of_eventuallyEq
        ((e.open_target.eventually_mem hy).mono fun _ hz => indicator_of_mem hz _)
    · simp only [φ, support_indicator]
      exact fun y hy => ⟨_, subset_tsupport f hy.2, e.right_inv hy.1⟩
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (e : V 4 → V 4) '' e.source)
       (f := fun y => F y * φ y) (by
         rw [e.image_source_eq_target]
         intro y hy
         simp [φ, hy]),
      integral_image_eq_integral_abs_det_fderiv_smul volume e.open_source.measurableSet
        (fun x _ => (d x).hasFDerivWithinAt) e.injOn]
    refine Eq.trans (setIntegral_congr_fun e.open_source.measurableSet ?_)
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hf.off (mt (@sub x) hx), mul_zero])
    intro x hx
    dsimp only
    rw [← jac]
    rw [eq x hx]
    by_cases hu : x ∈ U
    · rw [abs_of_pos (pos x hu), smul_mul_assoc]
    · rw [hf.off hu, mul_zero, smul_zero, mul_zero]

end Chart

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (V 4)} {f : V 4 → E}

lemma Test.push (hf : Test U f) (g : E → F) (hg : ContDiff ℝ ∞ g) (hz : g 0 = 0) :
    Test U (fun x => g (f x)) :=
  ⟨hg.comp hf.cd, hf.compact.comp_left hz, (tsupport_comp_subset hz f).trans hf.supp⟩

lemma Test.int (hf : Test U f) : Integrable f :=
  hf.cd.continuous.integrable_of_hasCompactSupport hf.compact

end

namespace Chart

variable [Fintype I] [DecidableEq I] {e : Home} {U Ω : Set (V 4)}

abbrev spike (i : I) : I → ℂ := Pi.single i 1

abbrev pull (e : Home) (F : I → V 4 → ℂ) : Field I :=
  fun x i => jac e x • F i (e x)

lemma pullback (h : ContDiff ℝ ∞ (e : V 4 → V 4)) (sub : U ⊆ e.source)
    (pos : ∀ x ∈ U, 0 < jac e x) (uΩ : U ⊆ Ω)
    {w : Functional I} (lin : LinearOn Ω w)
    {ψ : V 4 → ℝ} (hs : Test e.source ψ) (one : ∀ x ∈ U, ψ x = 1)
    {F : I → V 4 → ℂ}
    (rep : ∀ i (φ : V 4 → ℂ), Test univ φ →
      w (fun x => φ (e x) • ψ x • spike i) = ∫ y, F i y * φ y)
    (cd : ∀ x ∈ U, ContDiffAt ℝ ∞ (pull e F) x)
    (f : Field I) (hf : Test U f) :
    w f = ∫ x, pull e F x ⬝ᵥ f x := by
  have scalar i : Test U (fun x => f x i) :=
    hf.push (· i) (contDiff_apply ℝ ℂ i) rfl
  let g (i : I) (x : V 4) := f x i • spike i
  have sum : ∑ i, g i = f := by
    ext x i
    simp [Finset.sum_apply, g, spike, Pi.single_apply]
  have tests i : Test Ω (g i) :=
    ((scalar i).push (· • spike i) (contDiff_id.smul contDiff_const) (zero_smul ..)).mono uΩ
  refine ((congrArg w sum.symm).trans (lin.sum tests _).2).trans ?_
  unfold dotProduct
  rw [integral_finsetSum (f := fun i x => pull e F x i * f x i)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨φ, t, eq, cv⟩ := lift h sub pos (scalar i)
    refine Eq.trans (congrArg w (funext fun x => ?_)) ((rep i φ t).trans (cv _))
    by_cases ux : x ∈ U
    · rw [one x ux, one_smul, eq x (sub ux)]
    unfold g
    by_cases hx : x ∈ e.source
    · rw [eq x hx, (scalar i).off ux, zero_smul, zero_smul]
    · rw [hs.off hx, zero_smul, smul_zero, (scalar i).off ux, zero_smul]
  · exact fun i _ => ((scalar i).smul_func fun x hx => contDiffAt_pi.mp (cd x hx) i).int

end Chart

/-! ## Vertex regularity -/

open Chart in
/-- Receiver vertex estimate (also allowing smooth volume forcing). We
test each component separately with a cutoff inside the local diffeomorphism
patch and change variables in the resulting density formula. -/
theorem vertex [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [Fintype I]
    {s : Scene Θ I} (h : s.Back k d) (v : s.FromVertex) (blank : s.Blank k d) :
    ∃ B, IsOpen B ∧ s.θ₀ ∈ B ∧ B ⊆ s.A ∧
    ∃ U, IsOpen U ∧ s.z ∈ U ∧ U ⊆ s.Ω ∧
      ∃ F : Hy (Θ × V 4 → I → ℂ),
        Tame k (B ×ˢ U) F ∧ Ev (∀ θ ∈ B, ∀ f, Test U f →
          s.w θ f = ∫ x, F (θ, x) ⬝ᵥ f x) := by
  classical
  obtain ⟨_, cd, eq, B, bo, ba, sub, S, so, sz, inside, disp⟩ :=
    Scene.vertex_disperse h blank v
  obtain ⟨e, rfl, src, det⟩ := home cd eq
  obtain ⟨B', bc, base, bsub⟩ := exists_compact_subset bo ba
  obtain ⟨r, hr, zone⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (so.mem_nhds sz) (inter_mem (e.open_source.mem_nhds src)
      ((jac_cd cd).continuous.continuousAt (Ioi_mem_nhds det))))
  let ψ : ContDiffBump s.z := ⟨_, _, half_pos hr, half_lt_self hr⟩
  let U := ball s.z ψ.rIn
  have u : U ⊆ closedBall s.z r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall ψ.rIn_lt_rOut.le)
  have uΩ : U ⊆ s.Ω := fun _ hx => inside (zone (u hx)).1
  have test : Test (closedBall s.z r) (ψ : V 4 → ℝ) :=
    ⟨ψ.contDiff, ψ.hasCompactSupport, by rw [ψ.tsupport_eq]⟩
  have cut i : Test S (fun x => ψ x • spike (I := I) i) :=
    (test.mono (fun _ hx => (zone hx).1)).push (· • spike i)
      (contDiff_id.smul contDiff_const) (zero_smul ..)
  choose F rep tame using fun i => disp (fun p => ψ p.2 • spike i)
    (tame_iff.mpr fun p _ => (Fee.of_compactSupport (cut i).compact (cut i).cd p.2).right)
    (.of_forall fun _ _ => (cut i).supp)
  have pay : Tame k (interior B' ×ˢ U) (fun p i => Chart.jac e p.2 • F i (p.1, e p.2)) := by
    refine tame_iff.mpr fun p hp => ?_
    have lim := norm_limited (bc.prod (isCompact_closedBall ..)) (hp.mono fun m =>
      show p ∈ B' ×ˢ closedBall s.z r from ⟨interior_subset m.1, u m.2⟩)
    have p0 := Fee.id (m := k) lim
    refine .pi fun i => (p0.snd.smooth _ (jac_cd cd)).smul
      (.comp (f := fun q : Θ × V 4 => (q.1, e q.2))
        ((tame i).at_fee (hp.mono fun m => ⟨bsub (interior_subset m.1), trivial⟩))
        (p0.fst.prod (p0.snd.smooth _ cd)))
  refine ⟨interior B', isOpen_interior, base, interior_subset.trans (bsub.trans sub),
    U, isOpen_ball, mem_ball_self ψ.rIn_pos, uΩ, _, pay, ?_⟩
  filter_upwards [h.linear, eventually_all.mpr rep, pay.cd] with _ lin rep reg
  intro θ hb
  have ha := bsub (interior_subset hb)
  exact pullback cd (fun _ hx => (zone (u hx)).2.1) (fun _ hx => (zone (u hx)).2.2)
    uΩ (lin θ (sub ha)) (test.mono fun _ hx => (zone hx).2.1)
    (fun _ hx => ψ.one_of_mem_closedBall (ball_subset_closedBall hx))
    (F := fun i y => F i (θ, y)) (fun i => (rep i θ ha).2)
    (fun x hx => cd_section (reg (θ, x) ⟨hb, hx⟩))

public theorem provideAPI : API where
  vertex h v c := vertex h.back v c.blank
  arc := Scene.arc_disperse
  contact h a t := Scene.at_contact h a t

/-! ## Smooth fields as distributions -/

namespace SmoothField

variable [Fintype I] {Ω T E : Set (V 4)}

abbrev Reg (Ω : Set (V 4)) (u : Field I) : Prop :=
  ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x

abbrev pair (u : Field I) : Functional I := fun f => ∫ x, u x ⬝ᵥ f x

section

variable {u v : Field I}

lemma pair_int (hu : Reg Ω u) {f : Field I} (hf : Test Ω f) :
    Integrable (fun x => u x ⬝ᵥ f x) := by
  unfold dotProduct
  refine integrable_finsetSum _ fun i _ => ?_
  have fi := hf.push (· i) (contDiff_apply ℝ ℂ i) rfl
  exact (fi.smul_func (fun x hx => contDiffAt_pi.mp (hu x hx) i)).int

lemma linear (hu : Reg Ω u) : LinearOn Ω (pair u) := by
  intro f g hf hg a b
  simp only [pair, Pi.add_apply, Pi.smul_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [integral_add ((pair_int hu hf).const_mul a) ((pair_int hu hg).const_mul b),
      integral_const_mul, integral_const_mul]

lemma pair_unique (hu : Reg Ω u) (hv : Reg Ω v) (ho : IsOpen Ω)
    (h : ∀ f, Test Ω f → pair u f = pair v f) : EqOn u v Ω := by
  classical
  intro z hz
  funext i
  by_contra ne
  let d (x : V 4) := u x i - v x i
  have cd x hx : ContDiffAt ℝ ∞ d x :=
    contDiffAt_pi.mp ((hu x hx).sub (hv x hx)) i
  obtain ⟨r, hr, good⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds hz)
      ((cd z hz).continuousAt.eventually_ne (sub_ne_zero.mpr ne)))
  let b : ContDiffBump z := ⟨_, _, half_pos hr, half_lt_self hr⟩
  have t : Test (closedBall z r) (b : V 4 → ℝ) :=
    ⟨b.contDiff, b.hasCompactSupport, by rw [b.tsupport_eq]⟩
  let f (x) := (d x)⁻¹ • b x • Chart.spike i
  have tf : Test Ω f :=
    ((t.push (· • Chart.spike i) (contDiff_id.smul contDiff_const) (zero_smul ..)).smul_func
      (fun x hx => (cd _ (good hx).1).inv (good hx).2)).mono fun _ hx => (good hx).1
  have prod (x) : u x ⬝ᵥ f x - v x ⬝ᵥ f x = ↑(b x) := by
    rw [← sub_dotProduct]
    simp only [f, Chart.spike, dotProduct_smul, dotProduct_single, Pi.sub_apply, mul_one]
    by_cases hx : x ∈ closedBall z r
    · rw [smul_comm, smul_eq_mul, inv_mul_cancel₀ (good hx).2]
      simp
    · rw [t.off hx, zero_smul, smul_zero, Complex.ofReal_zero]
  have p : 0 < ∫ x, b x := integral_pos_of_integrable_nonneg_nonzero
    t.cd.continuous t.int (fun x => b.nonneg) (x := z) (by
      rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]; exact one_ne_zero)
  apply Complex.ofReal_ne_zero.mpr p.ne'
  rw [← integral_complex_ofReal, ← sub_eq_zero.mpr (h f tf)]
  unfold pair
  rw [← integral_sub (pair_int hu tf) (pair_int hv tf)]
  simp_rw [prod]

lemma terminal (h : ∀ x ∈ T, u x = 0) {f : Field I} (hf : Test T f) :
    pair u f = 0 := by
  have zero x : u x ⬝ᵥ f x = 0 := by
    by_cases hx : x ∈ T
    · rw [h x hx, zero_dotProduct]
    · rw [hf.off hx, dotProduct_zero]
  simp [pair, zero]

lemma crude (bound : ∀ x ∈ Ω, ‖u x‖ ≤ 1) {K}
    (hc : IsCompact K) (sub : K ⊆ Ω) (r : ℕ) :
    Scene.Estimate univ K (fun _ : V 0 => pair u) r 0
      (Fintype.card I * volume.real K) := by
  intro f _ supp b
  have eq : (fun θ => pair u (sectionAt θ f)) = fun _ => pair u (sectionAt 0 f) :=
    funext fun θ => by rw [Subsingleton.elim θ 0]
  unfold sectionAt at eq
  rw [eq]
  refine ⟨contDiffOn_const, fun θ _ => ?_⟩
  rw [jnorm_const, pair, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := K) (f := fun x => u x ⬝ᵥ f (0, x)) (fun x hx => by
      have e : f (0, x) = 0 := image_eq_zero_of_notMem_tsupport (f := sectionAt 0 f)
        (mt (@supp 0 trivial x) hx)
      rw [e, dotProduct_zero])]
  refine norm_setIntegral_le_of_norm_le_const hc.measure_lt_top fun x hx =>
    (norm_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans (by simp))
  intro i _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm ..).trans (bound x (sub hx)))).trans
    ((norm_le_pi_norm ..).trans ((norm_le_jnorm ..).trans (b 0 trivial x)))

end

/-! ## Vertex estimate for smooth fields -/

variable {g : Met} {p : Hy (Coeff I)} {u : Hy (Field I)}

structure Uniform (k : ℕ) (g : Met) (Ω T : Set (V 4))
    (p : Hy (Coeff I)) (u : Hy (Field I)) : Prop where
  open_Ω : IsOpen Ω
  open_T : IsOpen T
  regular : ∀ x ∈ Ω, Regular g x
  coef : ∀ K, IsCompact K → K ⊆ Ω → Tame (loss k 0 + 2) K p
  principal : ∀ x ∈ Ω, ∃ c : ℝ, 0 < c ∧ ‖(p x).a - c • (g x)⁻¹‖ ≺ 1
  smooth : Ev (Reg Ω u)
  bound : Ev (∀ x ∈ Ω, ‖u x‖ ≤ 1)
  source : Tame (depth k 0) Ω (act p u)
  zero : Ev (∀ x ∈ Ω ∩ T, u x = 0)

abbrev scene (g : Met) (Ω T : Set (V 4)) (p : Hy (Coeff I)) (u : Hy (Field I)) (z : V 4) :
    Scene (V 0) I where
  Ω := Ω
  T := T
  g := g
  z := z
  A := univ
  θ₀ := 0
  p := fun q => adj p q.2
  w := fun _ => pair u
  lo := fun _ => 1
  hi := 0
  path := 0
  src := 0

namespace Uniform
open Ultra.Extensions

variable {z : V 4}

lemma forces (h : Uniform k g Ω T p u) (K) (hc : IsCompact K) (sub : K ⊆ Ω) :
    Wallet (depth k 0) ((scene g Ω T p u z).SmoothOn K) := by
  apply ((h.source.subset sub).wallet hc).map
  filter_upwards [(h.coef _ hc sub).cd, h.smooth] with _ hp hu
  intro j C paid θ _
  exact ⟨_, paid, fun f hf => (ibp
    (fun x hx => (hp _ (hf.supp hx)).of_le (by decide))
    (fun x hx => (hu _ (sub (hf.supp hx))).of_le (by decide))
    (hf.cd.of_le (by decide)) hf.compact).symm⟩

lemma back (h : Uniform k g Ω T p u) (hz : z ∈ Ω) :
    (scene g Ω T p u z).Back k 0 where
  open_Ω := h.open_Ω
  open_T := h.open_T
  launch := hz
  open_A := isOpen_univ
  base := trivial
  regular := h.regular
  coef _ hc sub := tame_iff.mpr fun x hx =>
    (((h.coef _ hc sub).at_fee (hx.mono fun m => m.2)).right (z := x)).section_j2.map
      (adjCoeffsL ..)
  principal := h.principal
  linear := h.smooth.mono fun hu _ _ => linear hu
  crude _ hc sub := ⟨_, h.bound.mono fun b => crude b hc sub _⟩
  crude_high _ hc sub := h.bound.mono fun b _ => ⟨_, _, crude b hc sub _⟩
  terminal := h.zero.mono fun zero _ _ _ => terminal zero
  forcing _ hc sub := Scene.smooth_forces (h.forces _ hc sub)
  path _ _ := tame_iff.mpr fun _ _ => .std 0

lemma sweep_sub (hs : Sweep g Ω T E) : E ⊆ Ω := by
  intro z hz
  obtain ⟨_, ex, -⟩ := hs z hz 1 one_ne_zero
  simpa only [ray_self, tx_sp] using ex.2.1.mem _ left_mem_uIcc

lemma sweep_vertex (hs : Sweep g Ω T E) (hz : z ∈ E) :
    (scene g Ω T p u z).FromVertex := by
  intro q hq
  obtain ⟨t, ex, lens⟩ := hs z hz _ hq
  refine ⟨t, ex, fun _ _ _ _ _ hr => ?_, lens⟩
  obtain ⟨_, h⟩ := hr.exists
  exact False.elim (not_le_of_gt (zero_lt_one' ℝ) (h.1.trans h.2))

/-- Apply the vertex estimate at standard points, then use uniqueness of
smooth density and compactness to recover a bound everywhere. -/
lemma propagate (h : Uniform k g Ω T p u) (hs : Sweep g Ω T E) (hc : IsCompact E)
    {x : Hy (V 4)} (hx : Ev (x ∈ E)) : Fee k u x := by
  obtain ⟨z, hz, near⟩ := hc.exists_near hx
  have m := sweep_sub hs hz
  obtain ⟨_, _, base, _, _, ho, mem, sub, F, tame, rep⟩ :=
    vertex (h.back m) (sweep_vertex hs hz) ⟨Ω, h.open_Ω, m, h.forces⟩
  have hu := near.open ho mem
  refine (tame.at_fee (x := (0, x)) (hu.mono fun hx => ⟨base, hx⟩)).slice.congr ?_
  filter_upwards [hu, h.smooth, tame.cd, rep] with _ hx smooth cd rep
  have eq := pair_unique (fun y hy => smooth y (sub hy)) (v := sectionAt 0 F)
    (fun y hy => cd_section (cd (_, y) ⟨base, hy⟩))
    ho (rep 0 base)
  exact eq.eventuallyEq_of_mem (ho.mem_nhds hx)

end Uniform

end SmoothField

/-! ## Perturbative real estimate -/

namespace Pre

open SmoothField

variable [Fintype I]

abbrev Co (I : Type) := V 4 → LC I ℝ
abbrev Vec (I : Type) := V 4 → I → ℝ

structure Stage (k : ℕ) (g : Met) (Ω T E : Set (V 4)) (p₀ : Co I) : Prop where
  open_Ω : IsOpen Ω
  open_T : IsOpen T
  compact : IsCompact E
  regular : ∀ x ∈ Ω, Regular g x
  cd : ∀ x ∈ Ω, ContDiffAt ℝ (preLoss k) p₀ x
  principal : ∀ x ∈ Ω, ∃ d : ℝ, 0 < d ∧ (p₀ x).a = d • (g x)⁻¹
  sweep : Sweep g Ω T E

structure Trial (k : ℕ) (Ω T : Set (V 4)) (p₀ : Co I) (ε : ℝ)
    (p : Co I) (u : Vec I) (M : ℝ) : Prop where
  coef : ∀ x ∈ Ω, ContDiffAt ℝ ∞ p x
  near : ∀ x ∈ Ω, jnorm (preLoss k) (p - p₀) x ≤ ε
  field : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x
  zero : ∀ x ∈ Ω ∩ T, u x = 0
  bound : ∀ x ∈ Ω, ‖u x‖ ≤ M
  force : ∀ x ∈ Ω, jnorm (preLoss k) (act p u) x ≤ M

abbrev liftC : (I → ℝ) →L[ℝ] (I → ℂ) :=
  .pi (fun i => Complex.ofRealCLM.comp (.proj i))

variable {g : Met} {Ω T E : Set (V 4)} {p₀ : Co I}

section

variable {p : Hy (Co I)} {u : Hy (Vec I)} {ε : Hy ℝ}

lemma uniform (s : Stage k g Ω T E p₀) (h : Ev (Trial k Ω T p₀ ε p u 1)) (n : Near (𝓝 0) ε) :
    Uniform k g Ω T (fun x => toComplexL I (p x)) (fun x => liftC (u x)) where
  open_Ω := s.open_Ω
  open_T := s.open_T
  regular := s.regular
  coef K hc sub := by
    obtain ⟨B, hb⟩ := (hc.image_of_continuousOn (fun _ hx =>
      (s.cd _ (sub hx)).continuousAt_jnorm.continuousWithinAt)).bddAbove
    have tame : Tame (preLoss k) K p := by
      apply tame_paid (C := 1 + B)
      filter_upwards [h, n.ev (ge_mem_nhds one_pos)] with _ t e
      refine ⟨fun x hx => t.coef _ (sub hx), fun x hx => ?_⟩
      have c := s.cd _ (sub hx)
      have le := jnorm_add (f := p - p₀) (((t.coef _ (sub hx)).of_le (finite_le _)).sub c) c
      rw [sub_add_cancel] at le
      exact le.trans (add_le_add ((t.near _ (sub hx)).trans e) (hb ⟨x, hx, rfl⟩))
    have margin : loss k 0 + 2 ≤ preLoss k := by
      simp only [loss, preLoss, Nat.add_zero]
      have : 1 ≤ (k + 20)^2 := Nat.one_le_pow _ _ (by omega)
      omega
    exact tame_iff.mpr fun _ hx => ((tame.at_fee hx).mono margin).map _
  principal x hx := by
    obtain ⟨c, pos, eq⟩ := s.principal x hx
    refine ⟨c, pos, ?_⟩
    rw [← eq]
    refine Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_) (near_zero_iff.mp n)
    exact h.mono fun t => le_trans (le_max_left ..) ((norm_le_jnorm ..).trans (t.near x hx))
  smooth := h.mono fun t x hx => (liftC (I := I)).contDiff.comp_contDiffAt _ (t.field x hx)
  bound := by
    refine h.mono fun t x hx => (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    exact (Complex.norm_real (u x i)).le.trans ((norm_le_pi_norm ..).trans (t.bound x hx))
  source := by
    have tame : Tame (preLoss k) Ω (act p u) :=
      tame_paid (C := 1) (h.mono fun t =>
        ⟨fun x hx => act_cd (t.coef x hx) (t.field x hx) (by decide), t.force⟩)
    have le : depth k 0 ≤ preLoss k := by
      simp only [depth, preLoss, Nat.add_zero]
      omega
    refine tame_iff.mpr fun x hx => (((tame.at_fee hx).mono le).map liftC).congr ?_
    exact (h.and hx).mono fun ⟨t, m⟩ => (s.open_Ω.eventually_mem m).mono
      fun y hy => act_toComplex ((t.field y hy).of_le (by decide))
  zero := h.mono fun t x hx => by rw [t.zero x hx, map_zero]

lemma limited (s : Stage k g Ω T E p₀) (h : Ev (Trial k Ω T p₀ ε p u 1)) (n : Near (𝓝 0) ε)
    {x : Hy (V 4)} (hx : Ev (x ∈ E)) :
    Fee k u x := by
  have c := (uniform s h n).propagate s.sweep s.compact hx
  exact .pi fun i => (c.app i).map Complex.reCLM

end

lemma unit_price (s : Stage k g Ω T E p₀) :
    ∀ᶠ C in atTop, ∀ p u, Trial k Ω T p₀ C⁻¹ p u 1 → ∀ x ∈ E, jnorm k u x ≤ C := by
  refine eventually_iff_near.mpr fun C hc => ev_forall.mpr fun p => ev_forall.mpr fun u =>
    ev_imp.mpr fun h => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨B, b⟩ := bound_one_iff.mp (limited s h (hc.map tendsto_inv_atTop_zero) hx).bound
  exact (b.and (hc.ev (eventually_ge_atTop B))).mono fun ⟨b, c⟩ => le_of_abs_le (b.trans c)

variable {p : Co I} {u : Vec I} {ε M : ℝ}

lemma Trial.normalize (t : Trial k Ω T p₀ ε p u M) (pos : 0 < M) :
    Trial k Ω T p₀ ε p (M⁻¹ • u) 1 where
  coef := t.coef
  near := t.near
  field x hx := (t.field x hx).const_smul M⁻¹
  zero x hx := by rw [Pi.smul_apply, t.zero x hx, smul_zero]
  bound x hx := by
    rw [Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg pos.le,
        inv_mul_le_iff₀ pos, mul_one]
    exact t.bound x hx
  force x hx := by
    have cd := act_cd (t.coef x hx) (t.field x hx) (by decide)
    rw [act_real_smul, jnorm_const_smul _ (cd.of_le (finite_le _)), norm_inv,
        Real.norm_of_nonneg pos.le, inv_mul_le_iff₀ pos, mul_one]
    exact t.force x hx

lemma price (s : Stage k g Ω T E p₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ p u M, Trial k Ω T p₀ C⁻¹ p u M →
      ∀ x ∈ E, jnorm k u x ≤ C*M := by
  obtain ⟨C, c, h⟩ := ((eventually_gt_atTop 0).and (unit_price s)).exists
  refine ⟨C, c, fun p u M t x hx => ?_⟩
  have m := Uniform.sweep_sub s.sweep hx
  rcases ((norm_nonneg _).trans (t.bound x m)).eq_or_lt with rfl | pos
  · have z : u =ᶠ[𝓝 x] 0 := (s.open_Ω.eventually_mem m).mono fun y hy =>
      norm_le_zero_iff.mp (t.bound y hy)
    rw [jnorm_congr z, jnorm_zero_fun, mul_zero]
  · have b := h _ _ (t.normalize pos) x hx
    rw [jnorm_const_smul _ ((t.field x m).of_le (finite_le _)), norm_inv,
      Real.norm_of_nonneg pos.le, inv_mul_le_iff₀ pos, mul_comm] at b
    exact b

end Pre

public theorem providePreAPI : PreAPI where
  pre_box k ho ht hc hg hp ha hs := by
    obtain ⟨C, c, b⟩ := Pre.price (k := k) ⟨ho, ht, hc, hg,
      fun _ hx => hp.contDiffAt (ho.mem_nhds hx), ha, hs⟩
    exact ⟨C, c, C⁻¹, inv_pos.mpr c, fun p u M cp near cu z low force =>
      b p u M ⟨fun _ hx => cp.contDiffAt (ho.mem_nhds hx), near,
        fun _ hx => cu.contDiffAt (ho.mem_nhds hx), z, low, force⟩⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Shard.provideAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Shard.providePreAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard
