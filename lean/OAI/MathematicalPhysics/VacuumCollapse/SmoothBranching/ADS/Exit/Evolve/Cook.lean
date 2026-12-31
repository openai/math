module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve.Gated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GaugeState
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gated compact evolution by a PEC sweep

Assuming the reference threading is vertical.

* Encode reference CEFE, actual seed and outer patch as PEC states.
* The outer patch has negligible PEC defect: it suffices to check
  on the dense-near exact pieces.
* Solve forced PEC by stability. Two cutoffs: prescribe the forcing
  from this patch defect near the rim, but gated off at high scale (Ω).
  The feeding is exactly consistent with the patch there; this is why
  we can match by uniqueness.
* Above the threshold discharge to exact CEFE on retained compacta.
* Elsewhere propagate small errors.

See Gated for the statement, Straighten to reduce the general
threading case to this one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve

set_option autoImplicit false

noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix FilterAll PolyFamily

open Filter Set Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Sweep

/-! ## PEC encoding of spacetime fields -/

def readState (u : Fields) (p : V 4) := stateOf (u p).spatial

def tag (u : Fields) (p : V 4) := (u p).A 0

def bare (u : Fields) : Problem where
  a := tag u

def residue (u : Fields) := (bare u).resid (readState u)

def breach (u : Fields) (p : V 4) := unsplitAt u p 0

variable {k l : ℕ∞} {p : V 4}

section
variable {u : Fields} {κ : ℝ}

lemma read_cof :
    (readState u p).cof (tag u p) = (u p).cof :=
  stateOf_spatial_cof _

lemma recover [StateAPI] (ht : TimeFrame (u p).cof) (h : Exact u κ p 0) :
    (readState u p).raw 1 (tag u p) = u p := by
  apply recode_eq_self ht
  have e : hWedge (legs (u p).A) (u p).r - hTarget (u p).I.Ω 0 = 0 :=
    congrArg Res.H h.eqn
  rw [sub_eq_zero.mp e]
  funext i
  simp [hTarget]

lemma breach_vanish (h : ExactNear u κ p) :
    breach u =ᶠ[𝓝 p] fun _ => 0 :=
  h.mono fun _ he => he.eqn

lemma residue_zero [DecodeAPI] (cd : ContDiffAt ℝ 2 u p)
    (ht : TimeFrame (u p).cof) (h : ExactNear u κ p) :
    residue u p = 0 := by
  obtain ⟨f,hf,eq⟩ := decoded_residual
  refine (eq u p cd ht).trans ?_
  change f (_, (breach u p, parts (breach u) p)) = _
  have e : parts (breach u) p = 0 := by
    funext i
    simp [parts, pd, (breach_vanish h).fderiv_eq]
  rw [(breach_vanish h).self_of_nhds, e]
  exact (hf _ ht).2

end

lemma state_readable [StateAPI] {z : Raw} (ht : TimeFrame z.cof) :
    SmoothNear stateOf z.spatial := by
  rw [← stateOf_spatial_cof] at ht
  exact ((cd_stateOf ω ht).eventually (by decide)).mono fun _ h => h.of_le le_top

/-! ### Tracking jets under encoding and evaluation of residuals -/

lemma JetClose.parts_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {f₀ : V 4 → E} {x : Hy (V 4)}
    (h : JetClose k f f₀ x p) (hl : l+1 ≤ k) :
    JetClose l (fun y => (f y, parts f y)) (fun y => (f₀ y, parts f₀ y)) x p := by
  have op : ContDiff ℝ ∞
      (fun L : V 4 →L[ℝ] E => fun i => L (Pi.single i 1)) :=
    contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const
  exact (h.of_le (le_self_add.trans hl)).prodMk ((h.fderiv_right hl).map op)

section
variable {u : Hy Fields} {u₀ : Fields} {x : Hy (V 4)}

lemma track_read [StateAPI] (h : JetClose k u u₀ x p) (ht : TimeFrame (u₀ p).cof) :
    JetClose k (readState u) (readState u₀) x p :=
  (h.map rawSpCL.contDiff).post (state_readable ht)

lemma track_tag (h : JetClose k u u₀ x p) :
    JetClose k (tag u) (tag u₀) x p :=
  h.map (g := fun a => a.A 0) (contDiff_iff_contDiffAt.mpr fun _ => cd_rawA contDiffAt_id 0)

lemma track_breach (h : JetClose k u u₀ x p) (hl : l+1 ≤ k) :
    JetClose l (breach u) (breach u₀) x p := by
  have cd : ContDiff ℝ ∞ (fun z : Raw × Frm Raw => unsplitRaw z.1 z.2 0) := by poly_fam
  have less := h.of_le (show 1 ≤ k from le_add_self.trans hl)
  refine ((h.parts_pair hl).map cd).congr ?_ ?_
  · exact filter_all _ => ((¡less.cd).eventually (by decide)).mono fun y cy =>
      (unsplitAt_eq cy.differentiableAt_one 0).symm
  · exact (less.ref_cd.eventually (by decide)).mono fun y cy =>
      (unsplitAt_eq cy.differentiableAt_one 0).symm

end

structure Reads (u : Fields) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 2 u p
  time : TimeFrame (u p).cof

lemma Reads.eventually {u : Fields} (h : Reads u p) : ∀ᶠ q in 𝓝 p, Reads u q :=
  ((h.cd.eventually (by decide)).and
    ((cd_rawcof h.cd).continuousAt.eventually h.time.eventually)).mono
    fun _ h => ⟨h.1,h.2⟩

lemma track_residue [DecodeAPI] {u : Hy Fields} {u₀ : Fields} {x : Hy (V 4)}
    (h : JetClose ⊤ u u₀ x p) (ht : TimeFrame (u₀ p).cof) :
    JetClose ⊤ (residue u) (residue u₀) x p := by
  obtain ⟨f,hf,e⟩ := decoded_residual
  have rx : Ev (Reads u x) :=
    filter_all _ => ⟨(¡h.cd).of_le (by decide), ¡(h.time ht)⟩
  have rp : Reads u₀ p := ⟨h.ref_cd.of_le (by decide), ht⟩
  have cd := ((hf (u₀ p, parts u₀ p) ht).1 ω
    (breach u₀ p, parts (breach u₀) p)).eventually (by decide)
  have hb := track_breach h (l := ⊤) le_top
  refine (((h.parts_pair (l := ⊤) le_top).prodMk (hb.parts_pair le_top)).post
    (cd.mono fun _ g => g.of_le le_top)).congr ?_ ?_
  · exact filter_all _ => (¡rx).eventually.mono fun _ hy => (e _ _ hy.cd hy.time).symm
  · exact rp.eventually.mono fun _ hy => (e _ _ hy.cd hy.time).symm

variable {s : Setup}

lemma Setup.Outer.reads (h : s.Outer p) (ht : TimeFrame (s.ref p).cof) :
    Throughout p (Reads s.outer) :=
  fun _ hx => filter_all _ =>
    ⟨(¡(h.tracks _ hx).cd).of_le (by decide), ¡((h.tracks _ hx).time ht)⟩

/-- The prescribed patch forces only negligible jets at any fixed order. -/
lemma Setup.Outer.tiny [DecodeAPI] (h : s.Outer p)
    (ht : TimeFrame (s.ref p).cof) {x : Hy (V 4)} (hx : Near (𝓝 p) x) :
    TinyJet (losses s.β) (residue s.outer) x := by
  have tracks : JetTracks ⊤ (residue s.outer) (residue s.ref) p :=
    fun _ hy => track_residue (h.tracks _ hy) ht
  obtain ⟨y,d,e⟩ := h.dense x hx
  refine tracks.tiny hx d (.congr .zero ?_)
  filter_upwards [e, h.reads ht _ (dist_negligible_near hx d)] with _ he ry
  obtain ⟨κ,ex⟩ : ∃ κ, ExactNear s.outer κ y := he.elim (⟨_,·⟩) (⟨_,·⟩)
  exact (ry.eventually.and (eventually_eventually_nhds.mpr ex)).mono
    fun _ h => (residue_zero h.1.cd h.1.time h.2).symm

/-! ## The forced problem

The forcing may depend on the trial scale τ. We'll need it negligible
even after differentiation through scale. We switch the forcing off
above twice the gate threshold.
-/

def shape (θ : V 4 → ℝ) (u : Fields) (p : V 4) := θ p • residue u p

def recipe (θ : V 4 → ℝ) (v u : Fields) (β : ℝ) : Problem where
  a p := tag v p + θ p • (tag u p - tag v p)
  force z := (1 - gate β z.2) • shape θ u z.1

section
variable {θ : V 4 → ℝ} {v u : Fields} {β : ℝ}

lemma force_smooth (hs : SmoothNear (shape θ u) p) (τ : ℝ) :
    SmoothNear (recipe θ v u β).force (p,τ) :=
  ((continuous_fst.tendsto (p,τ)).eventually hs).mono fun z cd =>
    (contDiffAt_const.sub ((gate_cd β).contDiffAt.comp z contDiffAt_snd)).smul
      (cd.comp z contDiffAt_fst)

lemma source_high (hb : 0 < β) {w : V 4 → State} (hi : 2*β ≤ (w p).I.Ω) :
    (recipe θ v u β).source w p = 0 := by
  simp [Problem.source, recipe, gate_one hb hi]

lemma recipe_a (he : θ p = 1) : (recipe θ v u β).a p = tag u p := by
  simp [recipe, he]

lemma seam_sol [StateAPI] [DecodeAPI] {κ : ℝ}
    (hv : (recipe θ v u β).Valid .space p)
    (cd : ContDiffAt ℝ 2 u p) (ht : Thread (u p).cof 0)
    (he : ∀ᶠ q in 𝓝 p, θ q = 1)
    (hb : 0 < β) (hi : β ≤ (cap u).Ω p → ExactNear u κ p) :
    (recipe θ v u β).Sol .space (readState u) p := by
  have ep := he.self_of_nhds
  have a : (recipe θ v u β).a =ᶠ[𝓝 p] (bare u).a :=
    he.mono fun _ => recipe_a
  have cof : (recipe θ v u β).cof (readState u) p = (u p).cof := by
    rw [Problem.cof, recipe_a ep, read_cof]
  have src : (recipe θ v u β).source (readState u) p = residue u p := by
    change (1 - gate β ((cap u).Ω p)) • shape θ u p = _
    rw [shape, ep, one_smul]
    rcases le_total ((cap u).Ω p) β with lo | hi'
    · rw [gate_zero hb lo, sub_zero, one_smul]
    · rw [residue_zero cd ht.toTimeFrame (hi hi'), smul_zero]
  refine ⟨hv, ?_, cof.symm ▸ ht, ?_, fun hx => False.elim hx⟩
  · exact ((state_readable ht.toTimeFrame).self_of_nhds.of_le (by decide)).comp p
      (rawSpCL.contDiff.contDiffAt.comp p cd)
  · have eq : slowParts (recipe θ v u β).α (recipe θ v u β).a p =
        slowParts (bare u).α (bare u).a p := by
      funext i
      simp only [slowParts, parts, pd, a.fderiv_eq]
      rfl
    rw [Problem.resid, src, residue, Problem.resid, eq, Problem.cof, a.self_of_nhds]
    exact sub_eq_zero.mpr (sub_zero _).symm

end

namespace Setup

structure Ready (s : Setup) : Prop extends s.Valid where
  vert : s.Threaded

structure Cutoff (s : Setup) (θ : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ θ
  one : ∀ᶠ p in 𝓝ˢ s.rim, θ p = 1
  off (p : V 4) : s.Outer p ∨ ∀ᶠ q in 𝓝 p, θ q = 0

def θ (s : Setup) := Classical.epsilon s.Cutoff

def prob (s : Setup) : Hy Problem := recipe s.θ s.ref s.outer s.β

def init (s : Setup) : Hy (V 3 → State) := fun x => stateOf (s.seed x)

/-- Good reference. -/
structure Station (s : Setup) (p : V 4) : Prop where
  cd : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ (cost s.k) s.ref q
  thread : Thread (s.ref p).cof 0
  exact_near : ExactNear s.ref 0 p

namespace Ready
variable (h : s.Ready)
include h

lemma two : 2 ≤ s.k := le_trans (by decide) h.low
lemma two_cost : (2 : ℕ∞ω) ≤ cost s.k :=
  WithTop.coe_le_coe.mpr (h.two.trans (le_cost _))

open scoped Manifold in
lemma cutoff : s.Cutoff s.θ := by
  apply Classical.epsilon_spec
  obtain ⟨U,op,sub,good⟩ := mem_nhdsSet_iff_exists.mp h.outer
  obtain ⟨f,h0,h1,-⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, V 4)
    (n := ⊤) op.isClosed_compl h.toValid.compact_rim.isClosed (disjoint_compl_left.mono_right sub)
  exact ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, h1, fun p => or_iff_not_imp_left.mpr
    fun he => (nhds_le_nhdsSet (show p ∈ Uᶜ from fun hp => he (good hp))) h0⟩

lemma station : ∀ᶠ p in 𝓝ˢ s.K, s.Station p := by
  refine eventually_nhdsSet_iff_forall.mpr fun p hp => ?_
  have e := h.reference.filter_mono (nhds_le_nhdsSet hp)
  have c := (cd_rawcof e.self_of_nhds.1).continuousAt
  exact ((eventually_eventually_nhds.mpr e).and
    (c.eventually (isOpen_thread.eventually_mem (h.vert p hp)))).mono
      fun _ h => ⟨h.1.mono fun _ h => h.1, h.2, h.1.mono fun _ h => h.2.2⟩

lemma a (hp : s.Station p) : JetTracks (cost s.k) s.prob.a (tag s.ref) p := by
  intro x hx
  have tag₀ := track_tag (JetClose.fixed hp.cd hx)
  rcases h.cutoff.off p with ho | off
  · have tag₁ := (track_tag (ho.tracks x hx)).of_le (show cost s.k ≤ ⊤ from le_top)
    have c := tag₀.add ((JetClose.smooth h.cutoff.cd hx).smul (tag₁.sub tag₀))
    exact c.congr_right (.of_forall fun _ => by simp)
  · apply tag₀.congr_left
    exact filter_all _ => (¡(hx.ev (eventually_eventually_nhds.mpr off))).mono
      fun _ e => by simp [prob, recipe, e]

lemma init_tracks [StateAPI] :
    ∀ᶠ y in 𝓝ˢ s.feet, JetTracks (cost s.k) s.init (readState s.ref ∘ base) y := by
  filter_upwards [h.seed, s.feet_tendsto.eventually h.station] with y hy hp
  exact fun _ hx => (hy _ hx).post (state_readable hp.thread.toTimeFrame)

variable [DecodeAPI]

lemma tiny_shape (hp : s.Station p) {x : Hy (V 4)} (hx : Near (𝓝 p) x) :
    TinyJet (losses s.β) (shape s.θ s.outer) x := by
  rcases h.cutoff.off p with ho | off
  · exact (ho.tiny hp.thread.toTimeFrame hx).smul
      ((JetClose.smooth h.cutoff.cd hx).moderate _)
  · apply TinyJet.zero.congr
    exact filter_all _ => (¡(hx.ev (eventually_eventually_nhds.mpr off))).mono
      fun _ e => by simp [shape, e]

lemma force (hp : s.Station p) {x : Hy (V 4)} (hx : Near (𝓝 p) x)
    {c : ℝ} {τ : Hy ℝ} (ht : Near (𝓝 c) τ) :
    TinyJet (losses s.β) s.prob.force (x,τ) := by
  have hz := hx.prodMk ht
  have sh := (h.tiny_shape hp hx).comp (f := Prod.fst) (x := (x,τ))
    ((JetClose.smooth contDiff_fst hz).moderate _)
  exact sh.smul ((ModerateJet.fixed 1).sub
    (h.rate.gate_moderate ((JetClose.smooth contDiff_snd hz).moderate _)))

lemma nice (hp : s.Station p) : Throughout p (s.prob.Nice .space) := by
  have sh : Throughout p (fun x => ContDiffAt ℝ ∞ (shape s.θ s.outer) x) :=
    fun _ hx => (h.tiny_shape hp hx).cd
  intro x hx
  filter_upwards [(h.a hp x hx).cd, sh.germ x hx] with _ cd hs
  have cf : ∀ τ, SmoothNear s.prob.force (x,τ) := force_smooth hs
  exact {
    allows := ⟨zero_lt_one, .inl rfl⟩
    cd_a := cd.of_le h.two_cost
    cd_force τ := (cf τ).self_of_nhds.of_le (by decide)
    cd_shadow hx := False.elim hx
    wallLaw hx := False.elim hx
    smooth_force := cf
    smooth_wall hx := False.elim hx
  }

end Ready

/-! ## Obtain a sweep -/

abbrev Wave := V 4 → State

structure Run (s : Setup) (w : Hy Wave) : Prop extends s.Ready where
  close : ∀ᶠ p in 𝓝ˢ s.K, JetTracks s.k w (readState s.ref) p
  sol : ∀ p ∈ s.K, Throughout p (s.prob.Sol .space w)
  data : ∀ y ∈ s.feet, Throughout y (fun x => w (base x) = s.init x)

namespace Ready
variable (h : s.Ready)
include h

lemma fine [StateAPI] (hk : s.k = ⊤) : Fine .space s.K s.prob s.init where
  time x hx := by
    obtain ⟨p,hp,hx⟩ := hx.near
    exact ((h.a (h.station.self_of_nhdsSet p hp)).of_le
      (hk ▸ le_cost _)).cd.germ _ hx
  bottom x hx := by
    obtain ⟨y,hy,hx⟩ := hx.slice
    exact ((h.init_tracks.self_of_nhdsSet y hy).of_le (hk ▸ le_cost _)).cd.germ _
      (hx.mono nhdsWithin_le_nhds)

variable [StateAPI] [DecodeAPI]

lemma perturb :
    ∀ᶠ p in Drum.space.hood s.K, ∀ n : ℕ, (n : ℕ∞ω) ≤ s.k →
      PerturbAt .space (price n) (bare s.ref) (readState s.ref) s.prob s.init p := by
  apply Eventually.filter_mono inf_le_left
  filter_upwards [h.station, base_margin h.init_tracks] with p hp bot
  intro n hn
  have pay : (price n : ℕ∞) ≤ cost s.k := by
    unfold price cost
    push_cast
    exact add_le_add (mul_le_mul_right (cast_enat_le.mp hn) _) (by decide)
  have tf := hp.thread.toTimeFrame
  exact {
    cd := ((track_read (.fixed hp.cd (.const _)) tf).of_le pay).ref_cd
    thread := by
      change Thread ((readState s.ref p).cof (tag s.ref p)) 0
      rw [read_cof]
      exact hp.thread
    eqn := residue_zero (hp.cd.self_of_nhds.of_le h.two_cost) tf hp.exact_near
    bc e := False.elim e
    nice x hx := h.nice hp x (hx.mono nhdsWithin_le_nhds)
    corner _ _ _ hx := (hx.mem self_mem_nhdsWithin).mono fun e => False.elim e
    c := .const _
    α := .const _
    a x hx := (h.a hp x (hx.mono nhdsWithin_le_nhds)).jet _ pay
    shadow _ hx := (JetClose.const (.const _) (hx.mono nhdsWithin_le_nhds)).jet _ le_top
    force x hx _ _ ht := by
      have hx := hx.mono nhdsWithin_le_nhds
      exact ((h.force hp hx ht).close (hx.prodMk ht)).jet _ le_top
    bottom y e x hx := (bot y e x (hx.mono nhdsWithin_le_nhds)).jet _ pay
  }

lemma run [Stability] : ∃ w : Hy Wave, s.Run w := by
  obtain ⟨O,w,r⟩ := Stability.perturb coe_le_smooth h.toValid.compact (subset_univ _) h.perturb
  refine ⟨w, h, ?_, ?_, ?_⟩
  · refine eventually_of_mem (r.isOpen.mem_nhdsSet.mpr r.sub) fun p hp x hx => ?_
    refine ⟨?_, fun n hn =>
      r.nearJet ⟨hp,trivial⟩ (cast_enat_le.mpr hn) hx⟩
    cases hk : s.k with
    | top =>
      exact filter_all _ => ((¡(r.smooth (h.fine hk))) x
        ¡(hx.mem (r.isOpen.mem_nhds hp))).self_of_nhds
    | coe n =>
      exact (r.nearJet ⟨hp,trivial⟩ (n := n) (by simp [hk]) hx).cd
  · exact fun _ hp _ hx => r.sol_at _ ⟨.of_forall trivial, _, hp, hx⟩
  · exact fun _ hy _ hx => r.bottom_at _ ⟨.of_forall trivial, _, hy, near_base hx⟩

end Ready

/-! ## Read the output as spacetime fields -/

lemma Ready.upright (h : s.Ready) (hp : p ∈ s.K) :
    Upright ((cap s.ref).g p) :=
  .of_thread (h.vert p hp)

lemma Ready.plumb (h : s.Ready) {K : Set (V 4)} (sub : K ⊆ s.K) :
    Plumb .space (lor s.ref) K := by
  intro p hp
  rw [Drum.tube_space, nhdsWithin_univ]
  refine (h.station.filter_mono (nhds_le_nhdsSet (sub hp))).mono fun q g =>
    ⟨.of_thread g.thread, rfl,
      (cd_rawmetric g.cd.self_of_nhds).continuousAt.continuousWithinAt⟩

namespace Run

variable {w : Hy Wave} (r : s.Run w)
include r

section
variable [StateAPI]

lemma tracks : ∀ᶠ p in 𝓝ˢ s.K, JetTracks s.k (s.prob.raw w) s.ref p := by
  filter_upwards [r.close, r.station, r.reference.eventually_nhdsSet] with p cl hp ex
  intro x hx
  have ca := (r.a hp x hx).of_le (le_cost _)
  have cd : ContDiff ℝ ∞ (fun z : State × TAlg => z.1.raw 1 z.2) := by poly_fam
  exact (((cl x hx).prodMk ca).map cd).congr_right
    (ex.mono fun _ e => recover e.2.1 e.2.2)

lemma tracks_two (hp : p ∈ s.K) : JetTracks 2 (s.prob.raw w) s.ref p :=
  (r.tracks.self_of_nhdsSet p hp).of_le r.two

lemma follows {K : Set (V 4)} (sub : K ⊆ s.K) :
    Tracks .space (lor s.ref) K (s.prob.metric w) where
  bound _ hx := by
    obtain ⟨p,hp,hx⟩ := hx.near
    exact (r.tracks_two (sub hp) _ hx).metric.jetAt 1 (by decide) _
  symm _ hx := by
    obtain ⟨p,hp,hx⟩ := hx.near
    exact filter_all _ => (¡(r.sol p (sub hp) _ hx)).thread.toTimeFrame.sliced.isSymm
  limit p hp := ⟨_, (r.tracks_two (sub hp)).self.metric.near, r.upright (sub hp),
    fun _ => id⟩

end

lemma bottom [StateAPI] (y : V 3) (hy : y ∈ s.feet) :
    Throughout y (fun x =>
      cutSp (s.prob.raw w) 0 x = s.seed x ∧ (w (base x)).ψ = 0) := by
  intro x hx
  filter_upwards [r.sol (base y) hy _ (near_base hx), r.data y hy x hx] with _ hs e
  change ((w (base x)).raw 1 (s.prob.a (base x))).spatial = _ ∧ _
  have ht := hs.thread.toTimeFrame
  rw [Problem.cof, e] at ht
  rw [e, Sweep.raw_spatial]
  exact ⟨spatialOf_stateOf ht, rfl⟩

/-! ### Match on the rim -/

variable [StateAPI] [DecodeAPI] [Propagation]

lemma equal_rim (hp : p ∈ s.rim) :
    Throughout p (fun x => w x = readState s.outer x) := by
  have sub := r.rim_sub
  have hd : Drained .space (lor s.ref) s.rim :=
    drained_of_zero r.compact_rim (subset_univ _) (by rintro _ ⟨y,-,rfl⟩; rfl)
  intro x hx
  refine Propagation.unique_hy (.of_forall rfl) hd.toEmpty (r.plumb sub) (r.follows sub)
    ?_ ?_ ?_ x ⟨.of_forall trivial, _, hp, hx⟩
  · intro y hy
    obtain ⟨q,hq,ny⟩ := hy.near
    have eq := ny.ev ((r.cutoff.one.filter_mono (nhds_le_nhdsSet hq)).eventually_nhds)
    have o := r.outer.self_of_nhdsSet q hq
    have ty := (o.tracks y ny).cof.near.ev (isOpen_thread.eventually_mem (r.vert q (sub hq)))
    exact filter_all _ =>
      let sol := ¡(r.sol q (sub hq) y ny)
      ⟨sol, seam_sol sol.valid ((¡(o.tracks y ny).cd).of_le (by decide))
        ¡ty ¡eq ¡r.rate.pos ¡(o.high y ny)⟩
  · intro x hx
    obtain ⟨y,hy,nx⟩ := hx.slice
    obtain ⟨z,hz,e⟩ := hy
    have hp : y ∈ s.patch := (closed_base.injective e) ▸ hz
    have nx := nx.mono nhdsWithin_le_nhds
    exact filter_all _ => (¡(r.data _ (r.sub hp) _ nx)).trans
      (congrArg stateOf (¡(r.patch_match y hp x nx)).symm)
  · exact fun _ hx => hx.near.choose_spec.1.elim

lemma matched (hp : p ∈ s.rim) :
    Throughout p (fun x => Match (s.prob.raw w) s.outer x ∧
      ∀ κ, Exact s.outer κ x 0 → s.prob.raw w x = s.outer x) := by
  intro x hx
  have o := r.outer.self_of_nhdsSet p hp
  filter_upwards [r.equal_rim hp x hx, (o.tracks x hx).time
    (r.vert p (r.rim_sub hp)).toTimeFrame,
    hx.ev (r.cutoff.one.filter_mono (nhds_le_nhdsSet hp))] with _ e ht one
  have eq : s.prob.raw w x = (readState s.outer x).raw 1 (tag s.outer x) := by
    have a : s.prob.a x = tag s.outer x := recipe_a one
    rw [Problem.raw, e, a]
    rfl
  have recov := fun κ (ex : Exact s.outer κ x 0) => eq.trans (recover ht ex)
  refine ⟨⟨?_, ?_, recov 0⟩, recov⟩
  · change pull _ (s.prob.raw w x).cof = _
    rw [eq]
    exact congrArg (pull _) read_cof
  · exact congrArg (fun a => a.I.Ω) eq

lemma rim_exact (hp : p ∈ s.rim) :
    Throughout p (fun x => ∀ κ, ExactNear s.outer κ x → Exact (s.prob.raw w) κ x 0) :=
  fun _ hx => filter_all _ => fun κ ex =>
    ex.self_of_nhds.congr ((ex.and ¡((r.matched hp).germ _ hx)).mono fun _ h => h.2.2 κ h.1)

/-! ### Exact recovery on retained sets -/

omit [DecodeAPI] [Propagation] in
lemma away (y : V 3) (hy : y ∈ s.feet \ s.patch) :
    Throughout y (fun x => ExactSp (cutSp (s.prob.raw w) 0) s.κ x 0) :=
  fun _ hx => filter_all _ => (¡(r.exact_sp y hy _ hx)).congr
    ((¡((r.bottom y hy.1).germ _ hx)).mono fun _ e => e.1.symm)

lemma high (y : V 3) (hy : y ∈ s.feet) :
    Throughout y (fun x => s.β ≤ (cap (s.prob.raw w)).Ω (base x) →
      s.prob.Initial (w ∘ base) s.κ x) := by
  intro x hx
  have cut : Ev (s.β ≤ (cap (s.prob.raw w)).Ω (base x) →
      ExactSp (cutSp (s.prob.raw w) 0) s.κ x 0) := by
    by_cases py : y ∈ s.patch
    · have m : base y ∈ s.rim := ⟨y,py,rfl⟩
      have n := near_base hx
      filter_upwards [r.rim_exact m _ n, r.matched m _ n,
        (r.outer.self_of_nhdsSet _ m).high _ n,
        (r.tracks_two hy _ n).cd] with _ ex match' e cd h
      rw [match'.1.Ω] at h
      exact (ex _ (e h)).cut (cd.differentiableAt (by decide))
    · exact filter_all _ => fun _ => ¡(r.away y ⟨hy,py⟩ x hx)
  exact filter_all _ => fun h =>
    let e := (¡cut) h
    ⟨e.cons,e.normEq,(¡(r.bottom y hy x hx)).2⟩

lemma retains :
    ∃ O ∈ 𝓝ˢ s.K, Ev (Retains (s.prob.raw w) s.κ s.β O) := by
  obtain ⟨U,u,work⟩ := compact_room r.compact _ (fun p hp =>
    (r.sol p hp).and (r.tracks_two hp).cd)
  obtain ⟨B,b,bot⟩ := compact_room r.compact_feet _ r.high
  obtain ⟨O,op,inO,sub⟩ := mem_nhdsSet_iff_exists.mp
    (inter_mem u (base_margin (eventually_mem_set.mpr b)))
  refine ⟨O,op.mem_nhdsSet.mpr inO,?_⟩
  filter_upwards [r.rate.pos, work, bot] with _ hb wk ini
  intro L l hd high
  have near (p) (hp : p ∈ L) :
      ∀ᶠ q in 𝓝 p, q ∈ O ∧ s.prob.Sol .space w q ∧
        2*s.β ≤ (cap (s.prob.raw w)).Ω q := by
    have c := (cd_rawIΩ (wk p (sub (l hp)).1).2).continuousAt
    have gt := lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (by norm_num : (2:ℝ) < 4) hb) (high p hp)
    filter_upwards [op.mem_nhds (l hp), c.eventually (le_mem_nhds gt)] with q hq e
    exact ⟨hq,(wk q (sub hq).1).1,e⟩
  have full : ∀ p ∈ L, ∀ᶠ q in 𝓝[Drum.space.tube] p, s.prob.Full w s.κ q := by
    refine Propagation.full (b := w ∘ base) rfl one_ne_zero hd.toEmpty ?_ ?_
      (by simp)
    · intro p hp
      rw [Drum.tube_space, nhdsWithin_univ]
      exact (near p hp).mono fun _ h => ⟨h.2.1, source_high hb h.2.2⟩
    · intro x hx
      rw [Drum.base_space, nhdsWithin_univ]
      filter_upwards [(continuous_base.tendsto x).eventually (near _ hx)]
        with y ⟨hy,sol,hi⟩
      exact ⟨(sol.cd.of_le (by decide)).comp y (smooth_base.contDiffAt.of_le (by decide)),
        rfl, ini y ((sub hy).2 y rfl) ((le_mul_of_one_le_left hb.le (by norm_num)).trans hi)⟩
  simp only [Drum.tube_space, nhdsWithin_univ] at full
  exact fun p hp => (full p hp).mono fun _ h => h.1

end Run

/-! ## Approximate discharge -/

/-- Defects relevant on the initial surface. -/
def charges (u : Fields) (p : V 4) : ResSp × ℝ :=
  ((breach u p).spatial, (u p).I.dot (u p).I)

lemma track_charges {u : Hy Fields} {u₀ : Fields}
    (h : JetTracks 2 u u₀ p) : JetTracks 1 (charges u) (charges u₀) p := by
  let L := LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := Res.spatial
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have dot : ContDiff ℝ ∞ (fun a : Raw => a.I.dot a.I) := by
    simp_rw [← Tcr.pair_vec]
    exact contDiff_iff_contDiffAt.mpr fun _ =>
      Cartan.cd_pair (Tcr.cd_vec (cd_rawI contDiffAt_id)) (Tcr.cd_vec (cd_rawI contDiffAt_id))
  intro x hx
  exact ((track_breach (h x hx) (l := 1) (by decide)).map L.contDiff).prodMk
    (((h x hx).of_le (by decide)).map dot)

lemma charges_exact {u : Fields} {κ : ℝ} (h : Exact u κ p 0) :
    ‖charges u p‖ = |κ| := by
  have e : (breach u p).spatial = 0 := by rw [breach, h.eqn]; rfl
  rw [charges, e, h.normEq]
  simp

lemma charges_cut {u : Fields} {κ : ℝ} {x : V 3}
    (cd : ContDiffAt ℝ 2 u (base x))
    (h : ExactSp (cutSp u 0) κ x 0) :
    ‖charges u (base x)‖ = |κ| := by
  have e : (breach u (base x)).spatial = 0 :=
    (sliceCons_iff (cd.differentiableAt (by decide)) 0).mp h.cons
  have n : (u (base x)).I.dot (u (base x)).I = κ := h.normEq
  rw [charges, e, n]
  simp

lemma seed_le {P : Problem} {w : Wave} {x : V 3}
    (cd : ContDiffAt ℝ 2 w (base x)) (zero : ∀ᶠ y in 𝓝 x, (w (base y)).ψ = 0) :
    P.seed w 0 (base x) ≤
      ‖charges (P.raw w) (base x)‖ + ‖charges (P.raw w) (base x)‖ := by
  let f := fun p => (w p).ψ
  have d : DifferentiableAt ℝ f (tx 0 x) :=
    (differentiableAt_pi.mp (cd.differentiableAt (by decide)).snd) 0
  have e : (fun y => f (tx 0 y)) =ᶠ[𝓝 x] fun _ => 0 := zero
  have tail_zero : tail (parts (fun p => (w p).ψ) (base x)) = 0 := by
    funext i
    change pd i.succ f (tx 0 x) = 0
    rw [← pd_tx_right d, pd, e.fderiv_eq]
    simp
  rw [Problem.seed, sub_zero, tail_zero, norm_zero, add_zero, zero.self_of_nhds,
    norm_zero, add_zero]
  rw [charges, Prod.norm_mk, Real.norm_eq_abs]
  exact add_le_add (le_max_left ..) (le_max_right ..)

namespace Run

variable {w : Hy Wave} (r : s.Run w)
include r

variable [StateAPI] [DecodeAPI] [Propagation]

lemma charges_tiny {y : V 3} (hy : y ∈ s.feet) {x : Hy (V 3)} (hx : Near (𝓝 y) x) :
    Negligible (losses s.β) ‖charges (s.prob.raw w) (base x)‖ := by
  have nκ : Negligible (losses s.β) |s.κ| := r.tiny.of_limited Bound.rfl.abs
  have t := r.tracks_two hy
  have nx := near_base hx
  by_cases py : y ∈ s.patch
  · have m : base y ∈ s.rim := ⟨y,py,rfl⟩
    obtain ⟨z,d,e⟩ := (r.outer.self_of_nhdsSet _ m).dense _ nx
    have nz := dist_negligible_near nx d
    have lip := (track_charges t).lip le_rfl nx nz
    refine ((d.of_limited lip).add nκ).of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [e, r.rim_exact m _ nz] with _ dual exact'
    rw [← dist_zero_right]
    refine (dist_triangle _ (charges (s.prob.raw w) z) _).trans (add_le_add_right ?_ _)
    rw [dist_zero_right]
    rcases dual with h|h
    · exact (charges_exact (exact' _ h)).le
    · rw [charges_exact (exact' _ h)]
      simp
  · exact nκ.of_ev_eq (filter_all _ =>
      charges_cut ¡(t _ nx).cd ¡(r.away y ⟨hy,py⟩ x hx))

lemma seed_bound (x : Hy (V 3)) (hx : Drum.space.Halo s.K (tx 0 x)) :
    s.prob.seed w 0 (tx 0 x) ≲ s.β^16 := by
  obtain ⟨y,hy,nx⟩ := hx.slice
  have nx := nx.mono nhdsWithin_le_nhds
  have n := r.charges_tiny hy nx
  refine (r.rate.pow_small ?_ 16).bound
  refine (n.add n).of_le ?_ ?_
  · filter_upwards with _
    unfold Problem.seed
    positivity
  exact filter_all _ => seed_le (¡(r.sol _ hy _ (near_base nx))).cd
    ((¡((r.bottom _ hy).germ _ nx)).mono fun _ h => h.2)

omit [Propagation] in
lemma source_bound (x : Hy (V 4)) (hx : Drum.space.Halo s.K x) :
    JetAt .base 1 (s.β^16) (s.prob.source w) x := by
  obtain ⟨p,hp,nx⟩ := hx.near
  have sc := (r.tracks_two hp x nx).Ω
  have f := r.force (r.station.self_of_nhdsSet _ hp) nx sc.near
  exact (((JetClose.id nx).prodMk sc).jetAt 1 (by decide) _).comp_left
    ((f.base (r.rate.pow_bound 16)) 1) (.const _)

lemma flaw_bound (x : Hy (V 4)) (hx : Drum.space.Halo s.K x) :
    flaw (s.prob.raw w) x ≲ s.β := by
  have defect : s.prob.defect w 0 x ≲ s.β := by
    refine Propagation.approx (.of_forall rfl) (.of_forall rfl) .zero r.rate.tiny r.rate.pos
      r.drained (r.plumb le_rfl) (r.follows le_rfl) ?_ r.source_bound r.seed_bound x hx
    intro z hz
    obtain ⟨p,hp,nz⟩ := hz.near
    exact ⟨r.sol p hp z nz,
      (r.a (r.station.self_of_nhdsSet p hp) z nz).jetAt 2 (r.two.trans (le_cost _)) _,
      (r.close.self_of_nhdsSet p hp z nz).jetAt 2 r.two _,
      ⟨_, r.vert p hp, (r.tracks_two hp z nz).cof.near⟩⟩
  refine .trans (.of_le (.of_forall (add_nonneg (norm_nonneg _) (abs_nonneg _))) ?_) defect
  filter_upwards with _
  rw [Problem.defect, sub_zero]
  exact le_add_of_nonneg_right (norm_nonneg _)

lemma solution : s.Solution (s.prob.raw w) where
  tracks := r.tracks
  flaw _ hp x hx := r.flaw_bound x ⟨.of_forall trivial, _, hp, hx⟩
  seed y hy x hx := (r.bottom y hy x hx).mono fun e => e.1
  outer _ hp x hx := (r.matched hp x hx).mono fun e => e.1
  retains := r.retains

end Run
end Setup

public theorem threadedAPI [Stability] [Propagation] [StateAPI] [DecodeAPI] :
    ThreadedAPI where
  solve h t := by
    obtain ⟨_,run⟩ := Setup.Ready.run ⟨h,t⟩
    exact ⟨_,run.solution⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Evolve.threadedAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve
