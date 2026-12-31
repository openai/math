module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.RigMRankDotJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact

/-!
# From a local scattering to jet variation on a full ray segment

For a flight between two slices, the Hamiltonian of a dotted effect
is taut applied to the variation at the **outgoing** phase. The beat
observable uses fixed baselines and a short tested arc. Its dotted jet
prescribes the Hamiltonian jet for the arc. By inserting the arc, with
unchanged geometry before and after it, one obtains a prescription also
for the whole flight:

* `insertion` — the Hamiltonian jet is just pulled back by ray transport.

This is the basic propagation rule used to test output readings, cf.
Md3–5.

Times on the ray can run either way throughout. Dots typically
differentiate through spaces of metrics.

Finally, because the flight preserves taut, its variation is a
Hamiltonian field along it (through the appropriate jet order).
In particular, for a negative half-square positional power as
Hamiltonian at test time t, there is zero variation of the output
at the baseline ray. But for the flight differential J one gets
a rank-one effect

    variation of J : x ↦ ω(u,x) • J u

where ω is the differential of taut and u is the pullback of the
vertical vector at t (`Strike.toShear`). The same formula works for
the derivative of the projectivized flight (`Dot.Shear.projective`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe

set_option autoImplicit false

noncomputable section

open Bichar Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastFinite

/-- Observe scattering from time `a` to time `b`, referenced to a baseline
`g₀`; the inputs are parametrized at time `t`. -/
def beat (g₀ g : Met) (a t b : ℝ) (e : Phase) : ℝ :=
  let u := ray g₀ t e a
  taut (ray g₀ t e b) (ray g a u b - ray g₀ t e b)

variable {M X : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {m : M} {x : X} {G : M → Met} {D : Dot m} {S : Submodule ℝ M} {n : ℕ}
  {s a t b q : ℝ} {e : Phase}

/-! ## Regularity helpers -/

/-- Adequate regularity for dotted flight effects through order n. -/
def Plots (n : ℕ) (G : M → Met) (m : M) : Prop :=
  ∀ z, Regular (G m) z → FamilyAt (n + 3 : ℕ) G (m, z)

namespace Plots

variable (h : Plots n G m) {k : ℕ∞ω}
include h

lemma get {z} (hz : Regular (G m) z) (le : k ≤ (n + 3 : ℕ)) : FamilyAt k G (m, z) :=
  ⟨(h z hz).cd.of_le le, (h z hz).sliced_near⟩

lemma of_le {i : ℕ} (hi : i ≤ n) : Plots i G m :=
  fun _ hz => h.get hz (by exact_mod_cast Nat.add_le_add_right hi 3)

lemma along (l : Lives (G m) s e t) (hk : k ≤ (n + 3 : ℕ)) :
    Along (G m) s e t (fun z => FamilyAt k G (m, z)) :=
  fun _ hu => h.get (l.sub hu).finish.1 hk

variable [CompleteSpace M]

lemma ev (l : Lives (G m) s e t) :
    ∀ᶠ y : M × ℝ × Phase × ℝ in 𝓝 (m, s, e, t),
      Lives (G y.1) y.2.1 y.2.2.1 y.2.2.2 :=
  l.eventually_param (h.along l (by exact_mod_cast show 2 ≤ n + 3 by omega))

lemma joint (l : Lives (G m) s e t) :
    Joint (n + 2) (fun z => inputs (ray (G z))) m (s, e, t) :=
  l.cd_param (by exact_mod_cast show 1 ≤ n + 2 by omega) (by simp)
    (h.along l (by rw [Nat.cast_add (n + 2) 1, Nat.cast_one]))

lemma compose {ini : X → Phase} {stop : X → ℝ}
    (l : Lives (G m) s (ini x) (stop x))
    (hi : ContDiffAt ℝ (n + 2 : ℕ) ini x)
    (ht : ContDiffAt ℝ (n + 2 : ℕ) stop x) :
    Joint (n + 2) (fun z y => ray (G z) s (ini y) (stop y)) m x :=
  (h.joint l).jointComp (Joint.fixed (contDiffAt_const.prodMk (hi.prodMk ht)))

end Plots

/-! ## Where a test does not change the metric -/

/-- Open set of points around which the metric doesn't change along the line. -/
def fixedSet (G : M → Met) (m w : M) : Set (V 4) :=
  interior {z | ∀ u : ℝ, G (m + u • w) z = G m z}

lemma fixed_germ {w : M} (u : ℝ) (z : V 4) (hz : z ∈ fixedSet G m w) :
    G (m + u • w) =ᶠ[𝓝 z] G m :=
  Eventually.mono
    (mem_interior_iff_mem_nhds.mp hz : ∀ᶠ y in 𝓝 z, ∀ v : ℝ, G (m + v • w) y = G m y)
    (fun _ hy => hy u)

/-- Points around which the test variations do not change the metric.
There is no requirement that the neighborhood of agreement be independent
of the variation. -/
def fixed (G : M → Met) (m : M) (S : Submodule ℝ M) : Set (V 4) :=
  {z | ∀ w ∈ S, z ∈ fixedSet G m w}

lemma fixed_sub {w : M} (hw : w ∈ S) : fixed G m S ⊆ fixedSet G m w :=
  fun _ hz => hz w hw

lemma fixed_ray (f : Through (G m) (fixed G m S) s e t)
    {w} (hw : w ∈ S) (u : ℝ) :
    ray (G (m + u • w)) s e t = ray (G m) s e t :=
  ((f.mono (fixed_sub hw)).congr (fixed_germ u)).2

/-! ## Carrying Hamiltonian jets -/

section

variable [FiniteDimensional ℝ X] {F : M → X → Phase} {H : X → ℝ}

/-- The dotted jet gives Hamiltonian H. -/
def Dot.Signal (D : Dot m) (n : ℕ) (F : M → X → Phase) (H : X → ℝ) (x : X) : Prop :=
  ∃ V, D.Jet n F V x ∧ EqJet n (fun y => taut (F m y) (V y)) H x

namespace Dot.Signal

lemma of_beat {A : X → Phase} (hf : Joint (n + 2) F m x)
    (ha : F m =ᶠ[𝓝 x] A)
    (h : D.Jet n (fun z y => taut (A y) (F z y - A y)) H x) :
    D.Signal n F H x := by
  obtain ⟨V, hv⟩ := D.exists_jet hf
  refine ⟨V, hv, ?_⟩
  have hs := Jet.fixed (D := D) hf.baseline
  have hp := hs.bil tautB (hv.sub hs)
  simp only [map_zero, zero_apply, sub_zero, add_zero] at hp
  refine hp.unique (h.congr_left ?_)
  filter_upwards [continuous_snd.continuousAt.eventually ha] with p hpa
  rw [hpa]
  rfl

lemma congr_line {F' : M → X → Phase} (h : D.Signal n F H x) (hS : D.In S)
    (hf : Joint (n + 2) F' m x)
    (ha : ∀ w ∈ S, ∀ᶠ u : ℝ in 𝓝 0, F' (m + u • w) =ᶠ[𝓝 x] F (m + u • w)) :
    D.Signal n F' H x := by
  obtain ⟨V, hv, he⟩ := h
  refine ⟨V, hv.congr_line hS hf ha, he.congr_left ?_⟩
  have hg : F' m =ᶠ[𝓝 x] F m := by
    simpa using (ha 0 S.zero_mem).self_of_nhds
  filter_upwards [hg] with y hy
  rw [hy]

lemma post [CompleteSpace M] {stop : X → ℝ}
    (h : D.Signal n F H x) (hg : Plots n G m)
    (ht : ContDiffAt ℝ (n + 2 : ℕ) stop x) (l : Lives (G m) b (F m x) (stop x)) :
    D.Signal n (fun z y => ray (G m) b (F z y) (stop y)) H x := by
  obtain ⟨V, hv, he⟩ := h
  have hb : ContDiffAt ℝ (n + 2 : ℕ) (fun _ => b) x := contDiffAt_const
  have hi := (Jet.fixed hb).prodMk (hv.prodMk (Jet.fixed ht))
  refine ⟨_, hi.post (hg.joint l).baseline, he.congr_left ?_⟩
  filter_upwards [hi.left.baseline.continuousAt.eventually l.eventually] with y ly
  rw [ly.fderiv_ray, zero_smul, sub_zero, zero_smul, add_zero, ly.taut_ray]

end Dot.Signal
end

/-! ## Insertion -/

/-- For an entire flight from s to q through the tested arc:
time t and endpoint b are reached, and before the arc (up to a) and
after it (from b), the trajectory is in the fixed set. -/
structure Across (G : M → Met) (m : M) (S : Submodule ℝ M)
    (s : ℝ) (e : Phase) (q a t b : ℝ) : Prop where
  pre : Through (G m) (fixed G m S) s e a
  mid : Lives (G m) s e t
  far : Lives (G m) s e b
  post : Through (G m) (fixed G m S) b (ray (G m) s e b) q

namespace Across

variable (h : Across G m S s e q a t b)
include h

lemma full : Lives (G m) s e q := h.far.trans h.post.lives

lemma arc : Lives (G m) a (ray (G m) s e a) b := h.pre.lives.changeStart h.far

lemma arc_end : ray (G m) a (ray (G m) s e a) b = ray (G m) s e b :=
  h.pre.lives.comp h.far

end Across

lemma curry_nhds {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {x : A} {y : B} {p : A → B → Prop}
    (h : ∀ᶠ z : A × B in 𝓝 (x, y), p z.1 z.2) : ∀ᶠ a in 𝓝 x, ∀ᶠ b in 𝓝 y, p a b := by
  rw [nhds_prod_eq] at h
  exact h.curry

lemma tendsto_line (m w : M) :
    Tendsto (fun u : ℝ => m + u • w) (𝓝 0) (𝓝 m) := by
  simpa using (tendsto_const_nhds (x := m)).add
    ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) _).smul (tendsto_const_nhds (x := w)))

section
variable [CompleteSpace M]

/-- Insertion: a dotted Hamiltonian jet tested on a short arc
propagates to the entire flight by pullback to the test time t.
We allow the flights parametrized by X and even the end time variable. -/
theorem insertion [FiniteDimensional ℝ X] {ini : X → Phase} {stop : X → ℝ}
    (hg : Plots n G m) (hS : D.In S)
    (hi : ContDiffAt ℝ (n + 2 : ℕ) ini x) (ht : ContDiffAt ℝ (n + 2 : ℕ) stop x)
    (h : Across G m S s (ini x) (stop x) a t b)
    {P : Phase → ℝ}
    (hb : D.Jet n (fun z => beat (G m) (G z) a t b) P (ray (G m) s (ini x) t)) :
    D.Signal n (fun z y => ray (G z) s (ini y) (stop y))
      (fun y => P (ray (G m) s (ini y) t)) x := by
  let F z y := ray (G z) s (ini y) b
  have hf : Joint (n + 2) F m x := hg.compose h.far hi contDiffAt_const
  let ref y := ray (G m) s (ini y) t
  have hr : ContDiffAt ℝ (n + 2 : ℕ) ref x :=
    (hg.compose h.mid hi contDiffAt_const).baseline

  have hfst := continuous_fst.tendsto ((0 : ℝ), x)
  have hsnd := continuous_snd.tendsto ((0 : ℝ), x)
  have hv (w) : ∀ᶠ u : ℝ in 𝓝 0, ∀ᶠ y in 𝓝 x, Lives (G (m + u • w)) s (ini y) b := by
    apply curry_nhds
    have ht' : Tendsto (fun z : ℝ × X => (m + z.1 • w, s, ini z.2, b))
        (𝓝 (0, x)) (𝓝 (m, s, ini x, b)) :=
      ((tendsto_line m w).comp hfst).prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        ((hi.continuousAt.tendsto.comp hsnd).prodMk_nhds tendsto_const_nhds))
    exact ht'.eventually (hg.ev h.far)

  -- First the flight up to b.
  have hsignal : D.Signal n F (fun y => P (ref y)) x := by
    refine Dot.Signal.of_beat hf (.refl ..) ((hb.pre (f := ref) (x := x) hr).congr_line hS ?_ ?_)
    · exact ((tautB.contDiff.contDiffAt.comp _ (Joint.fixed hf.baseline)).clm_apply
        (hf.sub (Joint.fixed hf.baseline)))
    intro w hw
    have hpre : ∀ᶠ y in 𝓝 x, Through (G m) (fixedSet G m w) s (ini y) a :=
      (tendsto_const_nhds.prodMk_nhds (hi.continuousAt.prodMk_nhds tendsto_const_nhds)).eventually
        ((h.pre.mono (fixed_sub hw)).eventually isOpen_interior)
    filter_upwards [hv w] with u hu
    filter_upwards [hu, hpre, hi.continuousAt.eventually h.mid.eventually_phase,
      hi.continuousAt.eventually h.far.eventually_phase] with y lv lp lt lb
    obtain ⟨lv', he⟩ := lp.congr (fixed_germ u)
    dsimp only [F, beat, ref]
    rw [lt.comp lb, lt.comp lp.lives, ← he, lv'.lives.comp lv]

  refine (hsignal.post hg ht h.post.lives).congr_line hS (hg.compose h.full hi ht) ?_
  intro w hw
  have hp : ∀ᶠ u : ℝ in 𝓝 0, ∀ᶠ y in 𝓝 x,
      Through (G m) (fixedSet G m w) b (F (m + u • w) y) (stop y) := by
    apply curry_nhds
    have ht' : Tendsto (fun z : ℝ × X => (b, F (m + z.1 • w) z.2, stop z.2))
        (𝓝 (0, x)) (𝓝 (b, F m x, stop x)) :=
      tendsto_const_nhds.prodMk_nhds
        ((hf.continuousAt.tendsto.comp
          (((tendsto_line m w).comp hfst).prodMk_nhds hsnd)).prodMk_nhds
          (ht.continuousAt.tendsto.comp hsnd))
    exact ht'.eventually ((h.post.mono (fixed_sub hw)).eventually isOpen_interior)
  filter_upwards [hv w, hp] with u hu hp'
  filter_upwards [hu, hp'] with y l p
  obtain ⟨p', he⟩ := p.congr (fixed_germ u)
  rw [← he]
  exact (l.comp (l.trans p'.lives)).symm

end

/-! ## Hamiltonian field -/

lemma fderiv_bil (B : Phase →L[ℝ] Phase →L[ℝ] ℝ)
    {f g : Phase → Phase} (hf : DifferentiableAt ℝ f e) (hg : DifferentiableAt ℝ g e)
    (v : Phase) :
    fderiv ℝ (fun y => B (f y) (g y)) e v =
      B (f e) (fderiv ℝ g e v) + B (fderiv ℝ f e v) (g e) := by
  exact DFunLike.congr_fun
    ((B.hasFDerivAt.comp e hf.hasFDerivAt).clm_apply hg.hasFDerivAt).fderiv v

/-- The pullback condition `Fᵐ*α = α`, differentiated by dot, gives
Hamilton's equation for a representative `v` of dotted `F`, through
the appropriate jet order. -/
lemma Dot.Jet.hamilton {F : M → Phase → Phase} {H : Phase → ℝ} {v : Phase → Phase}
    (h : D.Jet (n + 1) F v e)
    (hs : ∀ᶠ z : M × Phase in 𝓝 (m, e), ∀ w,
      taut (F z.1 z.2) (fderiv ℝ (F z.1) z.2 w) = taut z.2 w)
    (he : EqJet (n + 1) (fun y => taut (F m y) (v y)) H e) (w) :
    EqJet n (fun y => fderiv ℝ H y w)
      (fun y => dtaut (fderiv ℝ (F m) y w) (v y)) e := by
  -- Differentiated preservation.
  have hw : D.Jet n (fun z y => fderiv ℝ (F z) y w) (fun y => fderiv ℝ v y w) e :=
    h.fderiv.clm (ContinuousLinearMap.apply ℝ _ w)
  have h₁ : EqJet n
      (fun y => taut (F m y) (fderiv ℝ v y w) + taut (v y) (fderiv ℝ (F m) y w))
      (fun _ => 0) e := by
    refine ((h.of_le (Nat.le_succ n)).bil tautB hw).unique ?_
    apply (Dot.Jet.fixed (tautB.flip w).contDiff.contDiffAt).congr_left
    exact hs.mono fun _ hz => hz w
  have h₂ := he.symm.fderiv.clm_apply (EqJet.const w)
  refine ((h₂.sub h₁.symm).congr_left (by simp)).congr_right ?_
  filter_upwards [(h.left.trim (Nat.le_add_right _ 2)).baseline.eventually (by simp),
    h.right.eventually (by simp)] with y hf hv
  simp only [dtaut, taut_eq]
  rw [fderiv_bil tautB (hf.differentiableAt (by simp)) (hv.differentiableAt (by simp)),
      add_sub_add_left_eq_sub]

lemma dtaut_ext {v w : Phase} (h : ∀ x, dtaut x v = dtaut x w) : v = w := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [dtaut, taut] using h (0, Pi.single i 1)
  · simpa [dtaut, taut] using h (Pi.single i 1, 0)

lemma dtaut_ray_ext {g : Met} {v w : Phase} (l : Lives g s e t)
    (h : ∀ x, dtaut (phaseD (ray g) s e t x) v = dtaut (phaseD (ray g) s e t x) w) :
    v = w := by
  apply dtaut_ext
  intro x
  let y := phaseD (ray g) t (ray g s e t) s x
  have he := l.rev.comp_phaseD (lives_refl l.finish)
  rw [l.back, phaseD_self] at he
  have : phaseD (ray g) s e t y = x := DFunLike.congr_fun he x
  simpa only [this] using h y

/-! ## Two low-order propagation rules

For fixed-time flights we spell out effects corresponding to linear
or quadratic beat jets. -/

section
variable [CompleteSpace M]

private lemma preserves (hg : Plots n G m) (l : Lives (G m) s e q) :
    ∀ᶠ z : M × Phase in 𝓝 (m, e), ∀ w, taut (ray (G z.1) s z.2 q)
      (fderiv ℝ (fun y => ray (G z.1) s y q) z.2 w) = taut z.2 w := by
  have hm : Tendsto (fun z : M × Phase => (z.1, s, z.2, q)) (𝓝 (m, e)) (𝓝 (m, s, e, q)) :=
    continuousAt_fst.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (continuousAt_snd.prodMk_nhds tendsto_const_nhds))
  filter_upwards [hm.eventually (hg.ev l)] with z lz
  exact lz.taut_ray

/-- Hypotheses on the test effect for a flight. -/
structure Strike (G : M → Met) (m : M) (D : Dot m) (S : Submodule ℝ M)
    (s : ℝ) (e : Phase) (q a t b : ℝ) (n : ℕ) (P : Phase → ℝ) : Prop where
  plots : Plots n G m
  support : D.In S
  across : Across G m S s e q a t b
  beat : D.Jet n (fun z => Probe.beat (G m) (G z) a t b) P (ray (G m) s e t)

namespace Strike

variable {P : Phase → ℝ}

omit [CompleteSpace M] in
lemma of_le (h : Strike G m D S s e q a t b n P) {k} (hk : k ≤ n) :
    Strike G m D S s e q a t b k P :=
  ⟨h.plots.of_le hk, h.support, h.across, h.beat.of_le hk⟩

lemma signal (h : Strike G m D S s e q a t b n P) :
    D.Signal n (fun z y => ray (G z) s y q) (fun y => P (ray (G m) s y t)) e :=
  insertion h.plots h.support contDiffAt_id contDiffAt_const h.across h.beat

lemma value (h : Strike G m D S s e q a t b n P) :
    ∃ v, D.Has (fun z => ray (G z) s e q) v ∧
      taut (ray (G m) s e q) v = P (ray (G m) s e t) := by
  obtain ⟨_, hv, he⟩ := h.signal
  exact ⟨_, hv.value, he.value⟩

lemma linear (h : Strike G m D S s e q a t b 1 P)
    {u : Phase} (hp : ∀ w, fderiv ℝ P (ray (G m) s e t) w =
      dtaut w (phaseD (ray (G m)) s e t u)) :
    D.Has (fun z => ray (G z) s e q) (phaseD (ray (G m)) s e q u) := by
  obtain ⟨v, hv, he⟩ := h.signal
  have ht : DifferentiableAt ℝ (fun y => ray (G m) s y t) e :=
    (h.plots.compose h.across.mid contDiffAt_id contDiffAt_const).baseline.differentiableAt
      (by decide)
  have hd : DifferentiableAt ℝ P (ray (G m) s e t) :=
    h.beat.right.differentiableAt (by decide)
  have eq : v e = phaseD (ray (G m)) s e q u := by
    apply dtaut_ray_ext h.across.full
    intro w
    refine (hv.hamilton (preserves h.plots h.across.full) he w).value.symm.trans ?_
    rw [fderiv_fun_comp e hd ht, ContinuousLinearMap.comp_apply, hp]
    exact (h.across.mid.symplectic w u).trans (h.across.full.symplectic w u).symm
  exact eq ▸ hv.value

lemma still (h : Strike G m D S s e q a t b 1 P)
    (hp : fderiv ℝ P (ray (G m) s e t) = 0) :
    D.Has (fun z => ray (G z) s e q) 0 := by
  simpa only [map_zero] using h.linear (u := 0) fun w => by simp [hp, dtaut_eq]

lemma radial_response (h : Strike G m D S s e q a t b 1 P)
    (hp : ∀ w, fderiv ℝ P (ray (G m) s e t) w = -taut (ray (G m) s e t) w) :
    D.Has (fun z => ray (G z) s e q) (radial (ray (G m) s e q)) := by
  rw [← h.across.full.phaseD_radial]
  apply h.linear
  intro w
  rw [hp, h.across.mid.phaseD_radial]
  simp [dtaut, taut, radial]

private lemma hess {f : Phase → Phase} (hf : ContDiffAt ℝ 2 f e)
    (hp : ContDiffAt ℝ 2 P (f e)) (hz : fderiv ℝ P (f e) = 0)
    (w x : Phase) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => P (f z)) y w) e x =
      fderiv ℝ (fderiv ℝ P) (f e) (fderiv ℝ f e x) (fderiv ℝ f e w) := by
  have he : (fun y => fderiv ℝ (fun z => P (f z)) y w)
      =ᶠ[𝓝 e] (fun y => fderiv ℝ P (f y) (fderiv ℝ f y w)) := by
    filter_upwards [hf.eventually (by decide), hf.continuousAt.eventually (hp.eventually (by decide))]
      with y hy hz'
    rw [fderiv_fun_comp y (hz'.differentiableAt (by decide)) (hy.differentiableAt (by decide))]
    rfl
  have dh := (hp.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have df := hf.differentiableAt (by decide)
  have dw : DifferentiableAt ℝ (fun y => fderiv ℝ f y w) e :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [he.fderiv_eq]
  refine (DFunLike.congr_fun (((dh.hasFDerivAt.comp e df.hasFDerivAt).clm_apply
    dw.hasFDerivAt).fderiv) x).trans ?_
  simp [hz]

lemma shear (h : Strike G m D S s e q a t b 2 P)
    (hz : fderiv ℝ P (ray (G m) s e t) = 0)
    {u : Phase} (hp : ∀ x w, fderiv ℝ (fderiv ℝ P) (ray (G m) s e t) x w =
      -(dtaut (phaseD (ray (G m)) s e t u) x * dtaut (phaseD (ray (G m)) s e t u) w))
    (x : Phase) :
    D.Has (fun z => phaseD (ray (G z)) s e q x) (dtaut u x • phaseD (ray (G m)) s e q u) := by
  obtain ⟨v, hv, he⟩ := h.signal
  have hv0 : v e = 0 := hv.value.unique ((h.of_le (show 1 ≤ 2 by decide)).still hz)
  have ht : ContDiffAt ℝ 2 (fun y => ray (G m) s y t) e :=
    (h.plots.compose h.across.mid contDiffAt_id contDiffAt_const).baseline.of_le (by decide)
  have hx : D.Has (fun z => phaseD (ray (G z)) s e q x) (fderiv ℝ v e x) :=
    hv.fderiv.value.clm (ContinuousLinearMap.apply ℝ _ x)
  have eq : fderiv ℝ v e x = dtaut u x • phaseD (ray (G m)) s e q u := by
    apply dtaut_ray_ext h.across.full
    intro w
    have h₁ := hv.hamilton (preserves h.plots h.across.full) he w
    have h₂ := DFunLike.congr_fun (h₁.fderiv_eq (by decide)) x
    have dw : DifferentiableAt ℝ (fun y => phaseD (ray (G m)) s y q w) e :=
      (hv.fderiv.left.baseline.differentiableAt (by decide)).clm_apply (differentiableAt_const _)
    rw [hess ht h.beat.right hz, hp] at h₂
    rw [dtaut_eq, dtaut_eq, map_smul]
    change -(dtaut _ (phaseD (ray (G m)) s e t x) * dtaut _ (phaseD (ray (G m)) s e t w)) =
      fderiv ℝ (fun y => dtautB (phaseD (ray (G m)) s y q w) (v y)) e x at h₂
    rw [h.across.mid.symplectic, h.across.mid.symplectic,
      fderiv_bil dtautB dw (hv.right.differentiableAt (by decide)), hv0, map_zero, add_zero] at h₂
    rw [← h₂, ← dtaut_eq, h.across.full.symplectic, dtaut_skew w u, smul_eq_mul, mul_neg]
  exact eq ▸ hx

end Strike
end

/-! ## Pure-power probes -/

/-- A pure positional power centered at the event. -/
def powerBeat (n : ℕ) (c : ℝ) (r : V 3) (e y : Phase) : ℝ :=
  c * (r ⬝ᵥ (y.1 - e.1)) ^ n

private def lateral (r : V 3) : Phase →L[ℝ] ℝ := dtautB (0, r)

private lemma lateral_eq (r : V 3) (y : Phase) : lateral r y = r ⬝ᵥ y.1 := by
  rw [lateral, ← dtaut_eq]
  simp [dtaut, taut]

private lemma lateral_deriv (r : V 3) (e y) :
    HasFDerivAt (fun y => lateral r (y - e)) (lateral r) y := by
  simp only [map_sub]
  exact (lateral r).hasFDerivAt.sub_const _

private lemma powerBeat_fderiv {c : ℝ} {r : V 3} :
    fderiv ℝ (powerBeat n c r e) =
      fun y => (c * (n * lateral r (y - e) ^ (n - 1))) • lateral r := by
  funext y
  apply ContinuousLinearMap.ext
  intro w
  have hy := lateral_deriv r e y
  have he : powerBeat n c r e = fun y => c * lateral r (y - e) ^ n := by
    simp only [lateral_eq]; rfl
  rw [he, ((hy.pow n).const_mul c).fderiv]
  simp [mul_assoc]

lemma powerBeat_linear (w : Phase) :
    fderiv ℝ (powerBeat 1 (-1) e.2 e) e w = -taut e w := by
  rw [powerBeat_fderiv]
  simp [lateral_eq, taut]

lemma powerBeat_quiet {c : ℝ} {r : V 3} (h : c = 0 ∨ 2 ≤ n) :
    fderiv ℝ (powerBeat n c r e) e = 0 := by
  rw [powerBeat_fderiv]
  rcases h with rfl|h
  · simp
  · simp [zero_pow (show n - 1 ≠ 0 by omega)]

lemma powerBeat_quadratic (r : V 3) (x w : Phase) :
    fderiv ℝ (fderiv ℝ (powerBeat 2 (-(1 / 2)) r e)) e x w =
      -(dtaut (0, r) x * dtaut (0, r) w) := by
  rw [powerBeat_fderiv]
  simp only [show 2 - 1 = (1 : ℕ) by decide, pow_one]
  rw [((((lateral_deriv r e e).const_mul _).const_mul _).smul_const _).fderiv]
  rw [dtaut_eq, dtaut_eq]
  simp [lateral]

/-! ## Shears

A stationary effect with a rank-at-most-one Jacobi-map variation
(the zero effect is included). -/

structure Dot.Shear (D : Dot m) (G : M → Met) (s : ℝ) (e : Phase) (q : ℝ) (u : Phase) : Prop where
  contact : taut e u = 0
  value : D.Has (fun z => ray (G z) s e q) 0
  jac (x : Phase) :
    D.Has (fun z => phaseD (ray (G z)) s e q x) (dtaut u x • phaseD (ray (G m)) s e q u)

variable [CompleteSpace M]

lemma Strike.toShear {r : V 3}
    (h : Strike G m D S s e q a t b 2 (powerBeat 2 (-(1 / 2)) r (ray (G m) s e t)))
    {u} (hu : phaseD (ray (G m)) s e t u = (0, r)) :
    D.Shear G s e q u where
  contact := by rw [← h.across.mid.taut_ray, hu]; simp [taut]
  value := (h.of_le (by decide : 1 ≤ 2)).still (powerBeat_quiet (.inr le_rfl))
  jac := h.shear (powerBeat_quiet (.inr le_rfl)) fun x w => by rw [hu, powerBeat_quadratic]

lemma fixed_shear (hg : Plots 1 G m) (hS : D.In S) (f : Through (G m) (fixed G m S) s e q) :
    D.Shear G s e q 0 := by
  have hj := hg.compose f.lives contDiffAt_id contDiffAt_const
  have hv : D.Jet 1 (fun z y => ray (G z) s y q) (fun _ => 0) e := by
    apply (Dot.Jet.fixed hj.baseline).congr_line hS hj
    intro w hw
    have hc : Tendsto (fun y => (s, y, q)) (𝓝 e) (𝓝 (s, e, q)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    exact Eventually.of_forall fun u =>
      (hc.eventually ((f.mono (fixed_sub hw)).eventually isOpen_interior)).mono
        (fun _ h => (h.congr (fixed_germ u)).2)
  refine ⟨by simp [taut_eq], hv.value, fun x => ?_⟩
  rw [map_zero, smul_zero]
  have h := hv.fderiv.value
  rw [fderiv_fun_const] at h
  exact h.clm (ContinuousLinearMap.apply ℝ _ x)

/-- Effect on the projective differential. -/
lemma Dot.Shear.projective {u : Phase} (h : D.Shear G s e q u)
    (hg : Plots 0 G m) (l : Lives (G m) s e q) (x : Phase) :
    D.Has (fun z => phaseD (pRay (G z)) s e q x)
      (dtaut u x • phaseD (pRay (G m)) s e q u) := by
  have hd := (h.value.post ((cd_normed (n := 3) l.finish.2).fderiv_right le_rfl)).clm_apply (h.jac x)
  rw [map_zero, zero_apply, add_zero, map_smul] at hd
  rw [l.p_phaseD_eq]
  refine hd.congr ?_
  have hm := tendsto_id.prodMk_nhds (tendsto_const_nhds (x := (s, e, q)) (f := 𝓝 m))
  filter_upwards [hm.eventually (hg.ev l)] with z hz
  exact DFunLike.congr_fun hz.p_phaseD_eq x

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe
