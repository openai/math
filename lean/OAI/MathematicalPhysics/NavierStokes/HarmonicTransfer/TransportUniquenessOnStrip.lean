module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MotionInProfileCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Duct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
public import OAI.Analysis.AsymptoticField.Integral
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Back
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Ultrametric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Transport uniqueness on a strip

A maximum principle for the profile fields. Any site can be joined to an
initial one by a material path, i.e. a near-internal curve along which the
operator `IncompressibleFlow.VolumePreserving.Motion.D` acts as genuine differentiation. No uniqueness of
trajectories is needed for this primitive argument; hence we don't have
to assume quantitative stability of the characteristic flow.

Indeed, for a motion with real velocity and the vertical coordinate
frozen in the collar (`Cruise`), the three spatial velocity components
give an ODE on a duct; the other coordinates are parameters. Thus
a material path (`Route`) exists to any specified slab time. Apply
the mean value theorem to get quantitative propagation (`Route.bound`)
or simply uniqueness from initial values (`Cruise.eq_zero`).

For an axial velocity of unit size (`Forward`) get also a weighted
estimate (`Route.toll`) for logarithmic-scale integration.
`Route.drag` gives a one-sided estimate allowing for damping.
-/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped FastPack

variable [Scale]

/-! ## Weighted estimate -/

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
  {a b : 𝓡} {f : 𝓡 → E} {R : ℝ}

/-- Integrate errors of size like reciprocal distance to the interaction.
No log loss is needed (in valuation). -/
theorem intervalIntegral_zSpan
    (z : 𝓡 → 𝓡)
    (hz : NearlyInternalOn z (uIcc a b))
    (hd : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, ‖s - t‖ ≤ ‖z s - z t‖)
    (hlen : ‖b - a‖ ≤ ‖emissionTimescale‖)
    (hf : NearlyInternalOn f (uIcc a b))
    (hb : ∀ s ∈ uIcc a b, ‖f s‖ ≤ R / zSpan (z s)) :
    ‖intervalIntegral a b f‖ ≤ R := by
  -- Reduce to distances from a single center of closest approach
  obtain ⟨p, hp, hm⟩ := kSet_uIcc.exists_min_norm ⟨_, left_mem_uIcc⟩ hz
  apply norm_intervalIntegral_le_of_center hf p
  intro s hs
  have : ‖s - p‖ ≤ zSpan (z s) :=
    le_min ((col_span (uIcc_subset_uIcc hp hs)).trans hlen)
      (le_max_of_le_right ((hd s hs p hp).trans (um_sub le_rfl (hm s hs))))
  exact (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans
    ((le_div_iff₀' (zSpan_pos _)).mp (hb s hs))

end

/-! ## Real characteristics -/

namespace Motion

structure Cruise (l : Motion) : Prop where
  u : star l.u = l.u
  v : star l.v = l.v
  w : star l.w = l.w
  collar : ∀ x ∈ physQ.dom, x.2 ∈ qBand.rims → l.w x = 0

def direction (l : Motion) (x : QSite) : QSite :=
  (((((1, cre (l.u x)), cre (l.v x)), 0), 0), cre (l.w x))

structure Route (l : Motion) (I : Set 𝓡) (p : 𝓡 → QSite) : Prop where
  ni : NearlyInternalOn p I
  maps : MapsTo p I physQ.dom
  time : ∀ s ∈ I, Frame.t (p s) = s
  direction : ∀ s ∈ I, HasDerivWithinAt p (l.direction (p s)) I s
  cruise : Cruise l

def Forward (l : Motion) : Prop :=
  ∀ p ∈ physQ.dom, 0 < cre (l.u p) ∧ ‖cre (l.u p)‖ = 1

variable {l : Motion}

theorem dirDerivWithin_direction (hu : star l.u = l.u) (hv : star l.v = l.v) (hw : star l.w = l.w)
    (f : PhysQ) {x} (hx : x ∈ physQ.dom) :
    dirDerivWithin univ (l.direction x) f x = l.D f x :=
  (l.D_apply f hx (TrigonometricField.ofReal_cre_apply hu x).symm
    (TrigonometricField.ofReal_cre_apply hv x).symm
    (TrigonometricField.ofReal_cre_apply hw x).symm).symm

theorem forward_near {f : PhysQ} (hf : ∀ x ∈ physQ.dom, 0 < cre (f x) ∧ ‖cre (f x)‖ = 1)
    (h : ‖l.u - f‖ < 1) : l.Forward := by
  intro x hx
  obtain ⟨pos, unit⟩ := hf x hx
  have near : ‖cre (l.u x) - cre (f x)‖ < 1 := by
    rw [← map_sub]
    exact (norm_cre_le _).trans_lt (((l.u - f).norm_apply_le x).trans_lt h)
  refine ⟨?_, um_eq unit near⟩
  rw [← sub_sub_self (cre (f x)) (cre (l.u x))]
  exact sub_pos.mpr (col_lt pos.le (by rwa [unit, norm_sub_rev]))

/-! ## Existence -/

private def site (ψ y : 𝓡) (x : 𝓡 × AsymptoticVector3) : QSite :=
  (((((x.1, x.2 0), x.2 1), ψ), y), x.2 2)

private theorem site_maps (ψ : 𝓡) {y : 𝓡} (hy : y ∈ yBand.dom) :
    MapsTo (site ψ y) (timeTile.dom ×ˢ qBand.space) physQ.dom :=
  fun _ hx => ⟨⟨⟨⟨⟨hx.1, trivial⟩, trivial⟩, trivial⟩, hy⟩, hx.2⟩

private theorem site_ni (ψ y) {s} : NearlyInternalOn (site ψ y) s :=
  ((((NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.apply 0)).prod
    (NearlyInternalOn.id.snd.apply 1)).prod
    (.const _)).prod (.const _)).prod (NearlyInternalOn.id.snd.apply 2)

private def vector (l : Motion) (x : QSite) : AsymptoticVector3 :=
  fun i => cre (l.vel i x)

private theorem duct (h : Cruise l) (ψ) {y} (hy : y ∈ yBand.dom) :
    qBand.Duct timeTile.dom (vector l ∘ site ψ y) where
  ord := Time.ordConnected
  ni := (NearlyInternalOn.pi fun i => (l.vel i).reg.ni.cre).comp (site_ni ψ y) (site_maps ψ hy)
  bounded := ⟨‖l.vel‖, fun _ _ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (norm_cre_le _).trans (((l.vel i).norm_apply_le _).trans (norm_le_pi_norm _ i))⟩
  collar x hx hr := by
    change cre (l.w (site ψ y x)) = 0
    rw [h.collar _ (site_maps ψ hy hx) hr, map_zero]

private theorem trip (h : Cruise l) (ψ y : 𝓡) {I : Set 𝓡} {p : 𝓡 → AsymptoticVector3}
    (hp : CTraj (fun s b => vector l (site ψ y (s, b))) p I)
    (hm : MapsTo (fun s => site ψ y (s, p s)) I physQ.dom) :
    Route l I (fun s => site ψ y (s, p s)) where
  ni := (site_ni _ _).comp (NearlyInternalOn.id.prod hp.ni) (mapsTo_univ ..)
  maps := hm
  time _ _ := rfl
  cruise := h
  direction s hs := by
    have hd := hasDerivWithinAt_pi.mp (hp.deriv _ hs)
    exact (((((hasDerivWithinAt_id s I).prodMk (hd 0)).prodMk (hd 1)).prodMk
      (hasDerivWithinAt_const s I ψ)).prodMk (hasDerivWithinAt_const s I y)).prodMk (hd 2)

theorem Cruise.route (h : Cruise l) {x : QSite} (hx : x ∈ physQ.dom)
    {t : 𝓡} (ht : t ∈ timeTile.dom) :
    ∃ p, p (Frame.t x) = x ∧ Route l (uIcc (Frame.t x) t) p := by
  rcases x with ⟨⟨⟨⟨⟨s, z⟩, a⟩, ψ⟩, y⟩, q⟩
  change ∃ p, p s = _ ∧ Route l (uIcc s t) p
  have hy : y ∈ yBand.dom := hx.1.2
  have hs : s ∈ timeTile.dom := hx.1.1.1.1.1
  obtain ⟨p, h0, hp, hm⟩ := (duct h ψ hy).walk hs ht (x := ![z, a, q]) hx.2
  refine ⟨fun r => site ψ y (r, p r), ?_, trip h ψ y hp fun r hr => ?_⟩
  · exact congrArg (fun v => site ψ y (s, v)) h0
  · exact site_maps ψ hy ⟨Time.ordConnected.uIcc_subset hs ht hr, hm hr⟩

/-! ## Estimates on a route -/

namespace Route

variable {p : 𝓡 → QSite} {I : Set 𝓡} {s t : 𝓡} {f : PhysQ}

theorem mono (h : Route l I p) {J} (hs : J ⊆ I) : Route l J p where
  ni := h.ni.mono hs
  maps _ hx := h.maps (hs hx)
  time _ hx := h.time _ (hs hx)
  direction _ hx := (h.direction _ (hs hx)).mono hs
  cruise := h.cruise

theorem sz (h : Route l I p) (hs : s ∈ I) : ‖s‖ ≤ ‖emissionTimescale‖ :=
  h.time _ hs ▸ Time.norm_le (show Frame.t (p s) ∈ timeTile.dom from
    (h.maps hs).1.1.1.1.1)

theorem length (h : Route l (uIcc s t) p) : ‖t - s‖ ≤ ‖emissionTimescale‖ :=
  um_sub (h.sz right_mem_uIcc) (h.sz left_mem_uIcc)

theorem along (h : Route l I p) (f : PhysQ) : NearlyInternalOn (f ∘ p) I :=
  f.reg.ni.comp h.ni h.maps

theorem deriv (h : Route l I p) (f : PhysQ) (s) (hs : s ∈ I) :
    HasDerivWithinAt (f ∘ p) (l.D f (p s)) I s := by
  rw [← dirDerivWithin_direction h.cruise.u h.cruise.v h.cruise.w f (h.maps hs)]
  rw [dirDerivWithin_univ]
  exact (f.reg.regAt (physQ.isOpen.mem_nhds (h.maps hs))).diff.hasFDerivAt.comp_hasDerivWithinAt
    s (h.direction s hs)

theorem intervalIntegral_deriv (h : Route l (uIcc s t) p) (f : PhysQ) :
    intervalIntegral s t (l.D f ∘ p) = f (p t) - f (p s) :=
  intervalIntegral_eq_sub (h.along f) (h.deriv f)

theorem bound (h : Route l (uIcc s t) p) {A : ℝ} (hb : ∀ r ∈ uIcc s t, ‖l.D f (p r)‖ ≤ A) :
    ‖f (p t) - f (p s)‖ ≤ ‖t - s‖ * A :=
  (h.along f).norm_sub_le' (h.deriv f) hb

theorem steady (h : Route l (uIcc s t) p) (hb : ∀ r ∈ uIcc s t, l.D f (p r) = 0) :
    f (p t) = f (p s) := by
  simpa [sub_eq_zero] using h.bound (f := f) (A := 0) (fun _ hr => by rw [hb _ hr, norm_zero])

private theorem z_ni (h : Route l I p) : NearlyInternalOn (fun r => Frame.z (p r)) I :=
  h.ni.fst.fst.fst.fst.snd

theorem dz (h : Route l I p) (hs : s ∈ I) :
    HasDerivWithinAt (fun r => Frame.z (p r)) (cre (l.u (p s))) I s :=
  (h.direction _ hs).fst.fst.fst.fst.snd

theorem advance (h : Route l (uIcc s t) p) (hl : l.Forward) :
    (s ≤ t → Frame.z (p s) ≤ Frame.z (p t)) ∧ ‖Frame.z (p t) - Frame.z (p s)‖ = ‖t - s‖ := by
  obtain ⟨r, hr, e⟩ := h.z_ni.mvtWithin (fun _ hr => h.dz hr)
  obtain ⟨pos, unit⟩ := hl _ (h.maps hr)
  rw [← sub_nonneg (a := Frame.z (p t)), e, norm_mul, unit, one_mul]
  exact ⟨fun hs => mul_nonneg pos.le (sub_nonneg.mpr hs), rfl⟩

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

theorem weighted_intervalIntegral (h : Route l (uIcc s t) p) (hl : l.Forward) {f : 𝓡 → E} {R : ℝ}
    (hf : NearlyInternalOn f (uIcc s t))
    (hb : ∀ r ∈ uIcc s t, ‖f r‖ ≤ R / zSpan (Frame.z (p r))) :
    ‖intervalIntegral s t f‖ ≤ R :=
  intervalIntegral_zSpan _ h.z_ni
    (fun _ hx _ hy => ((h.mono (uIcc_subset_uIcc hy hx)).advance hl).2.ge) h.length hf hb

theorem toll (h : Route l (uIcc s t) p) (hl : l.Forward) {f : PhysQ} {R : ℝ}
    (hb : ∀ r ∈ uIcc s t, ‖l.D f (p r)‖ ≤ R / zSpan (Frame.z (p r))) :
    ‖f (p t) - f (p s)‖ ≤ R := by
  rw [← h.intervalIntegral_deriv]
  exact h.weighted_intervalIntegral hl (h.along _) hb

private theorem drift (h : Route l (uIcc s t) p)
    (g : 𝓡 → 𝓡) (hg : NearlyInternalOn g (uIcc s t))
    (hd : ∀ r ∈ uIcc s t, HasDerivWithinAt g (cre (f (p r))) (uIcc s t) r) :
    ‖g t - g s‖ ≤ ‖emissionTimescale‖ * ‖f‖ :=
  (hg.norm_sub_le' hd (fun _ _ => (norm_cre_le _).trans (f.norm_apply_le _))).trans
    (mul_le_mul_of_nonneg_right h.length (norm_nonneg _))

end Route

/-! ## One-sided estimate: also with drag

Energy derivative: a term with good sign, plus weighted cost.
Integrate out the former (helping, in order sense) and use
`weighted_intervalIntegral` for the latter. Avoids integrating factors.
-/

namespace Route

open HarmonicTransfer.Frame (z)

variable {p : 𝓡 → QSite} {a b : 𝓡} {f d : PhysQ} {R : ℝ}

private theorem anchored (h : l.Route (uIcc a b) p) (hl : l.Forward)
    (hd : (a ≤ b ∧ ∀ x ∈ physQ.dom, 0 ≤ cre (d x)) ∨
      (b ≤ a ∧ ∀ x ∈ physQ.dom, cre (d x) ≤ 0))
    (hf : ∀ t ∈ uIcc a b, ‖(l.D f + d * f) (p t)‖ ≤ R / zSpan (z (p t))) :
    ‖f (p b)‖ ≤ max ‖f (p a)‖ R := by
  let I := uIcc a b
  let F t := f (p t)
  let E t := cre (F t) ^ 2 + cim (F t) ^ 2
  let q t := 2 * cre (d (p t)) * E t
  have fn : NearlyInternalOn F I := h.along f
  have en : NearlyInternalOn E I := (fn.cre.pow 2).add (fn.cim.pow 2)
  have qn : NearlyInternalOn q I := ((NearlyInternalOn.const _).mul (h.along d).cre).mul en
  obtain ⟨u, hu, high⟩ := kSet_uIcc.exists_max_norm nonempty_uIcc fn
  have sub : uIcc a u ⊆ I := uIcc_subset_uIcc left_mem_uIcc hu

  -- Read energy plus cumulative drag cost at a point attaining the maximum.
  let H := l.D f + d * f
  have bound : ‖E u + intervalIntegral a u q - E a‖ ≤ ‖F u‖ * R := by
    let dot t := cre (F t) * cre (H (p t)) + cim (F t) * cim (H (p t))
    let G t := dot t + dot t
    have hn := h.along H
    have dn : NearlyInternalOn dot I := (fn.cre.mul hn.cre).add (fn.cim.mul hn.cim)
    have gn : NearlyInternalOn G I := dn.add dn
    have deriv t (ht : t ∈ I) : HasDerivWithinAt E (G t - q t) I t := by
      have D := h.deriv f t ht
      have r := cre.hasFDerivAt.comp_hasDerivWithinAt t D
      have i := cim.hasFDerivAt.comp_hasDerivWithinAt t D
      refine Eq.mp (congrArg (HasDerivWithinAt _ · _ _) ?_) ((r.pow 2).add (i.pow 2))
      simp only [Function.comp_apply, F, E, G, dot, H, q,
        TrigonometricField.add_apply, TrigonometricField.mul_apply,
        map_add, cre_mul, cim_mul]
      ring
    rw [add_sub_right_comm,
      ← intervalIntegral_eq_sub_of_derivWithin ordConnected_uIcc en (g := fun t => G t - q t)
        deriv left_mem_uIcc hu,
      intervalIntegral_sub (gn.mono sub) (qn.mono sub), sub_add_cancel]
    apply (h.mono sub).weighted_intervalIntegral hl (gn.mono sub)
    intro t ht
    rw [mul_div_assoc]
    have hf' := hf t (sub ht)
    have hm := high t (sub ht)
    have g := um_add
      (norm_mul_le_of_le ((norm_cre_le _).trans hm) ((norm_cre_le _).trans hf'))
      (norm_mul_le_of_le ((norm_cim_le _).trans hm) ((norm_cim_le _).trans hf'))
    exact um_add g g

  have Enn (t) : 0 ≤ E t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have eq (t) : ‖E t‖ = ‖F t‖ ^ 2 := by rw [← norm_cabs, ← norm_pow, cabs_sq]
  have sign : 0 ≤ intervalIntegral a u q := by
    have j := qn.mono sub
    rcases hd with ⟨ab, pos⟩ | ⟨ba, neg⟩
    · have au : a ≤ u := (uIcc_of_le ab ▸ hu : u ∈ Icc a b).1
      rw [uIcc_of_le au] at sub j
      exact intervalIntegral_nonneg au j fun t ht =>
        mul_nonneg (mul_nonneg (by norm_num) (pos _ (h.maps (sub ht)))) (Enn _)
    · have ua : u ≤ a := (uIcc_of_ge ba ▸ hu : u ∈ Icc b a).2
      rw [← neg_neg (intervalIntegral a u q), ← intervalIntegral_neg j, ← intervalIntegral_symm j.neg]
      rw [uIcc_of_ge ua] at sub j
      exact intervalIntegral_nonneg ua j.neg fun t ht =>
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg _ (h.maps (sub ht)))) (Enn _))
  refine (high b right_mem_uIcc).trans ?_
  change ‖F u‖ ≤ max ‖F a‖ R
  by_contra! big
  obtain ⟨i, j⟩ := max_lt_iff.mp big
  have bound' : ‖E u + intervalIntegral a u q‖ < ‖F u‖ ^ 2 := um_pass_lt
    (bound.trans_lt (sq ‖F u‖ ▸ mul_lt_mul_of_pos_left j ((norm_nonneg _).trans_lt i)))
    (by rw [eq]; exact pow_lt_pow_left₀ i (norm_nonneg _) (by decide))
  exact bound'.not_ge (eq u ▸ norm_mono (Enn u) (le_add_of_nonneg_right sign))

/-- Forward estimate with drag. -/
theorem drag (h : l.Route (uIcc a b) p) (hl : l.Forward)
    (hd : ∀ x ∈ physQ.dom, 0 ≤ cre (d x)) (hab : a ≤ b)
    (hf : ∀ t ∈ uIcc a b, ‖(l.D f + d * f) (p t)‖ ≤ R / zSpan (z (p t))) :
    ‖f (p b)‖ ≤ max ‖f (p a)‖ R :=
  h.anchored hl (.inl ⟨hab, hd⟩) hf

/-- Backward estimate with anti-drag. -/
theorem drag_back (h : l.Route (uIcc a b) p) (hl : l.Forward)
    (hd : ∀ x ∈ physQ.dom, 0 ≤ cre (d x)) (hab : a ≤ b)
    (hf : ∀ t ∈ uIcc a b, ‖(l.D f - d * f) (p t)‖ ≤ R / zSpan (z (p t))) :
    ‖f (p a)‖ ≤ max ‖f (p b)‖ R := by
  rw [uIcc_comm] at h hf
  refine h.anchored (d := -d) hl (.inr ⟨hab, ?_⟩) ?_
  · intro x hx
    rw [TrigonometricField.neg_apply, map_neg]
    exact neg_nonpos.mpr (hd x hx)
  · rwa [neg_mul, ← sub_eq_add_neg]

end Route

/-! ## Uniqueness from initial data -/

namespace Cruise

variable {f : PhysQ}

/-- Finite propagation version: the equation need only hold in a local box. -/
theorem zero_at (h : Cruise l)
    (hs : ∀ x ∈ physQ.dom, Early (Frame.t x) → f x = 0)
    {x} (hx : x ∈ physQ.dom)
    (hd : ∀ y ∈ physQ.dom, ‖y.2 - x.2‖ ≤ ‖emissionTimescale‖ * ‖l.w‖ →
      ‖Frame.z y - Frame.z x‖ ≤ ‖emissionTimescale‖ * ‖l.u‖ → l.D f y = 0) :
    f x = 0 := by
  obtain ⟨p, hp, r⟩ := h.route hx Time.start_mem
  rw [← hp]
  refine (r.steady ?_).symm.trans (hs _ (r.maps right_mem_uIcc)
    (by rw [r.time _ right_mem_uIcc]; exact early_start))
  intro t ht
  have m := r.mono (uIcc_subset_uIcc_left ht)
  apply hd _ (r.maps ht)
  · rw [← hp]; exact m.drift _ m.ni.snd (fun _ he => (m.direction _ he).snd)
  · rw [← hp]; exact m.drift _ m.z_ni (fun _ he => m.dz he)

/-- Match any site to an initial site for conserved scalar fields. -/
theorem carries (h : Cruise l) {x} (hx : x ∈ physQ.dom) :
    ∃ y ∈ physQ.dom, Frame.t y = Time.start ∧
      ∀ f : PhysQ, l.D f = 0 → f y = f x := by
  obtain ⟨p, hp, r⟩ := h.route hx Time.start_mem
  exact ⟨_, r.maps right_mem_uIcc, r.time _ right_mem_uIcc,
    fun _ hf => (r.steady (by simp [hf])).trans (congrArg _ hp)⟩

theorem eq_zero (h : Cruise l) (hf : l.D f = 0)
    (h0 : ∀ x ∈ physQ.dom, Frame.t x = Time.start → f x = 0) :
    f = 0 := by
  ext x hx
  obtain ⟨y, hy, ht, hc⟩ := h.carries hx
  exact (hc f hf).symm.trans (h0 y hy ht)

end Cruise

end Motion
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
