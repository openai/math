module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Statement
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Duct
import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Euler
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Action
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Verification with costs

Completion of the verification criterion (`verify`). See here also:
identification at a slice given matching observables (`aligned`),
and transfer of particle stability.

One of the directions (time) can be much more expensive than the
others. This only affects which boxes to use for jet comparisons.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalLayer

open Set Filter Analysis.AsymptoticField
open scoped Topology Matrix FastCol Matrix.Norms.Elementwise

variable [Scale]

/-! ## Verification -/

section
open Verify

variable {T : Trial} {s : Spot}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : Spot → E}

/-! ### Descent and cost in the film

The price box is anisotropic only in time. To estimate descent
through the chart we conjugate by a linear change of time to
use the ordinary round-box lemma. This will work locally at
each instant even if `D` varies.
-/

open Metric Vortex

variable {A B D : ℝ}

namespace SceneTag

def clock (d : 𝓡ˣ) : Spot ≃L[𝓡] Spot :=
  ((d • ContinuousLinearEquiv.refl 𝓡 𝓡).prodCongr (.refl _ _)).prodCongr (.refl _ _)

theorem speed (hd : 0 < D) : ∃ d : 𝓡ˣ, ‖(d : 𝓡)‖ = D := by
  obtain ⟨d, rfl⟩ := exists_norm_col_eq hd
  exact ⟨.mk0 d (norm_pos_iff.mp hd), rfl⟩

variable [ModelVectorSpace E E₀] {d : 𝓡ˣ}

theorem reset (ha : 0 < A) (hd : ‖(d : 𝓡)‖ = D) :
    JetBound (priceDirs A D) f (clock d s) B ↔
      JetBound {v | ‖v‖ ≤ A⁻¹} (f ∘ clock d) s B := by
  have hp : 0 < D := hd ▸ norm_pos_iff.mpr d.ne_zero
  have he (v : Spot) : clock d v ∈ priceDirs A D ↔ ‖v‖ ≤ A⁻¹ := by
    rw [price_mem]
    change ‖(d : 𝓡) * v.1.1‖ ≤ _ ∧ ‖v.1.2‖ ≤ _ ∧ ‖v.2‖ ≤ _ ↔ _
    simp [norm_mul, hd, div_eq_mul_inv, mul_le_mul_iff_right₀ hp, Prod.norm_def, and_assoc]
  constructor
  · exact fun h => h.comp ((PositiveOrderJetBound.id_box s (inv_nonneg.mpr ha.le)).clm
      (clock d).toContinuousLinearMap (fun v => (he v).mpr))
  · intro h
    have hj : PositiveOrderJetBound (priceDirs A D) (clock d).symm (clock d s) {v | ‖v‖ ≤ A⁻¹} :=
      (PositiveOrderJetBound.refl _ (price_zero ha hp.le)).clm (clock d).symm.toContinuousLinearMap
        (fun v hv => (he ((clock d).symm v)).mp (by rwa [(clock d).apply_symm_apply]))
    rw [← (clock d).symm_apply_apply s] at h
    exact (h.comp hj).congr (Eventually.of_forall fun v => congrArg f
      ((clock d).apply_symm_apply v).symm)

theorem fiber (hd : ‖(d : 𝓡)‖ = D) (ht : SceneTag A D T (clock d s).1)
    (hs : clock d s ∈ T.film) :
    FiberJet A (T.Y ∘ clock d) s :=
  ⟨ht.large, ((reset (zero_lt_one.trans_le ht.large) hd).mp (ht.y _ hs)).map, ht.jac _ hs⟩

theorem jacBounds (ht : SceneTag A D T s.1) (hs : s ∈ T.film) :
    ‖Verify.jac T.Y s‖ ≤ A ^ 2 ∧ ‖(Verify.jac T.Y s)⁻¹‖ ≤ A ^ 5 := by
  obtain ⟨d, hd⟩ := speed ht.pos
  obtain ⟨r, rfl⟩ := (clock d).surjective s
  exact ⟨(fiber hd ht hs).norm_jacobianWithin, (fiber hd ht hs).norm_inv⟩

theorem descend (ht : SceneTag A D T s.1) (hs : s ∈ T.film)
    (h : JetBound (priceDirs A D) (f ∘ T.place) s B) :
    JetBound (priceDirs (A ^ 17) D) f (T.place s) B := by
  obtain ⟨d, hd⟩ := speed ht.pos
  obtain ⟨r, rfl⟩ := (clock d).surjective s
  have hp := zero_lt_one.trans_le ht.large
  change JetBound _ f (clock d (r.1, T.Y _)) B
  rw [reset (pow_pos hp _) hd]
  exact (fiber hd ht hs).descend ((reset hp hd).mp h)

end SceneTag

theorem cost_curl {u : Spot → AsymptoticVector3} (ha : 0 < A) (hd : 0 ≤ D)
    (hu : JetBound (priceDirs A D) u s B) :
    JetBound (priceDirs A D) (curlX u) s (A * B) := by
  unfold curlX
  simp only [ccurl_eq_axial]
  rw [mul_comm, ← div_inv_eq_mul]
  apply (hu.jacobianWithin_slice (inv_pos.mpr ha) ?_).axial
  exact fun y hy => ⟨(price_zero ha hd).1, mem_closedBall_zero_iff.mpr hy⟩

namespace Built
variable (h : Built T)
include h

theorem inside_price (hs : s ∈ T.inside) (ht : SceneTag A D T s.1) :
    JetBound (priceDirs (A ^ 17) D) (Function.uncurry T.layer) (T.place s) (A ^ 18) := by
  have hi := Slab.interiorFilm hs
  have hp := zero_lt_one.trans_le ht.large
  have ha : JetBound (priceDirs (A ^ 17) D) T.weight (T.place s) A := by
    apply ht.descend hi
    refine (ht.a _ hi).congr ?_
    filter_upwards [h.insideOpen.mem_nhds hs] with z hz
    exact h.paint_a (Slab.interiorFilm hz)
  have hw : JetBound (priceDirs (A ^ 17) D) T.ringField (T.place s) (A * A) := by
    apply ht.descend hi
    refine ((ht.cut _ hi).smul (ht.strand _ hi)).congr ?_
    filter_upwards [h.insideOpen.mem_nhds hs] with z hz
    exact h.paint_w (Slab.interiorFilm hz)
  have hv : JetBound (priceDirs (A ^ 17) D) T.velocity (T.place s) A := by
    apply ht.descend hi
    refine (ht.vel _ hi).congr ?_
    filter_upwards [h.insideOpen.mem_nhds hs] with z hz
    exact h.paint_v (Slab.interiorFilm hz)
  have he : curlX T.b =ᶠ[𝓝 (T.place s)] curlX T.velocity := by
    rw [← h.map_place (h.insideFull hs), EventuallyEq, eventually_map]
    filter_upwards [h.insideOpen.mem_nhds hs] with z hz
    exact (h.curl_velocity (Slab.interiorFilm hz)).symm
  have hc := (cost_curl (pow_pos hp _) ht.pos.le hv).congr he
  exact (hc.prod (hw.prod ha)).mono (max_le (by rw [← pow_succ]) (max_le
    (by rw [← sq]; exact pow_le_pow_right₀ ht.large (by decide))
    (le_self_pow₀ ht.large (by decide))))

theorem vacuum_price (hs : s ∈ T.vacuum) :
    JetBound (priceDirs A D) (Function.uncurry T.layer) s 0 := by
  refine ⟨h.layerAt hs.1, fun vs _ => ?_⟩
  rw [h.vac_flat hs (h.layerAt hs.1) (fun _ => h.paint_zero), norm_zero]

theorem price {p} (hp : p ∈ T.base) (ht : SceneTag A D T p) :
    Price (A ^ 1000) D T.layer p where
  large := one_le_pow₀ ht.large
  jet x := by
    have ha := zero_lt_one.trans_le ht.large
    rcases T.cover (s := (p, x)) ⟨hp, trivial⟩ with ⟨z, hz, he⟩ | hv
    · have hp' : z.1 = p := congrArg Prod.fst he
      subst p
      rw [← he]
      exact ((h.inside_price hz ht).mono (pow_le_pow_right₀ ht.large (by decide))).mono_set
        (priceDirs_subset (pow_pos ha _) (pow_le_pow_right₀ ht.large (by decide)) le_rfl ht.pos.le)
    · exact (h.vacuum_price hv).mono (pow_nonneg ha.le _)
  support x hx := by
    obtain ⟨z, hz, he⟩ := h.layer_support hp hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact mem_closedBall_zero_iff.mpr ((ht.y _ (Slab.interiorFilm hz)).norm.trans
      (le_self_pow₀ ht.large (by decide)))
  safe x hx :=
    (inv_anti₀ (zero_lt_one.trans_le ht.large) (le_self_pow₀ ht.large (by decide))).trans
      (h.safe_tag hp ht x hx)

variable [NearlyInternal.ColKernelTheory]

theorem historic :
    T.layer.Historic T.base (Function.curry T.H) T.coeff where
  isOpen := h.base_open
  reg := h.layerReg
  limited := by
    obtain ⟨A, ha⟩ := h.bound
    refine ⟨A ^ 1000, fun p hp => ?_⟩
    obtain ⟨_, ht⟩ := ha p hp
    exact (h.price hp ht).support
  safe := h.safe
  div _ := h.omega_div
  ambient := h.incidentReg
  harmonic _ := h.harmonic
  shader _ := h.shader
  frame _ hp _ := h.frame hp

theorem physical :
    Physical T T.layer :=
  ⟨h.painted, h.toScene, h.baseRep, h.historic, fun _ _ _ => h.price⟩

end Built

/-- Layer verification criterion. -/
public theorem verify [NearlyInternal.ColKernelTheory] (T : Trial) (ho : OpenRep T.base)
    (h : Direct T ∨ ∃ t, Dynamic T t)
    (bound : ∃ A, ∀ p ∈ T.base, ∃ D, SceneTag A D T p) :
    ∃ L, Physical T L := by
  have hr : Ready T := by
    rcases h with d | ⟨_, d⟩ <;> exact d.ready
  exact ⟨_, (Built.mk hr ho bound).physical⟩

/-! ### Comparing two paintings -/

variable {T' : Trial} {L L' : Vortex} {p : 𝓡 × 𝓡} {x : AsymptoticVector3}

/-- Total velocity. -/
def Trial.wind (T : Trial) (L : Vortex) (s : Spot) := T.H s + L.b s.1 s.2

namespace Physical

variable (h : Physical T L)
include h

theorem zero_unless_wet (hp : p ∈ T.base)
    (hn : ¬ (∀ᶠ y in 𝓝 x, (p, y) ∈ T.wet)) :
    L p x = 0 := by
  rcases T.cover (s := (p, x)) ⟨hp, trivial⟩ with ⟨s, hs, he⟩ | hv
  · have : T.wet ∈ 𝓝 (p, x) := by
      rw [← he, ← h.map_place (h.insideFull hs), mem_map]
      exact mem_of_superset (h.insideOpen.mem_nhds hs)
        (fun _ hz => wetted (Slab.interiorFilm hz))
    exact (hn ((tendsto_const_nhds.prodMk_nhds tendsto_id) this)).elim
  · exact h.zero _ hv

theorem shown (g : Physical T' L') (a : Aligned T T' p) (hx : (p, x) ∈ T.wet) :
    T.wind L (p, x) = T'.wind L' (p, x) ∧
    (L p).W x = (L' p).W x ∧ (L p).a x = (L' p).a x := by
  obtain ⟨y, hy, rfl⟩ := Slab.mem_wet.mp hx
  obtain ⟨z, hz, ey, ev, ea, ew⟩ := a.toRight y hy
  refine ⟨(h.vel _ hy).trans (ev.trans ?_), (h.w _ hy).trans (ew.trans ?_),
    (h.a _ hy).trans (ea.trans ?_)⟩
  · rw [ey]; exact (g.vel _ hz).symm
  · rw [ey]; exact (g.w _ hz).symm
  · rw [ey]; exact (g.a _ hz).symm

variable [NearlyInternal.ColKernelTheory]

theorem windReg : RegularOn (T.wind L) T.world := h.incidentReg.add h.history.reg_b

theorem curl_wet (hx : (p, x) ∈ T.wet) :
    curlX (T.wind L) (p, x) = (L p).ω x := by
  have hw := Slab.wet_subset hx
  have rb := h.history.reg_b.regAt (h.worldOpen.mem_nhds hw)
  obtain ⟨_, hy, rfl⟩ := Slab.mem_wet.mp hx
  change curlX (fun z => T.H z + Function.uncurry L.b z) _ = _
  have e : curlX T.H (p, T.Y _) = 0 := (h.incident _ hy).2
  rw [curl_add (h.HAt hw) rb, e, zero_add]
  exact congrFun (h.history.ccurl_b hw.1) _

public theorem aligned (g : Physical T' L') (a : Aligned T T' p) : L p = L' p := by
  funext x
  by_cases hi : ∀ᶠ y in 𝓝 x, (p, y) ∈ T.wet
  · have hx := hi.self_of_nhds
    obtain ⟨-, hw, ha⟩ := h.shown g a hx
    refine Prod.ext ?_ (Prod.ext hw ha)
    change (L p).ω x = (L' p).ω x
    rw [← h.curl_wet hx, ← g.curl_wet (a.wet.mp hx)]
    exact ccurl_congr (hi.mono fun _ hz => (h.shown g a hz).1)
  · exact (h.zero_unless_wet a.left hi).trans
      (g.zero_unless_wet a.right (fun e => hi (e.mono fun _ => a.wet.mpr))).symm

end Physical

end

/-! ## Film particles

Linear stability in chart coordinates gives stability in physical
space. The key Jacobian identity `D P = B P - P A` (A and B the
chart and physical linearized velocity matrices) holds even on the
faces by density and smooth return across the faces. The derivative
budgets bound the change of frame P in both directions.
-/

open Matrix
open scoped FastMatrix

/-- Transfer linear stability along two corresponding trajectories. -/
theorem change_frame {u v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {x y : 𝓡 → AsymptoticVector3}
    {s t : 𝓡} {C A : ℝ} (hl : LinStable (clin u x) s t C)
    {X Y P : 𝓡 → AsymptoticMatrix3}
    (hx : ∀ r ∈ uIcc s t, ∀ d, X r *ᵥ d = clin u x r d)
    (hy : ∀ r ∈ uIcc s t, ∀ d, Y r *ᵥ d = clin v y r d)
    (hY : NearlyInternalOn Y (uIcc s t))
    (hP : NearlyInternalOn P (uIcc s t))
    (hd : ∀ r ∈ uIcc s t,
      HasDerivWithinAt P (Y r * P r - P r * X r) (uIcc s t) r)
    (hu : ∀ r ∈ uIcc s t, (P r).det ≠ 0)
    (ha : 1 ≤ A)
    (hb : ∀ r ∈ uIcc s t, ‖P r‖ ≤ A ^ 2 ∧ ‖(P r)⁻¹‖ ≤ A ^ 5) :
    LinStable (clin v y) s t (C * A ^ 8) := by
  have hc := hl.nonneg
  have ha' := zero_lt_one.trans_le ha
  refine ⟨by positivity, ?_, fun _ _ => ⟨_, rfl⟩, ?_⟩
  · exact ((hY.comp NearlyInternalOn.id.fst fun _ h => h.1).mulVec NearlyInternalOn.id.snd).congr
      fun _ h => (hy _ h.1 _).symm
  intro a h₁ b h₂ w hw
  have bmem := uIcc_subset_uIcc_right h₁ h₂
  have i := uIcc_subset_uIcc h₁ bmem
  have unit r hr := isUnit_iff_ne_zero.mpr (hu r hr)
  -- Pull back any linear solution via the inverse frame.
  let z r := (P r)⁻¹ *ᵥ w r
  have hz : CTraj (clin u x) z (uIcc a b) := by
    refine ⟨((hP.matInv hu).mono i).mulVec hw.ni, fun r hr => ?_⟩
    have inv : HasDerivWithinAt (fun r => (P r)⁻¹)
        (X r * (P r)⁻¹ - (P r)⁻¹ * Y r) (uIcc s t) r := by
      have hn := hu r (i hr)
      refine ((RegularAt.id.matInv hn).diff.hasFDerivAt.comp_hasDerivWithinAt
        r (hd r (i hr))).congr_deriv ?_
      rw [← dirDerivWithin_univ, RegularAt.id.cdr.dirDerivWithin_matInv hn,
        dirDerivWithin_id uniqueDiffWithinAt_univ,
        mul_sub, sub_mul, neg_sub,
        nonsing_inv_mul_cancel_left _ _ (unit _ (i hr)), Matrix.mul_assoc,
        mul_nonsing_inv_cancel_right _ _ (unit _ (i hr))]
    refine (hasDerivWithinAt_cmulVec (inv.mono i) (hw.deriv _ hr)).congr_deriv ?_
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hx r (i hr), hy r (i hr), sub_add_cancel]
  have e : P b *ᵥ z b = w b := mulVec_inv _ (unit _ bmem) _
  rw [← e, show C * A ^ 8 = A ^ 2 * C * A ^ 6 by ring, mul_assoc, mul_assoc]
  refine norm_mulVec_le_of_le (hb b bmem).1
    ((hl.bound _ h₁ _ h₂ _ hz).trans (mul_le_mul_of_nonneg_left ?_ hc))
  exact norm_mulVec_le_of_le ((hb a h₁).2.trans (pow_le_pow_right₀ ha (by decide))) le_rfl

namespace Physical

variable {T : Trial} {L : Vortex} (h : Physical T L)
include h

/-- Even seed points obtained as limits are on the physical shell. -/
public theorem seed {s : 𝓡} (ht : (s, 0) ∈ T.base) {x : AsymptoticVector3}
    (hx : L.Seed s x) : x ∈ T.shell 0 s := by
  by_contra n
  apply hx
  have t : Tendsto (fun z : 𝓡 × AsymptoticVector3 => ((s, z.1), z.2)) (𝓝 (0, x)) (𝓝 ((s, 0), x)) :=
    (tendsto_const_nhds.prodMk_nhds continuousAt_fst).prodMk_nhds continuousAt_snd
  exact (t.eventually ((h.outsideRep h.baseRep).isOpen.eventually_mem
    ⟨⟨ht, trivial⟩, n⟩)).mono fun _ hz =>
      not_not.mpr (h.zero _ (Slab.vacuum_of_outside hz.1.1 hz.2))

variable [NearlyInternal.ColKernelTheory]
open Verify (regJac)
open Verify renaming jac → spatial

lemma transport {s} (hs : s ∈ T.film) :
    T.D (spatial T.Y) s =
      spatial (T.wind L) (T.place s) * spatial T.Y s - spatial T.Y s * spatial T.v s := by
  have u q (hq : q ∈ T.full) := h.windReg.regAt
    (h.worldOpen.mem_nhds (show T.place q ∈ T.world from ⟨hq.1, trivial⟩))
  have i := h.filmFull hs
  have p := regJac (h.reg i)
  have v := h.vAt i
  have lhs := p.dir ((RegularAt.const (1, 0)).prod v)
  have rhs := (((regJac (u s i)).comp (h.atPlace i)).matMul p).sub (p.matMul (regJac v))
  refine tendsto_nhds_unique_of_frequently_eq lhs.diff.continuousAt rhs.diff.continuousAt
    ((h.inside_frequently hs).mono fun q hq => ?_)
  have j := h.insideFull hq
  exact jac_transport (h.reg j) (h.vAt j) (u q j)
    ((h.insideOpen.eventually_mem hq).mono fun _ hz => (h.vel _ (Slab.interiorFilm hz)).symm)

/-- Particle stability on the physical shell, in a fixed slice
(parameter zero). The `current` is specified separately for use
when concatenating realizations. -/
public theorem shell {I : Set 𝓡} (ht : ∀ t ∈ I, (t, 0) ∈ T.base) {A C : ℝ}
    (tag : ∀ t ∈ I, ∃ D, SceneTag A D T (t, 0))
    (hc : Carries I (fun t x => T.v ((t, 0), x)) (fun _ => T.sleeve) C)
    {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (hv : ∀ t ∈ I, ∀ x, T.H ((t, 0), x) = v t x) :
    Carries I (L.current v) (T.shell 0) (C * A ^ 8) := by
  intro s t i x hx
  obtain ⟨a, ha, rfl⟩ := Slab.mem_shell.mp hx
  obtain ⟨z, hz, rfl, hm, hl⟩ := hc i ha.2
  let q r : Spot := ((r, 0), z r)
  have ni : NearlyInternalOn q (uIcc s t) := (NearlyInternalOn.id.prod (.const _)).prod hz.ni
  have wet : MapsTo q (uIcc s t) T.film :=
    fun r hr => ⟨ht _ (i hr), hm r hr⟩
  have full := wet.mono_right h.filmFull
  have dq (r) (hr : r ∈ uIcc s t) : HasDerivWithinAt q ((1, 0), T.v (q r)) (uIcc s t) r :=
    ((hasDerivWithinAt_id r _).prodMk (hasDerivWithinAt_const r _ (0 : 𝓡))).prodMk (hz.deriv _ hr)
  have cu (r) (hr : r ∈ uIcc s t) :
      L.current v r = fun x => T.wind L ((r, 0), x) := by
    funext x
    rw [Vortex.current, Raw.vel, one_smul, Trial.wind, hv _ (i hr)]
    rfl
  refine ⟨T.Y ∘ q, ⟨h.regular.ni.comp ni full, ?_⟩, rfl,
    fun _ hr => Slab.mem_shell.mpr ⟨_, wet hr, rfl⟩, ?_⟩
  · intro r hr
    rw [cu r hr]
    change HasDerivWithinAt _ (T.wind L (T.place (q r))) _ _
    rw [show T.wind L _ = _ from h.vel _ (wet hr), Trial.V, Trial.D, dirDerivWithin_univ]
    exact (h.reg (full hr)).diff.hasFDerivAt.comp_hasDerivWithinAt r (dq r hr)
  refine change_frame (X := spatial T.v ∘ q)
    (Y := spatial (T.wind L) ∘ (T.place ∘ q)) (P := spatial T.Y ∘ q)
    hl ?_ ?_ ?_ ((jacReg h.regular h.fullOpen).ni.comp ni full)
    ?_ (fun _ hr => h.nonsingular _ (full hr)) ?_ ?_
  · intro r _ d
    rw [Function.comp_apply, spatial, jacobianWithin_mulVec, dirDerivWithin_univ]
    rfl
  · intro r hr d
    rw [clin, cu r hr, Function.comp_apply, spatial, jacobianWithin_mulVec, dirDerivWithin_univ]
    rfl
  · exact (jacReg h.windReg h.worldOpen).ni.comp (h.placeReg.ni.comp ni full)
      fun _ hr => ⟨(full hr).1, trivial⟩
  · intro r hr
    simp only [Function.comp_apply, ← h.transport (wet hr), Trial.D, dirDerivWithin_univ]
    exact (regJac (h.reg (full hr))).diff.hasFDerivAt.comp_hasDerivWithinAt r (dq r hr)
  · obtain ⟨_, g⟩ := tag _ (i left_mem_uIcc)
    exact g.large
  · intro r hr
    obtain ⟨_, g⟩ := tag r (i hr)
    exact g.jacBounds (wet hr)

end Physical

end HarmonicTransfer.PhysicalLayer

/-! ## Inheritance from an enlarged band -/

namespace HarmonicTransfer.Band

open Analysis.AsymptoticField Set

variable [Scale]

/-- Restrict from the slightly enlarged band to the closed film. -/
public theorem Ferries.carries {b : Band} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {I C}
    (hf : b.Ferries I v C) (hd : b.Duct I (Function.uncurry v)) :
    PhysicalLayer.Carries I v (fun _ => {x | x 2 ∈ Icc b.lo b.hi}) C := by
  intro s t hst x hx
  have hs := hst left_mem_uIcc
  have ht := hst right_mem_uIcc
  obtain ⟨p, hp, hpv, hpm⟩ := hd.walk hs ht (x := x) (b.Icc_dom hx)
  refine ⟨p, hpv, hp, ?_, hf _ hs _ ht _ hpv hpm⟩
  intro r hr
  change p r 2 ∈ Icc _ _
  rcases rimsOr (hpm hr) with h | h
  · have hsub : uIcc s r ⊆ uIcc s t := uIcc_subset_uIcc left_mem_uIcc hr
    rw [← hd.freeze hs (hst hr) (hpv.mono hsub) (fun _ hm => hpm (hsub hm)) (.inr h), hp]
    exact hx
  · exact Ioo_subset_Icc_self h

end HarmonicTransfer.Band

end

end OAI.MathematicalPhysics.NavierStokes
