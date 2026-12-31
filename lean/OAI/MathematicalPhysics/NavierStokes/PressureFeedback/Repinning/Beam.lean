module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CleatExposure
public import OAI.Analysis.AsymptoticField.CompactKernelFamilies
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.LocalNewtonPotentials

import OAI.Analysis.AsymptoticField.ChartIntegration

/-! # Exterior beam calculus

Both momentum and vorticity emissions are read as fields sampled through
steady trajectories. Develop their exterior pairing formula and the
basic differential calculus for such pairings.
-/

open OAI.Analysis.AsymptoticField SpatialIntegral
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set
open scoped FastCol

variable [Scale]

open MovingDomain Filter Metric
open scoped Topology Matrix Matrix.Norms.Elementwise

local notation "ST" => 𝓡 × AsymptoticVector3

/-! ## Exterior kernel formula for station emissions

Both lenses are matrix kernels outside the physical image. Field
regularity follows from ordinary pushforward; price and
differentiation arguments will then use the entrywise exterior
formula paired against the *label* density, without need to
estimate the Jacobian.
-/

section

variable {U : Set 𝓡} {S K : Set ST} {Y m : ST → AsymptoticVector3}

theorem Source.lading (hm : Source S K m)
    (hi : MovingDomain.Inlage U S K) : MovingDomain.Lading U S m :=
  hi.lading hm.reg hm.inside

/-- Separated physical probe. -/
def Separated (S : Set ST) (Y : ST → AsymptoticVector3)
    (t : 𝓡) (x : AsymptoticVector3) (R : ℝ) : Prop :=
  ∀ y, (t, y) ∈ S → R ≤ ‖x - Y (t, y)‖

theorem Separated.vacuum {t x R} (h : Separated S Y t x R) (hr : 0 < R) :
    MovingDomain.freeze (MovingDomain.denPush2 S Y m) t =ᶠ[𝓝 x] 0 := by
  filter_upwards [ball_mem_nhds x hr] with z hz
  refine MovingDomain.denPush2_off (p := (t, z)) ?_
  rintro ⟨⟨s, y⟩, hy, e⟩
  have : s = t := congrArg Prod.fst e
  subst s
  have : Y (t, y) = z := congrArg Prod.snd e
  rw [mem_ball, dist_comm, dist_eq_norm, ← this] at hz
  exact hz.not_ge (h y hy)

variable [NearlyInternal.ColKernelTheory]

theorem Lens.op (L : Lens) : ∃ s, NearlyInternal.COp s L.map := by
  cases L
  · exact ⟨_, NearlyInternal.cLeray_op⟩
  · exact ⟨_, NearlyInternal.cBs_op⟩

/-! ### Differences

The density-push kernel API gives a difference rule on base
fibers. We use that a compact moving source gives zero even
off the base (all fibers empty there).
-/

section

variable {L : Lens} {n : ST → AsymptoticVector3} {χ : 𝓡 → 𝓡} (hy : MovingDomain.Travel S Y)
include hy

omit [NearlyInternal.ColKernelTheory] in
theorem expose_congr (e : EqOn m n S) :
    expose L S Y m χ = expose L S Y n χ :=
  funext fun t => congrArg (fun f => χ t • L.map f) <|
    (hy.slice t).denPush_congr (fun _ _ => rfl) (fun _ hx => e hx)

theorem beam_zero_at {t} (h : ∀ x, (t, x) ∈ S → m (t, x) = 0) :
    beam L S Y m t = 0 := by
  obtain ⟨_, op⟩ := L.op
  refine (congrArg L.map ?_).trans op.zero
  change MovingDomain.denPush (MovingDomain.fibre S t)
    (MovingDomain.freeze Y t) (MovingDomain.freeze m t) = 0
  unfold MovingDomain.denPush
  refine (hy.slice t).put_unique (fun x hx => ?_) (fun _ _ => rfl)
  rw [show MovingDomain.freeze m t x = 0 from h _ hx, smul_zero]
  rfl

theorem expose_zero (e : EqOn m 0 S) : expose L S Y m χ = 0 :=
  funext fun _ => by rw [expose, beam_zero_at hy (fun _ hx => e hx), smul_zero]; rfl

variable (hi : MovingDomain.Inlage U S K)
include hi

theorem beam_off {t} (ht : t ∉ U) : beam L S Y m t = 0 :=
  beam_zero_at hy fun _ hx => (ht (hi.time hx)).elim

variable (hm : Source S K m) (hn : Source S K n)
include hm hn

theorem beam_sub : beam L S Y (m - n) = beam L S Y m - beam L S Y n := by
  obtain ⟨_, op⟩ := L.op
  funext t
  by_cases ht : t ∈ U
  · exact funext fun x => COp.emit_sub op hy (hm.lading hi) (hn.lading hi)
      (p := (t, x)) ht (fun _ _ => rfl)
  · simp only [Pi.sub_apply, beam_off hy hi ht, sub_self]

theorem expose_sub : expose L S Y (m - n) χ = expose L S Y m χ - expose L S Y n χ := by
  unfold expose
  rw [beam_sub hy hi hm hn]
  exact funext fun _ => smul_sub ..

end

/-! ### Spatial regularity -/

section

variable (hm : MovingDomain.Lading U S m) (hy : MovingDomain.Travel S Y) (L : Lens) {t : 𝓡}
include hm hy

theorem reg_beam : RegularOn (Function.uncurry <| beam L S Y m) (U ×ˢ univ) := by
  obtain ⟨_, hop⟩ := L.op
  exact COp.reg_emitOp hop hy hm

variable (ht : t ∈ U)
include ht

theorem regular_beam_slice : Regular (beam L S Y m t) :=
  ((reg_beam hm hy L).freeze t).mono fun _ _ => ⟨ht, trivial⟩

theorem cdiv_beam : cdiv univ (beam L S Y m t) = 0 := by
  have h := hm.denPush hy
  cases L
  · exact NearlyInternal.cdiv_cLeray (h.regFreeze ht) (h.bounded ht)
  · exact NearlyInternal.cdiv_cBs (h.regFreeze ht) (h.bounded ht)

theorem clap_beam {x R} (h : Separated S Y t x R) (hr : 0 < R) :
    clap univ (beam L S Y m t) x = 0 := by
  let f := MovingDomain.freeze (MovingDomain.denPush2 S Y m) t
  have e : ccurl univ f =ᶠ[𝓝 x] 0 := by
    filter_upwards [eventually_eventually_nhds.mpr (h.vacuum (m := m) hr)] with z hz
    exact (ccurl_congr hz).trans (ccurl_const ..)
  have double : ccurl univ (ccurl univ (beam L S Y m t)) x = 0 := by
    have fr : Regular f := (hm.denPush hy).regFreeze ht
    have fb : BoundedSupport f := (hm.denPush hy).bounded ht
    cases L
    · change ccurl _ (ccurl _ (NearlyInternal.cLeray f)) _ = _
      rw [NearlyInternal.ccurl_cLeray fr fb, ccurl_congr e]
      exact ccurl_const ..
    · change ccurl _ (ccurl _ (NearlyInternal.cBs f)) _ = _
      rw [NearlyInternal.ccurl_cBs fr fb, NearlyInternal.ccurl_cLeray fr fb]
      exact e.self_of_nhds
  rw [((regular_beam_slice hm hy L ht).regAt univ_mem).ccurl_ccurl,
    cdiv_beam hm hy L ht, sub_eq_zero] at double
  exact double.symm.trans (cgrad_const ..)

end

/-! ### Matrix kernel -/

/-- Entries of the matrix kernel. -/
def Lens.kernel (L : Lens) (i j : Fin 3) : AsymptoticVector3 → 𝓡 :=
  match L with
  | .leray => NearlyInternal.cKernel (partialDeriv i (partialDeriv j (newtonKernel 0)))
  | .bs =>
    if j = i + 1 then -(NearlyInternal.cKernel (partialDeriv (i + 2) (newtonKernel 0)))
    else if j = i + 2 then NearlyInternal.cKernel (partialDeriv (i + 1) (newtonKernel 0))
    else 0

structure Polished (k : AsymptoticVector3 → 𝓡) : Prop where
  reg : RegularOn k {0}ᶜ
  jet {R} (hr : 0 < R) (h1 : R ≤ 1) {x} (hx : R ≤ ‖x‖) :
    JetBound (closedBall 0 ‖x‖) k x (R⁻¹ ^ 3)

open Moments in
theorem Polished.of_ckernel {s k} (h : NearlyInternal.IsCKernel s k) (hs : 0 ≤ s) (hs' : s ≤ 3) :
    Polished (NearlyInternal.cKernel k) where
  reg := h.regOn
  jet {R} hr h1 {x} hx := by
    rw [show closedBall (0 : AsymptoticVector3) ‖x‖ =
      steps _ from Set.ext fun _ => mem_closedBall_zero_iff]
    refine (kernelJet h (norm_pos_iff.mp (hr.trans_le hx))).mono ?_
    refine (Real.rpow_le_rpow_of_nonpos hr hx (sub_nonpos.mpr hs')).trans ?_
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
    exact Real.rpow_le_rpow_of_exponent_ge hr h1 (by push_cast; linarith only [hs])

theorem Lens.polished (L : Lens) (i j : Fin 3) : Polished (L.kernel i j) := by
  cases L
  · exact Polished.of_ckernel ((NearlyInternal.newtonianPotential_isCKernel.partialDeriv
      j).partialDeriv i) (by norm_num) (by norm_num)
  · have h (d) := Polished.of_ckernel (NearlyInternal.newtonianPotential_isCKernel.partialDeriv d)
      (by norm_num) (by norm_num)
    rw [kernel]
    split_ifs
    · exact ⟨(h _).reg.neg, fun hr h1 _ hx => ((h _).jet hr h1 hx).neg⟩
    · exact h _
    · exact ⟨RegularOn.const 0, fun hr _ _ _ => (JetBound.const 0).mono
        (by rw [norm_zero]; positivity)⟩

def backSlice (S : Set ST) (Y m : ST → AsymptoticVector3)
    (k : AsymptoticVector3 → 𝓡) (j : Fin 3) (t : 𝓡) (x : AsymptoticVector3) :
    AsymptoticVector3 → 𝓡 :=
  (MovingDomain.fibre S t).indicator fun y => k (x - Y (t, y)) * m (t, y) j

variable (hm : MovingDomain.Lading U S m) (hy : MovingDomain.Travel S Y)
  {t x R} (h : Separated S Y t x R) (hr : 0 < R)

section
omit [NearlyInternal.ColKernelTheory]
include hm hy h hr

variable {k : AsymptoticVector3 → 𝓡} (hk : RegularOn k {0}ᶜ)
include hk

private theorem ni_slice (j : Fin 3) :
    NearlyInternalOn (fun y => k (x - Y (t, y)) * m (t, y) j) (MovingDomain.fibre S t) :=
  ((hk.comp ((RegularOn.const x).sub (hy.reg.freeze t))
    (fun _ hz => norm_pos_iff.mp (hr.trans_le (h _ hz)))).mul ((hm.reg.freeze t).apply j)).ni

theorem backSlice_space (j : Fin 3) : Spaceable (backSlice S Y m k j t x) := by
  obtain ⟨_, hI, hi⟩ := hm.compact
  obtain ⟨_, hc, hkc, hcs⟩ := hI.slice t
  refine IsChange.spaceable_of_support (hy.slice t).op hc hcs
    ((ni_slice hm hy h hr hk j).congr fun _ hy => indicator_of_mem hy _) ?_
  rw [backSlice, support_indicator]
  refine fun y hy => hkc (hi hy.1 ?_)
  intro e
  exact hy.2 (by dsimp; rw [e]; exact mul_zero _)

private theorem pair_physical (j : Fin 3) :
    spaceIntegral (fun y => k (x - y) • MovingDomain.freeze (MovingDomain.denPush2 S Y m) t y j) =
      spaceIntegral (backSlice S Y m k j t x) := by
  obtain ⟨_, hI, hi⟩ := hm.compact
  exact (hy.slice t).spaceIntegral_test_denPush (f := MovingDomain.freeze m t)
    (k := fun y v => k (x - y) * v j)
    (hI.slice t) (fun _ _ v => by rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm])
    (ni_slice hm hy h hr hk j) (hi.slice t)

private theorem backSlice_neg (j : Fin 3) :
    spaceIntegral (backSlice S Y m (-k) j t x) =
      -spaceIntegral (backSlice S Y m k j t x) := by
  rw [← spaceIntegral_neg (backSlice_space hm hy h hr hk j)]
  congr 1
  funext y
  by_cases h : y ∈ MovingDomain.fibre S t <;> simp [backSlice, h]

end

omit [NearlyInternal.ColKernelTheory] in
private theorem backSlice_zero (j : Fin 3) :
    spaceIntegral (backSlice S Y m 0 j t x) = 0 := by
  convert (spaceIntegral_zero (d := 3) (Y := 𝓡)) using 2
  ext
  simp [backSlice, indicator]

include hm hy h hr

/-- Exterior beam formula. -/
theorem beam_kernel (ht : t ∈ U) (L : Lens) (i : Fin 3) :
    beam L S Y m t x i =
      ∑ j, spaceIntegral (backSlice S Y m (L.kernel i j) j t x) := by
  let f := MovingDomain.freeze (MovingDomain.denPush2 S Y m) t
  have fr : Regular f := (hm.denPush hy).regFreeze ht
  have fb : BoundedSupport f := (hm.denPush hy).bounded ht
  cases L
  · change NearlyInternal.cLeray f x i = _
    rw [NearlyInternal.cLeray_off fr fb (notMem_tsupport_iff_eventuallyEq.mpr (h.vacuum hr))]
    exact Finset.sum_congr rfl fun j _ => pair_physical hm hy h hr (Lens.leray.polished i j).reg j
  · change NearlyInternal.cBs f x i = _
    have hk (d) := NearlyInternal.newtonianPotential_isCKernel.partialDeriv d
    have step (d j) :
        NearlyInternal.cPDNewton d (fun y => f y j) x =
          spaceIntegral (backSlice S Y m
            (NearlyInternal.cKernel (partialDeriv d (newtonKernel 0))) j t x) := by
      rw [NearlyInternal.cPDNewton, (hk d).conv_off (by norm_num) (fr.apply j).ni (fb.apply j)]
      · exact pair_physical hm hy h hr (hk d).regOn j
      · rw [notMem_tsupport_iff_eventuallyEq]
        exact (h.vacuum hr).mono fun _ hy => congrFun hy j
    have hz : i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 2 ≠ i + 1 := by fin_cases i <;> decide
    rw [NearlyInternal.cBs_apply, step, step, ← Equiv.sum_comp (Equiv.addLeft i), Fin.sum_univ_three]
    simp only [Equiv.coe_addLeft, add_zero, Lens.kernel, ite_eq_right hz.1, ite_eq_right hz.2.1,
      ite_eq_right hz.2.2, ite_true]
    rw [backSlice_zero, backSlice_neg hm hy h hr (hk _).regOn, zero_add, sub_eq_neg_add]

end

/-! ## Pairings with compact moving densities

Scalar pairings and their derivatives on the label region.
We use Lading (uniform fibre compact support over each compact
base), closed under differentiation; in particular derivatives
of all orders commute through extension off the region and
integration.
-/

section

variable {U : Set 𝓡} {S : Set ST} {f g : ST → 𝓡} {m : ST → AsymptoticVector3} {t : 𝓡}

theorem lading_apply (hm : MovingDomain.Lading U S m)
    (i) : MovingDomain.Lading U S (fun p => m p i) := by
  obtain ⟨_, hi, hs⟩ := hm.compact
  exact hi.lading (hm.reg.apply _) (hs.of_imp fun _ _ h => congrFun h i)

/-- Label integral at each time. -/
def gather (S : Set ST) (f : ST → 𝓡) (t : 𝓡) : 𝓡 :=
  spaceIntegral (MovingDomain.freeze (S.indicator f) t)

theorem reg_gather (hf : MovingDomain.Lading U S f) : RegularOn (gather S f) U :=
  hf.indicator.reg_integral

theorem gather_space (hf : MovingDomain.Lading U S f) (ht : t ∈ U) :
    Spaceable (MovingDomain.freeze (S.indicator f) t) :=
  ⟨(hf.indicator.regFreeze ht).ni, hf.indicator.bounded ht⟩

theorem gather_add (hf : MovingDomain.Lading U S f) (hg : MovingDomain.Lading U S g) (ht : t ∈ U) :
    gather S (fun p => f p + g p) t = gather S f t + gather S g t := by
  unfold gather
  rw [indicator_add, ← spaceIntegral_add (gather_space hf ht) (gather_space hg ht)]

theorem gather_sub (hf : MovingDomain.Lading U S f) (hg : MovingDomain.Lading U S g) (ht : t ∈ U) :
    gather S (fun p => f p - g p) t = gather S f t - gather S g t := by
  unfold gather
  rw [indicator_sub, ← spaceIntegral_sub (gather_space hf ht) (gather_space hg ht)]

theorem gather_congr (h : EqOn f g S) : gather S f = gather S g := by
  unfold gather
  rw [indicator_congr h]

/-! ### Commuting derivatives -/

/-- Zero extension passes through local operations preserving zero. -/
theorem freeze_through {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : ST → E} (hf : MovingDomain.Lading U S f) (ht : t ∈ U)
    (A : (ST → E) → ST → 𝓡)
    (ha : ∀ {g k p}, g =ᶠ[𝓝 p] k → A g p = A k p)
    (hz : ∀ p, A (fun _ => 0) p = 0) :
    MovingDomain.freeze (A (S.indicator f)) t = MovingDomain.freeze (S.indicator (A f)) t := by
  funext x
  unfold MovingDomain.freeze
  by_cases hx : (t, x) ∈ S
  · rw [indicator_of_mem hx]
    exact ha (eventually_of_mem (hf.isOpen.mem_nhds hx) fun _ hy => indicator_of_mem hy _)
  · obtain ⟨_, hi, hs⟩ := hf.compact
    obtain ⟨V, ho, he, h⟩ := hi.gap
    have hv : (t, x) ∈ S ∪ V := by rw [he]; exact ⟨ht, trivial⟩
    have e : S.indicator f =ᶠ[𝓝 (t, x)] fun _ => 0 := by
      filter_upwards [ho.isOpen.mem_nhds (hv.resolve_left hx)] using fun _ hy =>
        hs.indicator.eq_zero trivial (h hy)
    rw [indicator_of_notMem hx, ha e, hz]

theorem cds_gather (hf : MovingDomain.Lading U S f) (ht : t ∈ U) (vs) :
    cds univ vs (gather S f) t = gather S (cds univ (vs.map (·, 0)) f) t := by
  unfold gather
  rw [hf.indicator.cds_integral ht, freeze_through hf ht]
  · exact fun h => cds_congr_nhds h _
  · intro
    cases vs
    · rfl
    · exact cds_const _ (by simp)

theorem deriv_gather (hf : MovingDomain.Lading U S f) (ht : t ∈ U) :
    deriv (gather S f) t = gather S (MovingDomain.dot f) t := by
  rw [← derivWithin_univ, ← dirDerivWithin_one]
  exact cds_gather hf ht [1]

/-! ### Weighing -/

theorem lading_test (hm : MovingDomain.Lading U S m) (hf : RegularOn f S) (j) :
    MovingDomain.Lading U S (fun p => f p * m p j) :=
  (lading_apply hm j).smul hf

def weigh (S : Set ST) (f : ST → 𝓡) (m : ST → AsymptoticVector3) (j : Fin 3) : 𝓡 → 𝓡 :=
  gather S (fun p => f p * m p j)

theorem reg_weigh (hm : MovingDomain.Lading U S m)
    (hf : RegularOn f S) (j) : RegularOn (weigh S f m j) U :=
  reg_gather (lading_test hm hf j)

theorem deriv_weigh (hm : MovingDomain.Lading U S m) (hf : RegularOn f S) (ht : t ∈ U) (j) :
    deriv (weigh S f m j) t =
      weigh S (MovingDomain.dot f) m j t + weigh S f (MovingDomain.dot m) j t := by
  have hd : MovingDomain.Lading U S (MovingDomain.dot m) := hm.cd _
  have he : RegularOn (MovingDomain.dot f) S := hf.cds_univ hm.isOpen [(1, 0)]
  unfold weigh
  rw [deriv_gather (lading_test hm hf j) ht,
    ← gather_add (lading_test hm he j) (lading_test hd hf j) ht]
  refine congrFun (gather_congr fun p hp => ?_) _
  have h := hm.isOpen.mem_nhds hp
  unfold MovingDomain.dot
  rw [(hf.regAt h).cdr.dirDerivWithin_mul ((hm.reg.apply j).regAt h).cdr,
    (hm.reg.regAt h).cdr.dirDerivWithin_apply]

end

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
