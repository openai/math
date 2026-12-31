module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBicharCut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Longitudinal transitions at a corner (Nd1)

We use two cuts, minus and plus, on the same slice of a ray. They share
the transverse coordinates, so position in the second chart is governed
by a longitudinal transition map `T`. Matching through the transition
is `Join`, a positional and an angular equation. The latter is the
stationarity equation. We collect the elementary identities needed to
work with it independently of the optics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar
open Filter Set
open scoped Topology Matrix FastInstances

abbrev Pos := ℝ × V 2

variable (T : Pos → ℝ)

/-- Position after the transition. -/
def step (p : Pos) : Pos := (T p, p.2)

def dw (p : Pos) : ℝ := fderiv ℝ T p (1, 0)

def dx (p : Pos) : V 2 :=
  fun i => fderiv ℝ T p (0, Pi.single i 1)

def mismatch (p : Pos) (η θ : V 2) : V 2 :=
  dx T p + dw T p • η - θ

/-- Matching phase states through the transition. -/
structure Join (l r : Hb.Phase) : Prop where
  pos : step T l.1 = r.1
  match_angle : mismatch T l.1 l.2 r.2 = 0

theorem dx_dot (p : Pos) (x : V 2) :
    dx T p ⬝ᵥ x = fderiv ℝ T p (0, x) :=
  Cut.covector_dot ((fderiv ℝ T p).comp (ContinuousLinearMap.inr ..)) x

theorem dx_formula (p v : Pos) :
    fderiv ℝ T p v = v.1 * dw T p + dx T p ⬝ᵥ v.2 := by
  rw [dx_dot, dw, ← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  simp

theorem mismatch_zero_iff {p : Pos} {η θ : V 2} :
    mismatch T p η θ = 0 ↔
    ∀ v : Pos, fderiv ℝ T p v - θ ⬝ᵥ v.2 = dw T p * (v.1 - η ⬝ᵥ v.2) := by
  constructor
  · intro h v
    obtain rfl := sub_eq_zero.mp h
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dx_formula]
    ring
  · intro h
    funext i
    have he := h (0, Pi.single i 1)
    rw [← dx_dot] at he
    simp at he
    change dx T p i + dw T p * η i - θ i = 0
    linarith

/-! ## Construction and interpretation in cuts -/

def changeCut (a b : Cut) : Pos → ℝ :=
  fun p => (b.coord (a.space p)).1

/-- Same transverse coordinates, longitudinal transition `T`. -/
structure Transition (a b : Cut) : Prop where
  before : a.Global
  after : b.Global
  coord (p : Pos) : b.coord (a.space p) = step T p

variable {T} {a b : Cut}

theorem changeCut_spec (ha : a.Global) (hb : b.Global)
    (h : ∀ x, (a.coord x).2 = (b.coord x).2) :
    Transition (changeCut a b) a b :=
  ⟨ha, hb, fun p => Prod.ext rfl (by rw [← h, (ha.there _).eq]; rfl)⟩

namespace Transition

variable (h : Transition T a b)
include h

theorem space (p : Pos) : b.space (step T p) = a.space p := by
  rw [← h.coord, (h.after.here _).eq]

theorem eq_changeCut : T = changeCut a b := by
  funext p
  rw [changeCut, h.coord]; rfl

theorem cd (p : Pos) : ContDiffAt ℝ 2 T p := by
  rw [h.eq_changeCut]
  exact ((h.after.here _).coord.comp p (h.before.there p).space).fst

theorem derivative (p v : Pos) :
    fderiv ℝ b.coord (a.space p) (fderiv ℝ a.space p v) =
      (fderiv ℝ T p v, v.2) := by
  have hstep := ((h.cd p).differentiableAt (by decide)).hasFDerivAt.prodMk
    (hasFDerivAt_id (𝕜 := ℝ) p).snd
  have h1 := (h.before.there p).space.differentiableAt (by decide)
  have h2 := (h.after.here (a.space p)).coord.differentiableAt (by decide)
  have hc := h2.hasFDerivAt.comp p h1.hasFDerivAt
  exact DFunLike.congr_fun (hc.unique
    (hstep.congr_of_eventuallyEq (.of_forall h.coord))) v

private theorem plus_formula (p : Pos) {r : Hb.Phase} (hr : step T p = r.1) (v : Pos) :
    (b.ofChart r).2 ⬝ᵥ fderiv ℝ a.space p v =
      fderiv ℝ T p v - r.2 ⬝ᵥ v.2 := by
  rw [Cut.ofChart_dot, ← hr, h.space, h.derivative]

variable {l r : Hb.Phase}

/-- Matching identifies normalized directions up to the longitudinal factor. -/
theorem ofChart (hJ : Join T l r) :
    b.ofChart r = rescale (dw T l.1) (a.ofChart l) := by
  have hl := h.before.there l.1
  apply Prod.ext
  · change b.space r.1 = _
    rw [← hJ.pos, h.space]; rfl
  have he (v : Pos) :
      (b.ofChart r).2 ⬝ᵥ fderiv ℝ a.space l.1 v =
        (dw T l.1 • (a.ofChart l).2) ⬝ᵥ fderiv ℝ a.space l.1 v := by
    rw [h.plus_formula _ hJ.pos, smul_dotProduct, hl.ofChart_dot]
    exact (mismatch_zero_iff _).mp hJ.match_angle v
  funext i
  let u : V 3 := Pi.single i 1
  have hv := hl.here.d_left u
  rw [hl.eq] at hv
  have hv' := he (fderiv ℝ a.coord (a.space l.1) u)
  rw [hv] at hv'
  simpa only [u, rescale, dotProduct_single, mul_one] using hv'

theorem decode {k : ℝ} (hk : b.ofChart r = rescale k (a.ofChart l)) :
    Join T l r ∧ k = dw T l.1 := by
  have hp : b.space r.1 = a.space l.1 := congrArg Prod.fst hk
  have hpos : step T l.1 = r.1 := by rw [← h.coord, ← hp, (h.after.there _).eq]
  have he (v : Pos) :
      fderiv ℝ T l.1 v - r.2 ⬝ᵥ v.2 = k * (v.1 - l.2 ⬝ᵥ v.2) := by
    rw [← h.plus_formula _ hpos, hk]
    change (k • (a.ofChart l).2) ⬝ᵥ _ = _
    rw [smul_dotProduct, (h.before.there l.1).ofChart_dot, smul_eq_mul]
  have hke : k = dw T l.1 := by simpa [dw] using (he (1, 0)).symm
  subst k
  exact ⟨⟨hpos, (mismatch_zero_iff _).mpr he⟩, rfl⟩

end Transition

/-! ## Longitudinal variation -/

section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z : Z}

/-- Pairing the momentum and the position variation in cut coordinates.
Only needs a derivative of the position, not of angle. -/
def slip (d : Z → Hb.Phase) (z v : Z) : ℝ :=
  let w := fderiv ℝ (fun z => (d z).1) z v
  w.1 - (d z).2 ⬝ᵥ w.2

theorem slip_congr {d e : Z → Hb.Phase} (h : d =ᶠ[𝓝 z] e) (v : Z) :
    slip d z v = slip e z v := by
  dsimp only [slip]
  have he : (fun z => (d z).1) =ᶠ[𝓝 z] fun z => (e z).1 :=
    h.mono fun _ hx => congrArg Prod.fst hx
  rw [he.fderiv_eq, h.eq_of_nhds]

theorem slip_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {d : W → Hb.Phase} {f : Z → W}
    (hd : DifferentiableAt ℝ (fun w => (d w).1) (f z))
    (hf : DifferentiableAt ℝ f z) (v : Z) :
    slip (d ∘ f) z v = slip d (f z) (fderiv ℝ f z v) := by
  have h : fderiv ℝ (fun z => ((d ∘ f) z).1) z v =
      fderiv ℝ (fun w => (d w).1) (f z) (fderiv ℝ f z v) :=
    DFunLike.congr_fun (hd.hasFDerivAt.comp z hf.hasFDerivAt).fderiv v
  dsimp only [slip]
  rw [h]
  rfl

theorem Join.slip_eq {l r : Z → Hb.Phase} (h : Join T (l z) (r z))
    (ht : DifferentiableAt ℝ T (l z).1)
    (hl : DifferentiableAt ℝ (fun z => (l z).1) z)
    (hp : ∀ᶠ z in 𝓝 z, step T (l z).1 = (r z).1) (v : Z) :
    slip r z v = dw T (l z).1 * slip l z v := by
  have hs := (ht.hasFDerivAt.comp z hl.hasFDerivAt).prodMk hl.hasFDerivAt.snd
  have hp' : (fun z => step T (l z).1) =ᶠ[𝓝 z] fun z => (r z).1 := hp
  dsimp only [slip]
  rw [(hs.congr_of_eventuallyEq hp'.symm).fderiv]
  exact (mismatch_zero_iff _).mp h.match_angle _

variable {L : Hb.Ends → ℝ} {q : Z → Hb.Ends}

theorem slip_launch (hq : DifferentiableAt ℝ q z) (v : Z) :
    slip (Hb.launch L ∘ q) z v = Hb.pair (Hb.launch L (q z)) (fderiv ℝ q z v) := by
  dsimp only [slip, Function.comp_apply, Hb.launch_fst]
  rw [hq.hasFDerivAt.fst.fderiv]; rfl

theorem slip_land (hL : DifferentiableAt ℝ L (q z)) (hlu : Hb.lu L (q z) ≠ 0)
    (hq : DifferentiableAt ℝ q z) (v : Z) :
    slip (Hb.land L ∘ q) z v = Hb.lu L (q z) * slip (Hb.launch L ∘ q) z v := by
  have hd := (hL.hasFDerivAt.comp z hq.hasFDerivAt).prodMk hq.hasFDerivAt.snd
  rw [slip_launch hq]
  dsimp only [slip, Function.comp_apply, Hb.land_fst]
  dsimp only [Function.comp_apply] at hd
  rw [hd.fderiv]
  exact Hb.leg_formula hlu _

/-! ## Linearized stationarity -/

def twist (T : Pos → ℝ) (p : Pos) : V 2 →L[ℝ] V 2 :=
  (fderiv ℝ (dx T) p).comp (ContinuousLinearMap.inr ..)

theorem linearized {p : Z → Pos} {η θ : Z → V 2}
    (hx : DifferentiableAt ℝ (dx T) (p z)) (hw : DifferentiableAt ℝ (dw T) (p z))
    (hp : DifferentiableAt ℝ p z) (hi : DifferentiableAt ℝ η z)
    (ho : DifferentiableAt ℝ θ z)
    (hm : ∀ᶠ y in 𝓝 z, mismatch T (p y) (η y) (θ y) = 0) (v : Z) :
    let u := fderiv ℝ p z v
    fderiv ℝ (dx T) (p z) u +
      (dw T (p z) • fderiv ℝ η z v + fderiv ℝ (dw T) (p z) u • η z) =
      fderiv ℝ θ z v := by
  have h := (hx.hasFDerivAt.comp z hp.hasFDerivAt).add
    ((hw.hasFDerivAt.comp z hp.hasFDerivAt).smul hi.hasFDerivAt)
  exact DFunLike.congr_fun (h.unique (ho.hasFDerivAt.congr_of_eventuallyEq
    (hm.mono fun _ => sub_eq_zero.mp))) v

theorem dx_split (T : Pos → ℝ) (p v : Pos) :
    fderiv ℝ (dx T) p v = v.1 • fderiv ℝ (dx T) p (1, 0) + twist T p v.2 := by
  rw [twist, ContinuousLinearMap.comp_apply, ← map_smul, ← map_add]
  congr 1
  simp

end

/-! ## Calculus of scaled delay -/

open scoped ContDiff

section

variable (T)

/-- Delay in units of the small parameter. -/
def delay (ε : ℝ) (p : Pos) : ℝ :=
  (T p - p.1) / ε

theorem delay_eq {ε : ℝ} (hε : ε ≠ 0) (p : Pos) :
    T p = p.1 + ε * delay T ε p := by
  rw [delay, mul_div_cancel₀ _ hε]
  abel

variable {T} {p : Pos}

theorem d_delay (h : DifferentiableAt ℝ T p) (ε : ℝ) (v : Pos) :
    fderiv ℝ (delay T ε) p v = (fderiv ℝ T p v - v.1) / ε := by
  have hd := (h.hasFDerivAt.sub (hasFDerivAt_id p).fst)
  have he : delay T ε = fun z => ε⁻¹ • (T z - z.1) := by
    funext z
    rw [delay, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [he]
  refine (DFunLike.congr_fun (hd.const_smul ε⁻¹).fderiv v).trans ?_
  change ε⁻¹ * (fderiv ℝ T p v - v.1) = _
  rw [div_eq_mul_inv, mul_comm]

theorem dw_delay (h : DifferentiableAt ℝ T p) {ε : ℝ} (hε : ε ≠ 0) :
    dw T p = 1 + ε * dw (delay T ε) p := by
  rw [dw, dw, d_delay h, mul_div_cancel₀ _ hε]; simp

theorem dx_delay (h : DifferentiableAt ℝ T p) {ε : ℝ} (hε : ε ≠ 0) :
    dx T p = ε • dx (delay T ε) p := by
  funext i
  rw [Pi.smul_apply, dx, dx, smul_eq_mul, d_delay h, mul_div_cancel₀ _ hε]; simp

theorem mismatch_delay (h : DifferentiableAt ℝ T p) {ε : ℝ} (hε : ε ≠ 0) (η θ : V 2) :
    ε⁻¹ • mismatch T p η θ =
      dx (delay T ε) p + ε⁻¹ • (dw T p • η - θ) := by
  rw [mismatch, dx_delay h hε, add_sub_assoc, smul_add, inv_smul_smul₀ hε]

end

/-! ## Convergence -/

section
open SmoothBranching.Extensions

variable {ι : Type*} {l : Filter ι} {Ti : ι → Pos → ℝ} {p : Pos} {m n : ℕ∞ω}

theorem tends_changeCut {ai bi : ι → Cut}
    (h : TendsCAt n l (fun i => (ai i).space) a.space p)
    (h' : TendsCAt n l (fun i => (bi i).coord) b.coord (a.space p)) :
    TendsCAt n l (fun i => changeCut (ai i) (bi i)) (changeCut a b) p :=
  (h.andThen h').fst

theorem tends_dw (h : TendsCAt n l Ti T p) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i => dw (Ti i)) (dw T) p :=
  (h.fderiv_right hm).clm_apply (tendsCAt_fixed (c := (1, 0)))

theorem tends_dx (h : TendsCAt n l Ti T p) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i => dx (Ti i)) (dx T) p :=
  .pi fun j => (h.fderiv_right hm).clm_apply (tendsCAt_fixed (c := (0, Pi.single j 1)))

theorem tends_delay (h : TendsCAt n l Ti T p) (ε : ℝ) :
    TendsCAt n l (fun i => delay (Ti i) ε) (delay T ε) p := by
  unfold delay
  simp only [div_eq_mul_inv]
  exact (h.sub tendsCAt_id.fst).mul (tendsCAt_fixed (c := ε⁻¹))

theorem cd_dx (h : ContDiffAt ℝ n T p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (dx T) p :=
  (tends_dx (h.tendsCAt (l := pure ())) hm).contDiffAt

theorem cd_dw (h : ContDiffAt ℝ n T p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (dw T) p :=
  (tends_dw (h.tendsCAt (l := pure ())) hm).contDiffAt

theorem cd_delay (h : ContDiffAt ℝ n T p) (ε : ℝ) :
    ContDiffAt ℝ n (delay T ε) p :=
  (tends_delay (h.tendsCAt (l := pure ())) ε).contDiffAt

theorem d_dx_delay (h : ContDiffAt ℝ 2 T p) {ε : ℝ} (hε : ε ≠ 0) :
    fderiv ℝ (dx T) p = ε • fderiv ℝ (dx (delay T ε)) p := by
  have h₁ := cd_dx (cd_delay h ε) (m := 1) (by decide)
  have hd := (h₁.differentiableAt (by decide)).hasFDerivAt.const_smul ε
  refine (hd.congr_of_eventuallyEq ?_).fderiv
  exact (h.eventually (by simp)).mono fun _ hq => dx_delay (hq.differentiableAt (by decide)) hε

theorem twist_delay (h : ContDiffAt ℝ 2 T p) {ε : ℝ} (hε : ε ≠ 0) :
    twist T p = ε • twist (delay T ε) p := by
  rw [twist, twist, d_dx_delay h hε]; rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
