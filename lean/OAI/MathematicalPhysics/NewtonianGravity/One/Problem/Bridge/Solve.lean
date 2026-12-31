module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge.Prepare
import OAI.MathematicalPhysics.NewtonianGravity.Fiber
import OAI.MathematicalPhysics.NewtonianGravity.One.Jac

noncomputable section

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge

open Filter
open scoped Topology
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastVolume

set_option maxSynthPendingDepth 3

open Module (finrank)

/-! ## Two block identities -/

section

variable {K M T B : Type}
  [FastBox K] [FastVolume K] [FastBox T] [FastVolume T]
  [FastBox M] [FastVolume M] [FastBox B] [FastVolume B]

open ContinuousLinearMap in
private lemma jac_minor (hd : finrank ℝ K = finrank ℝ T)
    (H : T × B →L[ℝ] K × M) (A : K →L[ℝ] T × B) (L : B →L[ℝ] M)
    (ha : ∀ u, H (A u) = (u, 0)) (hl : ∀ v, (H (0, v)).2 = L v) :
    jac H * jac ((fst ℝ T B).comp A) = jac L := by
  -- Multiply H by [A inr]. Both this and the product are triangular.
  let R : K × B →L[ℝ] T × B := A.coprod (inr ℝ T B)
  have hr : jac R = jac ((fst ℝ T B).comp A) := by
    rw [jac_lower_triangular hd R ((fst ℝ T B).comp A) (.id ℝ B), jac_id, mul_one]
    · simp [R]
    · simp [R]
  rw [← hr, ← jac_comp (by simp [hd])]
  by_cases hm : finrank ℝ B = finrank ℝ M
  · rw [jac_upper_triangular hm _ (.id ℝ K) L, jac_id, one_mul]
    · simp [R, ha, show ((0, 0) : T × B) = 0 from rfl]
    · simp [R, ha, hl]
  · rw [jac_of_finrank_ne hm, jac_of_finrank_ne (by simpa using hm)]

private lemma jac_constraint (hd : finrank ℝ K = finrank ℝ T)
    {h : T × B → K × M} {f : K → T × B} {u : K} {m : B → M} (c : M)
    (hf : DifferentiableAt ℝ f u)
    (hh : DifferentiableAt ℝ h (f u))
    (hu : ∀ᶠ w in 𝓝 u, h (f w) = (w, 0))
    (hm : ∀ y, (h ((f u).1, y)).2 = m y - c) :
    jac (fderiv ℝ h (f u)) * jac (fderiv ℝ (fun w => (f w).1) u) =
      jac (fderiv ℝ m (f u).2) := by
  rw [hf.hasFDerivAt.fst.fderiv]
  apply jac_minor hd
  · have hid := (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (0 : M) u)
    have eq := (hh.hasFDerivAt.comp u hf.hasFDerivAt).unique (hid.congr_of_eventuallyEq hu)
    exact DFunLike.congr_fun eq
  · have d := (hh.hasFDerivAt.comp (f := fun y => ((f u).1, y)) (f u).2
      ((hasFDerivAt_const (f u).1 _).prodMk (hasFDerivAt_id _))).snd.add_const c
    have dm := d.congr_of_eventuallyEq (f₁ := m) (.of_forall fun y => by
      change m y = (h ((f u).1, y)).2 + c
      rw [hm, sub_add_cancel])
    intro y
    rw [dm.fderiv]
    rfl

variable {A : Type} [FastBox A] [FastVolume A]

private def scaleParam (r : ℝ) : A × B × K →L[ℝ] (A × B) × K :=
  (ContinuousLinearEquiv.prodAssoc ℝ A B K).symm.toContinuousLinearMap.comp
    ((r • ContinuousLinearMap.id ℝ A).prodMap (ContinuousLinearMap.id ℝ (B × K)))

private lemma jac_scaleParam {r : ℝ} (hr : 0 < r) :
    jac (scaleParam r : A × B × K →L[ℝ] (A × B) × K) = r ^ finrank ℝ A := by
  rw [scaleParam, jac_comp rfl, jac_symm, jac_prodAssoc, jac_prodMap, jac_smul,
    abs_of_pos hr, jac_id, jac_id, mul_one, mul_one, inv_one, one_mul]

private lemma recording (hd : finrank ℝ K = finrank ℝ T) {r : ℝ} (hr : 0 < r)
    {f : (A × B) × K → T} {g : (A × B) × T → M} {p : A × B × K}
    (hf : DifferentiableAt ℝ f (scaleParam r p))
    (hg : DifferentiableAt ℝ g ((scaleParam r p).1, f (scaleParam r p))) :
    let recd := (g ∘ fun x => (x.1, f x)) ∘ scaleParam r
    DifferentiableAt ℝ recd p ∧ jac (fderiv ℝ recd p) =
      jac (fderiv ℝ g ((scaleParam r p).1, f (scaleParam r p))) *
        jac (fderiv ℝ (fun k => f ((scaleParam r p).1, k)) (scaleParam r p).2) *
        r ^ finrank ℝ A := by
  dsimp only
  have hs := (scaleParam r).differentiableAt (x := p)
  have hl := differentiableAt_fst.prodMk hf
  have hm := DifferentiableAt.comp (f := fun x => (x.1, f x)) _ hg hl
  refine ⟨hm.comp p hs, ?_⟩
  rw [jac_fderiv_comp (by simp [add_assoc]) hm hs,
      jac_fderiv_comp (f := fun x => (x.1, f x)) (by simp [hd]) hg hl,
      jac_fderiv_fst_prod hf, (scaleParam r).fderiv, jac_scaleParam hr]

end

/-! ## Solve at the true energy

Angular momentum can vary in `Param`. For local calculations we assume
agreement and consistency of forward and reverse solves (`Pass`), together
with precise half-flight properties.
-/

variable {P : Problem}

local notation "J" => Biv P.D.d
local notation "C" => Seat P.D.p P.D.d
local notation "K" => Key P.D.d
local notation "T" => Ticket P.D.d
local notation "U" => Param P.D
local notation "X" => Vars P.D
local notation "M" => Middle P.D.Ext P.D.d

section

variable (b : P.Bridge) (s : Side) (n : ℕ)

abbrev work := b.solve s n b.energy

/-- Arguments for this half flight and the opposite one. -/
def here (u : U) : Half.Args P.D := (b.energy s, u.1, (b.work s n u).1)
def there (u : U) : Half.Args P.D := (b.energy s.flip, (b.work s n u).2)

/-- Turn to opposite parameters. -/
def turn (u : U) : U := ((b.work s n u).2.1, u.1.2.beta, u.2.2)

/-- Reverse solution candidate. -/
def back (u : U) : X := ((b.work s n u).2.2, u.1, (b.work s n u).1)

def Works (u : U) : Prop :=
  b.constraint s n b.energy u.1 (b.work s n u) = (u.2, 0)

structure Ready (g : Gr P.D.d) (u : U) : Prop where
  works : b.Works s n u
  valid : (b.half s).Valid g (b.here s n u) n
  solution : DifferentiableAt ℝ (b.work s n) u
  constraint : DifferentiableAt ℝ (b.constraint s n b.energy u.1) (b.work s n u)
  z : DifferentiableAt ℝ (b.half s).z (b.here s n u)
  middle : DifferentiableAt ℝ ((b.half s).middle n) (b.here s n u)

structure Pass (g : Gr P.D.d) (u : U) : Prop extends Ready b s n g u where
  other : b.Ready s.flip n g (b.turn s n u)
  reverse : b.work s.flip n (b.turn s n u) = b.back s n u

/-! ### Consequences -/

variable {b s n} {u : Param P.D} {g : Gr P.D.d}

private lemma Works.key (h : b.Works s n u) :
    b.key s (b.work s n u) = u.2 := congrArg Prod.fst h

private lemma Works.middle (h : b.Works s n u) :
    (b.half s.flip).middle n (b.there s n u) = (b.half s).middle n (b.here s n u) :=
  sub_eq_zero.mp (congrArg Prod.snd h)

private lemma Works.reverse (h : b.Works s n u) :
    b.constraint s.flip n b.energy (b.turn s n u).1 (b.back s n u) =
      ((b.turn s n u).2, 0) := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · have e := congrArg Prod.snd h.key
    cases s <;> exact e
  · cases s <;> exact sub_eq_zero.mpr h.middle.symm

lemma Pass.here_turn (h : b.Pass s n g u) :
    b.here s.flip n (b.turn s n u) = b.there s n u := by
  rw [here, h.reverse]; rfl

private lemma Pass.middle_eq (h : b.Pass s n g u) :
    (b.half s).middle n (b.here s n u) =
      (b.half s.flip).middle n (b.here s.flip n (b.turn s n u)) := by
  rw [h.here_turn, h.works.middle]

lemma Pass.endpoint (h : b.Pass s n g u) (hk : K.Spec) :
    (b.half s).endpoint n (b.here s n u) =
      (b.half s.flip).endpoint n (b.here s.flip n (b.turn s n u)) := by
  have m := h.middle_eq
  rw [Half.middle_def, Half.middle_def, half_dep, half_dep] at m
  have hv := h.valid
  have hv' := h.other.valid
  refine (hk.reports P.t P.m_pos b.d.L_pos b.d.V_pos P.D.hd).unique
    hv.good hv'.good hv.axis_ne hv'.axis_ne ?_ m
  rw [hv.H, hv'.H]
  change (b.q s).e * (b.q s).V ^ 2 = (b.q s.flip).e * (b.q s.flip).V ^ 2
  rw [Query.e_mul, Query.e_mul]
  cases s <;> rfl

/-! ### Physical parametrization -/

variable (b s n)

private def physParam : J × Booking P.D →L[ℝ] U :=
  scaleParam ((b.q s).V / (b.q s).L)

private lemma physParam_actual (x : Booking P.D) :
    b.physParam s (b.d.x.J, x) = b.actual s x.1 x.2 := by cases s <;> rfl

private def record (p : J × Booking P.D) : M :=
  (b.half s).middle n (b.here s n (b.physParam s p))

private def switch (p : J × Booking P.D) : Booking P.D :=
  let v := b.turn s n (b.physParam s p)
  (v.1.2, v.2)

private lemma switch_actual (x : Booking P.D) :
    b.switch s n (b.d.x.J, x) = b.flip s n x := by rw [switch, physParam_actual]; rfl

variable {b s n}

private lemma Pass.switch_param {p : J × Booking P.D}
    (h : b.Pass s n g (b.physParam s p)) (hk : K.Spec) :
    b.physParam s.flip (p.1, b.switch s n p) = b.turn s n (b.physParam s p) := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  have law := congrArg P.m.J (h.endpoint hk)
  rw [h.valid.J, h.other.valid.J] at law
  let r (q : P.Query) := q.V / q.L
  have hr (q : P.Query) : r q ≠ 0 := (div_pos q.V_pos q.L_pos).ne'
  let v := b.turn s n (b.physParam s p)
  rw [← inv_div, ← inv_div ((b.half s.flip).q.V)] at law
  change (r (b.q s))⁻¹ • (r (b.q s) • p.1) = (r (b.q s.flip))⁻¹ • v.1.1 at law
  rw [inv_smul_smul₀ (hr _)] at law
  change r (b.q s.flip) • p.1 = v.1.1
  rw [law, smul_inv_smul₀ (hr _)]

variable {c : Seat P.D.p P.D.d} {η : Key P.D.d}

private lemma Pass.turn_actual (h : b.Pass s n g (b.actual s c η)) (hk : K.Spec) :
    b.turn s n (b.actual s c η) =
      b.actual s.flip (b.flip s n (c, η)).1 (b.flip s n (c, η)).2 := by
  have hp : b.Pass s n g (b.physParam s (b.d.x.J, (c, η))) := by rwa [physParam_actual]
  have he := hp.switch_param hk
  rw [switch_actual, physParam_actual, physParam_actual] at he
  exact he.symm

private lemma Pass.record_switch {p : J × Booking P.D} (h : b.Pass s n g (b.physParam s p))
    (hk : K.Spec) :
    b.record s n p = b.record s.flip n (p.1, b.switch s n p) := by
  rw [record, record, h.switch_param hk]
  exact h.middle_eq

private lemma Ready.diff_switch {p : J × Booking P.D} (h : b.Ready s n g (b.physParam s p)) :
    DifferentiableAt ℝ (b.switch s n) p :=
  let hd := h.solution
  let hx := (b.physParam s).differentiableAt (x := p)
  (hd.comp p hx).snd.fst.snd.prodMk (hx.fst.snd.snd.prodMk hx.snd.snd)

/-- Compression to the ticket fiber. -/
private def compression (b : P.Bridge) (s : Side) (n : ℕ) (c : C) (η : K) :=
  jac (fderiv ℝ (b.ticketAt s n c) η)

private lemma Ready.slice (h : b.Ready s n g (b.actual s c η)) :
    DifferentiableAt ℝ (fun k => b.work s n (b.actual s c k)) η :=
  h.solution.comp
    (f := fun k => b.actual s c k) _ ((differentiableAt_const _).prodMk differentiableAt_id)

private lemma Ready.D_eq (h : b.Ready s n g (b.actual s c η)) :
    b.D s n c η = jac ((b.half s).dz (b.args s n (c, η))) * b.compression s n c η :=
  have hm : DifferentiableAt ℝ (b.terminal s c) (b.ticketAt s n c η) :=
    h.z.comp
      (f := fun t => ((b.q s).e, ((b.q s).ang, c), t)) _
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
  jac_fderiv_comp (f := b.ticketAt s n c) (key_dim P.D) hm h.slice.fst

private def midFactor (b : P.Bridge) :=
  Middle.density P.D.Ext P.D.d b.d.L b.d.V

private lemma midFactor_pos (b : P.Bridge) : 0 < b.midFactor :=
  mul_pos (pow_pos (div_pos b.d.L_pos b.d.V_pos) _) (pow_pos (inv_pos.mpr b.d.V_pos) _)

private def mapMid (b : P.Bridge) (s : Side) (n : ℕ) (x : Base P.D × T) :=
  (b.half s).middle n ((b.q s).e, x)

/-- Flux read via the middle. -/
private lemma Ready.recording (h : b.Ready s n g (b.actual s c η)) :
    DifferentiableAt ℝ (b.record s n) (b.d.x.J, (c, η)) ∧
    b.midFactor * jac (fderiv ℝ (b.record s n) (b.d.x.J, (c, η))) = b.rate s n (c, η) := by
  let p : J × Booking P.D := ((b.q s).x.J, (c, η))
  have px : (b.d.x.J, (c, η)) = p := by cases s <;> rfl
  rw [px]
  let x := b.args s n (c, η)
  let r := (b.q s).V / (b.q s).L
  have hm : DifferentiableAt ℝ (b.mapMid s n) x.2 :=
    h.middle.comp (f := fun y => ((b.q s).e, y)) _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hr : 0 < r := div_pos (b.q s).V_pos (b.q s).L_pos
  have hrj : finrank ℝ J = bivDim P.D.d := by simp [Biv, V]
  have hd : DifferentiableAt ℝ (b.record s n) p ∧
      jac (fderiv ℝ (b.record s n) p) =
        jac (fderiv ℝ (b.mapMid s n) x.2) * b.compression s n c η * r ^ finrank ℝ J :=
    Bridge.recording (p := p) (f := fun v => (b.work s n v).1) (g := b.mapMid s n)
      (key_dim P.D) hr h.solution.fst hm
  refine ⟨hd.1, ?_⟩
  let en := (b.q s).enc (b.p s)
  let ρ := en.rho (b.q s).e (b.q s).ang c
  have hm' : b.midFactor * jac (fderiv ℝ (b.mapMid s n) x.2) =
      (en.fullFactor * ρ) * jac ((b.half s).dz x) := by
    have h' := h.valid.density
    rw [half_dep] at h'
    exact h'
  rw [hd.2, hrj, ← mul_assoc, ← mul_assoc, hm']
  change _ = en.fullFactor * r ^ bivDim P.D.d * ρ * b.D s n c η
  rw [h.D_eq]
  ac_rfl

private lemma reparam
    {E F G : Type} [FastBox E] [FastVolume E] [FastBox F] [FastVolume F]
    [FastBox G] [FastVolume G]
    {p : E × F} {f : E × F → F} {r r' : E × F → G} {m a a' : ℝ}
    (hr : DifferentiableAt ℝ r p ∧ m * jac (fderiv ℝ r p) = a)
    (hr' : DifferentiableAt ℝ r' (p.1, f p) ∧ m * jac (fderiv ℝ r' (p.1, f p)) = a')
    (hf : DifferentiableAt ℝ f p)
    (he : r =ᶠ[𝓝 p] (r' ∘ fun x => (x.1, f x))) :
    a = a' * jac (fderiv ℝ (fun y => f (p.1, y)) p.2) := by
  have hl := differentiableAt_fst.prodMk hf
  rw [← hr.2, ← hr'.2, he.fderiv_eq,
      jac_fderiv_comp (f := fun x => (x.1, f x)) rfl hr'.1 hl,
      jac_fderiv_fst_prod hf, mul_assoc]

private lemma flux (hk : K.Spec)
    (h : ∀ᶠ v in 𝓝 (b.actual s c η), b.Pass s n g v) :
    b.rate s n (c, η) =
      b.rate s.flip n (b.flip s n (c, η)) * jac (fderiv ℝ (b.flip s n) (c, η)) := by
  have h₁ := h.self_of_nhds
  have h₂ := h₁.other
  rw [h₁.turn_actual hk] at h₂
  let p := (b.d.x.J, (c, η))
  have h' : ∀ᶠ z in 𝓝 p, b.Pass s n g (b.physParam s z) :=
    (b.physParam s).continuous.continuousAt.eventually (by
      dsimp only [p]
      rwa [physParam_actual])
  have he : b.flip s n = fun x => b.switch s n (p.1, x) :=
    funext fun x => (b.switch_actual s n x).symm
  conv_rhs => rhs; rw [he]
  refine reparam h₁.recording (r' := b.record s.flip n) ?_
    h'.self_of_nhds.diff_switch (h'.mono fun _ hp => hp.record_switch hk)
  rw [switch_actual]
  exact h₂.recording

/-! ### Compression formula -/

/-- Constraint Jacobian on unknowns. -/
private def cost (b : P.Bridge) (s : Side) (n : ℕ) (a : Base P.D) (x : X) :=
  jac (fderiv ℝ (b.constraint s n b.energy a) x)

private def localDet (b : P.Bridge) (s : Side) (x : Half.Args P.D) :=
  jac ((b.half s).dz x)

private def localWeight (b : P.Bridge) (s : Side) (x : Half.Args P.D) :=
  (b.half s).r.rho x.1 x.2.1.1 x.c

private lemma D_formula (h : ∀ᶠ v in 𝓝 (b.actual s c η), b.Pass s n g v) :
    let u := b.actual s c η
    let x := b.here s n u
    let y := b.there s n u
    b.D s n c η * b.cost s n u.1 (b.work s n u) * b.midFactor =
      b.localDet s x * b.localDet s.flip y * (b.half s.flip).r.fullFactor *
        b.localWeight s.flip y := by
  intro u x y
  have hp := h.self_of_nhds
  have hc : b.cost s n u.1 (b.work s n u) * b.compression s n c η =
      jac (fderiv ℝ (b.mapMid s.flip n) y.2) := by
    refine jac_constraint (m := b.mapMid s.flip n) (key_dim P.D)
      ((b.half s).middle n x) hp.slice hp.constraint ?_ (fun _ => rfl)
    have hd : ContinuousAt (b.actual s c) η := continuousAt_const.prodMk continuousAt_id
    exact (hd.eventually h).mono fun _ hv => hv.works
  have hy : b.midFactor * jac (fderiv ℝ (b.mapMid s.flip n) y.2) =
      (b.half s.flip).r.fullFactor * b.localWeight s.flip y * b.localDet s.flip y := by
    have hy := hp.other.valid.density
    rw [half_dep, hp.here_turn] at hy
    exact hy
  have he : b.D s n c η = b.localDet s x * b.compression s n c η := hp.D_eq
  rw [he, mul_assoc (b.localDet ..), mul_comm (b.compression ..), hc, mul_assoc,
    mul_comm _ b.midFactor, hy]
  ac_rfl

private lemma jac_cont {E F G : Type} [FastBox E] [FastVolume E] [FastBox F] [FastVolume F]
    [FastBox G] [FastVolume G] {f : E × F → G} {p : E × F} (hf : ContDiffAt ℝ 1 f p) :
    ContinuousAt (fun x : E × F => jac (fderiv ℝ (fun y => f (x.1, y)) x.2)) p := by
  have h := (contDiffAt_fst.prodMk hf).continuousAt_fderiv one_ne_zero
  refine (continuous_jac.continuousAt.comp h).congr ?_
  exact (hf.eventually (by decide)).mono fun _ hx => jac_fderiv_fst_prod
    (hx.differentiableAt one_ne_zero)

private lemma exact_of_pass (hk : K.Spec)
    (h : ∀ᶠ v in 𝓝 (b.actual s c η), b.Pass s n g v)
    (hd : 0 < b.D s n c η)
    (hz : ContDiffAt ℝ 1 (fun x : Booking P.D => b.z s n x.1 x.2) (c, η))
    (hf : DifferentiableAt ℝ (b.flip s n) (c, η)) :
    b.Exact s n c η := by
  have hp := h.self_of_nhds
  have hb := congrArg Prod.fst hp.works.key
  have hrev := hp.reverse
  rw [hp.turn_actual hk] at hrev
  have hend := hp.endpoint hk
  rw [hp.turn_actual hk] at hend
  have hdz := hz.differentiableAt one_ne_zero
  refine ⟨hb, ?_, hend, differentiableAt_fst.prodMk hdz, hf, jac_cont hz, hd,
    jac_fderiv_fst_prod hdz, flux hk h⟩
  have hac := congrArg (fun x : X => x.2.1.2) hrev
  exact Prod.ext hac (Prod.ext hb rfl)

end

/-! ## The tame solve -/

variable {α : Type} (l : Filter α) (b : α → P.Bridge)

local notation "A" => fun i => Query.a (d (b i))
local notation "W" => fun i => Query.w (d (b i))

variable (s : Side) (n : α → ℕ) (e : α → Side → ℝ) (g : α → Gr P.D.d)

def origin (P : Problem) (g : Gr P.D.d) : Param P.D :=
  (base P g, 0)

-- Keep the scale etc. abstract in unification.
attribute [local irreducible] Moderate Half.ticket Half.refCount Query.a

variable {l b s n e g}
local notation "p₀" => fun i => origin P (g i)

lemma Scene.param (h : Scene l b g) : Moderate l A p₀ :=
  h.base.prod (.const 0)

namespace Roster

variable (h : Roster l b g n) (H : Env P) (f : Fuel l b e) (s : Side)
  {u : α → Param P.D}

local notation "x₀" => fun i => Bridge.start (b i) s (g i)
local notation "solveFn" => fun i => solve (b i) s (n i) (e i)

private def target (u : U) : Base P.D × Goal P.D := (u.1, u.2, 0)

private lemma solve_as (b : P.Bridge) (s : Side) (n : ℕ) (e : Side → ℝ) (u : U) :
    b.solve s n e u =
      inverseNear (b.constraint s n e u.1) (b.start s u.1.2.gr) (u.2, 0) := by
  rw [solve_def]; rfl

private lemma guess_adj (d : Adjacent l A u p₀) :
    Adjacent l A (fun i => (b i).start s (u i).1.2.gr) x₀ :=
  .prod .refl (.prod (.prod .refl (.prod (d.fst.snd.fst.fst.prod .refl) .refl)) .refl)

include h H f

private lemma goal :
    Within l A W (fun i => target (p₀ i)) (fun i => ((p₀ i).1,
      (b i).constraint s (n i) (e i) (p₀ i).1 (x₀ i))) :=
  .prod .refl (Within.zero (h.residual H f s)).symm

/-- Local solve: it works and stays near. -/
lemma solved (d : Adjacent l A u p₀) :
    Adjacent l A (fun i => solveFn i (u i)) x₀ ∧
    ∀ᶠ i in l, (b i).constraint s (n i) (e i) (u i).1
      (solveFn i (u i)) = ((u i).2, 0) := by
  have d' : Adjacent l A (fun i => target (u i)) (fun i => target (p₀ i)) :=
    d.fst.prod (d.snd.prod .refl)
  simp only [solve_as]
  have z := (h.family H f s).solve
    (d'.trans ((h.goal H f s).adj h.tiny_w)).sub (guess_adj s d).sub
  exact z

/-- Smooth implicit solve, using a nearby guess as the root selector. -/
lemma solution : Tracks 3 l A p₀ solveFn x₀ := by
  have hu := Tame.id (k := 3) h.param
  have hy : Tame 3 l A p₀ (fun _ => target) :=
    hu.fst.prod (hu.snd.prod (.const (.const 0)))
  let r i (u : U) := (b i).start s u.1.2.gr
  have dg := guess_adj (b := fun p : α × U => b p.1) (g := fun p => g p.1) s
    (adjacent_micro (l := l) (a := A) (x := p₀))
  have z := (h.family H f s).implicit (r := r) hy
    ((h.goal H f s).adj h.tiny_w).sub dg.sub
  exact ⟨z.congr (.of_forall fun _ => (solve_as ..).symm), (h.solved H f s .refl).1⟩

lemma unique (d : Adjacent l A u p₀)
    {x} (dx : Adjacent l A x x₀)
    (hx : ∀ᶠ i in l, (b i).constraint s (n i) (e i) (u i).1 (x i) = ((u i).2, 0)) :
    ∀ᶠ i in l, solveFn i (u i) = x i := by
  obtain ⟨du, hu⟩ := h.solved H f s d
  have hf := ((h.family H f s).move (d.fst.prod dx).sub).fiber
  have eq := hf.unique (du.trans dx.symm).sub
    ((hu.and hx).mono fun _ he => he.1.trans he.2.symm)
  exact eq

/-- Displacement on width scale. -/
lemma bound (d : Within l A W u p₀) :
    Within l A W (fun i => solveFn i (u i)) x₀ := by
  have dt := d.adj h.tiny_w
  obtain ⟨du, hu⟩ := h.solved H f s dt
  have d' : Within l A W (fun i => target (u i)) (fun i => target (p₀ i)) :=
    d.fst.prod (d.snd.prod .refl)
  have e' : Within l A W _ _ := Within.prod (.refl (x := fun i => (u i).1)) (.of_eventuallyEq hu)
  have hl := (h.family H f s).augment.lips (dt.fst.prod du).sub
  exact (hl.2.trans (e'.trans (d'.trans (h.goal H f s))).sub).snd

variable {E : Type} [FastBox E] {z : α → E} {p : α → E → Param P.D}

lemma trial (dp : Tracks 3 l A z p p₀) :
    Trial l b g n e s z (fun i y => (p i y).1) (fun i y => solveFn i (p i y)) :=
  ⟨h, f, dp.fst, dp.trans (h.solution H f s)⟩

lemma fits (dp : Tracks 3 l A z p p₀) {v} :
    Trial.Fits l b n e s z v (fun i y => (p i y).1) (fun i y => solveFn i (p i y)) := by
  have sh := (h.reindex micro_fst).solved H (f.reindex micro_fst) s dp.adj_micro
  exact Shadows.of_eq (sh.2.mono fun _ he => sub_eq_zero.mp (congrArg Prod.snd he))

end Roster

/-! ## Consistency of solves for true energy -/

local notation "hh" s => fun i => Bridge.half (b i) s
local notation "rf" s => fun i => Half.ref ((hh s) i) (g i)

namespace Roster

variable (h : Roster l b g n) (H : Env P) {u : α → Param P.D}
include h H

private lemma displacements (s) (d : Adjacent l A u p₀) :
    Adjacent l A (fun i => (b i).here s (n i) (u i)) (rf s) ∧
    Adjacent l A (fun i => (b i).there s (n i) (u i)) (rf s.flip) :=
  have dz := (h.solved H h.fuel s d).1
  have de t := Adjacent.zero (h.energy t)
  ⟨(de s).prod (d.fst.prod dz.fst), (de s.flip).prod dz.snd⟩

private lemma ready (s) (d : Adjacent l A u p₀) :
    ∀ᶠ i in l, (b i).Ready s (n i) (g i) (u i) := by
  obtain ⟨dx, he⟩ := h.solved H h.fuel s d
  have nh := h.near s (h.displacements H s d).1.sub
  have sh := ((h.family H h.fuel s).move (d.fst.prod dx).sub).fiber.tame.diff
  have fe := H.half.flight nh (h.countNear s)
  filter_upwards [he, fe.valid, ((h.solution H h.fuel s).tame.move d.sub).diff, sh,
    (H.half.estimates nh).z.diff, fe.middle.diff]
  exact fun _ he hv hu sh hz hm => ⟨he, hv, hu, sh, hz, hm⟩

private lemma pass (s) (d : Adjacent l A u p₀) :
    ∀ᶠ i in l, (b i).Pass s (n i) (g i) (u i) := by
  have dx := (h.solved H h.fuel s d).1
  have dv : Adjacent l A (fun i => (b i).turn s (n i) (u i)) p₀ :=
    dx.snd.fst.prod (d.fst.snd.snd.prod d.snd.snd)
  have hb : Adjacent l A (fun i => (b i).back s (n i) (u i))
      (fun i => (b i).start s.flip (g i)) := by
    cases s <;> exact dx.snd.snd.prod (d.fst.prod dx.fst)
  have hr := h.ready H s d
  have he := h.unique H h.fuel s.flip dv hb (hr.mono fun _ hi => hi.works.reverse)
  filter_upwards [hr, h.ready H s.flip dv, he]
  exact fun _ r r' e => ⟨r, r', e⟩

/-- At true energy, reversing parameters gives the same flight by uniqueness.
This works also varying parameters locally, so one can differentiate the
physical relations. -/
lemma pass_nhds (s) (d : Adjacent l A u p₀) :
    ∀ᶠ i in l, ∀ᶠ v in 𝓝 (u i), (b i).Pass s (n i) (g i) v :=
  eventually_micro_center (a := A) ((h.reindex micro_fst).pass H s
    (adjacent_micro.trans (d.reindex micro_fst)))

end Roster

/-! ## Jacobian estimates

Normalize by the expected scale. Replace each factor in D_formula by its reference value,
a moderate unit (grouping and normalizing the constant scaling terms first).
-/

section

private def CloseUnit (l : Filter α) (a x y : α → ℝ) : Prop :=
  ModUnit l a y ∧ Tiny l a (fun i => x i - y i)

variable {a x y x' y' : α → ℝ}

private lemma CloseUnit.unit (h : CloseUnit l a x y) : ModUnit l a x := by growth [h.1, h.2]

private lemma CloseUnit.mul (h : CloseUnit l a x y) (k : CloseUnit l a x' y') :
    CloseUnit l a (fun i => x i * x' i) (fun i => y i * y' i) := by
  constructor
  · growth [h.1, k.1]
  · exact ((h.2.mul k.unit.moderate).add
      (h.1.moderate.mul_tiny k.2)).congr (.of_forall fun _ => by ring)

private lemma CloseUnit.inv (h : CloseUnit l a x y) :
    CloseUnit l a (fun i => (x i)⁻¹) (fun i => (y i)⁻¹) := by
  constructor
  · growth [h.1]
  · refine ((h.2.symm.mul h.unit.moderate_inv).mul h.1.moderate_inv).congr ?_
    filter_upwards [h.unit.ne_zero, h.1.ne_zero]
    intro i hx hy
    field_simp

private lemma CloseUnit.ratio (h : CloseUnit l a x y) (h' : CloseUnit l a x' y) :
    Tiny l a (fun i => x i / x' i - 1) := by
  refine (h.mul h'.inv).2.congr ?_
  filter_upwards [h.1.ne_zero] with i hi
  rw [div_eq_mul_inv, mul_inv_cancel₀ hi]

private lemma CloseUnit.congr (h : CloseUnit l a x y) (he : x =ᶠ[l] x') :
    CloseUnit l a x' y :=
  ⟨h.1, h.2.congr (he.mono fun i hi =>
      congrArg (· - y i) hi)⟩

-- Last-block Jacobian with reassociation.
private lemma last_tame {E F G R : Type} [FastBox E] [FastBox F] [FastBox G]
    [FastBox R] [FastVolume G] [FastVolume R]
    {z : α → E × F × G → R} {c c' : α → E × F × G}
    (dz : α → E × F × G → G →L[ℝ] R)
    (hz : Tame 3 l a c z) (hm : Moderate l a c)
    (hi : ModIso l a (fun i => dz i (c i)))
    (he : dz = fun i p => fderiv ℝ (fun t => z i (p.1, p.2.1, t)) p.2.2)
    (d : Tiny l a (fun i => c' i - c i)) :
    CloseUnit l a (fun i => jac (dz i (c' i))) (fun i => jac (dz i (c i))) := by
  subst dz
  let c₀ i := (((c i).1, (c i).2.1), (c i).2.2)
  let c₁ i := (((c' i).1, (c' i).2.1), (c' i).2.2)
  have m : Moderate l a c₀ := (hm.fst.prod hm.snd.fst).prod hm.snd.snd
  have d' : Tiny l a (fun i => c₁ i - c₀ i) :=
    (d.fst.prod d.snd.fst).prod d.snd.snd
  have t := Tame.id (k := 3) m
  have jt := (t.fst.fst.prod (t.fst.snd.prod t.snd))
  have det := (jt.trans hz).partial_right.jac hi
  exact ⟨hi.jac, det.tiny d'⟩

end

namespace Roster

variable (h : Roster l b g n) (H : Env P)
include h H

private lemma det (s : Side) {x : α → Half.Args P.D}
    (d : Adjacent l A x (rf s)) :
    CloseUnit l A (fun i => (b i).localDet s (x i)) (fun i => (b i).localDet s ((rf s) i)) := by
  have hm := (h.family H h.fuel s).source
  have hc : Moderate l A (rf s) := (Moderate.const 0).prod (hm.fst.prod hm.snd.fst)
  have e := h.toScene.estimates H s
  have sub := h.subscale s
  exact last_tame (fun i => ((hh s) i).dz) (e.z.scale sub) hc (e.dz.scale sub) rfl d.sub

private lemma weight (s : Side) {x : α → Half.Args P.D}
    (d : Adjacent l A x (rf s)) :
    CloseUnit l A (fun i => (b i).localWeight s (x i))
      (fun i => (b i).localWeight s ((rf s) i)) := by
  have batch : Seating.Batch l (fun i => (b i).q s) (fun i => (b i).p s) g :=
    ⟨(h.active s).query, (h.active s).panel, h.mem.mono fun _ hx => Half.subset_box _ hx⟩
  have q := H.input.tame batch
  exact ⟨q.unit.scale (h.subscale s), (q.rho.scale (h.subscale s)).tiny
    (x' := fun i => ((x i).1, (x i).2.1)) (d.fst.prod d.snd.fst).sub⟩

private lemma cost_tracks (s : Side) {u : α → Base P.D × X}
    (d : Adjacent l A u (fun i => (base P (g i), (b i).start s (g i)))) :
    CloseUnit l A (fun i => (b i).cost s (n i) (u i).1 (u i).2)
      (fun i => (b i).cost s (n i) (base P (g i)) ((b i).start s (g i))) := by
  have p := (h.family H h.fuel s)
  exact ⟨p.regular.jac, (p.tame.partial_right.jac p.regular).tiny d.sub⟩

omit h H

private def full (q : P.Query) :=
  q.L ^ (P.D.d * P.D.p) / q.V ^ (P.D.d * (P.D.p + 2) - 1)

private lemma full_regular : Regular (P := P) full :=
  (P.L_regular.pow _).div (P.V_regular.pow _)

private lemma mid_full (b : P.Bridge) :
    b.midFactor * b.d.L⁻¹ ^ P.D.d = full b.d := by
  have hd : P.D.d * (P.D.p + 2) - 1 = P.D.d * (P.D.p + 1) + (P.D.d - 1) := by
    have := P.D.two_le
    rw [show P.D.p + 2 = (P.D.p + 1) + 1 by rfl, Nat.mul_succ]
    omega
  have hL := b.d.L_pos
  have hV := b.d.V_pos
  rw [full, hd, midFactor, Middle.density, Fintype.card_fin, Nat.mul_succ,
    div_pow, inv_pow, inv_pow, pow_add, pow_add, pow_add]
  field_simp
  exact pow_add ..

include h

private lemma ratio (s : Side) :
    ModUnit l A (fun i => full ((b i).q s) / full (b i).d) := by
  growth [h.toBatch.compare s full_regular, fun i => full_regular.pos (b i).d]

private def reference (b : P.Bridge) (s : Side) (n : ℕ) (g : Gr P.D.d) : ℝ :=
  let x := (b.half s).ref g
  let y := (b.half s.flip).ref g
  b.localDet s x * b.localDet s.flip y * b.localWeight s.flip y *
    (full (b.q s.flip) / full b.d) *
      (b.cost s n (base P g) (b.start s g))⁻¹

omit h in
private lemma cancel (D x y c m F σ : ℝ) (eq : D * c * m = x * F * y)
    (hc : c ≠ 0) (hm : 0 < m) (hs : 0 < σ) :
    x * y * (F / (m * σ)) * c⁻¹ = D / σ := by
  field_simp
  linear_combination -eq

variable {c : α → Seat P.D.p P.D.d} {η : α → Key P.D.d}

local notation "σ" => fun i => (Query.L (d (b i)))⁻¹ ^ P.D.d

local notation "u" => fun i => Bridge.actual (b i) s (c i) (η i)
local notation "p" => fun i => (c i, η i)

lemma actual_tracks (d : Adjacent l A u p₀) :
    Tracks 3 l A p (fun i x => (b i).actual s x.1 x.2) p₀ :=
  have m := d.moderate h.param
  have id := Tame.id (k := 3) (m.fst.snd.prod m.snd)
  ⟨((Tame.const m.fst.fst).prod id.fst).prod id.snd, d⟩

include H

private lemma tracks (d : Adjacent l A u p₀) :
    CloseUnit l A (fun i => (b i).D s (n i) (c i) (η i) / σ i)
      (fun i => reference (b i) s (n i) (g i)) := by
  have dz := (h.solved H h.fuel s d).1
  have tc := h.cost_tracks H s (d.fst.prod dz)
  obtain ⟨dx, dy⟩ := h.displacements H s d
  have t := ((h.det H s dx).mul (h.det H _ dy)).mul (h.weight H _ dy)
  refine ((t.mul ⟨h.ratio s.flip, Adjacent.refl.sub⟩).mul tc.inv).congr ?_
  filter_upwards [h.pass_nhds H s d, tc.unit.ne_zero] with i hp hc
  rw [← mid_full]
  exact cancel _ _ _ _ _ _ _ (D_formula hp) hc (b i).midFactor_pos
    (pow_pos (inv_pos.mpr (b i).d.L_pos) _)

/-! ## Solved flights at true energy and angular momentum -/

private lemma smooth (d : Adjacent l A u p₀) :
    Tame 3 l A (fun i => (c i, η i)) (fun i x => (b i).z s (n i) x.1 x.2) ∧
    Tame 3 l A (fun i => (c i, η i)) (fun i => (b i).flip s (n i)) ∧
    Tame 3 l A η (fun i => (b i).ticketAt s (n i) (c i)) := by
  have du := h.actual_tracks d
  have t := h.trial H h.fuel s du
  refine ⟨t.here.tame.trans ?_, t.vars.tame.snd.fst.snd.prod
    (t.base.tame.snd.snd.prod du.tame.snd.snd), t.vars.tame.fst.section_right ?_⟩
  · exact (((h.toScene.estimates H s).z.scale (h.subscale s)).move t.here.target.sub)
  · exact du.tame.moderate.fst.snd.prod du.tame.moderate.snd

/-- The solved-flight properties; comparison of split velocities with the straight
solution is provided separately. -/
lemma flights (d : Within l A W u p₀)
    (velocity : Tame 2 l A η (fun i x =>
      ((b i).ticketAt s (n i) (c i) x).1 - (b i).star s (c i) ((b i).ωn (n i)))
      (fun i => (b i).d.L⁻¹)) :
    Flights l b s n c η := by
  have dt := d.adj h.tiny_w
  have dz := h.bound H h.fuel s d
  obtain ⟨tz, tf, tt⟩ := h.smooth H dt
  have t := h.tracks H dt
  have t₀ := h.tracks H (s := s) (c := c) (η := fun _ => 0) (dt.fst.prod .refl)
  have pos i : 0 < σ i := pow_pos (inv_pos.mpr (b i).d.L_pos) _
  refine ⟨?_, tt.of_le (by decide), dz.fst.sub, velocity, tz.of_le (by decide), ?_, ?_, ?_,
    tf.of_le (by decide)⟩
  · filter_upwards [h.pass_nhds H s dt, t.unit.ne_zero, (tz.of_le (show 1 ≤ 3 by decide)).cd,
      tf.diff] with i ph nz z f
    have nz' : (b i).D s (n i) (c i) (η i) ≠ 0 := by
      intro he; apply nz; rw [he, zero_div]
    exact exact_of_pass H.k ph (lt_of_le_of_ne (jac_nonneg _) nz'.symm) z f
  · growth [t.unit, pos]
  · exact (t.ratio t₀).congr (.of_forall fun i =>
      congrArg (· - (1 : ℝ)) (div_div_div_cancel_right₀ (pos i).ne' ..))
  · exact (dz.snd.fst.snd.trans d.fst.snd.symm).sub

end Roster

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge
