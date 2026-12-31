module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora.Rig.Cruise
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora.Rig

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Inverse fare

Although spreading can be weak along the late rays, it is not prohibitively
weak. Use the flight lower bound for transverse angular derivatives to control
inverse conditioning of the path coordinates. Then recover high inverse jet
bounds, and build the road for long-time transports.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

-- Keep a common API context across a stage.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser
  Stabilization.Branching.Stab.Laser.Ray

open Set Filter Stabilization.Branching.Cal SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Cyl Stabilization.Branching.Cyl Bichar SmoothBranching.Ultra Stabilization.Branching.Ultra Geometry
open PRS PRS.Flight
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable [SiteCore] [HeaderWorld] [HeaderFace] [LensAPI]
  [Course.API] [Flight.API] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI]
variable {a : Rig} {q : ℕ} {i : Fin a.n} {p : Hy Portmanteau}

namespace Seat
open scoped Ultra.Grow

variable (b : a.Seat q i p)
include b

local notation "R" => a.bill q p
local notation "D" => fderiv ℝ (a.hit i) p

lemma jac : ‖D‖ ≲ R :=
  Budget.bound_base.mp ((b.direct.of_le (j := 0+1) (ev_const.mpr b.count)).fderiv.val)

omit b in
lemma vanishes {X : Type} [SeminormedAddCommGroup X] {x : Hy X} {v : X}
    [T2Space X] (n : Near (𝓝 v) x) (small : ‖x‖ ≺ 1) : v = 0 := by
  refine n.unique (Metric.tendsto_nhds.mpr fun ε hp => ?_)
  simpa using! small.lt_mul hp

/-! ## Detection in late time -/

lemma at_infinity (late : Near atTop p.2) {v : Hy Label} {w}
    (n : Near (𝓝 w) v) (z : Ev (v.1 = 0))
    (low : ‖D (v, 0)‖ ≺ (R)⁻¹) :
    w = 0 := by
  by_contra nz
  obtain ⟨m, hm, nm⟩ := b.label
  have cd := b.ready.cd_ray i hm
  have w0 := n.fst.eq_of_const z
  have huge : 1 ≺ Real.exp (Flight.cap a.level * p.2) * ‖D (v, 0)‖ := by
    apply costly
    refine (b.ready.steady.slow (b.ready.ok i hm) (nm.map_nhds cd.continuousAt)
      (fun _ e => nz (b.ready.rank i hm w0 e))
      (((nm.map_nhds (cd.continuousAt_fderiv (by simp))).clm_apply n).snd) true _ late).congr ?_
    refine (b.travel.and z).mono fun ⟨g, z⟩ => ?_
    rw [b.ready.D_hit g]
    dsimp only
    conv_rhs => rw [← Prod.eta (fderiv ℝ (a.ray i) p.1 v), b.ready.vert i g.label z]
  have modest : Real.exp (Flight.cap a.level * p.2) ≲ R := by
    have r : Flight.cap a.level ≤ a.rate := by
      unfold rate tax; linarith only [cap_pos a.level]
    exact .trans (.of_le (.of_forall (Real.exp_pos _).le)
      ((late.ev (eventually_ge_atTop 0)).mono
        fun t => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right r t))) b.up
  exact huge (by ugrow [modest, low])

/-- A limiting tangent is detected quantitatively along any sequence.
In the late case read off time and phase; subtracting the corresponding
components leaves just an angular variation with very small image. -/
lemma detect {v : Hy Portmanteau} {w} (n : Near (𝓝 w) v)
    (low : ‖D v‖ ≺ ((R)^3)⁻¹) :
    w = 0 := by
  rcases b.split with ⟨x, g, nx⟩ | late
  · have nw := (nx.map_nhds ((b.ready.cd_hit g.go).continuousAt_fderiv
      (by simp))).clm_apply n
    exact (b.ready.switch g.go).full.1
      ((vanishes nw (by ugrow [b.one, low])).trans (map_zero _).symm)
  have t : ‖v.2‖ ≺ ((R)^3)⁻¹ := by
    vgrow [b.travel.mono fun g => b.ready.time g v, low]
  have u : ‖v.1.1‖ ≺ ((R)^2)⁻¹ := by
    have h : Ev (‖v.1.1‖ ≤ (4:ℕ) * ‖a.contact i p‖ * ‖D v‖) := b.travel.mono fun g => by
      rw [← b.ready.phase g]
      exact norm_dotProduct_le ..
    ugrow [h, b.contact_bound, low]
  have l : ‖D ((0, v.1.2), 0)‖ ≺ (R)⁻¹ := by
    have e : Ev (D ((0, v.1.2), 0) = D v - D ((v.1.1, 0), v.2)) := .of_forall (by
      intro; rw [← map_sub]; congr 1; ext <;> simp)
    vgrow [e, b.one, b.jac, low, t, u]
  have z := b.at_infinity late ((Near.const 0).prodMk n.fst.snd) (.of_forall rfl) l
  have z' := congrArg Prod.snd z
  exact Prod.ext (Prod.ext (vanishes n.fst.fst (by ugrow [u, b.one])) z')
    (vanishes n.snd (by ugrow [t, b.one]))

/-- Consequently a left inverse costs at most a few powers: otherwise,
normalize the inverse to norm one, and its nonzero limit will produce
a nonvanishing tangent with tiny image. -/
lemma condition {M : Hy (V 4 →L[ℝ] Portmanteau)}
    (inv : Ev (M ∘L D = .id ℝ _)) : ‖M‖ ≲ (R)^3 := by
  by_contra bad
  have large : (R)^3 ≺ ‖M‖ := bad
  let N : Hy (V 4 →L[ℝ] Portmanteau) := ‖M‖⁻¹ • M
  have unit : Ev (‖N‖ = 1) := large.nz.mono fun nz => by
    unfold N
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ nz]
  obtain ⟨G, n⟩ := exists_near_of_norm_le (unit.mono fun e => e.le)
  have z : G = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have e : Ev (D (N v) = ‖M‖⁻¹ • v) := (b.travel.and inv).mono fun ⟨g, j⟩ => by
      obtain ⟨u, rfl⟩ := (b.ready.switch g).full.2 v
      change D (‖M‖⁻¹ • ((M ∘L D) u)) = _
      rw [j, map_smul]
      rfl
    exact b.detect (n.clm_apply (Near.const v)) (by vgrow [e, large, b.one])
  simpa [z] using n.norm.eq_of_const unit

/-! ## Inverse coordinates -/

variable (k : Hy ℤ)
local notation "x" => a.path i k p

lemma inv_read : Ev (fderiv ℝ a.read x ∘L D = .id ℝ _) := by
  refine b.opened.mono fun g => ?_
  have e := (b.ready.left k g).fderiv_eq (𝕜 := ℝ)
  have s := b.ready.pathSwitch k g
  rwa [fderiv_comp p ((b.ready.cd_read k g).differentiableAt s.order) s.diff,
    b.ready.pathDeriv k, fderiv_id] at e

lemma read : JetAt .base q ((R) ^ (12*q)) a.read x := by
  have center := b.travel.mono fun g => b.ready.read_path k g
  have max_fee : R ≲ (R)^3 := by ugrow [b.one]
  have jc : JetAt .base q ((R)^3) (fun y => a.hit i (a.read y) - a.hit i (a.read x)) x := by
    refine (JetAt.id_minus_base.mono (Budget.bound_base.mpr (b.one.trans max_fee))).congr ?_
    refine b.opened.mono fun g => (b.ready.right k g).mono fun y hy => ?_
    rw [Function.comp_apply, id_eq, path] at hy
    dsimp only
    rw [b.ready.read_path k g.go, path]
    conv_rhs => rw [← hy]
    rw [add_sub_add_right_eq_sub]
  refine JetAt.of_minus_base ?_ ?_
  · have inv := b.inv_read k
    rw [show 12*q = 3*(4*q) by ring]
    simp only [pow_mul (m := 3)]
    refine JetAt.inverse_large (g := a.hit i)
      (Budget.bound_base.mpr (b.one.trans max_fee))
      (Budget.bound_base.mpr (b.condition inv)) ?_ ?_ ?_ jc
    · exact (inv.and center).mono fun ⟨j, e⟩ => by rw [e]; exact j
    · exact ((b.direct.congr_point (center.mono Eq.symm)).mono (Budget.bound_base.mpr max_fee)).minus_base
    · exact b.opened.mono fun g => (b.ready.cd_read k g).of_le (by exact_mod_cast b.regular)
  · obtain ⟨_, _, n⟩ := b.label
    have h : ‖p‖ ≲ R := by
      change ‖(p.1, p.2)‖ ≲ R
      vgrow [limited n.norm, b.one, b.duration]
    have fee := powers b.one (show 1 ≤ 12*q by have := b.count; omega)
    simp only [pow_one] at fee
    exact Budget.bound_base.mpr (.trans (.of_ev_eq (center.mono fun e => congrArg norm e)) (h.trans fee))

/-! ## Fees -/

lemma lane : JetAt .base q ((R) ^ (12*q*q)) (a.size ∘ a.read) x := by
  have fee := (b.one.pow (12*q))
  simp only [one_pow] at fee
  obtain ⟨_, _, n⟩ := b.label
  have j := (b.read k).fst.comp_large (g := a.fleet.size)
    (.of_near (a.fleet.cd_size (m := q)).contDiffAt
      (n.congr (b.travel.mono fun g => congrArg Prod.fst (b.ready.read_path k g).symm)))
    (Budget.bound_base.mpr fee)
  simpa only [one_mul, ← pow_mul] using! j

lemma timeFee : a.timeFee i p ≲ (R)^2 := by
  let G : Hy (Mat 4 4) := a.air (a.hit i p)
  let v : Hy (V 4) := G *ᵥ D (0, 1)
  have d (w : Portmanteau) : ‖D w‖ ≲ R := by vgrow [b.jac]
  have hv : ‖v‖ ≲ R :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_mulVec_le ..)))
      (by ugrow [b.pressure.1, d (0, 1)])
  have dot : ‖v ⬝ᵥ D ((1, 0), 0)‖ ≲ (R)^2 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_dotProduct_le ..)))
      (by ugrow [hv, d ((1, 0), 0)])
  have g : ‖G⁻¹ 0 0‖ ≲ 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall
      (Matrix.norm_entry_le_entrywise_sup_norm _))) b.pressure.2
  change (- (G⁻¹ 0 0)) * (v ⬝ᵥ D ((1, 0), 0)) ≲ (R)^2
  vgrow [g, dot]

lemma entry (m n) : jacmat (a.localMap i p) 0 m n ≲ R := by
  let u := fderiv ℝ decode 0 (Pi.single n 1)
  have e : Ev (jacmat (a.localMap i p) 0 m n = D u m) := b.travel.mono fun g => by
    have z : decode 0 + p = p := by rw [Ready.decode_zero, zero_add]
    have d := Ready.decode_cd.differentiable (by simp) 0
    have dx : DifferentiableAt ℝ (a.hit i) (decode 0 + p) := by rw [z]; exact (b.ready.switch g).diff
    rw [jacmat_apply, pd, show a.localMap i p = a.hit i ∘ fun y => decode y + p from rfl,
      fderiv_comp (f := fun y => decode y + p) 0 dx (d.add_const _), fderiv_add_const, z]
    rfl
  vgrow [e, b.jac]

lemma detFee : (jacmat (Next.Beam.frame a.mark) x).det⁻¹ ≲ (R)^4 := by
  refine .trans (.of_ev_eq (b.opened.mono fun g =>
    inv_eq_of_mul_eq_one_right (b.ready.det k g))) ?_
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  refine Bound.sum fun σ _ => Bound.const_mul _ ?_
  ugrow [b.entry (σ 0) 0, b.entry (σ 1) 1, b.entry (σ 2) 2, b.entry (σ 3) 3]

end Seat

open SmoothBranching.Stab.Laser.Next Stabilization.Branching.Stab.Laser.Next

namespace Ready
open scoped Ultra.UPar

variable (h : a.Ready)
include h

lemma count (hi : q ≤ a.φ.θ.L^2) : q ≤ a.fine := hi.trans (by
  unfold fine
  exact Nat.le_sub_one_of_lt (by unfold order; upar at h.header.farm.turf.tower))

lemma allowance (lo : 1 ≤ q) (hi : q ≤ a.φ.θ.L^2) :
    ((4*q * (12*q*q) : ℕ) : ℝ) * a.rate ≤ Tiny q := by
  have p : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_lt lo)
  rw [rate, tax, Flight.cap, Tiny]
  push_cast
  field_simp
  calc
    _ = 432 * (q:ℝ)^35 := by ring
    _ ≤ 432 * ((a.φ.θ.L^2:ℕ):ℝ)^35 := by gcongr
    _ ≤ _ := by unfold level; upar at h.header.farm.turf.tower

end Ready

namespace Seat

variable (b : a.Seat q i p)
include b
local notation "R" => a.bill q p

lemma final_fee (hi : q ≤ a.φ.θ.L^2) :
    (R) ^ (12*q*q) ≲ Real.exp (Tiny q * p.2) := by
  let u := ((4*q * (12*q*q) : ℕ) : ℝ) * a.rate
  let d := Tiny q - u
  obtain ⟨t, h⟩ := b.lower
  simp only [bill, fare, ← pow_mul]
  simp only [← Real.exp_nat_mul, ← mul_assoc _ a.rate]
  change Real.exp (u * p.2) ≲ _
  refine ⟨Real.exp (-(d*t)), Real.exp_pos _, h.mono fun ht => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add,
    Real.exp_le_exp]
  have e : d * t ≤ d * p.2 :=
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (b.ready.allowance b.count hi))
  unfold d at *
  linarith only [e]

lemma pay (hi : q ≤ a.φ.θ.L^2) {C f : Hy ℝ} (top : Near atTop C)
    {n : ℕ} (le : n ≤ 12*q*q) (cost : f ≲ (R)^n) :
    Ev (|f| ≤ C * Real.exp (Tiny q * p.2)) := by
  obtain ⟨B, _, e⟩ := cost.trans ((powers b.one le).trans (b.final_fee hi))
  filter_upwards [e, top.ev (eventually_ge_atTop B)] with _ e ge
  rw [abs_of_pos (Real.exp_pos _)] at e
  exact e.trans (mul_le_mul_of_nonneg_right ge (Real.exp_pos _).le)

lemma jpay (hi : q ≤ a.φ.θ.L^2) {C : Hy ℝ} (top : Near atTop C)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E} {x : Hy (V 4)}
    {n : ℕ} (le : n ≤ 12*q*q) (cost : JetAt .base q ((R)^n) f x) :
    Ev (ContDiffAt ℝ q f x ∧ jnorm q f x ≤ C * Real.exp (Tiny q * p.2)) :=
  cost.cd.and ((b.pay hi top le (Budget.bound_base.mp cost.bound)).mono fun e =>
    (le_abs_self _).trans e)

variable {k : Hy ℤ}
local notation "x" => a.path i k p

lemma manifest (hi : q ≤ a.φ.θ.L^2) {C : Hy ℝ} (top : Near atTop C)
    {A : Met} (eq : Ev (A x = beamSymbol a.east x)) :
    Ev (a.beam.Paved A a.mark q (Tiny q) C x) := by
  have pilot : Ev (a.Pilot A x i p) :=
    ((b.opened.and b.size).and eq).mono fun ⟨⟨g, s⟩, e⟩ =>
      b.ready.pilot g (s.trans_lt (by norm_num)) e
  have big : 4 ≤ 12*q := by have := b.count; omega
  have le : 12*q ≤ 12*q*q := Nat.le_mul_of_pos_right _ b.count
  have rd := b.read k
  have mark : JetAt .base q ((R)^ (12*q)) a.mark x :=
    rd.fst.map (txCLE 2).toContinuousLinearMap
  obtain ⟨t, tle⟩ := b.lower
  filter_upwards [pilot, b.opened, tle, top.ev (eventually_ge_atTop (-t)),
    b.jpay hi top le_rfl ((b.lane k).congr (pilot.mono fun j => j.germ_ρ)),
    b.jpay hi top le (rd.fst.fst.congr (pilot.mono fun j => j.germ_φ)),
    b.jpay hi top le (rd.snd.congr (pilot.mono fun j => j.germ_age)),
    b.jpay hi top le mark,
    b.pay hi top (by omega) b.timeFee,
    b.pay hi top (big.trans le) (b.detFee k)] with _ j g t1 t2 ρ φ age m time d
  have e : a.beam.age x = p.2 :=
    j.germ_age.self_of_nhds.trans (congrArg Prod.snd (b.ready.read_path k g.go))
  refine ⟨j.toOptical, ρ.1, φ.1, age.1, m.1, ?_, ?_, j.duration _, j.station,
    j.germ_φ.self_of_nhds.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [j.germ_ρ.self_of_nhds]
    exact a.size_nonneg _
  · rw [e]; exact (neg_le.mp t2).trans t1
  · rw [e]; exact ρ.2
  · rw [e]; exact φ.2
  · rw [e]; exact age.2
  · rw [e]; exact m.2
  · rwa [e, ← abs_inv, j.time]
  · exact (left_ne_zero_of_mul_eq_one (b.ready.det k g))
  · rwa [e, ← abs_inv]

end Seat

namespace Ready

variable (h : a.Ready)
include h

lemma paved (lo : 1 ≤ q) (hi : q ≤ a.φ.θ.L^2) (A : Met) :
    ∃ C > 0, ∀ x : V 4, 0.114 ≤ radF (sp x) → A x = beamSymbol a.east x →
      a.beam.ρ x ≤ 10 → a.beam.Paved A a.mark q (Tiny q) C x := by
  have m : ∀ᶠ C in atTop, ∀ i k p, a.Travels i p → a.size p ≤ 10 →
      0.114 ≤ radF (sp (a.hit i p)) →
      A (a.path i k p) = beamSymbol a.east (a.path i k p) →
      a.beam.Paved A a.mark q (Tiny q) C (a.path i k p) := by
    refine eventually_all.mpr fun i => eventually_iff_near.mpr fun C top =>
      ev_forall.mpr fun k => ev_forall.mpr fun p => ev_imp.mpr fun g =>
      ev_imp.mpr fun s => ev_imp.mpr fun r => ev_imp.mpr fun e => ?_
    exact (show a.Seat q i p from ⟨h, lo, h.count hi, g, s, r⟩).manifest hi top e
  obtain ⟨C, f, pos⟩ := (m.and (eventually_gt_atTop 0)).exists
  refine ⟨C, pos, fun x r eq l => ?_⟩
  have s := (low (by norm_num : (10:ℝ) ≤ 13) l).1
  obtain ⟨i, k, g, e⟩ := h.found (s.trans_lt (by norm_num))
  rw [e, path, sp_add, step, Fleet.sp_step, add_zero] at r
  rw [e] at eq ⊢
  exact f i k _ g s r eq

lemma road (lo : 1 ≤ q) (hi : q ≤ a.φ.θ.L^2)
    {A B : Set Sp} {g : Met}
    (radius : ∀ x ∈ closure A, 0.114 ≤ radF (sp x))
    (sub : B ⊆ A) (belt : ∀ x ∈ closure B, radF (sp x) < 0.134)
    (eq : EqOn g (beamSymbol a.east) (closure A)) :
    a.beam.Road A B g a.s.P q (Tiny q) := by
  obtain ⟨C, pos, f⟩ := h.paved lo hi g
  have m (x) (hx : x ∈ closure B) := h.collar (x := x)
    ⟨lt_of_lt_of_le (by norm_num) (radius x (closure_mono sub hx)), belt x hx⟩
  have le : (q:ℕ∞ω) ≤ a.fine := by exact_mod_cast h.count hi
  refine ⟨?_, fun r hr M =>
    isClosed_closure.inter (h.closed (hr.le.trans (by norm_num)) M),
    a.mark, C, pos, a.mark_per, fun x hx l => f x (radius x hx) (eq hx) l.le⟩
  obtain ⟨ρ, φ, t⟩ := a.per
  refine ⟨ρ, φ, t, fun x hx => (m x hx).1.of_le le, fun x hx => (m x hx).2.1.of_le le,
    fun x hx => (m x hx).2.2.of_le le, fun x hx l => ?_⟩
  have r := closure_mono sub hx
  exact (f x (radius x r) (eq r) (l.le.trans (by norm_num))).toOptical

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora.Rig
