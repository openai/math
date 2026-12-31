module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabCuspSlotAligning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Cusp slot ODE

The vector field depends smoothly on a finite-dimensional read. We discuss
bootstrap, variational equations (including the moving observation point
contribution), and their realization by smooth families of actual solutions,
up to endpoint jets. No periodicity assumed here. Supports Hc4 and V.F3.3–4.

-/

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open Stabilization

section
open SmoothBranching SmoothBranching.Cusp

open Stabilization.Branching.Frame SmoothBranching.Frame Set Filter SmoothBranching.Weyl Stabilization.Branching.WJ SmoothBranching.WJ Stabilization.Branching.EAlg SmoothBranching.EAlg
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {θ : Turf} {n k : ℕ} {i v : Input θ} {T : Set ℝ} {s t : ℝ}

theorem cd_of_apply {L : E → F →L[ℝ] G} {x : E}
    (h : ContDiffAt ℝ ∞ (fun y : E × F => L y.1 y.2) (x, 0)) :
    ContDiffAt ℝ ∞ L x := by
  have a := ContDiffAt.fderiv (f := fun x => ⇑(L x)) (g := fun _ => 0) h
    (contDiffAt_const (n := ∞)) (by simp)
  simpa only [ContinuousLinearMap.fderiv] using a

/-! ### Vertical stripes

Linearizing the vector field at fixed time and in a slot direction only.
The matrix is smooth in a one-longer lens. -/

def ptL {a : ℕ} : Slot a →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap (IsLinearMap.mk' (fun s => s.pt 0) (by
    constructor
    · intro x y
      unfold Slot.pt
      rw [(Slot.lin_X _).map_add, ← tx_add, add_zero]
    · intro c x
      unfold Slot.pt
      rw [(Slot.lin_X _).map_smul, ← tx_smul, mul_zero]))

def stripe (a : Lens θ (n+1)) : Slots θ →L[ℝ] Lens θ n :=
  LinearMap.toContinuousLinearMap
    (IsLinearMap.mk' (fun x => (0, x, a.g.step (ptL x.1))) (by
      constructor
      · intro x y
        simp [Jar.step, add_smul, Finset.sum_add_distrib]
      · intro c x
        simp [Jar.step, Finset.smul_sum, mul_smul]))

theorem cd_stripe {a : Lens θ (n+1)} : ContDiffAt ℝ ∞ stripe a := by
  apply cd_of_apply
  change ContDiffAt ℝ ∞ (fun y => ((0 : Rates), y.2, y.1.g.step (ptL y.2.1))) (a, (0 : Slots θ))
  exact contDiffAt_const.prodMk (contDiffAt_snd.prodMk (Jar.cd_step contDiffAt_fst.snd.snd
    (ptL.contDiff.comp_contDiffAt _ contDiffAt_snd.fst)))

theorem dlens_inject (i : Input θ) (f) (t) :
    i.dlens ((0 : Input θ).setQ f) n t =
    stripe (i.lens (n+1) t) (f t) := by
  change (_, _, jar n (fun _ : V 4 => (0 : Aux)) _ + _) = _
  rw [Jar.jar_zero, zero_add]
  rfl

variable [Engine]

/-- The matrix of the linearized ODE. -/
def deck (a : Lens θ (depth θ + 1)) : Slots θ →L[ℝ] Slots θ :=
  (fderiv ℝ cook (a.low (Nat.le_succ _))).comp (stripe a)

variable [LocatorAPI]

theorem cd_dcook (hθ : θ.Valid) {a : Readout θ} (ha : a.Fine) :
    ContDiffAt ℝ ∞ (fderiv ℝ cook) a :=
  (LocatorAPI.smooth hθ ha).fderiv_right (by simp)

theorem cd_deck (hθ : θ.Valid) {a : Lens θ (depth θ + 1)} (ha : a.Fine) :
    ContDiffAt ℝ ∞ deck a := by
  have h := Nat.le_succ (depth θ)
  have hc := ((cd_dcook hθ (fine_low ha h)).comp a (cd_low h)).clm_comp cd_stripe
  exact hc

def coef (i : Input θ) (t : ℝ) := deck (i.lens (depth θ + 1) t)

def source (i v : Input θ) := i.dfield (v.setQ 0)

theorem dfield_inject (i : Input θ) (f) (t) :
    i.dfield ((0 : Input θ).setQ f) t = coef i t (f t) := by
  rw [LocatorAPI.dfield, dlens_inject]
  · rfl
  · exact contDiffAt_const (c := (0 : Aux))

theorem dfield_setQ (i v : Input θ) (f) (t) :
    i.dfield (v.setQ f) t = coef i t (f t) + source i v t := by
  rw [show v.setQ f = (0 : Input θ).setQ f + v.setQ 0 from by
    simp [Input.setQ, Input.r, Input.s, Input.u]]
  rw [map_add, Pi.add_apply, dfield_inject]
  rfl

theorem dfield_eq (i v : Input θ) (t) :
    i.dfield v t = coef i t (v.q t) + source i v t :=
  dfield_setQ i v v.q t

theorem dlaw_setQ {f} :
    i.DLaw (v.setQ f) T ↔ ∀ t ∈ T, HasDerivAt f (coef i t (f t) + source i v t) t := by
  unfold Input.DLaw
  simp_rw [dfield_setQ]
  rfl

theorem cd_coef (hθ : θ.Valid) (hf : i.Fine T)
    (hi : i.Class (k + depth θ + 1) T) (hq : i.QClass k T) (ht : t ∈ T) :
    ContDiffAt ℝ k (coef i) t := by
  have h := Input.cd_lens (n := depth θ + 1) (hi.tip ht) (hq _ ht)
  exact ((cd_deck hθ (hf.lens ht)).of_le nat_infty).comp _ h

omit [Engine] [LocatorAPI] in
theorem cd_dlens (hi : i.Class (k + n + 1) T) (hq : i.QClass k T)
    (hv : v.Class (k + n) T) (hvq : v.QClass k T) (ht : t ∈ T) :
    ContDiffAt ℝ k (i.dlens v n) t := by
  have ct : ContDiffAt ℝ k i.tip t := Slot.cd_pt (hq _ ht).fst contDiffAt_id
  have cv : ContDiffAt ℝ (k+n : ℕ) v.g (i.tip t) := (hv.s.at ht).prodMk (hv.u.at ht)
  have c := (Jar.cd cv).slotComp ct rfl
  have d := (Jar.cd (n := n+1) (hi.tip ht)).slotComp ct rfl
  exact contDiffAt_const.prodMk ((hvq _ ht).prodMk (c.add
    (Jar.cd_step d (Slot.cd_pt (hvq _ ht).fst contDiffAt_const))))

theorem cd_dfield (hθ : θ.Valid) (hf : i.Fine T)
    (hi : i.Class (k + depth θ + 1) T) (hq : i.QClass k T)
    (hv : v.Class (k + depth θ) T) (hvq : v.QClass k T) (ht : t ∈ T) :
    ContDiffAt ℝ k (i.dfield v) t := by
  have c := Input.cd_lens ((hi.of_le (Nat.le_succ _)).tip ht) (hq _ ht)
  have d := cd_dlens hi hq hv hvq ht
  have e := ((cd_dcook hθ (hf.lens ht)).of_le nat_infty).slotComp c rfl
  refine (e.clm_apply d).congr_of_eventuallyEq ?_
  have ct : ContDiffAt ℝ k i.tip t := Slot.cd_pt (hq _ ht).fst contDiffAt_id
  have hh := hv.of_le (Nat.le_add_left (depth θ) k)
  have cv : ContDiffAt ℝ (depth θ) v.g (i.tip t) := (hh.s.at ht).prodMk (hh.u.at ht)
  filter_upwards [ct.continuousAt.eventually (cv.eventually (by simp))] with _ hj using LocatorAPI.dfield hj

omit [Engine] [LocatorAPI] in
theorem setQ_class (hi : i.Class k T) (f) : (i.setQ f).Class k T :=
  ⟨hi.s, hi.u⟩

theorem cd_source (hθ : θ.Valid) (hf : i.Fine T)
    (hi : i.Class (k + depth θ + 1) T) (hq : i.QClass k T)
    (hv : v.Class (k + depth θ) T) (ht : t ∈ T) :
    ContDiffAt ℝ k (source i v) t :=
  cd_dfield hθ hf hi hq (setQ_class hv 0) (fun _ _ => contDiffAt_const (c := 0)) ht

/-! ### Regularity and linear IVP -/

omit [Engine] [LocatorAPI] in
theorem boot {f g : ℝ → E} (ho : IsOpen T) (hd : ∀ t ∈ T, HasDerivAt f (g t) t)
    (step : ∀ n : ℕ, n ≤ k →
      (∀ t ∈ T, ContDiffAt ℝ n f t) → (∀ t ∈ T, ContDiffAt ℝ n g t)) :
    ∀ t ∈ T, ContDiffAt ℝ (k+1 : ℕ) f t := by
  have h (n : ℕ) (hn : n ≤ k+1) : ContDiffOn ℝ n f T := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    | succ n ih =>
      have hi := ih (by omega)
      have hh : ContDiffOn ℝ n g T := fun _ ht =>
        (step n (by omega) (fun _ hu => hi.contDiffAt (ho.mem_nhds hu)) _ ht).contDiffWithinAt
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen ho]
      exact ⟨fun _ h => (hd _ h).differentiableAt.differentiableWithinAt, by simp,
        hh.congr fun _ h => (hd _ h).deriv⟩
  exact fun _ ht => (h _ le_rfl).contDiffAt (ho.mem_nhds ht)

theorem regular (hθ : θ.Valid) (hf : i.Fine T) (h : i.Class (k + depth θ) T) (hl : i.Law T) :
    i.QClass (k + 1) (interior T) := by
  apply boot isOpen_interior (fun _ ht => hl _ (interior_subset ht))
  intro n hn hq _ ht
  exact Input.cd_field hθ (hf.mono interior_subset)
    ((h.of_le (Nat.add_le_add_right hn _)).mono interior_subset) hq ht

theorem dregular (hθ : θ.Valid) (hf : i.Fine T) (h : i.Class (k + depth θ + 1) T)
    (hq : i.QClass k T) (hv : v.Class (k + depth θ) T) (hl : i.DLaw v T) :
    v.QClass (k + 1) (interior T) := by
  apply boot isOpen_interior (fun _ ht => hl _ (interior_subset ht))
  intro n hn hq' _ ht
  exact cd_dfield hθ (hf.mono interior_subset)
    ((h.of_le (by omega)).mono interior_subset) ((hq.of_le hn).mono interior_subset)
    ((hv.of_le (by omega)).mono interior_subset) hq' ht

omit [Engine] [LocatorAPI] in
theorem affine_ivp [CompleteSpace E] (hT : IsPreconnected T) {A : ℝ → E →L[ℝ] E} {b : ℝ → E}
    (hA : ∀ t ∈ T, ContDiffAt ℝ k A t) (hb : ∀ t ∈ T, ContDiffAt ℝ k b t) (hs : s ∈ T) (w : E) :
    ∃ f, f s = w ∧ (∀ t ∈ T, HasDerivAt f (A t (f t) + b t) t) ∧
      ∀ t ∈ T, ContDiffAt ℝ (k+1 : ℕ) f t := by
  let D := {t | ContDiffAt ℝ k A t ∧ ContDiffAt ℝ k b t}
  have ho : IsOpen D := isOpen_iff_mem_nhds.mpr fun _ h =>
    (h.1.eventually (by simp)).and (h.2.eventually (by simp))
  let U := connectedComponentIn D s
  have huo : IsOpen U := ho.connectedComponentIn
  have hu : T ⊆ U := hT.subset_connectedComponentIn hs (fun _ ht => ⟨hA _ ht, hb _ ht⟩)
  have hd : U ⊆ D := connectedComponentIn_subset ..
  obtain ⟨f, he, hf⟩ := exists_linear_ode (I := U) isPreconnected_connectedComponentIn
    (fun _ ht => (hd ht).1.continuousAt.continuousWithinAt)
    (fun _ ht => (hd ht).2.continuousAt.continuousWithinAt)
    (hu hs) w
  have hf' t (ht : t ∈ U) := (hf t ht).hasDerivAt (huo.mem_nhds ht)
  refine ⟨f, he, fun _ ht => hf' _ (hu ht), fun _ ht => boot huo hf' ?_ _ (hu ht)⟩
  intro n hn h _ hx
  have hm : (n : ℕ∞ω) ≤ k := by exact_mod_cast hn
  exact (((hd hx).1.of_le hm).clm_apply (h _ hx)).add ((hd hx).2.of_le hm)

theorem linear (hθ : θ.Valid) (hT : Span T) (hf : i.Fine T) (h : i.Class (k + depth θ + 1) T)
    (hq : i.QClass k T) (hv : v.Class (k + depth θ) T) (hs : s ∈ T) (w : Slots θ) :
    ∃ f : ℝ → Slots θ, f s = w ∧ i.DLaw (v.setQ f) T ∧
      (v.setQ f).QClass (k + 1) T := by
  obtain ⟨f, he, hd, hc⟩ := affine_ivp hT.convex.isPreconnected
    (fun _ => cd_coef hθ hf h hq) (fun _ => cd_source hθ hf h hq hv) hs w
  exact ⟨f, he, dlaw_setQ.mpr hd, hc⟩

theorem linear_unique (hθ : θ.Valid) (hT : Span T)
    (hf : i.Fine T) (h : i.Class (depth θ + 1) T) (hq : i.QClass 0 T)
    (hs : s ∈ T) {f g} (hf' : i.DLaw (v.setQ f) T)
    (hg : i.DLaw (v.setQ g) T) (he : f s = g s) :
    EqOn f g T := by
  have hc : ContinuousOn (coef i) T := fun _ ht =>
    (cd_coef hθ hf (h.of_le (by omega)) hq ht).continuousAt.continuousWithinAt
  exact unique_linear_ode hT.convex.isPreconnected hc
    (fun _ ht => (dlaw_setQ.mp hf' _ ht).hasDerivWithinAt)
    (fun _ ht => (dlaw_setQ.mp hg _ ht).hasDerivWithinAt) hs he

/-! ### The derivative of a solution family realizes a tangent solution -/

omit [Engine] [LocatorAPI] in
theorem realize [CompleteSpace E] {F : ℝ × E → E} {q dq : ℝ → E}
    (hT : IsPreconnected T)
    (hc : ∀ t ∈ T, ContDiffAt ℝ 1 F (t, q t))
    (hq : ∀ t ∈ T, HasDerivAt q (F (t, q t)) t)
    (hd : ∀ t ∈ T, HasDerivAt dq (odeDx F (t, q t) (dq t)) t)
    (hs : s ∈ T) (ht : t ∈ T) :
    (odeC F).flow s (q s) t = q t ∧
    HasDerivAt (fun c : ℝ => (odeC F).flow s (q s + c • dq s) t) (dq t) 0 := by
  have G := odeC_good F
  have sol : (odeC F).Sol q T := fun _ h => ⟨hc _ h, (hq _ h).hasDerivWithinAt⟩
  have flow u (h : u ∈ T) := G.eq_of_sol hT sol hs h
  have live u (h : u ∈ T) := G.lives_of_sol hT sol hs h
  refine ⟨flow t ht, ?_⟩
  let A u := odeDx F (u, q u)
  have hA : ContinuousOn A T := fun u h =>
    ((continuousAt_odeDx (hc _ h)).comp_of_eq (continuousAt_id.prodMk (hq u h).continuousAt) rfl).continuousWithinAt
  let L := (odeC F).stateDeriv s (q s)
  let y u := L u (dq s)
  have hy (u) (h : u ∈ T) : HasDerivAt y (A u (y u)) u := by
    have hh := live u h
    have d := G.hasDerivAt_stateDeriv_apply hh
      (fun _ hu => G.finish (G.uIcc_life hh hu)) (dq s)
    unfold odeC at flow
    rwa [flow u h] at d
  have ey : y t = dq t :=
    unique_homogeneous_ode hT hA
      (fun _ h => (hy _ h).hasDerivWithinAt)
      (fun _ h => (hd _ h).hasDerivWithinAt)
      hs (by simp [y, L, Evolution.stateDeriv_self]) ht
  have hh := live t ht
  have d : HasFDerivAt (fun x => (odeC F).flow s x t) (L t) (q s + (0:ℝ) • dq s) := by
    rw [zero_smul, add_zero]
    exact G.hasFDerivAt_states hh (fun _ hu => G.finish (G.uIcc_life hh hu))
  rw [←ey]
  exact d.comp_hasDerivAt 0 (hd_line ..)

omit [Engine] [LocatorAPI] in
theorem jet_span {f g : ℝ → E} (hT : Span T) (hs : s ∈ T)
    (hf : ContDiffAt ℝ n f s) (hg : ContDiffAt ℝ n g s) (he : EqOn f g T) :
    EqJet n f g s := by
  refine ⟨hf, hg, fun m hm => ?_⟩
  have h : (m : ℕ∞ω) ≤ n := by exact_mod_cast hm
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hT.uniqueDiffOn (hf.of_le h) hs,
    ← iteratedFDerivWithin_eq_iteratedFDeriv hT.uniqueDiffOn (hg.of_le h) hs]
  exact iteratedFDerivWithin_congr he hs _

/-! ### Parameter-dependent motion

Adjoin a zero-mode (constant parameter) to realize variations by solutions.
The RHS is C⁶ in all variables on its domain.
-/

namespace Pencil

local notation "Q" => (ℝ × Slots θ)

def ray (i v : Input θ) (t c : ℝ) : Q := (c, i.q t + c • v.q t)

def glass (i v : Input θ) (x : ℝ × Q) : Readout θ :=
  ((line i v x.2.1).setQ (fun _ => x.2.2)).lens (depth θ) x.1

def rhs (i v : Input θ) (x : ℝ × Q) : Q := (0, cook (glass i v x))

omit [Engine] [LocatorAPI] in
theorem room6 (hθ : θ.Valid) : 6 + depth θ ≤ buffer θ := by
  have := room hθ
  unfold buffer depth
  omega

section
omit [Engine] [LocatorAPI]

theorem ray_zero : ray i v t 0 = (0,i.q t) := by simp [ray]

theorem glass_ray (c : ℝ) :
    glass i v (t, ray i v t c) = (line i v c).lens (depth θ) t := rfl

theorem glass_zero : glass i v (t, 0, i.q t) = i.lens (depth θ) t := by
  rw [← ray_zero (v:=v), glass_ray, line_zero]

theorem cd_glass (hθ : θ.Valid) (h : Pair i v t) :
    ContDiffAt ℝ 6 (glass i v) (t, 0, i.q t) := by
  let x : ℝ × Q := (t, 0, i.q t)
  let l (y : ℝ × Q) := (line i v y.2.1).setQ (fun _ => y.2.2)
  change ContDiffAt ℝ 6 (fun y => (l y).lens (depth θ) y.1) x
  apply cd_lens
  · exact contDiffAt_const.add (contDiffAt_snd.fst.smul contDiffAt_const)
  · exact contDiffAt_snd.snd
  · exact contDiffAt_fst
  · have hc := cd_line (h.toAt.c (room6 hθ)) (h.c_v (room6 hθ))
    rw [Nat.cast_add, Nat.cast_ofNat] at hc
    have hp := hc.slotComp (p := (x,i.tip t))
      (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd) rfl
    exact hp

end

theorem cd_rhs (hθ : θ.Valid) (h : Pair i v t) :
    ContDiffAt ℝ 6 (rhs i v) (t, 0, i.q t) := by
  have hc := ((LocatorAPI.smooth hθ h.toAt.lens).of_le (show (6 : ℕ∞ω) ≤ ∞ from nat_infty (n := 6))).slotComp
    (cd_glass hθ h) glass_zero
  exact contDiffAt_const.prodMk hc

theorem rhs_ray (c : ℝ) :
    rhs i v (t, ray i v t c) = (0,(line i v c).field t) := by
  rw [rhs, glass_ray, LocatorAPI.field]

theorem rhs_zero : rhs i v (t, 0, i.q t) = (0,i.field t) := by
  rw [← ray_zero (v:=v), rhs_ray, line_zero]

theorem dx (hθ : θ.Valid) (h : Pair i v t) :
    odeDx (rhs i v) (t, 0, i.q t) (1,v.q t) = (0,i.dfield v t) := by
  have hr : HasDerivAt (ray i v t) (1,v.q t) 0 := (hasDerivAt_id' _).prodMk (hd_line ..)
  have cr := room6 hθ
  have hd := Input.field_var hθ h.fine (h.toAt.c (by omega)) (h.c_v (by omega))
  have hc := hasFDerivAt_odeDx ((cd_rhs hθ h).of_le (by decide))
  dsimp only at hc
  rw [← ray_zero (v:=v)] at hc ⊢
  apply (hc.comp_hasDerivAt _ hr).unique
  change HasDerivAt (fun c => rhs i v (t, ray i v t c)) _ _
  simp_rw [rhs_ray]
  exact (hasDerivAt_const _ _).prodMk hd

def curve (i v : Input θ) (s c t : ℝ) : Slots θ :=
  ((odeC (rhs i v)).flow s (ray i v s c) t).2

omit [LocatorAPI] in
theorem initial (c : ℝ) : curve i v s c s = i.q s + c • v.q s := by
  rw [curve, Evolution.flow_self]
  rfl

theorem image (hθ : θ.Valid) (hT : Span T) (hi : i.Motion T)
    (hv : i.DMotion v T) (hs : s ∈ T) (ht : t ∈ T) :
    curve i v s 0 t = i.q t ∧ HasDerivAt (fun c => curve i v s c t) (v.q t) 0 := by
  have hh u (hu : u ∈ T) := pair_of hi.toBase hv.reg hu
  let q (u) : Q := (0,i.q u)
  let d (u) : Q := (1,v.q u)
  have a u (hu : u ∈ T) : HasDerivAt q (rhs i v (u, 0, i.q u)) u := by
    rw [rhs_zero]; exact (hasDerivAt_const _ _).prodMk (hi.law _ hu)
  have b u (hu : u ∈ T) :
      HasDerivAt d (odeDx (rhs i v) (u, 0, i.q u) (1,v.q u)) u := by
    rw [dx hθ (hh _ hu)]
    exact (hasDerivAt_const _ _).prodMk (hv.dlaw _ hu)
  obtain ⟨eq, hd⟩ := realize (q := q) (dq := d) hT.convex.isPreconnected
    (fun u hu => (cd_rhs hθ (hh _ hu)).of_le (by decide))
    a b hs ht
  have hr (c : ℝ) : q s + c • d s = ray i v s c := by simp [q,d,ray]
  simp_rw [hr] at hd
  refine ⟨?_, hd.slotSnd⟩
  rw [curve, ray_zero]
  exact congrArg Prod.snd eq

theorem rate {c : ℝ} (hl : (odeC (rhs i v)).Lives s (ray i v s c) t) :
    HasDerivAt (curve i v s c)
      (((line i v c).setQ (curve i v s c)).field t) t := by
  let R := odeC (rhs i v)
  let x := ray i v s c
  let U := R.life s x
  let y := R.flow s x
  have G := odeC_good (rhs i v)
  have hd u (hu : u ∈ U) : HasDerivAt y (rhs i v (u, y u)) u := G.hasDerivAt hu
  have hf u (hu : u ∈ U) : HasDerivAt (fun t => (y t).1) 0 u := (hd u hu).slotFst
  have he : (y t).1 = (y s).1 := (G.isOpen_life s x).is_const_of_deriv_eq_zero
    (G.isPreconnected_life s x) (fun _ h => (hf _ h).differentiableAt.differentiableWithinAt)
    (fun _ h => (hf _ h).deriv) hl (G.lives_refl (G.start hl))
  have e' := he.trans (congrArg Prod.fst (R.flow_self s x))
  have e : y t = (c, curve i v s c t) :=
    Prod.ext e' rfl
  have h := hd _ hl
  rw [e] at h
  rw [LocatorAPI.field]
  exact h.slotSnd

theorem curve_cd (hθ : θ.Valid) (h : Pair i v s) :
    ContDiffAt ℝ 6 (Function.uncurry (curve i v s)) (0,s) ∧
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,s), (odeC (rhs i v)).Lives s (ray i v s z.1) z.2 := by
  have G := odeC_good (rhs i v)
  have hc := cd_rhs hθ h
  rw [← ray_zero (v:=v)] at hc
  let r := ray i v s 0
  have hl : (odeC (rhs i v)).Lives s r s := G.lives_refl (hc.of_le (m:=1) (by decide))
  have a : ContDiffAt ℝ 6 (fun z : ℝ × ℝ => (s, ray i v s z.1, z.2)) (0,s) :=
    contDiffAt_const.prodMk ((contDiffAt_fst.prodMk
      (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const))).prodMk contDiffAt_snd)
  have b : ContDiffAt ℝ 6 (odeC (rhs i v)).flowMap (s, r, s) := by
    apply G.contDiffAt_flowMap hl (by decide) (by decide)
    rw [uIcc_self]
    rintro _ rfl
    rw [Evolution.flow_self]
    exact hc
  exact ⟨(b.slotComp a rfl).snd, a.continuousAt (G.isOpen_flowSet.mem_nhds hl)⟩

def trial (i v : Input θ) (s c : ℝ) :=
  (line i v c).setQ (curve i v s c)

theorem trial_fine (hθ : θ.Valid) (h : Pair i v s) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,s), ((trial i v s z.1).view z.2).Fine := by
  let x (z : ℝ × ℝ) := (z.2, z.1, curve i v s z.1 z.2)
  have a : ContDiffAt ℝ 6 x (0,s) :=
    contDiffAt_snd.prodMk (contDiffAt_fst.prodMk (curve_cd hθ h).1)
  have e : x (0,s) = (s, 0, i.q s) := by simp [x, initial]
  have hc := (cd_glass hθ h).slotComp a e
  have hd := ((Lens.cd_view (k := 6)).comp_contDiffAt _ hc).continuousAt.tendsto
  rw [Function.comp_apply,e, glass_zero, Input.view_lens] at hd
  filter_upwards [hd.eventually h.fine.eventually] with z hz
  change ((trial i v s z.1).lens (depth θ) z.2).view.Fine at hz
  rwa [Input.view_lens] at hz

theorem trial_motion (hθ : θ.Valid) (hi : i.Base T)
    (hv : v.Class (buffer θ) T) (hs : s ∈ T) :
    ∀ᶠ c : ℝ in 𝓝 0, ∃ U ∈ 𝓝 s, (trial i v s c).Motion (T ∩ U) := by
  have h := pair_of hi hv hs
  obtain ⟨hc,hl⟩ := curve_cd hθ h
  have ne := (trial_fine hθ h).and (hl.and (hc.eventually (by decide)))
  obtain ⟨V,hV,U,hU,e⟩ := mem_nhds_prod_iff.mp ne
  filter_upwards [hV] with c hc
  have a t (ht : t ∈ T ∩ U) := e (show (c,t) ∈ V ×ˢ U from ⟨hc,ht.2⟩)
  have hf t (ht : t ∈ T ∩ U) := (a _ ht).1
  have hb := (hf s ⟨hs,mem_of_mem_nhds hU⟩).bright
  have hr : (line i v c).Class (buffer θ) (T ∩ U) :=
    (hi.reg.add (hv.smul c)).mono inter_subset_left
  refine ⟨U,hU,⟨⟨hb,fun _ ht => (hf _ ht).ok,fun _ ht => (hf _ ht).good⟩,setQ_class hr _⟩,
    fun _ ht => rate (a _ ht).2.1, fun t ht => ?_⟩
  have cd := (a _ ht).2.2.slotComp (p:=t) ((contDiffAt_const (c := c)).prodMk contDiffAt_id) rfl
  exact cd.of_le (by decide)

end Pencil

open Pencil

theorem flow : FlowAPI where
  regular hθ _ _ _ hf h hl := regular hθ hf h hl
  dregular hθ _ _ _ _ hf h hq hv hl := dregular hθ hf h hq hv hl
  linear hθ _ hT _ _ _ hf h hq hv _ hs w := linear hθ hT hf h hq hv hs w
  linear_unique hθ _ hT _ _ hf h hq _ hs _ _ hf' hg he := linear_unique hθ hT hf h hq hs hf' hg he
  local_motion {θ} hθ {i T} hi {s} hs := by
    obtain ⟨U,hU,h⟩ := (trial_motion hθ hi .zero (interior_subset hs)).self_of_nhds
    rw [trial,line_zero] at h
    exact ⟨curve i 0 s 0, by simp [initial], T ∩ U,
      inter_mem (mem_interior_iff_mem_nhds.mp hs) hU, h⟩
  variations {_} hθ {T} hT {i v} hi hv {s} hs := by
    have h := pair_of hi.toBase hv.reg hs
    have c := (curve_cd hθ h).1
    have he {t} (ht : t ∈ T) := Pencil.image hθ hT hi hv hs ht
    refine ⟨curve i v s, c, jet_span hT hs ?_ (hi.qclass _ hs) (fun _ ht => (he ht).1),
      jet_span hT hs (cd_dPar (c.of_le (by decide))) (hv.qclass _ hs)
        (fun _ ht => (he ht).2.deriv), ?_⟩
    · have cd := c.slotComp (p:=s) ((contDiffAt_const (c := (0:ℝ))).prodMk contDiffAt_id) rfl
      exact cd.of_le (by decide)
    · filter_upwards [trial_motion hθ hi.toBase hv.reg hs] with c hc
      exact ⟨initial c,hc⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.SlotDesk.flow

end

/-!
## Periodic solver on continuous paths

For linear equations in a finite-dimensional space, with a general
linear twist. The obstruction is the gap between the monodromy
and the twist; on its invertible locus the solution depends smoothly
on continuous coefficient paths.

The time paths are always read starting at the time of observation.
This sliding treatment yields joint estimates in time and data
parameters without differentiating moving boundaries.
-/

section
namespace Band
open SmoothBranching SmoothBranching.Cusp

open Filter Set ContinuousLinearMap
open scoped Topology ContDiff unitInterval SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev End (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

attribute [local irreducible] pathPrimitive

theorem cd_push : ContDiff ℝ ∞ (fun p : C(I,E →L[ℝ] F) => nemCLM p) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (n:=∞) (E := C(I,E →L[ℝ] F))
    (F := C(I,E) →L[ℝ] C(I,F)) (nemCLM (K:=I) (E:=E) (F:=F))

section

variable [CompleteSpace E] {d : ℝ} {A : C(I, End E)} {Z : End E}

/-- Volterra map on a band of length d. -/
def vol (d : ℝ) (A : C(I, End E)) : End C(I,E) :=
  pathVolterra (nemCLM (d • A))

theorem vol_inv : (vol d A).IsInvertible ∧ ‖(vol d A).inverse‖ ≤ Real.exp ‖d • A‖ :=
  pathVolterra_inverse (d • A).continuous (nemCLM_apply _) (d • A).norm_coe_le_norm

/-- Read the endpoint of an IVP. -/
def read (d : ℝ) (A : C(I, End E)) : C(I,E) →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ 1).comp (vol d A).inverse

def mon (d : ℝ) (A : C(I, End E)) : End E :=
  (read d A).comp (pathConstL I)

def kick (d : ℝ) (A : C(I, End E)) : C(I,E) →L[ℝ] E :=
  (read d A).comp (d • pathPrimitive)

def gap (d : ℝ) (A : C(I, End E)) (Z : End E) : End E :=
  Z - mon d A

/-- Return the initial value satisfying the twist boundary condition. -/
def pick (d : ℝ) (A : C(I, End E)) (Z : End E) : C(I,E) →L[ℝ] E :=
  (gap d A Z).inverse.comp (kick d A)

theorem cd_inverse {Z : End E} (h : Z.IsInvertible) :
    ContDiffAt ℝ ∞ inverse Z := by
  obtain ⟨e,rfl⟩ := h
  exact contDiffAt_map_inverse e

section
variable {l : F → ℝ} {a : F → C(I, End E)} {z : F → End E} {x : F}
  (hl : ContDiffAt ℝ ∞ l x) (ha : ContDiffAt ℝ ∞ a x)
include hl ha

theorem cd_vol :
    ContDiffAt ℝ ∞ (fun y => vol (l y) (a y)) x :=
  contDiffAt_const.sub (contDiffAt_const.clm_comp
    (cd_push.comp_contDiffAt _ (hl.smul ha)))

theorem cd_read :
    ContDiffAt ℝ ∞ (fun y => read (l y) (a y)) x :=
  contDiffAt_const.clm_comp ((cd_inverse (vol_inv (A:=a x) (d:=l x)).1).slotComp (cd_vol hl ha) rfl)

theorem cd_mon :
    ContDiffAt ℝ ∞ (fun y => mon (l y) (a y)) x :=
  (cd_read hl ha).clm_comp contDiffAt_const

theorem cd_kick :
    ContDiffAt ℝ ∞ (fun y => kick (l y) (a y)) x :=
  (cd_read hl ha).clm_comp (hl.smul contDiffAt_const)

theorem cd_gap (hz : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun y => gap (l y) (a y) (z y)) x :=
  hz.sub (cd_mon hl ha)

theorem cd_pick (hz : ContDiffAt ℝ ∞ z x) (hg : (gap (l x) (a x) (z x)).IsInvertible) :
    ContDiffAt ℝ ∞ (fun y => pick (l y) (a y) (z y)) x :=
  ((cd_inverse hg).slotComp (cd_gap hl ha hz) rfl).clm_comp (cd_kick hl ha)

end

theorem endpoint {b y : C(I,E)} (hy : PathDeriv y (fun t => d • (A t (y t) + b t))) :
    y 1 = mon d A (y 0) + kick d A b := by
  let g := nemCLM (d • A) y
  have hg : PathDeriv y (g + d • b : C(I,E)) := by
    have e : ⇑(g + d • b : C(I,E)) = _ := funext fun t => (smul_add d (A t (y t)) (b t)).symm
    rw [e]
    exact hy
  have e := eq_pathPrimitive_iff.mpr ⟨hg,rfl⟩
  rw [map_add,map_smul] at e
  have hv : vol d A y = pathConstL I (y 0) + d • pathPrimitive b := by
    change y - pathPrimitive g = _
    rw [sub_eq_iff_eq_add, add_assoc, add_comm _ (pathPrimitive g)]
    exact e
  calc y 1 = read d A (vol d A y) :=
        (congrArg (fun f : C(I,E) => f 1) (vol_inv.1.inverse_apply_self y)).symm
    _ = _ := by rw [hv,map_add]; rfl

end

/-- Read a path on a sliding time window. -/
def scan (d : ℝ) (f : ℝ → E) (s : ℝ) : C(I,E) :=
  .mkD (fun u => f (s + (u:ℝ)*d)) 0

variable {s d : ℝ}

omit [NormedSpace ℝ E] in
theorem scan_val {f : ℝ → E} (h : ContinuousOn f (uIcc s (s+d))) (u : I) :
    scan d f s u = f (s + (u:ℝ)*d) := by
  apply ContinuousMap.mkD_apply_of_continuous
  have e : ⇑(pathTime s (s+d)) = (fun u : I => s + (u:ℝ)*d) := funext fun u => by
    simp [pathTime_apply]
  have h' : Continuous (f ∘ pathTime s (s+d)) :=
    h.comp_continuous (pathTime s (s+d)).continuous (pathTime_mem _ _)
  rw [e] at h'
  exact h'

omit [NormedSpace ℝ E] in
theorem scan_eq {f : ℝ → E} (h : Continuous f) (d s : ℝ) (u : I) :
    scan d f s u = f (s + (u:ℝ)*d) :=
  scan_val h.continuousOn u

theorem cd_scan {f : F → ℝ → E} {x : F} {k : ℕ∞ω}
    (h : ∀ t, ContDiffAt ℝ k (Function.uncurry f) (x,t)) (hk : k ≠ ω) (d s : ℝ) :
    ContDiffAt ℝ k (fun y : F × ℝ => scan d (f y.1) y.2) (x,s) := by
  let r (z : (F × ℝ) × ℝ) := f z.1.1 (z.1.2 + z.2*d)
  have c t : ContDiffAt ℝ k r ((x,s),t) :=
    (h (s+t*d)).slotComp (contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.add (contDiffAt_snd.mul contDiffAt_const))) rfl
  have g := contDiffAt_mkD (γ := ⟨_, continuous_subtype_val (p:=fun t => t ∈ I)⟩)
    (fun t => c _) hk
  exact g

omit [NormedSpace ℝ E] in
theorem scan_per {f : ℝ → E} {p : ℝ} (h : Function.Periodic f p) (d : ℝ) :
    Function.Periodic (scan d f) p := by
  intro s
  have e (u : I) : f (s+p + (u:ℝ)*d) = f (s + (u:ℝ)*d) := by rw [add_right_comm, h]
  simp_rw [scan,e]

omit [NormedSpace ℝ E] in
theorem scan_zero (d s : ℝ) : scan d (0 : ℝ → E) s = 0 :=
  ContinuousMap.ext fun _ => scan_eq continuous_zero d s _

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem scan_map {f : ℝ → E} {g : E → F} (hf : Continuous f)
    (hg : ∀ t, ContinuousAt g (f t)) (d s : ℝ) :
    scan d (fun t => g (f t)) s = nem g (scan d f s) := by
  have h : Continuous (fun t => g (f t)) :=
    continuous_iff_continuousAt.mpr fun t => (hg t).comp hf.continuousAt
  ext u
  rw [nem_apply_of_continuousAt,scan_eq h,scan_eq hf]
  intro t
  rw [scan_eq hf]
  exact hg _

omit [NormedSpace ℝ E] in
theorem continuous_scan {f : ℝ → E} (hf : Continuous f) (d : ℝ) :
    Continuous (scan d f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  unfold Function.uncurry
  simp_rw [scan_eq hf]
  exact hf.comp (continuous_fst.add ((continuous_subtype_val.comp continuous_snd).mul continuous_const))

variable {A : ℝ → End E} {Z : End E} {b y : ℝ → E}

def Solves (A : ℝ → End E) (b y : ℝ → E) : Prop :=
  ∀ t, HasDerivAt y (A t (y t) + b t) t

def Returns (Z : End E) (d : ℝ) (y : ℝ → E) : Prop :=
  ∀ s, y (s + d) = Z (y s)

variable [CompleteSpace E]

theorem hit (ha : ContinuousOn A (uIcc s (s+d))) (hb : ContinuousOn b (uIcc s (s+d)))
    (hy : ∀ t ∈ uIcc s (s+d), HasDerivWithinAt y (A t (y t) + b t) (uIcc s (s+d)) t) :
    y (s+d) = mon d (scan d A s) (y s) + kick d (scan d A s) (scan d b s) := by
  have hc : ContinuousOn y (uIcc s (s+d)) := fun _ h => (hy _ h).continuousWithinAt
  have h := pathDeriv_rescale hy (γ := scan d y s) (fun u => by
    simp [scan_val hc, pathTime_apply])
  have hd : PathDeriv (scan d y s)
      (fun u => d • (scan d A s u (scan d y s u) + scan d b s u)) := by
    simp_rw [scan_val ha,scan_val hb,scan_val hc]
    simpa [pathTime_apply] using h
  have e := endpoint hd
  rw [scan_val hc,scan_val hc] at e
  simpa using e

theorem cond (ha : Continuous A) (hb : Continuous b) (hy : Solves A b y) :
    y (s+d) = Z (y s) ↔
      gap d (scan d A s) Z (y s) = kick d (scan d A s) (scan d b s) := by
  rw [gap, sub_apply, sub_eq_iff_eq_add',
    hit ha.continuousOn hb.continuousOn (fun _ _ => (hy _).hasDerivWithinAt)]
  exact eq_comm

theorem picked (ha : Continuous A) (hb : Continuous b) (hy : Solves A b y)
    (hr : Returns Z d y) (hg : (gap d (scan d A s) Z).IsInvertible) :
    y s = pick d (scan d A s) Z (scan d b s) := by
  rw [pick, comp_apply, ← (cond ha hb hy).mp (hr s), hg.inverse_apply_self]

theorem ivp (ha : Continuous A) (hb : Continuous b) (s : ℝ) (x : E) :
    ∃ y, Solves A b y ∧ y s = x := by
  obtain ⟨y, he, hd⟩ := exists_linear_ode isPreconnected_univ ha.continuousOn
    hb.continuousOn (mem_univ s) x
  exact ⟨y, fun t => (hd _ (mem_univ t)).hasDerivAt univ_mem, he⟩

/-- Compatibility with translation through a period. Plus absence of twisted
homogeneous modes. -/
structure Clear (A : ℝ → End E) (Z : End E) (d : ℝ) : Prop where
  cont : Continuous A
  twists (t : ℝ) (x : E) : A (t+d) (Z x) = Z (A t x)
  zero {y : ℝ → E} : Solves A 0 y → Returns Z d y → y = 0

omit [CompleteSpace E] in
theorem Clear.ret (h : Clear A Z d) (hr : Returns Z d b) (hy : Solves A b y)
    (hs : y (s+d) = Z (y s)) :
    Returns Z d y := by
  have e : EqOn (fun t => y (t+d)) (fun t => Z (y t)) univ := by
    apply unique_linear_ode isPreconnected_univ (A := fun t => A (t+d)) (b := fun t => b (t+d))
      (h.cont.comp (continuous_id'.add continuous_const)).continuousOn _ _ (mem_univ s) hs
    · intro t _
      exact ((hy (t+d)).comp_add_const _ _).hasDerivWithinAt
    · intro t _
      have hh := Z.hasFDerivAt.comp_hasDerivAt t (hy t)
      rw [map_add, ← h.twists, ← hr] at hh
      exact hh.hasDerivWithinAt
  exact fun t => e (mem_univ t)

variable [FiniteDimensional ℝ E]

theorem Clear.inv (h : Clear A Z d) (s : ℝ) :
    (gap d (scan d A s) Z).IsInvertible := by
  let g := gap d (scan d A s) Z
  have hi (x : E) (hx : g x = 0) : x = 0 := by
    obtain ⟨y, hy, rfl⟩ := ivp h.cont continuous_zero s x
    have hs : y (s+d) = Z (y s) := (cond h.cont continuous_zero hy).mpr (by
      rw [scan_zero,map_zero]
      exact hx)
    rw [h.zero hy (h.ret (fun _ => (map_zero Z).symm) hy hs)]
    rfl
  have hb : (g : E →ₗ[ℝ] E).ker = ⊥ := LinearMap.ker_eq_bot'.mpr hi
  have hsur := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hb)
  exact ⟨ContinuousLinearEquiv.ofBijective g hb (LinearMap.range_eq_top.mpr hsur), rfl⟩

theorem Clear.solve (h : Clear A Z d) (hb : Continuous b) (hr : Returns Z d b) :
    ∃! y, Solves A b y ∧ Returns Z d y := by
  obtain ⟨y, hy, he⟩ := ivp h.cont hb 0 (pick d (scan d A 0) Z (scan d b 0))
  have r : Returns Z d y := h.ret hr hy ((cond (s := 0) h.cont hb hy).mpr (by
    rw [he,pick,comp_apply,(h.inv 0).self_apply_inverse]))
  refine ⟨y,⟨hy, r⟩, ?_⟩
  rintro z ⟨hz,rz⟩
  funext t
  rw [picked h.cont hb hz rz (h.inv t), picked h.cont hb hy r (h.inv t)]

end Band
end

namespace Band
open SmoothBranching SmoothBranching.Cusp

open Filter Set ContinuousLinearMap
open scoped Topology ContDiff unitInterval SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : ℝ → End E} {d μ : ℝ}

/-! ### A criterion from ancient uniqueness -/

def Past (y : ℝ → E) (μ t : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s ≤ t, ‖y s‖ ≤ C * Real.exp (-μ * s)

omit [NormedSpace ℝ E] in
theorem Past.zero (μ t : ℝ) : Past (0 : ℝ → E) μ t :=
  ⟨0, fun _ _ => by simp⟩

theorem Past.map (L : E →L[ℝ] F) {y : ℝ → E} {t} (h : Past y μ t) :
    Past (fun s => L (y s)) μ t := by
  obtain ⟨C,h⟩ := h
  refine ⟨‖L‖*C, fun s hs => (L.le_opNorm _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s hs) (norm_nonneg _)

theorem Returns.past {y : ℝ → E} {Z : End E}
    (h : Returns Z d y) (hd : 0 < d)
    (hc : Continuous y) (hz : ∀ x, Real.exp (-μ * d) * ‖x‖ ≤ ‖Z x‖)
    (t : ℝ) : Past y μ t := by
  let f s := ‖y s‖ / Real.exp (-μ*s)
  have hf : Continuous f := hc.norm.div (continuous_const.mul continuous_id').rexp
    (fun _ => Real.exp_ne_zero _)
  have step s : f s ≤ f (s+d) := by
    dsimp [f]
    rw [h,mul_add,Real.exp_add]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.exp_ne_zero _), mul_comm]
    exact hz _
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=t) (b:=t+d)).exists_bound_of_continuousOn hf.continuousOn
  have b (n : ℕ) (s) (hs : t-s ≤ n*d) (hs' : s ≤ t+d) : f s ≤ C := by
    induction n generalizing s with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hs
      exact (Real.le_norm_self _).trans (hC _ ⟨by linarith,hs'⟩)
    | succ n ih =>
      by_cases ht : t ≤ s
      · exact (Real.le_norm_self _).trans (hC _ ⟨ht,hs'⟩)
      rw [Nat.cast_succ] at hs
      exact (step _).trans (ih _ (by linarith) (by linarith))
  refine ⟨C, fun s hs => (div_le_iff₀ (Real.exp_pos _)).mp ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/d)
  exact b n s ((div_lt_iff₀ hd).mp hn).le (by linarith)

structure Stable (A : ℝ → End E) (d μ : ℝ) : Prop where
  pos : 0 < d
  cont : Continuous A
  period : Function.Periodic A d
  ancient {y : ℝ → E} (t : ℝ) : (∀ s ≤ t, HasDerivAt y (A s (y s)) s) →
    Past y μ t → y t = 0

theorem Stable.clear (h : Stable A d μ) {Z : End E}
    (hc : ∀ t x, A t (Z x) = Z (A t x))
    (hz : ∀ x, Real.exp (-μ * d) * ‖x‖ ≤ ‖Z x‖) : Clear A Z d := by
  refine ⟨h.cont, fun t x => by rw [h.period,hc], ?_⟩
  intro y hy hr
  have hdy s : HasDerivAt y (A s (y s)) s := by simpa using hy s
  have hcy := continuous_iff_continuousAt.mpr (fun s => (hdy s).continuousAt)
  exact funext fun t => h.ancient t (fun s _ => hdy s) (hr.past h.pos hcy hz t)

theorem Stable.real (h : Stable A d μ) {z : ℝ} (hz : Real.exp (-μ * d) ≤ |z|) :
    Clear A (z • ContinuousLinearMap.id ℝ _) d := by
  apply h.clear
  · exact fun _ _ => map_smul _ _ _
  · intro x
    rw [smul_apply,id_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-! ### Twisted solver -/

abbrev Scan (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := ℂ →L[ℝ] E

def cx : (E →L[ℝ] F) →L[ℝ] Scan E →L[ℝ] Scan F := compL ℝ ℂ E F

def cscalar : ℂ →L[ℝ] End (Scan E) :=
  (compL ℝ ℂ ℂ E).flip.comp (mul ℝ ℂ).flip

def pairL : E × E →L[ℝ] Scan E :=
  ((smulRightL ℝ ℂ E Complex.reCLM).comp (fst ℝ E E)) -
    ((smulRightL ℝ ℂ E Complex.imCLM).comp (snd ℝ E E))

theorem pairL_self (x : Scan E) : pairL (x 1, x (-Complex.I)) = x := by
  ext w
  exact (Cx.formula (Cx.ofLinear x.toLinearMap) w).symm

def probeL : ℂ →L[ℝ] Scan E →L[ℝ] E := apply ℝ E

def record (x : Cx E) : Scan E :=
  LinearMap.toContinuousLinearMap x.toLinear

def recordAt (y : Cx (ℝ → E)) (t : ℝ) : Scan E :=
  record (y.at t)

theorem cont_scan {x : ℝ → Scan E} (h : ∀ w, Continuous (fun t => x t w)) : Continuous x := by
  have hp := pairL.continuous.comp ((h 1).prodMk (h (-Complex.I)))
  exact hp.congr fun t => pairL_self _

theorem hd_scan {x : ℝ → Scan E} {t : ℝ} {v : Scan E} :
    HasDerivAt x v t ↔ ∀ w, HasDerivAt (fun s => x s w) (v w) t := by
  constructor
  · intro h w
    exact (probeL (E:=E) w).hasFDerivAt.comp_hasDerivAt t h
  · intro h
    have hp := pairL.hasFDerivAt.comp_hasDerivAt t ((h 1).prodMk (h (-Complex.I)))
    simpa only [Function.comp_def,pairL_self] using hp

theorem norm_spin {z : ℂ} (hz : z ≠ 0) (x : Scan E) :
    ‖z‖ * ‖x‖ ≤ ‖cscalar z x‖ := by
  rw [mul_comm]
  apply (le_div_iff₀ (norm_pos_iff.mpr hz)).mp
  apply opNorm_le_bound _ (by positivity)
  intro w
  have e := (cscalar z x).le_opNorm (w/z)
  change ‖x (w/z*z)‖ ≤ _ at e
  rwa [div_mul_cancel₀ _ hz,norm_div, ← mul_div_assoc,mul_comm _ ‖w‖,
    mul_div_assoc,mul_comm] at e

theorem Stable.complex (h : Stable A d μ) : Stable (fun t => cx (A t)) d μ := by
  refine ⟨h.pos, cx.continuous.comp h.cont, fun _ => congrArg cx (h.period _), ?_⟩
  intro y t hd hb
  ext w
  exact h.ancient t (fun _ hs => hd_scan.mp (hd _ hs) w) (hb.map (probeL w))

theorem Stable.twisted (h : Stable A d μ) {z : ℂ} (hz : Real.exp (-μ * d) ≤ ‖z‖) :
    Clear (fun t => cx (A t)) (cscalar z) d := by
  apply h.complex.clear (fun _ _ => rfl)
  have hn := norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)
  exact fun _ => (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (norm_spin hn _)

theorem returns_record {z : ℂ} {y : Cx (ℝ → E)} :
    Returns (cscalar z) d (recordAt y) ↔ Cx.Twist d z y := by
  constructor
  · exact fun h w t => congrArg (fun x : Scan E => x w) (h t)
  · exact fun h t => ContinuousLinearMap.ext fun w => h w t

theorem solves_record {b y : Cx (ℝ → E)} :
    Solves (fun t => cx (A t)) (recordAt b) (recordAt y) ↔
    ∀ w, Solves A (b w) (y w) :=
  ⟨fun h w t => hd_scan.mp (h t) w, fun h t => hd_scan.mpr fun w => h w t⟩

theorem Stable.twist_solve [FiniteDimensional ℝ E] (h : Stable A d μ)
    {z : ℂ} (hz : Real.exp (-μ * d) ≤ ‖z‖)
    {b : Cx (ℝ → E)} (hb : ∀ w, Continuous (b w)) (hr : Cx.Twist d z b) :
    ∃! y : Cx (ℝ → E), Cx.Twist d z y ∧ ∀ w, Solves A (b w) (y w) := by
  have hc : Continuous (recordAt b) := cont_scan hb
  obtain ⟨f, hf, hu⟩ := (h.twisted hz).solve hc (returns_record.mpr hr)
  let y := Cx.pack (fun t => Cx.ofLinear (f t).toLinearMap)
  have e : recordAt y = f := rfl
  rw [← e] at hf hu
  refine ⟨y,⟨returns_record.mp hf.2, solves_record.mp hf.1⟩, ?_⟩
  rintro x ⟨hr',hs⟩
  have hx := hu (recordAt x) ⟨solves_record.mpr hs, returns_record.mpr hr'⟩
  exact Cx.ext fun w => funext fun t =>
    congrArg (fun g : ℝ → Scan E => g t w) hx

end Band

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk
