module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# The seam reduction

Here we specify exactly what is needed from the WP theory on finite
slabs to run the spectral calculations. See Hc,Hf. In particular
we have a qualification (`Venue`) for a fixed take. It allows working
within a band of levels (up to `h`), freely relaxing `h` down to a fixed
`roof`. It includes a decomposition into rough/decaying and smoothing
parts (`Ice`). It allows us to work with actual solutions throughout
(i.e., no generalized solutions).

We **needn't** have uniform WP constants over the band (nor over
different slabs). For families of takes we also need hypotheses
on variation. We won't need any continuity of the decomposition.

The levels are spatial regularity exponents; wages for a drive include
some extra time regularity, see the `Gauge` file here.
-/

set_option autoImplicit false
set_option genSizeOf false

public section

noncomputable section

open SmoothBranching

open Set SmoothBranching.Ultra

namespace Turf
open SmoothBranching.Turf

@[expose, upar_def] def bottom (θ : Turf) : ℝ := 0.976 * θ.S

/-- A spare lower level with weaker rate (useful at exterior poles,
to be able to use forces even less regular than the cusps). -/
@[expose, upar_def] def tropical (θ : Turf) : ℕ := θ.S * 98 / 100

@[expose, upar_def] def roof (θ : Turf) : ℕ := θ.S + 5000 * θ.B

@[expose, upar_def] def attic (θ : Turf) : ℕ := θ.S + 15000 * θ.B

@[expose] def Level (θ : Turf) (h : ℕ) (j : ℝ) : Prop := θ.bottom ≤ j ∧ j ≤ h

/-- The projection is estimated on data down to this level. -/
@[expose, upar_def] def readLevel (θ : Turf) : ℝ := θ.S + 42

/-- Rate used in the decay condition. -/
@[expose, upar_def] def frost (θ : Turf) : ℝ := -(0.05 / θ.S)

theorem Level.mono {θ : Turf} {h h' : ℕ} {j : ℝ} (hj : θ.Level h j) (hle : h ≤ h') :
    θ.Level h' j :=
  ⟨hj.1, hj.2.trans (Nat.cast_le.mpr hle)⟩

end Turf

namespace Stab
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching.Stab

class StateAPI [Tracks] : Prop where
  st_valid {θ : Turf} {j : ℝ} : (stGauge θ j).Valid
  st_down {θ : Turf} {j k c : ℝ} {x : State θ}
    (hx : stGauge θ j x c) (h : k ≤ j) : stGauge θ k x c
  st_sep {θ : Turf} {j : ℝ} : (stGauge θ j).Separated
  st_complete {θ : Turf} {j : ℝ} (hj : 20 ≤ j) : (stGauge θ j).Complete
  st_compact {θ : Turf} {j k : ℝ} (hk : 20 ≤ k) (h : k < j) (c : ℝ) :
    (stGauge θ k).Compact {x | stGauge θ j x c}

export StateAPI (st_valid st_down st_sep st_complete st_compact)

variable [Tracks] {θ : Turf}

namespace Take

/-! ## The fixed take -/

abbrev slab (τ : Take θ) : Set ℝ := Icc 0 τ.P

/-- A good estimate for the linearization on a finite interval. -/
structure Desk (τ : Take θ) (fb : Bool) (a z j R M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound {s c} (hs : τ.FlowOn fb (Icc a z) s)
    (hd : τ.vol j (Icc a z) R s.drive c)
    (hx : stGauge θ j (τ.slice a s) c) :
    Body.volume θ (Icc a z) s.body (M * c) ∧
      ∀ t ∈ Icc a z, stGauge θ j (τ.slice t s) (M * c)

/-- A good decomposition of the true seam map. -/
structure Ice (τ : Take θ) (h : ℕ) (H : Module.End ℝ (State θ)) (M : ℝ) : Prop where
  smooth : (stGauge θ θ.bottom).op (stGauge θ h) ⇑(τ.A - H) M
  decay (j : ℕ) (lo : θ.S ≤ j) (hi : j ≤ h) :
    Green.Decay (stGauge θ j) (stGauge θ (j - 0.01)) H (θ.frost * τ.P) M
  tropical :
    Green.Decay (stGauge θ θ.tropical) (stGauge θ (θ.tropical - 0.01)) H (1.2 * τ.P) M

structure Venue (τ : Take θ) (h : ℕ) : Prop where
  valid : θ.Valid
  one : 1 ≤ τ.P
  gamma : 0 < τ.γ
  warmup : θ.frost < -100 * τ.γ
  roof : θ.roof ≤ h
  start (n : ℤ) : τ.Start true (n * τ.P)
  restrict {fb T U s} (hs : τ.FlowOn fb T s) (hU : U ⊆ T)
    (ht : τ.StageOn fb T) (hu : τ.StageOn fb U) : τ.FlowOn fb U s
  shift {s} (hs : τ.Flows s) (n : ℤ) : τ.Flows (Song.shift τ.P n s)
  slice_shift {s} (hs : τ.Flows s) (hp : τ.Spool s.tape) (n : ℤ) (t : ℝ) :
    τ.slice t (Song.shift τ.P n s) = τ.slice (t + n * τ.P) s
  ivp {fb a z j R d x} (haz : a < z) (ha : τ.Start fb a)
    (hj : θ.Level h j) (hR : 0 < R)
    (hd : (τ.vol j (Icc a z) R).mem d) (hx : (stGauge θ j).mem x) :
    ∃ s, τ.FlowOn fb (Icc a z) s ∧ s.drive = d ∧ τ.slice a s = x
  through {j d} {x : ℤ → State θ}
    (hj : θ.Level h j) (hd : τ.Admit j d) (hx : ∀ n, (stGauge θ j).mem (x n))
    (eqn : ∀ n, x (n + 1) = τ.A (x n) + τ.kick (Drive.shift τ.P n d)) :
    ∃ s, τ.Flows s ∧ s.drive = d ∧ τ.slices s = x
  desk {fb a z j R} (haz : a < z) (ha : τ.Start fb a)
    (hj : θ.Level h j) (hR : 0 < R) :
    ∃ M, τ.Desk fb a z j R M
  ice : ∃ H M, τ.Ice h H M

abbrev Ready (τ : Take θ) := τ.Venue θ.roof

/-! ## Families -/

/-- A venue within budget (possibly a polynomial budget). -/
structure Priced (b : Budget) (P : ℝ) (τ : Hy (Take θ)) (h : ℕ) : Prop where
  period : Ev (τ.P = P)
  venue : Ev (τ.Venue h)
  desk {fb : Bool} {a z j R : ℝ} (haz : a < z) (ha : Ev (τ.Start fb a))
    (hj : θ.Level h j) (hR : 0 < R) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (τ.Desk fb a z j R M)
  ice :
    ∃ (H : Hy (Module.End ℝ (State θ))) (M : Hy ℝ),
      M ≲[b] 1 ∧ Ev (τ.Ice h H M)

/-- Desk estimate for a difference at fixed input. -/
structure Rub (τ σ : Take θ) (fb : Bool) (a z j R ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  bound {s s' c}
    (hs : τ.FlowOn fb (Icc a z) s) (hs' : σ.FlowOn fb (Icc a z) s')
    (ed : s'.drive = s.drive) (ex : σ.slice a s' = τ.slice a s)
    (hd : τ.vol j (Icc a z) R s.drive c) (hx : stGauge θ j (τ.slice a s) c) :
    Body.volume θ (Icc a z) (s'.body - s.body) (ε * c) ∧
      ∀ t ∈ Icc a z, stGauge θ (j - 10) (σ.slice t s' - τ.slice t s) (ε * c)

/-- Smallness of changes within budget. -/
structure Close (b : Budget) (τ σ : Hy (Take θ)) (h : ℕ) : Prop where
  period : Ev (σ.P = τ.P)
  rub {fb : Bool} {a z j R : ℝ} (haz : a < z)
    (ha : Ev (τ.Start fb a)) (ha' : Ev (σ.Start fb a))
    (hj : θ.Level h j) (hR : 0 < R) :
    ∃ ε : Hy ℝ, ε ≺[b] 1 ∧ Ev (τ.Rub σ fb a z j R ε)

/-- The hypotheses for continuation from a given take. -/
structure Limit (τ : Take θ) (σ : Hy (Take θ)) : Prop where
  ready : τ.Ready
  priced : Priced .base τ.P σ θ.roof
  close : Close .base τ σ θ.roof
  gamma : σ.γ - τ.γ ≺₀ 1

/-- The cube analogue of the desk estimate (with a loss). The family
is assumed to have common period P. -/
structure DeskBox (P : ℝ) (B : Box) (τ : Cu (Take θ)) (fb : Bool)
    (a z j R M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound {s : Cu (Song θ)} {c : ℝ} (hs : B.At (τ.FlowOn fb (Icc a z) s))
    (hd : (volume θ P j (Icc a z) R θ.gain).box B s.drive c)
    (hx : (stGauge θ j).box B (τ.slice a s) c) :
    (Body.volume θ (Icc a z)).box B s.body (M * c) ∧
      ∀ t ∈ Icc a z, (stGauge θ (j - 10)).box B (τ.slice t s) (M * c)

structure Board (b : Budget) (P : ℝ) (B : Hy Box) (τ : HC (Take θ)) (h : ℕ) : Prop where
  dim : Ev (B.dim ≤ 10)
  price (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ B.axes)) : Priced b P (vertex s τ) h
  deskBox {fb : Bool} {a z j R : ℝ} (haz : a < z) (ha : Ev (B.At (τ.Start fb a)))
    (hj : θ.Level h j) (hR : 0 < R) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (DeskBox P B τ fb a z j R M)

/-! ## Linear solution selector -/

omit [Tracks] in
private theorem select {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (S : Submodule ℝ E) (f : E →ₗ[ℝ] F) :
    ∃ g : F →ₗ[ℝ] E, ∀ x ∈ S, g (f x) ∈ S ∧ f (g (f x)) = f x := by
  let l := f.comp S.subtype
  obtain ⟨s, hs⟩ := l.rangeRestrict.exists_rightInverse_of_surjective l.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨S.subtype.comp g, fun x hx => ⟨(g _).property, ?_⟩⟩
  rw [← hg] at hs
  exact congrArg Subtype.val (LinearMap.congr_fun hs (l.rangeRestrict ⟨x, hx⟩))

/-- A linear choice of slab solution. -/
def perform (τ : Take θ) (fb : Bool) (a z : ℝ) :
    State θ × Drive →ₗ[ℝ] Song θ :=
  (select (τ.flowSpace fb (Icc a z)) ((τ.slice a).prod Song.drive)).choose

variable {τ : Take θ} {h : ℕ} {j R M : ℝ} {x : State θ} {d : Drive}

theorem Venue.perform_spec (v : τ.Venue h) {fb : Bool} {a z : ℝ}
    (haz : a < z) (ha : τ.Start fb a)
    (hj : θ.Level h j) (hR : 0 < R)
    (hd : (τ.vol j (Icc a z) R).mem d) (hx : (stGauge θ j).mem x) :
    let s := τ.perform fb a z (x, d)
    τ.FlowOn fb (Icc a z) s ∧ s.drive = d ∧ τ.slice a s = x := by
  obtain ⟨s, hs, rfl, rfl⟩ := v.ivp haz ha hj hR hd hx
  have hb := (select _ ((τ.slice a).prod Song.drive)).choose_spec s hs
  exact ⟨hb.1, congrArg Prod.snd hb.2, congrArg Prod.fst hb.2⟩

/-! ## Basic consequences -/

variable {b : Budget} {P : ℝ} {σ : Hy (Take θ)}

theorem Venue.priced (v : τ.Venue h) (b) : Priced b τ.P τ h where
  period := .of_forall rfl
  venue := .of_forall v
  desk haz ha hj hR :=
    let ⟨_, hd⟩ := v.desk haz (ev_const.mp ha) hj hR
    ⟨_, .const _, .of_forall hd⟩
  ice :=
    let ⟨_, _, hi⟩ := v.ice
    ⟨_, _, .const _, .of_forall hi⟩

theorem Venue.pos (v : τ.Venue h) : 0 < τ.P := zero_lt_one.trans_le v.one

theorem Venue.bottom (v : τ.Venue h) : θ.Level h θ.bottom := by
  unfold Turf.Level
  upar at v.valid.tower [v.roof]

theorem Venue.high (v : τ.Venue h) : θ.Level h θ.high := by
  unfold Turf.Level Turf.high
  upar at v.valid.tower [v.roof]

theorem Venue.mid (v : τ.Venue h) : θ.Level h θ.mid := by
  unfold Turf.Level Turf.mid
  upar at v.valid.tower [v.roof]

theorem Venue.floor (v : τ.Venue h) : θ.Level h θ.floor := by
  unfold Turf.Level Turf.floor
  upar at v.valid.tower [v.roof]

theorem Venue.readLevel (v : τ.Venue h) : θ.Level h θ.readLevel := by
  unfold Turf.Level
  upar at v.valid.tower [v.roof]

theorem Priced.valid (v : Priced b P σ h) : θ.Valid :=
  ev_const.mp (v.venue.mono (fun p => p.valid))

theorem Priced.pos (v : Priced b P σ h) : 0 < P := by
  apply ev_const.mp
  filter_upwards [v.venue, v.period] with i hv he
  exact he ▸ hv.pos

end Take

variable [StateAPI]

theorem mem_st_down {j k : ℝ} {x : State θ}
    (hx : (stGauge θ j).mem x) (h : k ≤ j) : (stGauge θ k).mem x :=
  let ⟨_, hx⟩ := hx; ⟨_, st_down hx h⟩

theorem st_op_down {j k : ℝ} (h : k ≤ j) :
    (stGauge θ j).op (stGauge θ k) id 1 :=
  ⟨zero_le_one, fun _ _ hx => by rw [one_mul]; exact st_down hx h⟩

theorem st_banach {j : ℝ} (h : 20 ≤ j) : Green.Banach (stGauge θ j) :=
  ⟨st_valid, st_sep, st_complete h⟩

namespace Take

variable {τ : Take θ} {h h' : ℕ} {j R M c : ℝ}

theorem Ice.down {H} (hi : τ.Ice h H M) (hle : h' ≤ h) : τ.Ice h' H M :=
  ⟨⟨hi.smooth.1, fun _ _ hx => st_down (hi.smooth.2 hx) (by exact_mod_cast hle)⟩,
   fun j l u => hi.decay j l (u.trans hle), hi.tropical⟩

theorem Venue.down (v : τ.Venue h) (hr : θ.roof ≤ h') (hle : h' ≤ h) : τ.Venue h' :=
  { v with
    roof := hr
    ivp := fun haz ha hj => v.ivp haz ha (hj.mono hle)
    through := fun hj => v.through (hj.mono hle)
    desk := fun haz ha hj => v.desk haz ha (hj.mono hle)
    ice := let ⟨_, _, hi⟩ := v.ice; ⟨_, _, hi.down hle⟩ }

theorem Venue.ready (v : τ.Venue h) : τ.Ready := v.down le_rfl v.roof

variable {σ : Hy (Take θ)} {b : Budget} {P : ℝ}

theorem Priced.down (v : Priced b P σ h) (hr : θ.roof ≤ h') (hle : h' ≤ h) :
    Priced b P σ h' where
  period := v.period
  venue := v.venue.mono (fun vh => vh.down hr hle)
  desk haz ha hj := v.desk haz ha (hj.mono hle)
  ice := let ⟨_, _, hM, hi⟩ := v.ice; ⟨_, _, hM, hi.mono (fun i => i.down hle)⟩

omit [StateAPI] in
theorem Close.down {σ' : Hy (Take θ)} (v : Close b σ σ' h) (hle : h' ≤ h) :
    Close b σ σ' h' where
  period := v.period
  rub haz ha ha' hj := v.rub haz ha ha' (hj.mono hle)

theorem Board.down {B : Hy Box} {σ : HC (Take θ)} (v : Board b P B σ h)
    (hr : θ.roof ≤ h') (hle : h' ≤ h) : Board b P B σ h' where
  dim := v.dim
  price s hs := (v.price s hs).down hr hle
  deskBox haz ha hj := v.deskBox haz ha (hj.mono hle)

/-! ## Desk consequences and stepping -/

variable {s s' : Song θ} {d : Drive} {x : State θ} {a z : ℝ} {fb : Bool}

theorem Desk.zero (l : τ.Desk fb a z j R M) (hs : τ.FlowOn fb (Icc a z) s)
    (hd : s.drive = 0) (hx : τ.slice a s = 0) :
    Body.volume θ (Icc a z) s.body 0 ∧ ∀ t ∈ Icc a z, τ.slice t s = 0 :=
  have h := l.bound hs (hd ▸ vol_valid.zero) (hx ▸ st_valid.zero)
  have he := mul_zero M
  ⟨he ▸ h.1, fun _ ht => st_sep (he ▸ h.2 _ ht)⟩

theorem Desk.agree (l : τ.Desk fb a z j R M)
    (hs : τ.FlowOn fb (Icc a z) s) (hs' : τ.FlowOn fb (Icc a z) s')
    (hd : s.drive = s'.drive) (hx : τ.slice a s = τ.slice a s') :
    Body.volume θ (Icc a z) (s.body - s'.body) 0 ∧
      ∀ t ∈ Icc a z, τ.slice t s = τ.slice t s' := by
  have hss : τ.FlowOn fb (Icc a z) (s - s') := (τ.flowSpace _ _).sub_mem hs hs'
  have h := l.zero hss (by rw [map_sub, hd, sub_self]) (by rw [map_sub, hx, sub_self])
  simpa only [map_sub, sub_eq_zero] using h

theorem Desk.rub_self (l : τ.Desk fb a z j R M) : τ.Rub τ fb a z j R 0 :=
  ⟨le_rfl, fun hs hs' hd hx _ _ => by
    rw [zero_mul]
    have h := l.agree hs' hs hd hx
    exact ⟨h.1, fun t ht => by rw [h.2 t ht, sub_self]; exact st_valid.zero⟩⟩

theorem Venue.limit (v : τ.Venue h) : τ.Limit τ where
  ready := v.ready
  priced := v.ready.priced _
  close := {
    period := .of_forall rfl
    rub := fun haz ha _ hj hR =>
      let ⟨_, l⟩ := v.ready.desk haz (ev_const.mp ha) hj hR
      ⟨0, Budget.strict_base.mpr (strict_zero_iff.mpr (.of_forall one_ne_zero)),
        .of_forall l.rub_self⟩ }
  gamma := by simp only [sub_self]; exact .zero

theorem Desk.step (l : τ.Desk true 0 τ.P j R M) (hp : 0 ≤ τ.P)
    (hs : τ.FlowOn true τ.slab s) :
    τ.slice τ.P s = τ.A (τ.slice 0 s) + τ.kick s.drive :=
  step_eq (fun _ ht hx hd => (l.zero ht hd hx).2 _ (right_mem_Icc.mpr hp)) hs

theorem Venue.step (v : τ.Venue h) (hs : τ.FlowOn true τ.slab s) :
    τ.slice τ.P s = τ.A (τ.slice 0 s) + τ.kick s.drive :=
  let ⟨_, l⟩ := v.desk (fb := true) v.pos .zero v.bottom zero_lt_one
  l.step v.pos.le hs

theorem Desk.step_bound (l : τ.Desk true 0 τ.P j R M)
    (v : τ.Venue h) (hj : θ.Level h j) (hR : 0 < R)
    (hd : τ.vol j τ.slab R d c) (hx : stGauge θ j x c) :
    stGauge θ j (τ.A x + τ.kick d) (M * c) := by
  obtain ⟨s, hs, rfl, rfl⟩ := v.ivp (fb := true) v.pos .zero hj hR ⟨_, hd⟩ ⟨_, hx⟩
  rw [← v.step hs]
  exact (l.bound hs hd hx).2 _ (right_mem_Icc.mpr v.pos.le)

theorem Desk.A_bound (l : τ.Desk true 0 τ.P j R M)
    (v : τ.Venue h) (hj : θ.Level h j) (hR : 0 < R) :
    (stGauge θ j).op (stGauge θ j) τ.A M :=
  ⟨l.nonneg, fun _ _ hx => by
    simpa using l.step_bound v hj hR (vol_valid.zero_of_nonneg (st_valid.nonneg hx)) hx⟩

theorem Desk.kick_bound (l : τ.Desk true 0 τ.P j R M)
    (v : τ.Venue h) (hj : θ.Level h j) (hR : 0 < R) :
    (τ.vol j τ.slab R).op (stGauge θ j) τ.kick M :=
  ⟨l.nonneg, fun _ _ hd => by
    simpa using l.step_bound v hj hR hd (st_valid.zero_of_nonneg (vol_valid.nonneg hd))⟩

theorem Venue.A_bound (v : τ.Venue h) (hj : θ.Level h j) :
    ((stGauge θ j).op (stGauge θ j)).mem τ.A :=
  let ⟨_, l⟩ := v.desk (fb := true) v.pos .zero hj zero_lt_one
  ⟨_, l.A_bound v hj zero_lt_one⟩

theorem Venue.kick_bound (v : τ.Venue h) (hj : θ.Level h j) (hR : 0 < R) :
    ((τ.vol j τ.slab R).op (stGauge θ j)).mem τ.kick :=
  let ⟨_, l⟩ := v.desk (fb := true) v.pos .zero hj hR
  ⟨_, l.kick_bound v hj hR⟩

omit [StateAPI] in
theorem Venue.short (v : τ.Venue h) (hs : τ.Flows s) : τ.FlowOn true τ.slab s :=
  v.restrict hs (subset_univ _) .univ .zero

theorem Venue.recurrence (v : τ.Venue h) (hs : τ.Flows s) (hp : τ.Spool s.tape) (n : ℤ) :
    τ.slices s (n + 1) = τ.A (τ.slices s n) + τ.kick (Drive.shift τ.P n s.drive) := by
  have h := v.step (v.short (v.shift hs n))
  rw [v.slice_shift hs hp, v.slice_shift hs hp, zero_add, Song.drive_shift] at h
  rw [slices_apply, Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm]
  exact h

theorem Venue.unique (v : τ.Venue h) (hs : τ.Flows s) (hs' : τ.Flows s')
    (hd : s.drive = s'.drive) (hx : τ.slices s = τ.slices s') : s = s' := by
  have eq (t : ℝ) : s.u t = s'.u t ∧ s.slots t = s'.slots t := by
    obtain ⟨n, hn⟩ := exists_int_lt (t / τ.P)
    have ht := (lt_div_iff₀ v.pos).mp hn
    have ht' := right_mem_Icc.mpr ht.le
    obtain ⟨_, l⟩ := v.desk ht (v.start n) v.bottom zero_lt_one
    have h := l.agree
      (v.restrict hs (subset_univ _) .univ (v.start n).stage)
      (v.restrict hs' (subset_univ _) .univ (v.start n).stage) hd (congrFun hx n)
    obtain ⟨hu, hq⟩ := Body.volume_zero h.1
    rw [map_sub] at hu hq
    exact ⟨sub_eq_zero.mp (hu ht'), sub_eq_zero.mp (hq ht')⟩
  exact Song.ext hd (Body.ext (funext fun t => (eq t).1) (funext fun t => (eq t).2))

variable {τ' : Take θ}

theorem Rub.step_bound (l : τ.Rub τ' true 0 τ.P j R M)
    (v : τ.Venue h) (v' : τ'.Venue h) (he : τ'.P = τ.P)
    (hj : θ.Level h j) (hR : 0 < R)
    (hd : τ.vol j τ.slab R d c) (hx : stGauge θ j x c) :
    stGauge θ (j - 10) ((τ'.A x + τ'.kick d) - (τ.A x + τ.kick d)) (M * c) := by
  have hd' : τ'.vol j τ'.slab R d c := by unfold vol slab; rw [he]; exact hd
  obtain ⟨s, hs, rfl, rfl⟩ := v.ivp (fb := true) v.pos .zero hj hR ⟨_, hd⟩ ⟨_, hx⟩
  obtain ⟨s', hs', ed, ex⟩ := v'.ivp (fb := true) v'.pos .zero hj hR ⟨_, hd'⟩ ⟨_, hx⟩
  have h := v'.step hs'
  rw [ed, ex, he] at h
  rw [← h, ← v.step hs]
  rw [he] at hs'
  exact (l.bound hs hs' ed ex hd hx).2 _ (right_mem_Icc.mpr v.pos.le)

theorem Rub.A_bound (l : τ.Rub τ' true 0 τ.P j R M)
    (v : τ.Venue h) (v' : τ'.Venue h) (he : τ'.P = τ.P)
    (hj : θ.Level h j) (hR : 0 < R) :
    (stGauge θ j).op (stGauge θ (j - 10)) (fun x => τ'.A x - τ.A x) M :=
  ⟨l.nonneg, fun _ _ hx => by
    simpa using l.step_bound v v' he hj hR (vol_valid.zero_of_nonneg (st_valid.nonneg hx)) hx⟩

theorem Rub.kick_bound (l : τ.Rub τ' true 0 τ.P j R M)
    (v : τ.Venue h) (v' : τ'.Venue h) (he : τ'.P = τ.P)
    (hj : θ.Level h j) (hR : 0 < R) :
    (τ.vol j τ.slab R).op (stGauge θ (j - 10)) (fun d => τ'.kick d - τ.kick d) M :=
  ⟨l.nonneg, fun _ _ hd => by
    simpa using l.step_bound v v' he hj hR hd (st_valid.zero_of_nonneg (vol_valid.nonneg hd))⟩

theorem Priced.A_bound (v : Priced b P σ h) (hj : θ.Level h j) :
    (fun x => σ.A x) ≲g[b,(stGauge θ j).op (stGauge θ j)] 1 := by
  obtain ⟨M, c, l⟩ := v.desk (fb := true) v.pos (.of_forall .zero) hj zero_lt_one
  refine ⟨M, ?_, c⟩
  filter_upwards [l, v.venue, v.period] with i d a e
  rw [← e] at d
  exact d.A_bound a hj zero_lt_one

theorem Priced.kick_bound (v : Priced b P σ h) (hj : θ.Level h j) (hR : 0 < R) :
    (fun d => σ.kick d) ≲g[b,(σ.vol j σ.slab R).op (stGauge θ j)] 1 := by
  obtain ⟨M, c, l⟩ := v.desk (fb := true) v.pos (.of_forall .zero) hj hR
  refine ⟨M, ?_, c⟩
  filter_upwards [l, v.venue, v.period] with i d a e
  rw [← e] at d
  exact d.kick_bound a hj hR

variable {σ' : Hy (Take θ)}

theorem Close.A_bound (l : Close b σ σ' h) (v : Priced b P σ h) (v' : Priced b P σ' h)
    (hj : θ.Level h j) :
    (fun x => σ'.A x - σ.A x) ≺₀g[b,(stGauge θ j).op (stGauge θ (j - 10))] 1 := by
  obtain ⟨M, c, d⟩ := l.rub (fb := true) v.pos (.of_forall .zero) (.of_forall .zero)
    hj zero_lt_one
  refine ⟨M, ?_, c.little⟩
  filter_upwards [d, v.venue, v'.venue, v.period, l.period] with i d a a' e p
  rw [← e] at d
  exact d.A_bound a a' p hj zero_lt_one

theorem Close.kick_bound (l : Close b σ σ' h) (v : Priced b P σ h) (v' : Priced b P σ' h)
    (hj : θ.Level h j) (hR : 0 < R) :
    (fun d => σ'.kick d - σ.kick d) ≺₀g[b,(σ.vol j σ.slab R).op (stGauge θ (j - 10))] 1 := by
  obtain ⟨M, c, d⟩ := l.rub (fb := true) v.pos (.of_forall .zero) (.of_forall .zero) hj hR
  refine ⟨M, ?_, c.little⟩
  filter_upwards [d, v.venue, v'.venue, v.period, l.period] with i d a a' e p
  rw [← e] at d
  exact d.kick_bound a a' p hj hR

/-! ## The clean seam

We verify the hypotheses for the dichotomy. In essence the rough part
is past-invertible and remaining errors are compact; all compatibly
with the estimates as we vary the take. -/

open SmoothBranching.Green

variable {H : Module.End ℝ (State θ)} {r : ℝ}

theorem Ice.decay_relax (hi : τ.Ice h H M) (k : ℕ) {i j : ℝ}
    (le : θ.S ≤ k ∧ k ≤ h ∧ k ≤ i ∧ j ≤ k - (0.01 : ℝ)) :
    Decay (stGauge θ i) (stGauge θ j) H (θ.frost * τ.P) M := fun n =>
  let ⟨hm, ha⟩ := hi.decay k le.1 le.2.1 n
  ⟨hm, fun _ _ hx => st_down (ha (st_down hx le.2.2.1)) le.2.2.2⟩

local notation "low" => stGauge θ θ.bottom
local notation "base" => stGauge θ θ.floor
local notation "read" => stGauge θ θ.readLevel
local notation "hiG" => stGauge θ θ.high

private theorem ladder (u : θ.Valid) : Ladder low base read read hiG := by
  have bounds : 20 ≤ θ.bottom ∧ θ.bottom ≤ θ.floor ∧ θ.floor < θ.readLevel := by
    unfold Turf.floor
    upar at u.tower
  obtain ⟨hb, bf, fr⟩ := bounds
  have hf := hb.trans bf
  exact ⟨st_banach hb, st_banach hf, st_valid, st_banach (hf.trans fr.le), st_valid,
    ⟨_, st_op_down bf⟩, ⟨_, st_op_down fr.le⟩, ⟨_, st_op_down le_rfl⟩, st_compact hf fr⟩

private theorem chilled (v : τ.Venue h) (hi : τ.Ice h H M) :
    Chilled low base read read hiG τ.A H (θ.frost * τ.P) M where
  smooth :=
    ⟨hi.smooth.1, fun _ _ hx => st_down (hi.smooth.2 (st_down hx v.floor.1)) v.high.2⟩
  weak := hi.decay_relax (θ.S + 30) (by unfold Turf.floor; upar at v.valid.tower [v.roof])
  mid := hi.decay_relax (θ.S + 42) (by unfold Turf.floor; upar at v.valid.tower [v.roof])
  strong := hi.decay_relax (θ.S + 80) (by unfold Turf.high; upar at v.valid.tower [v.roof])

variable [Cold]

theorem Venue.clean (v : τ.Venue h) (hr : θ.frost < r) :
    Clean base read τ.A (r * τ.P) :=
  let ⟨_, _, hi⟩ := v.ice
  (chilled v hi).clean (ladder v.valid) (mul_lt_mul_of_pos_right hr v.pos)
    (v.A_bound v.floor) (v.A_bound v.readLevel)

theorem Priced.compactPast (v : Priced .base P σ h) (hr : θ.frost < r) :
    CompactPast base read σ.A (r * P) := by
  obtain ⟨H, M, c, e⟩ := v.ice
  refine Cold.compactPast (H := H) (ladder v.valid) (mul_lt_mul_of_pos_right hr v.pos)
    ?_ (Budget.bound_base.mp c)
  filter_upwards [v.venue, e, v.period] with i a g d
  rw [← d]
  exact chilled a g

theorem Limit.clean (l : τ.Limit σ) (hr : θ.frost < r) :
    CleanLimit base read τ.A (r * τ.P) σ.A where
  clean := l.ready.clean hr
  ev := by
    filter_upwards [l.priced.venue, l.priced.period] with i v e
    rw [← e]
    exact v.clean hr
  bound := l.priced.A_bound l.ready.floor
  near x hx := by
    have le : θ.floor ≤ θ.readLevel - 10 := by unfold Turf.floor; upar at l.ready.valid.tower
    have h := (l.close.A_bound (l.ready.priced _) l.priced l.ready.readLevel).apply
      (st_valid.bound_const hx)
    simp only [mul_one] at h
    obtain ⟨M, e, c⟩ := h
    exact ⟨M, e.mono (fun e => st_down e le), c⟩
  cp := l.priced.compactPast hr

variable [Dichotomy]

theorem Venue.ancient (v : τ.Venue h) (hr : θ.frost < r) :
    Ancient base read τ.A (r * τ.P) :=
  let ⟨_, h1, h2⟩ := exists_between hr
  (v.clean h1).ancient (mul_lt_mul_of_pos_right h2 v.pos)

theorem Venue.split (v : τ.Venue h) (hr : θ.frost < r) (hg : τ.Separated r) :
    ∃ M, Split base read τ.A (r * τ.P) M :=
  let ⟨_, h1, h2⟩ := exists_between hr
  (v.clean h1).split (mul_lt_mul_of_pos_right h2 v.pos) hg

theorem Venue.gaps {t : ℝ} (v : τ.Venue h) (hr : θ.frost ≤ r) (ht : r < t) :
    ∃ a b, r < a ∧ a < b ∧ b < t ∧ τ.Separated a ∧ τ.Separated b ∧
      τ.Un a = τ.Un b := by
  obtain ⟨r', h1, h2⟩ := exists_between ht
  obtain ⟨a, b, ha, hab, hb, g, g', e⟩ := (v.clean (hr.trans_lt h1)).gaps le_rfl
    (mul_lt_mul_of_pos_right h2 v.pos)
  refine ⟨_, _, h1.trans ((lt_div_iff₀ v.pos).mpr ha),
    div_lt_div_of_pos_right hab v.pos, (div_lt_iff₀ v.pos).mpr hb, ?_⟩
  unfold Separated Un
  simpa only [div_mul_cancel₀ _ v.pos.ne'] using And.intro g (And.intro g' e)

theorem Limit.split (l : τ.Limit σ) (hr : θ.frost < r) (hg : τ.Separated r)
    {r' : Hy ℝ} (hr' : r' - r ≺₀ 1) :
    SplitLimit base read τ.A (r * τ.P) σ.A (r' * σ.P) := by
  obtain ⟨_, h1, h2⟩ := exists_between hr
  refine (l.clean h1).splitLimit (mul_lt_mul_of_pos_right h2 l.ready.pos) hg ?_
  have h : (r' - r) * τ.P ≺₀ 1 := by simpa using hr'.mul_bound (.const τ.P)
  intro c hc
  filter_upwards [l.priced.period, h hc] with i e g
  simpa only [e, sub_mul] using g

omit [StateAPI] [Cold] [Dichotomy] in
theorem Venue.frost_gamma (v : τ.Venue h) : θ.frost < -τ.γ :=
  v.warmup.trans (by linarith only [v.gamma])

theorem Limit.stable (l : τ.Limit σ) (hs : τ.Stable) : Ev σ.Stable := by
  have hr : -σ.γ - -τ.γ ≺₀ 1 := by simpa [sub_eq_add_neg, add_comm] using Little.zero.sub l.gamma
  filter_upwards [(l.split l.ready.frost_gamma (gap_of_zero hs) hr).rank,
    l.priced.venue] with i e v
  let := (v.ancient v.frost_gamma).fd
  exact Submodule.finrank_eq_zero.mp (e.trans ((congrArg
    (fun A : Submodule ℝ (State θ) => Module.finrank ℝ A) hs).trans (finrank_bot ..)))

omit [Cold] [Dichotomy] in
theorem Venue.stable_of_nil (v : τ.Venue h) {n : ℕ} (hx : (base).mem x)
    (e : (τ.A ^ n) x = 0) :
    x ∈ Green.Stable base τ.A (r * τ.P) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at e
    rw [e]
    exact Submodule.zero_mem _
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at e
    obtain ⟨_, hA⟩ := v.A_bound v.floor
    obtain ⟨c, hc⟩ := hx
    obtain ⟨C, h⟩ := (mem_stable st_valid).mp (ih ⟨_, hA.2 hc⟩ e)
    refine (mem_stable st_valid).mpr ⟨max c (C / weight (r * τ.P) 1), ?_⟩
    intro k
    cases k with
    | zero => simpa using st_valid.mono hc (le_max_left ..)
    | succ k =>
      rw [pow_succ, Module.End.mul_apply, Nat.cast_succ, w_add, mul_comm (weight _ (k : ℤ)),
        ← mul_assoc]
      exact st_valid.mono (h k) (mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (w_pos ..)).mp (le_max_right ..)) (w_nn ..))

theorem Venue.proj_nil (v : τ.Venue h) (hr : θ.frost < r) (hg : τ.Separated r)
    {n : ℕ} (hx : (base).mem x) (e : (τ.A ^ n) x = 0) :
    τ.proj r x = 0 :=
  let ⟨_, h⟩ := v.split hr hg
  h.projects.kill (v.stable_of_nil hx e)

end Take

end Stab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
