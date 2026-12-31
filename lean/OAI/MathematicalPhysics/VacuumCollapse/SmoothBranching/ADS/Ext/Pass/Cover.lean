module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI

/-!
# Transport along a trajectory

Here is a device for pushing loads to waste (`Cover`). Work with a
first order system
`∂_a J^a = F + B J`,
with vector load F and pointwise linear operation B. We solve this along
a single trajectory, picking up a load supported near its start. The
equation need not hold at the terminal end.

We also track uniform regularity and estimates (width, price).

* `Transport.Data.transport`: solve the system with currents, via
  a material ODE and a conservation identity.
* `Prolong.Task.transport`: specialize it to solve symmetric tensor
  divergence, for load f. Take an auxiliary current `(Q,R)` with
  equations
  ```
  ∂_a Q^{ab}  = f^b + (∂_a Γ^b_cd) L^{cda}
  ∂_c R^{cab} = Q^{ab} - Γ^b_cd L^{cda},
  ```
  L linear in R, with symmetry in the first two indices, satisfying
  `L^{abc} + L^{cba} = R^{cab} + R^{acb}`. Then `S^{ab} := ∂_c L^{abc}`
  is symmetric with
  ```
  (div S)^b = ∂_a∂_c R^{cab} + Γ^b_cd S^{cd} = f^b.
  ```
  We get a localized version of this equation by transporting the
  auxiliary system, which has no symmetry constraint.
* `Metric`: bounds in terms of the metric.

This is for the compact WKB construction in the reflecting argument
(`breact` in ADS, "Divergence on an overlap"). Like ADS we use transport
to waste; here we write the prolongation behind the deformation complex
argument directly on the current side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Cover

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open ZoomCalc.Cart (size)

variable [Zoom]

local notation "Z" => (K × K4)

abbrev Coord := Fin 4

def axis (a : Coord) : Z := (0, Pi.single a 1)

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Space-time partial derivative. -/
def d (a : Coord) (f : Z → A) (z : Z) : A :=
  difZ f z (axis a)

end

namespace Transport

open scoped FastAdd

def time : Set K := Icc 0 1

structure Path where
  s : K → Z
  u : K → K4
  init : s 0 = 0
  lifts : LiftsOn s time
  velocity : LiftsOn u time
  dif (t : K) : t ∈ Ioo 0 1 → HasDifZ s t 1 (0, u t)
  price : ∀ t ∈ time, Price 0 (u t)

def send {A : Type} [SMul K A] (v : K4) (x : A) (a : Coord) : A :=
  v a • x

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [Reps A R]

abbrev Reaction (A : Type) [AddCommGroup A] [Module K A] :=
  Z → (Coord → A) →ₗ[K] A

variable [Cart A]

structure Data (r p : ℝ) (γ : Path) (B : Reaction A) (f : Z → A) (cut : Z → K) : Prop where
  uniform : UniformZ r f
  price : Price p f
  uniform_cut : UniformZ r cut
  range (z : Z) : cut z ∈ Icc 0 1
  one (z : Z) : f z ≠ 0 → cut z = 1
  lifts : Lifts (fun x : Z × (Coord → A) => B x.1 x.2)
  hol (z : Z) : Hol (fun x : Z × (Coord → A) => B x.1 x.2) (disc r z ×ˢ univ)
  /-- Tame reaction coefficients times speed. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ time, ∀ z, cut z ≠ 0 → ∀ y : A,
    size (B (z + γ.s t) (send (γ.u t) y)) ≤ K.real C * size y

theorem time_u : uIcc 0 1 = time :=
  uIcc_of_le zero_le_one

theorem time_ord : time.OrdConnected :=
  ordConnected_Icc

theorem time_zero : 0 ∈ time :=
  left_mem_Icc.mpr zero_le_one

theorem time_one : 1 ∈ time :=
  right_mem_Icc.mpr zero_le_one

variable {r p : ℝ} {γ : Path} {B : Reaction A} {f : K × K4 → A} {cut : K × K4 → K}

def field (γ : Path) (B : Reaction A) (cut : Z → K) (z : Z) (t : K) (x : A) : A :=
  cut z • B (z + γ.s t) (send (γ.u t) x)

def lag (γ : Path) (B : Reaction A) (f : Z → A) (cut : Z → K) (z : Z) : K → A :=
  flowZ (field γ B cut z) 0 (f z)

theorem lag_zero (z : Z) : lag γ B f cut z 0 = f z :=
  flowZ_self ..

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

namespace Data

variable (h : Data r p γ B f cut)

include h

theorem lifts_field {P S : Type} [Reps P S] {U : Set P} {z : P → Z} {t : P → K} {x : P → A}
    (hz : LiftsOn z U) (ht : LiftsOn t U) (hm : MapsTo t U time) (hx : LiftsOn x U) :
    LiftsOn (fun i => field γ B cut (z i) (t i) (x i)) U :=
  (h.uniform_cut.lifts.comp hz (mapsTo_univ ..)).smul <| h.lifts.comp
    ((hz.add (γ.lifts.comp ht hm)).pair
      (.pi fun a => ((γ.velocity.comp ht hm).apply a).smul hx))
    (mapsTo_univ ..)

variable [GenericTheory]

theorem soft (z : Z) :
    ∃ L, FlowSoftZ (field γ B cut z) time (fun _ => univ) L := by
  obtain ⟨C, hC, hb⟩ := h.bound
  have hc : 0 ≤ K.real C := by simpa using K.real_strictMono.monotone hC
  refine ⟨fun _ => K.real C, FlowSoftZ.of_limited
    (h.lifts_field (.const z) LiftsOn.id.fst (fun _ hw => hw.1) LiftsOn.id.snd)
    ?_ (.const _) (fun _ _ => hc) ?_⟩
  · intro t ht x _ y _
    unfold field
    have e : send (γ.u t) x - send (γ.u t) y = send (γ.u t) (x-y) :=
      funext fun a => (smul_sub ..).symm
    rw [← smul_sub, ← map_sub, e, Cart.size_smul, abs_of_nonneg (h.range z).1]
    by_cases hz : cut z = 0
    · rw [hz, zero_mul]
      exact mul_nonneg hc (Cart.size_nonneg _)
    · exact (mul_le_of_le_one_left (Cart.size_nonneg _) (h.range z).2).trans (hb t ht z hz _)
  · intro a b hs
    have ha := hs left_mem_uIcc
    have hb' := hs right_mem_uIcc
    refine ⟨C, ?_⟩
    rw [integralZ_const_boxZ, Cart.content_k, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_left hc (abs_sub_le_iff.mpr
      ⟨(sub_le_self b ha.1).trans hb'.2, (sub_le_self a hb'.1).trans ha.2⟩)

variable [SolveTheory]

theorem flow (z : Z) :
    FlowZ (field γ B cut z) (lag γ B f cut z) time :=
  let ⟨_, hs⟩ := h.soft z
  hs.toFlowLipZ.ivp time_ord time_zero _

theorem lifts_lag {P S : Type} [Reps P S] {U : Set P} {z : P → Z} {t : P → K}
    (hz : LiftsOn z U) (ht : LiftsOn t U) (hm : MapsTo t U time) :
    LiftsOn (fun i => lag γ B f cut (z i) (t i)) U := by
  have sub : ∀ i ∈ U, uIcc 0 (t i) ⊆ time :=
    fun _ hi => time_ord.uIcc_subset time_zero (hm hi)
  refine liftsOn_flowZ (D := fun _ _ => univ)
    (fun i hi => (h.flow (z i)).mono (sub i hi)) ?_
    (fun _ _ => ⟨1, zero_lt_one, fun _ _ _ _ => trivial⟩) (.const 0) ?_ ht
  · exact h.lifts_field (hz.comp LiftsOn.id.fst (fun _ hi => hi.1)) LiftsOn.id.snd.fst
      (fun _ hi => sub _ hi.1 hi.2.1) LiftsOn.id.snd.snd
  · simpa only [lag_zero] using h.uniform.lifts.comp hz (mapsTo_univ ..)

omit h [AddCommGroup R] [Module ℝ R] [RepsCart A R] [GenericTheory] [SolveTheory] in
theorem solves_zero (z : Z) : SolvesZ (field γ B cut z) (fun _ => 0) time := by
  have e (t) : field γ B cut z t 0 = 0 := by
    have : send (γ.u t) (0:A) = 0 := funext fun _ => smul_zero _
    rw [field, this, map_zero, smul_zero]
  exact ⟨.const _, (LiftsOn.const 0).congr (fun t _ => (e t).symm),
    fun _ => by simp only [e, sub_self, integralZ_zero]⟩

theorem price_lag (z : Z) {t : K} (ht : t ∈ time) :
    Price p (lag γ B f cut z t) := by
  obtain ⟨L, hs⟩ := h.soft z
  have sub := time_ord.uIcc_subset time_zero ht
  have cmp := hs.toFlowLipZ.compare (h.flow z).toSolvesZ (fun _ _ => trivial)
    (solves_zero z) (fun _ _ => trivial) sub
  simp only [sub_zero, lag_zero] at cmp
  have hp := (Cart.price_size.mpr (h.price.apply z)).mul (hs.price_growth sub)
  rw [add_zero] at hp
  exact Cart.price_size.mp (hp.of_le (Cart.size_nonneg _) cmp)

theorem vanishes {z : Z} (hz : f z = 0) {t : K} (ht : t ∈ time) :
    lag γ B f cut z t = 0 :=
  let sub := time_ord.uIcc_subset time_zero ht
  ((h.flow z).unique sub ((solves_zero z).mono sub) ((lag_zero z).trans hz).symm).symm

theorem hol_lag (z : Z) {t : K} (ht : t ∈ time) :
    Hol (fun y => lag γ B f cut y t) (disc r z) := by
  have sub := time_ord.uIcc_subset time_zero ht
  intro g ag mg
  refine arc_solution (c := fun _ _ => 0) (d := p-1)
    (fun q _ => (h.flow (g q)).toSolvesZ.mono sub) ?_ (fun _ _ => LiftsOn.const _) ?_
    (fun _ _ => Arc.const _) ?_ ?_
  · intro q _
    obtain ⟨L, hs⟩ := h.soft (g q)
    exact ⟨L, hs.mono sub (fun _ _ => subset_univ _)⟩
  · intro q _ s hs
    rw [mem_disc, sub_zero]
    exact (h.price_lag _ (sub hs)).high (sub_lt_self p zero_lt_one)
  · intro s _ x ax _
    have au : Arc (fun q => send (γ.u s) (x q)) :=
      arc_pi_iff.mpr fun _ => .smul (.const _) ax
    refine (h.uniform_cut.hol z ag mg).smul <|
      h.hol (z + γ.s s) ((ag.add (.const _)).pair au) (fun q hq => ⟨?_, trivial⟩)
    rw [mem_disc, add_sub_add_right_eq_sub]
    exact mg hq
  · simp only [lag_zero]
    exact h.uniform.hol z ag mg

end Data

/-! ### Eulerian identity -/

def eul (γ : Path) (B : Reaction A) (f : Z → A) (cut : Z → K) (z : Z) (t : K) : A :=
  lag γ B f cut (z - γ.s t) t

theorem time_near {t : K} (ht : t ∈ Ioo 0 1) : NearZ t time := by
  obtain ⟨p, hp⟩ := exists_low ht.1.ne'
  obtain ⟨q, hq⟩ := exists_low (sub_pos.mpr ht.2).ne'
  refine ⟨max p q, fun x hx => ?_⟩
  have hl := (mem_disc.mp hx).abs_lt (hp.mono (le_max_left _ q))
  have hu := (mem_disc.mp hx).abs_lt (hq.mono (le_max_right p _))
  rw [abs_of_pos ht.1, abs_lt] at hl
  rw [abs_of_pos (sub_pos.mpr ht.2), abs_lt] at hu
  exact ⟨by simpa using (lt_sub_iff_add_lt.mp hl.1).le,
    (sub_lt_sub_iff_right t).mp hu.2 |>.le⟩

variable [GenericTheory]
open Filter

theorem dif_of_slope {g j : K → A} {t : K} (ht : NearZ t time) (hj : LiftsOn j time)
    (he : ∀ v ∈ time, g v - g t = (v - t) • j v) :
    HasDifZ g t 1 (j t) := by
  have hj' : LiftsOn (fun v => size (j v - j t)) time :=
    Cart.lifts_size.comp (hj.sub (.const _)) (mapsTo_univ ..)
  have hn : LimZ (nhdsZ t) j (j t) := by
    have h := hj'.tendsto ht
    rw [sub_self, Cart.size_zero] at h
    intro p
    filter_upwards [h.eventually (eventually_high_nhdsZ p)] with v hv
    exact Cart.price_size.mp (by simpa using hv.price)
  have hm : Tendsto (fun s => t + s) (puncturedZ 0) (nhdsZ t) := by
    simpa only [add_zero] using ((LimZ.const t).add (LimZ.punctured (x := (0 : K)))).tendsto
  refine hasDifZ_iff_limZ.mpr ((hn.comp hm).congr ?_)
  filter_upwards [eventually_ne_puncturedZ, hm (mem_nhdsZ.mpr ht)] with s hs hv
  rw [smul_eq_mul, mul_one, he (t+s) hv, add_sub_cancel_left, inv_smul_smul₀ hs]

/-- Differentiate on the diagonal. Hold the new parameter fixed when
taking the time difference; its divided difference is an integral and
is continuous jointly. -/
theorem dif_diagonal [IntegrationTheory] {g j : K → K → A} {b : A} {t : K} (ht : NearZ t time)
    (hj : LiftsOn (Function.uncurry j) (time ×ˢ time))
    (he : ∀ v ∈ time, g v v - g v t = ∫ᶻ s in t..v, j v s)
    (hg : HasDifZ (fun v => g v t) t 1 b) :
    HasDifZ (fun v => g v v) t 1 (j t t + b) := by
  let D := fun v => ∫ᶻ x, j v (Cart.boxMap t v x) ∂unitZ
  have hbox {v} (hv : v ∈ time) : (boxZ t v).set ⊆ time :=
    boxZ_set_k t v ▸ time_ord.uIcc_subset ht.mem hv
  have hl : LiftsOn D time := by
    refine liftsOn_boxZ (.const _) (.const _) ?_
    exact hj.comp (f := fun w : K × K => (w.1, Cart.boxMap t w.1 w.2))
      (LiftsOn.id.fst.pair
        ((LiftsOn.const t).add ((LiftsOn.id.fst.sub (.const t)).mul LiftsOn.id.snd)))
      (fun _ hx => ⟨hx.1, hbox hx.1 (Cart.mapsTo_boxMap t _ hx.2)⟩)
  have hm (x : K) : Cart.boxMap t t x = t := by
    change t + (t-t)*x = _
    rw [sub_self, zero_mul, add_zero]
  have hd : D t = j t t := by
    simp only [D, hm, integralZ_const, unitZ_mass, one_smul]
  have hd' : HasDifZ (fun v => g v v - g v t) t 1 (D t) := by
    refine dif_of_slope ht hl (fun v hv => ?_)
    have h : LiftsOn (j v) (boxZ t v).set :=
      hj.comp ((LiftsOn.const v).pair .id) (fun _ hx => ⟨hv, hbox hv hx⟩)
    rw [sub_self, sub_zero, he v hv, boxZ_eq_unitZ h, Cart.content_k]
  simpa only [sub_add_cancel, hd] using hd'.add hg

namespace Data

variable [SolveTheory] (h : Data r p γ B f cut)

include h

theorem lifts_eul {P S : Type} [Reps P S] {U : Set P} {z : P → Z} {t : P → K}
    (hz : LiftsOn z U) (ht : LiftsOn t U) (hm : MapsTo t U time) :
    LiftsOn (fun i => eul γ B f cut (z i) (t i)) U :=
  h.lifts_lag (hz.sub (γ.lifts.comp ht hm)) ht hm

theorem hol_eul (z : Z) {t : K} (ht : t ∈ time) :
    Hol (fun x => eul γ B f cut x t) (disc r z) := by
  intro g ag mg
  exact h.hol_lag (z - γ.s t) ht (ag.sub (.const _)) <| fun q hq => by
    rw [mem_disc, sub_sub_sub_cancel_right]
    exact mg hq

theorem field_lag (z : Z) {t : K} (ht : t ∈ time) :
    field γ B cut (z - γ.s t) t (lag γ B f cut (z - γ.s t) t) =
      B z (send (γ.u t) (eul γ B f cut z t)) := by
  rw [field, sub_add_cancel, eul]
  by_cases hz : f (z - γ.s t) = 0
  · have : send (γ.u t) (0:A) = 0 := funext fun _ => smul_zero _
    rw [h.vanishes hz ht, this, map_zero, smul_zero]
  · rw [h.one _ hz, one_smul]

theorem dif_eul [ArcTheory] [IntegrationTheory] (z : Z) {t : K} (ht : t ∈ Ioo 0 1) :
    HasDifZ (eul γ B f cut z) t 1
      (B z (send (γ.u t) (eul γ B f cut z t)) -
        difZ (fun x => eul γ B f cut x t) z (0, γ.u t)) := by
  have ht' := (time_near ht).mem
  rw [← h.field_lag z ht', sub_eq_add_neg]
  refine dif_diagonal (g := fun v => lag γ B f cut (z - γ.s v))
    (j := fun v s => field γ B cut (z - γ.s v) s (lag γ B f cut (z - γ.s v) s))
    (time_near ht) ?_ (fun v hv => (h.flow _).sub (time_ord.uIcc_subset ht' hv)) ?_
  · have hl : LiftsOn (fun w => z - γ.s w.1) (time ×ˢ time) :=
      (LiftsOn.const z).sub (γ.lifts.comp LiftsOn.id.fst (fun _ hw => hw.1))
    exact h.lifts_field hl LiftsOn.id.snd (fun _ hw => hw.2)
      (h.lifts_lag hl LiftsOn.id.snd (fun _ hw => hw.2))
  · have hd := ((HasDifZ.const z).sub (γ.dif _ ht)).add (.const (γ.s t))
    have hh (x) := (h.hol_eul x ht').atZ (.disc r _)
    have hc := hd.comp (hh _)
    rw [← (hh z).difZ_dir_neg]
    simpa only [sub_add_cancel, add_zero, zero_sub, eul, add_sub_cancel_right] using hc

end Data

def current (γ : Path) (B : Reaction A) (f : Z → A) (cut : Z → K) (z : Z)
    (t : K) : Coord → A :=
  send (γ.u t) (eul γ B f cut z t)

def flux (γ : Path) (B : Reaction A) (f : Z → A) (cut : Z → K) (z : Z) : Coord → A :=
  ∫ᶻ t in (0:K)..1, current γ B f cut z t

omit [GenericTheory] in
theorem sum_axis (v : K4) : (∑ a, v a • axis a) = (0, v) := by
  ext
  · simp [axis, Prod.fst_sum]
  · simp [axis, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

omit [GenericTheory] in
theorem time_box : (boxZ (0:K) 1).set = time :=
  (boxZ_set_k ..).trans time_u

namespace Data

variable [SolveTheory] (h : Data r p γ B f cut)

include h

theorem lifts_current {P S : Type} [Reps P S] {U : Set P} {z : P → Z} {t : P → K}
    (hz : LiftsOn z U) (ht : LiftsOn t U) (hm : MapsTo t U time) :
    LiftsOn (fun i => current γ B f cut (z i) (t i)) U :=
  .pi fun a => ((γ.velocity.comp ht hm).apply a).smul (h.lifts_eul hz ht hm)

theorem hol_current (z : Z) {t : K} (ht : t ∈ time) :
    Hol (fun x => current γ B f cut x t) (disc r z) :=
  fun _ ag mg => arc_pi_iff.mpr fun _ => .smul (.const _) (h.hol_eul z ht ag mg)

theorem d_current [ArcTheory] (z : Z) {t : K} (ht : t ∈ time) :
    difZ (fun x => eul γ B f cut x t) z (0, γ.u t) =
      ∑ a, d a (fun x => current γ B f cut x t) z a := by
  have he := (h.hol_eul z ht).atZ (.disc _ _)
  have hc := (h.hol_current z ht).atZ (.disc _ _)
  rw [← sum_axis, he.difZ_dir_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [he.difZ_dir_smul]
  exact ((hc.hasDifZ (axis a)).apply a).uniq
    ((he.hasDifZ (axis a)).const_smul (γ.u t a)) |>.symm

theorem lifts_current_box (z : Z) :
    LiftsOn (current γ B f cut z) (boxZ 0 1).set :=
  h.lifts_current (.const z) .id (fun _ ht => time_box ▸ ht)

theorem support_flux (z : Z) (hne : flux γ B f cut z ≠ 0) :
    ∃ t ∈ time, f (z - γ.s t) ≠ 0 := by
  by_contra! hz
  apply hne
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  rw [time_box]
  intro t ht
  funext a
  rw [current, send, eul, h.vanishes (hz t ht) ht, smul_zero]
  rfl

variable [IntegrationTheory]

theorem uniform_flux : UniformZ r (flux γ B f cut) := by
  constructor
  · exact liftsOn_boxZ (.const _) (.const _) <|
      h.lifts_current LiftsOn.id.fst LiftsOn.id.snd (fun _ hx => time_box ▸ hx.2)
  · exact fun z => hol_integralZ (fun _ ht => h.hol_current z (time_box ▸ ht))
      (fun _ _ => (h.lifts_current_box _).integrableZ)

theorem price_flux : Price p (flux γ B f cut) := by
  intro z
  have pm : Price 0 (boxZ (0:K) 1).mass := by
    rw [boxZ_mass, Cart.content_k, sub_zero]
    exact .one
  rw [← zero_add p]
  refine price_integralZ_finite pm (h.lifts_current_box z) ?_
  rw [time_box]
  intro t ht a
  simpa only [current, send, eul, zero_add] using ((γ.price t ht).apply a).smul (h.price_lag (z - γ.s t) ht)

theorem lifts_d_current (z : Z) (a : Coord) :
    LiftsOn (fun t => d a (fun x => current γ B f cut x t) z) (boxZ 0 1).set :=
  (integrableZ_difZ_hol
    (fun _ ht => h.hol_current z (time_box ▸ ht))
    (fun _ _ => (h.lifts_current_box _).integrableZ) (.disc _ _) _).lifts

theorem d_flux (z : Z) (a : Coord) :
    d a (flux γ B f cut) z =
      ∫ᶻ t in (0:K)..1, d a (fun x => current γ B f cut x t) z :=
  (hasDifZ_integralZ_finite_hol
    (fun _ ht => h.hol_current z (time_box ▸ ht))
    (fun _ _ => h.lifts_current_box _) (.disc _ _) _).difZ

variable [ArcTheory]

theorem identity (z : Z) :
    eul γ B f cut z 1 - f z =
      B z (flux γ B f cut z) - ∑ a, d a (flux γ B f cut) z a := by
  have hzero : eul γ B f cut z 0 = f z := by rw [eul, lag_zero, γ.init, sub_zero]
  rw [← hzero]
  simp only [h.d_flux, integralZ_apply, flux, map_integralZ]
  rw [← integralZ_sum, ← integralZ_sub]
  refine (integralZ_eq_sub ?_ ?_ ?_).symm
  · rw [time_u]
    exact h.lifts_eul (.const _) .id (fun _ => id)
  · rw [← boxZ_set_k]
    exact ((h.lifts_current_box z).linear _).sub
      (.sum (fun a _ => (h.lifts_d_current z a).apply a))
  · rw [uIoo_of_le zero_le_one]
    intro t ht
    rw [← h.d_current z ⟨ht.1.le, ht.2.le⟩]
    exact h.dif_eul z ht

/-- Solve the vector divergence system by transport along the path.
The only region of error is the terminal translate of the load.
The solution has the original width and price. -/
theorem transport :
    ∃ J : Z → Coord → A, UniformZ r J ∧ Price p J ∧
      (∀ z, J z ≠ 0 → ∃ t ∈ time, f (z - γ.s t) ≠ 0) ∧
      (∀ z, f (z - γ.s 1) = 0 → ∑ a, d a J z a = f z + B z (J z)) := by
  refine ⟨_, h.uniform_flux, h.price_flux, h.support_flux, fun z hz => ?_⟩
  have e := h.identity z
  rw [eul, h.vanishes hz time_one] at e
  apply sub_eq_iff_eq_add.mp
  rw [← neg_sub, ← e, zero_sub, neg_neg]

end Data

end Transport

open Filter

section

theorem price_axis (a : Coord) : Price 0 (axis a) := by
  refine ⟨.zero, fun i => ?_⟩
  simp only [axis, Pi.single_apply]
  split
  · exact .one
  · exact .zero

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [ArcTheory]
variable [Reps A R] {r p : ℝ} {f : K × K4 → A}

theorem price_d (hf : UniformZ r f) (hp : Price p f) (a : Coord) :
    Price (p-r) (d a f) := by
  unfold d
  simpa only [add_zero] using hf.price_difZ hp (price_axis a)

theorem uniform_d [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [TransferTheory] [FilterTheory] (hf : UniformZ r f) (a : Coord) :
    UniformZ r (d a f) where
  lifts := LiftsOn.difZ_family
    (hf.lifts.comp LiftsOn.id.snd (mapsTo_univ ..))
    (fun _ _ => hf.hol _) .id (.const _)
  hol z := (hf.hol z).hol_difZ_const (.disc _ _) _

end

/-! ## Tensor algebra

Specialize to the divergence of a symmetric contravariant tensor
density; we want the load to be such a divergence everywhere except
at the terminal end. We prolong the transport system (in effect
pushing linear and angular momenta) to achieve this. The key is
to express a symmetric tensor correction as a derivative.
-/

abbrev Mat := Matrix Coord Coord K

abbrev Conn := Coord → Coord → Coord → K

def row (a : Coord) : Mat →ₗ[K] K4 where
  toFun x := x a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act : Conn →ₗ[K] Mat →ₗ[K] K4 :=
  LinearMap.mk₂ K (fun Γ x b => ∑ a, ∑ c, Γ b a c * x a c)
    (by intros; funext b; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by intros; funext b; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (by intros; funext b; simp only [Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro k Γ x
      funext b
      simp only [Matrix.smul_apply, Pi.smul_apply, mul_smul_comm, Finset.smul_sum])

theorem act_apply (Γ : Conn) (x : Mat) (b : Coord) :
    act Γ x b = ∑ a, ∑ c, Γ b a c * x a c := rfl

def divergence (Γ : Z → Conn) (x : Z → Mat) (z : Z) : K4 :=
  (∑ a, row a (d a x z)) + act (Γ z) (x z)

namespace Prolong

abbrev State := K4 × (Coord → K4)
abbrev Flux := Coord → State

/-- Symmetric in a,c. -/
def T (J : Flux) (a b c : Coord) : K :=
  (J c).2 a b + (J a).2 c b

/-- Rearrange indices to obtain symmetry in the tensor indices a,b,
recovering T on symmetrization in a,c. -/
def L (c : Coord) : Flux →ₗ[K] Mat where
  toFun J := Matrix.of fun a b => (T J a b c + T J b a c - T J a c b) / 2
  map_add' J J' := by
    ext a b
    simp only [Matrix.add_apply, Matrix.of_apply, T, Pi.add_apply, Prod.snd_add]
    ring
  map_smul' k J := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.of_apply, T, Pi.smul_apply, Prod.smul_snd,
      RingHom.id_apply, smul_eq_mul]
    ring

theorem L_apply (J : Flux) (a b c : Coord) :
    L c J a b = (T J a b c + T J b a c - T J a c b) / 2 := rfl

theorem symm_L (J : Flux) (c : Coord) : (L c J).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, L_apply, L_apply, add_comm (T J b a c)]
  have e : T J b c a = T J a c b := add_comm ..
  rw [e]

theorem row_L (J : Flux) (a c : Coord) :
    row a (L c J) + row c (L a J) = (J c).2 a + (J a).2 c := by
  funext b
  change L c J a b + L a J c b = T J a b c
  simp only [L_apply, T]
  ring

theorem sum_flip {f g : Coord → Coord → K4}
    (h : ∀ a c, f a c + f c a = g a c + g c a) :
    ∑ a, ∑ c, f a c = ∑ a, ∑ c, g a c := by
  have e (p : Coord → Coord → K4) :
      (2:K) • (∑ a, ∑ c, p a c) = ∑ a, ∑ c, (p a c + p c a) := by
    simp only [two_smul, Finset.sum_add_distrib]
    exact congrArg (_ + ·) Finset.sum_comm
  have h2 := two_ne_zero' K
  rw [← inv_smul_smul₀ h2 (∑ a, ∑ c, f a c), ← inv_smul_smul₀ h2 (∑ a, ∑ c, g a c), e, e]
  simp only [h]

def rhs (Γ : Conn) (D : Coord → Conn) : Flux →ₗ[K] State where
  toFun J := ((∑ a, act (D a) (L a J)), fun a => (J a).1 - act Γ (L a J))
  map_add' J J' := by
    simp only [map_add, Finset.sum_add_distrib, Pi.add_apply, Prod.fst_add, Prod.mk_add_mk]
    exact congrArg (Prod.mk _) (funext fun a => add_sub_add_comm ..)
  map_smul' k J := by
    simp only [map_smul, ← Finset.smul_sum, Pi.smul_apply, Prod.smul_fst, RingHom.id_apply]
    exact Prod.ext rfl (funext fun a => (smul_sub ..).symm)

def field (Γ : Z → Conn) : Transport.Reaction State :=
  fun z => rhs (Γ z) (fun a => d a Γ z)

def tensor (J : Z → Flux) (z : Z) : Mat :=
  ∑ c, L c (d c J z)

variable [ArcTheory] {J : K × K4 → Flux} {Γ : K × K4 → Conn} {z : K × K4}

theorem tensor_double (hJ : HolAt J z) :
    ∑ a, row a (d a (tensor J) z) = ∑ a, ∑ c, (d a (d c J) z c).2 a := by
  have hd (a) : d a (tensor J) z = ∑ c, L c (d a (d c J) z) :=
    (HasDifZ.sum (fun c _ =>
      ((hJ.holAt_difZ_const (axis c)).hasDifZ (axis a)).linear (L c))).difZ
  simp only [hd, map_sum]
  refine sum_flip (fun a c => ?_)
  have comm : d c (d a J) z = d a (d c J) z := hJ.difZ_comm ..
  rw [comm, row_L]

/-- Use the second component of the system, differentiated. -/
theorem tensor_step (hJ : HolAt J z) (hΓ : HolAt Γ z) (a : Coord)
    (hs : ∀ᶠ x in nhdsZ z, (∑ c, (d c J x c).2 a) = (J x a).1 - act (Γ x) (L a (J x))) :
    (∑ c, (d a (d c J) z c).2 a) =
      (d a J z a).1 - (act (d a Γ z) (L a (J z)) + act (Γ z) (L a (d a J z))) :=
  ((HasDifZ.sum (fun c _ =>
    (((hJ.holAt_difZ_const (axis c)).hasDifZ (axis a)).apply c).snd.apply a)).congr hs).uniq
      (((hJ.hasDifZ _).apply a).fst.sub
        ((hΓ.hasDifZ _).bilinear ((hJ.hasDifZ _).linear _) act))

/-- The divergence identity for a solution of the transport system. -/
theorem tensor_divergence (hJ : HolAt J z) (hΓ : HolAt Γ z) {f : Z → K4}
    (hs : ∀ᶠ x in nhdsZ z, ∑ c, d c J x c = (f x,0) + field Γ x (J x)) :
    divergence Γ (tensor J) z = f z := by
  have h1 : (∑ a, (d a J z a).1) = f z + ∑ a, act (d a Γ z) (L a (J z)) := by
    rw [← Prod.fst_sum, (mem_nhdsZ.mp hs).mem]
    rfl
  have h2 (a) := tensor_step hJ hΓ a (hs.mono (by
    intro x hx
    rw [← Finset.sum_apply, ← Prod.snd_sum, hx, Prod.snd_add, zero_add]
    rfl))
  rw [divergence, tensor_double hJ]
  simp only [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, tensor, map_sum]
  rw [h1, ← sub_sub, add_sub_cancel_right, sub_add_cancel]

end Prolong

/-! ## Bounds -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def Bound (x : A) (t : K) : Prop :=
  size x ≤ t

namespace Bound
variable {t s : K} {x y : A}

theorem self (x : A) : Bound x (size x) :=
  le_rfl

theorem mono (h : Bound x t) (ht : t ≤ s) : Bound x s :=
  le_trans h ht

variable [GenericTheory]

theorem nonneg (h : Bound x t) : 0 ≤ t :=
  (Cart.size_nonneg _).trans h

theorem add (h : Bound x t) (k : Bound y s) : Bound (x+y) (t+s) :=
  (Cart.size_add_le ..).trans (add_le_add h k)

theorem neg (h : Bound x t) : Bound (-x) t := by
  simpa only [Bound, Cart.size_neg]

theorem sub (h : Bound x t) (k : Bound y s) : Bound (x-y) (t+s) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem smul {c : K} (h : Bound c t) (k : Bound x s) : Bound (c • x) (t*s) := by
  rw [Bound, Cart.size_smul, ← Cart.size_k]
  exact mul_le_mul h k (Cart.size_nonneg _) h.nonneg

theorem mul {c d : K} (h : Bound c t) (k : Bound d s) : Bound (c*d) (t*s) := h.smul k

theorem div_two {c : K} (h : Bound c t) : Bound (c/2) (t/2) := by
  rw [Bound, Cart.size_k] at *
  rw [abs_div, abs_of_pos (zero_lt_two' K)]
  gcongr

theorem apply {f : Coord → A} (h : Bound f t) (i : Coord) : Bound (f i) t := by
  exact Cart.size_le_iff.mpr ⟨h.nonneg, fun j => (Cart.size_le_iff.mp h).2 ⟨i,j⟩⟩

theorem pi {f : Coord → A} (h : ∀ i, Bound (f i) t) : Bound f t :=
  Cart.size_le_iff.mpr ⟨(h 0).nonneg, fun j => (Cart.size_le_iff.mp (h j.1)).2 j.2⟩

theorem entry {m : Mat} (h : Bound m t) (a b) : Bound (m a b) t :=
  (apply (f := fun i j => m i j) h a).apply b

theorem matrix {m : Mat} (h : ∀ a b, Bound (m a b) t) : Bound m t :=
  pi (fun i => pi (h i))

theorem sum {f : Coord → A} (h : ∀ i, Bound (f i) t) : Bound (∑ i, f i) (4*t) := by
  refine Cart.size_le_iff.mpr ⟨mul_nonneg (by norm_num) (h 0).nonneg, fun i => ?_⟩
  rw [map_sum, Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (fun j _ => (Cart.size_le_iff.mp (h j)).2 i)).trans_eq (by simp [Coord]))

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem fst {q : A × B} (h : Bound q t) : Bound q.1 t :=
  Cart.size_le_iff.mpr ⟨h.nonneg, fun i => (Cart.size_le_iff.mp h).2 (Sum.inl i)⟩

theorem snd {q : A × B} (h : Bound q t) : Bound q.2 t :=
  Cart.size_le_iff.mpr ⟨h.nonneg, fun i => (Cart.size_le_iff.mp h).2 (Sum.inr i)⟩

theorem pair {z : B} (h : Bound x t) (k : Bound z t) : Bound (x,z) t := by
  refine Cart.size_le_iff.mpr ⟨h.nonneg, ?_⟩
  rintro (i | i)
  · exact (Cart.size_le_iff.mp h).2 i
  · exact (Cart.size_le_iff.mp k).2 i

theorem act_bound {Γ : Conn} {m : Mat} (h : Bound Γ t) (k : Bound m s) :
    Bound (act Γ m) (16*t*s) := by
  rw [show 16*t*s = 4*(4*(t*s)) by ring]
  refine pi (fun b => ?_)
  rw [act_apply]
  exact .sum fun a => .sum fun c => (((h.apply b).apply a).apply c).mul (k.entry a c)

end Bound
end

namespace Prolong

variable [GenericTheory]

theorem bound_L {J : Flux} {t : K} (h : Bound J t) (c : Coord) : Bound (L c J) (3*t) := by
  have ht (i j k) : Bound (T J i j k) (t+t) :=
    (((h.apply k).snd.apply i).apply j).add (((h.apply i).snd.apply k).apply j)
  refine .matrix (fun a b => ?_)
  rw [L_apply, show 3*t = ((t+t)+(t+t)+(t+t))/2 by ring]
  exact (((ht ..).add (ht ..)).sub (ht ..)).div_two

theorem bound_rhs {Γ : Conn} {D : Coord → Conn} {t s : K} {J : Flux}
    (ht : 1 ≤ t) (hg : Bound Γ t) (hd : ∀ a, Bound (D a) t) (hj : Bound J s) :
    Bound (rhs Γ D J) (192*t*s) := by
  refine Bound.pair
    ((Bound.sum fun a => (hd a).act_bound (bound_L hj a)).mono (le_of_eq (by ring)))
    (Bound.pi (fun a => ?_))
  refine ((hj.apply a).fst.sub (hg.act_bound (bound_L hj a))).mono ?_
  calc
    s + 16*t*(3*s) ≤ (144*t)*s + 16*t*(3*s) :=
      add_le_add_left (le_mul_of_one_le_left hj.nonneg
        (one_le_mul_of_one_le_of_one_le (by norm_num) ht)) _
    _ = 192*t*s := by ring

theorem price_L {J : Flux} {p : ℝ} (h : Price p J) (c : Coord) :
    Price p (L c J) := by
  refine Cart.price_size.mp ?_
  have hp := (Price.real 3).mul (Cart.price_size.mpr h)
  rw [zero_add, map_ofNat] at hp
  exact hp.of_le (Cart.size_nonneg _) (bound_L (.self _) c)

end Prolong

namespace Prolong

open Transport (Path time send)

structure Task (r p : ℝ) (γ : Path) (Γ : Z → Conn) (f : Z → K4) (cut : Z → K) : Prop where
  conn : UniformZ r Γ
  load : UniformZ r f
  price : Price p f
  mask : UniformZ r cut
  range (z : Z) : cut z ∈ Icc 0 1
  one (z : Z) : f z ≠ 0 → cut z = 1
  tame : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ time, ∀ z, cut z ≠ 0 →
    ∃ M, 1 ≤ M ∧ Bound (Γ (z+γ.s t)) M ∧ (∀ a, Bound (d a Γ (z+γ.s t)) M) ∧
      M * size (γ.u t) ≤ K.real C

variable [ArcTheory] [FilterTheory] [TransferTheory] {r p : ℝ} {Γ : K × K4 → Conn}

theorem lifts_field (hg : UniformZ r Γ) :
    Lifts (fun x : Z × Flux => field Γ x.1 x.2) := by
  have hj : UniformZ r (fun x : Z × Flux => x.2) := UniformZ.id.snd
  exact (UniformZ.pair (UniformZ.sum' (fun a _ =>
      (uniform_d hg a).pre_fst.bilinear (hj.linear' (L a)) act))
    (UniformZ.pi (fun a => (hj.apply a).fst.sub'
      (hg.pre_fst.bilinear (hj.linear' (L a)) act)))).lifts

theorem hol_field (hg : UniformZ r Γ) (z : Z) :
    Hol (fun x : Z × Flux => field Γ x.1 x.2) (disc r z ×ˢ univ) := by
  intro x ax mx
  have ag := hg.hol z ax.fst (fun _ ht => (mx ht).1)
  have ad (a) := (uniform_d hg a).hol z ax.fst (fun _ ht => (mx ht).1)
  exact Arc.pair (.sum (fun a _ => (ad a).bilinear (ax.snd.linear (L a)) act))
    (arc_pi_iff.mpr (fun a => (arc_pi_iff.mp ax.snd a).fst.sub
      (ag.bilinear (ax.snd.linear (L a)) act)))

variable [GenericTheory] {γ : Path} {f : K × K4 → K4} {cut : K × K4 → K}

theorem Task.data (h : Task r p γ Γ f cut) :
    Transport.Data r p γ (field Γ) (fun z => (f z,0)) cut := by
  refine ⟨h.load.pair (.const _), fun z => ⟨h.price z, .zero⟩, h.mask, h.range,
    fun z hz => h.one z (fun e => hz (Prod.ext e rfl)), lifts_field h.conn, hol_field h.conn, ?_⟩
  obtain ⟨C, hc, hb⟩ := h.tame
  refine ⟨192*C, by positivity, fun t ht z hz y => ?_⟩
  obtain ⟨M, hm, hg, hd, hu⟩ := hb t ht z hz
  have hj : Bound (send (γ.u t) y) (size (γ.u t) * size y) :=
    .pi fun a => ((Bound.self _).apply a).smul (.self y)
  refine (bound_rhs hm hg hd hj).mono ?_
  rw [map_mul, map_ofNat, mul_assoc, mul_assoc, ← mul_assoc M]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu (Cart.size_nonneg _)) (by norm_num)

/-- Solve the symmetric tensor divergence problem along a single
path. There is an exception in the equation at the terminal end. -/
theorem Task.transport [IntegrationTheory] [SolveTheory] (h : Task r p γ Γ f cut) :
    ∃ x : Z → Mat, UniformZ r x ∧ (∀ z, (x z).IsSymm) ∧ Price (p-r) x ∧
      (∀ z, (∀ᶠ y in nhdsZ z, ∀ t ∈ time, f (y - γ.s t) = 0) → x z = 0) ∧
      (∀ z, (∀ᶠ y in nhdsZ z, f (y - γ.s 1) = 0) → divergence Γ x z = f z) := by
  obtain ⟨J, u, p', support, eq⟩ := h.data.transport
  refine ⟨tensor J, UniformZ.sum' (fun c _ => (uniform_d u c).linear' _),
    fun z => ?_, fun z => .sum (fun c _ => price_L (price_d u p' c z) c), ?_, ?_⟩
  · rw [tensor, Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun c _ => symm_L _ _
  · intro z hz
    have e : J =ᶠ[nhdsZ z] fun _ => 0 := hz.mono (by
      intro y hy
      by_contra ne
      obtain ⟨t, ht, hn⟩ := support y ne
      exact hn (Prod.ext (hy t ht) rfl))
    exact Finset.sum_eq_zero fun c _ => by rw [d, difZ_congr e, difZ_const, map_zero]
  · intro z hz
    exact tensor_divergence (u.holAt z) (h.conn.holAt z)
      (hz.mono fun y hy => eq y (Prod.ext hy rfl))

end Prolong

/-! ## The metric connection -/

def dg (g : Z → Mat) (z : Z) (a : Coord) : Mat :=
  d a g z

def ddg (g : Z → Mat) (z : Z) (a b : Coord) : Mat :=
  d a (d b g) z

def gamma (g : Z → Mat) (z : Z) : Conn :=
  EE.christ (g z)⁻¹ (dg g z)

def strain (g : Z → Mat) (z : Z) : K :=
  1 + size (g z) + size ((g z)⁻¹) + size (dg g z) + size (ddg g z)

namespace Metric

def christ : Mat →ₗ[K] (Coord → Mat) →ₗ[K] Conn := by
  refine LinearMap.mk₂ K EE.christ ?_ ?_ ?_ ?_
  · intro m n x
    ext i j k
    simp only [EE.christ, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      Pi.add_apply, mul_add]
  · intro c m x
    ext i j k
    simp only [EE.christ, Matrix.smul_apply, smul_mul_assoc, Pi.smul_apply, ← Finset.smul_sum,
      mul_smul_comm]
  · intro m x y
    ext i j k
    simp only [EE.christ, Matrix.add_apply, Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (_ * ·) <| Finset.sum_congr rfl fun a _ => by ring
  · intro c m x
    ext i j k
    simp only [EE.christ, Pi.smul_apply, Matrix.smul_apply, ← smul_add, ← smul_sub,
      mul_smul_comm, ← Finset.smul_sum]

variable {w : ℝ} {g : K × K4 → Mat} {z : K × K4}

section

variable [ArcTheory]

theorem uniform_inv (h : UniformZ w g) (hw : 0 ≤ w) (hp : Price (-w) g)
    (hd : ∀ z, (g z).det ≠ 0) (hn : Price (-w) (fun z => (g z)⁻¹)) :
    UniformZ (12*w) (fun z => (g z)⁻¹) := by
  constructor
  · simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (h.det.lifts.inv (fun z _ => hd z)).smul h.adjugate.lifts
  · intro z
    have hf : FairZ w z g := ⟨hw, h.hol z, fun _ _ => hp _⟩
    have p := (hn z).detZ
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at p
    have l := p.inv (inv_ne_zero (hd z))
    rw [inv_inv, mul_neg, neg_neg] at l
    have hi := (hf.matrix_inv l).hol
    rw [show 12*w = 2*(4*w)+4*w by ring]
    simpa only [Coord, Fintype.card_fin, Nat.cast_ofNat] using hi

theorem uniform_gamma [FilterTheory] [TransferTheory]
    (h : UniformZ w g) (hw : 0 ≤ w) (hp : Price (-w) g)
    (hd : ∀ z, (g z).det ≠ 0) (hn : Price (-w) (fun z => (g z)⁻¹)) :
    UniformZ (12*w) (gamma g) :=
  (uniform_inv h hw hp hd hn).bilinear
    (.pi (fun i => (uniform_d h i).mono' (by linarith))) christ

theorem d_gamma (h : HolAt g z) (hd : (g z).det ≠ 0) (a : Coord) :
    d a (gamma g) z =
      christ (-((g z)⁻¹ * dg g z a * (g z)⁻¹)) (dg g z) +
      christ (g z)⁻¹ (ddg g z a) :=
  ((h.hasDifZ (axis a) |>.matrix_invZ hd).bilinear
    (hasDifZ_pi_iff.mpr (fun i => (h.holAt_difZ_const (axis i)).hasDifZ _))
    christ).difZ

end

variable [GenericTheory]

theorem bound_christ {t s : K} {m : Mat} {x : Coord → Mat}
    (hm : Bound m t) (hx : Bound x s) :
    Bound (christ m x) (6*t*s) := by
  refine .pi (fun i => .pi (fun j => .pi (fun k => ?_)))
  change Bound (EE.half * ∑ a, m i a * (x j k a + x k j a - x a j k)) _
  rw [EE.half, map_inv₀, map_ofNat, mul_comm, ← div_eq_mul_inv,
    show 6*t*s = (4 * (t * (s+s+s))) / 2 by ring]
  exact (Bound.sum fun a => (hm.entry i a).mul
    ((((hx.apply j).entry k a).add ((hx.apply k).entry j a)).sub ((hx.apply a).entry j k))).div_two

theorem bound_mat_mul {t s : K} {m n : Mat}
    (hm : Bound m t) (hn : Bound n s) :
    Bound (m*n) (4*(t*s)) := by
  refine .matrix fun i j => ?_
  rw [Matrix.mul_apply]
  exact .sum fun a => (hm.entry i a).mul (hn.entry a j)

theorem strain_bounds (g : Z → Mat) (z : Z) :
    1 ≤ strain g z ∧ Bound (g z) (strain g z) ∧
    Bound ((g z)⁻¹) (strain g z) ∧ Bound (dg g z) (strain g z) ∧
    Bound (ddg g z) (strain g z) := by
  suffices ∀ {a b c d e : K}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e →
      let s := a+b+c+d+e
      a ≤ s ∧ b ≤ s ∧ c ≤ s ∧ d ≤ s ∧ e ≤ s from
    this zero_le_one (Cart.size_nonneg _) (Cart.size_nonneg _)
      (Cart.size_nonneg _) (Cart.size_nonneg _)
  intro a b c d e ha hb hc hd he
  have h₁ : a+b+c+d ≤ a+b+c+d+e := le_add_of_nonneg_right he
  have h₂ := (le_add_of_nonneg_right hd).trans h₁
  have h₃ := (le_add_of_nonneg_right hc).trans h₂
  have hab := add_nonneg ha hb
  have habc := add_nonneg hab hc
  exact ⟨(le_add_of_nonneg_right hb).trans h₃,
    (le_add_of_nonneg_left ha).trans h₃,
    (le_add_of_nonneg_left hab).trans h₂,
    (le_add_of_nonneg_left habc).trans h₁,
    le_add_of_nonneg_left (add_nonneg habc hd)⟩

theorem strain_one (g : Z → Mat) (z : Z) : 1 ≤ strain g z := (strain_bounds g z).1

theorem bound_gamma [ArcTheory] (h : HolAt g z) (hd : (g z).det ≠ 0) :
    let M := 102 * strain g z ^ 10
    1 ≤ M ∧ Bound (gamma g z) M ∧ ∀ a, Bound (d a (gamma g) z) M := by
  let t := strain g z
  obtain ⟨ht, _, hi, h1, h2⟩ := strain_bounds g z
  have le : (6:K)*(4*((4*(t*t))*t))*t + 6*t*t ≤ 102*t^10 := by
    calc
      _ = 96*t^4 + 6*t^2 := by ring
      _ ≤ 96*t^10 + 6*t^10 := by gcongr <;> first | exact ht | decide
      _ = _ := by ring
  have hn : 0 ≤ t := zero_le_one.trans ht
  refine ⟨one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ ht),
    (bound_christ hi h1).mono (le_trans (le_add_of_nonneg_left (by positivity)) le),
    fun a => ?_⟩
  rw [d_gamma h hd]
  exact ((bound_christ (bound_mat_mul (bound_mat_mul hi (h1.apply a)) hi).neg h1).add
    (bound_christ hi (h2.apply a))).mono le

end Metric

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Cover
