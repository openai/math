module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.RayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot.Force
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ray routes: interior and radial flow

We give a desingularization of the ending-ray ODE by splicing in a
radial leg. First we set up the flows; next we prove the resulting paths
are genuine rays; finally we show actual ending rays admit this
description, obtaining also backward uniqueness.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot

set_option autoImplicit false

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr SmoothBranching.Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Radial and interior ODEs

We use the ordinary time ODE in the interior and switch to a power
variable `y`, `x = y^M`, near a transverse hit. In the latter ODE we
integrate the full state (including coordinate time). Its RHS uses the
metric jet at a projected point, even for the ambient ODE off the
constraint. This yields smoothness on open sets through y=0. We also
normalize by the speed in the *actual* x coordinate. Thus
`x(position) - y^M` is an exact first integral.

Both ODEs are written on formal metric first jets. This is useful for
interpolating nearby problems; no eikonal condition (even at the boundary)
is needed.

Here we set up the ODEs, domains and basic lemmas.
-/

section EngineSection

/-- Time and phase. -/
abbrev State4 := ℝ × Phase

open ContinuousLinearMap in
def place : State4 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp ((fst ..).prod ((fst ..).comp (snd ..)))

lemma place_def (a) : place a = tx a.1 a.2.1 := rfl
lemma place_space (a) : sp (place a) = a.2.1 := sp_tx ..

/-- Formal data for the ODEs: a metric first jet (potentially non-holonomic)
and a domain width. -/
structure Config where
  jet : V 4 → Jet
  w : ℝ

def cfg (c : Cyl) : Config := ⟨Scri.gw c.g, c.w⟩

section Leg
variable (d : Config)

def legField (a : State4) : Phase :=
  jetField (d.jet (place a)) a.2.2

structure LegAt (a : State4) : Prop where
  cd : ContDiffAt ℝ 1 (legField d) a
  depth : 0 < x (place a)
  width : x (place a) < d.w
  mom : a.2.2 ≠ 0

def leg : Evolution Phase :=
  ode {a | LegAt d a} (legField d)

lemma LegAt.stable {d : Config} {a : State4} (h : LegAt d a)
    {ι : Type*} {l : Filter ι} {D : ι → Config} {A : ι → State4}
    (hw : Tendsto (fun i ↦ (D i).w) l (𝓝 d.w)) (ha : Tendsto A l (𝓝 a))
    (hd : ∀ᶠ i in l, ContDiffAt ℝ 1 (legField (D i)) (A i)) :
    ∀ᶠ i in l, LegAt (D i) (A i) := by
  have hx := (continuous_x.comp place.continuous).continuousAt.tendsto.comp ha
  filter_upwards [hd, hx.eventually (lt_mem_nhds h.depth), hx.eventually_lt hw h.width,
    ha.snd_nhds.snd_nhds.eventually (eventually_ne_nhds h.mom)] with i d g w p
  exact ⟨d, g, w, p⟩

lemma leg_good : (leg d).Good := by
  apply ode_good_of_contDiffOn _ (fun _ h ↦ h.cd.contDiffWithinAt)
  exact isOpen_iff_mem_nhds.mpr fun _ h ↦
    h.stable tendsto_const_nhds tendsto_id (h.cd.eventually (by decide))

end Leg

/-! ### Radial ODE -/

abbrev Aug := ℝ × State4

def polarIn (u : Aug) : ℝ × V 3 × ℝ := (u.2.1, u.2.2.1, u.1)

def dxRate (a v : State4) : ℝ := fderiv ℝ x (place a) (place v)

lemma dxRate_cd {a : State4} (h : x (place a) < 2) (v : State4) {k : ℕ∞ω} :
    ContDiffAt ℝ k (fun p ↦ dxRate p.1 p.2) (a, v) := by
  have hp := place.contDiff (n := k)
  have hd := (contDiffAt_x (k := k + 1) h).fderiv_right le_rfl
  exact (hd.comp (a, v) (hp.comp contDiff_fst).contDiffAt).clm_apply
    (hp.comp contDiff_snd).contDiffAt

def powJac (M : ℕ) (y : ℝ) : ℝ := M * y ^ (M - 1)

lemma powJac_cd (M : ℕ) {k : ℕ∞ω} : ContDiff ℝ k (powJac M) :=
  contDiff_const.mul (contDiff_id.pow _)

lemma powJac_pos {M : ℕ} {y} (h : 0 < M) (hy : 0 < y) : 0 < powJac M y :=
  mul_pos (Nat.cast_pos.mpr h) (pow_pos hy _)

lemma pow_deriv (M : ℕ) (y : ℝ) :
    HasDerivAt (fun t ↦ t ^ M) (powJac M y) y := hasDerivAt_pow M y

section Radial

variable (d : Config) (M : ℕ)

def radialRaw (u : Aug) : State4 :=
  (1, jetField (d.jet (Scri.projects M (polarIn u))) u.2.2.2)

def speed (u : Aug) : ℝ :=
  dxRate u.2 (radialRaw d M u)

/-- Unit depth speed. -/
def perX (u : Aug) : State4 :=
  (speed d M u)⁻¹ • radialRaw d M u

def radialField (u : Aug) : State4 :=
  powJac M u.1 • perX d M u

structure RadialAt (u : Aug) : Prop where
  cd : ContDiffAt ℝ 1 (radialRaw d M) u
  neg : speed d M u < 0
  depth : x (place u.2) < 2
  width : x (place u.2) < d.w
  mom : u.2.2.2 ≠ 0

def radial : Evolution State4 :=
  ode {u | RadialAt d M u} (radialField d M)

namespace RadialAt
variable {d M} {u : Aug} (h : RadialAt d M u)
include h

lemma speed_cd : ContDiffAt ℝ 1 (speed d M) u :=
  (dxRate_cd h.depth (radialRaw d M u)).comp (f := fun p : Aug ↦ (p.2, radialRaw d M p)) u
    (contDiffAt_snd.prodMk h.cd)

lemma perX_cd : ContDiffAt ℝ 1 (perX d M) u :=
  (h.speed_cd.inv h.neg.ne).smul h.cd

lemma field_cd : ContDiffAt ℝ 1 (radialField d M) u :=
  ((powJac_cd M).comp contDiff_fst).contDiffAt.smul h.perX_cd

lemma stable {ι : Type*} {l : Filter ι} {D : ι → Config} {U : ι → Aug}
    (hw : Tendsto (fun i ↦ (D i).w) l (𝓝 d.w)) (hu : Tendsto U l (𝓝 u))
    (hv : Tendsto (fun i ↦ speed (D i) M (U i)) l (𝓝 (speed d M u)))
    (hd : ∀ᶠ i in l, ContDiffAt ℝ 1 (radialRaw (D i) M) (U i)) :
    ∀ᶠ i in l, RadialAt (D i) M (U i) := by
  have hx := (continuous_x.comp place.continuous).continuousAt.tendsto.comp hu.snd_nhds
  filter_upwards [hd, hv.eventually (gt_mem_nhds h.neg), hx.eventually (gt_mem_nhds h.depth),
    hx.eventually_lt hw h.width, hu.snd_nhds.snd_nhds.snd_nhds.eventually
      (eventually_ne_nhds h.mom)] with i a b c d e
  exact ⟨a, b, c, d, e⟩

lemma dxRate_perX : dxRate u.2 (perX d M u) = 1 := by
  rw [perX, dxRate, map_smul, map_smul]
  exact inv_mul_cancel₀ h.neg.ne

lemma dxRate_field : dxRate u.2 (radialField d M u) = powJac M u.1 := by
  rw [radialField, dxRate, map_smul, map_smul, ← dxRate, h.dxRate_perX, smul_eq_mul, mul_one]

lemma perX_neg : (perX d M u).1 < 0 := by
  change (speed d M u)⁻¹ * 1 < 0
  rw [mul_one, inv_neg'']; exact h.neg

lemma field_neg (hM : 0 < M) (hy : 0 < u.1) : (radialField d M u).1 < 0 :=
  mul_neg_of_pos_of_neg (powJac_pos hM hy) h.perX_neg

end RadialAt

lemma radial_good : (radial d M).Good := by
  apply ode_good_of_contDiffOn _ (fun _ h ↦ h.field_cd.contDiffWithinAt)
  exact isOpen_iff_mem_nhds.mpr fun _ h ↦
    h.stable tendsto_const_nhds tendsto_id h.speed_cd.continuousAt
      (h.cd.eventually (by decide))

end Radial

/-! ### Constraint -/

abbrev Runs (d : Config) (M : ℕ) := (radial d M).Lives

abbrev track (d : Config) (M : ℕ) := (radial d M).flow

variable {d : Config} {M : ℕ} {y s t : ℝ} {a : State4}

namespace Runs

lemma at_end (h : Runs d M y a s) : RadialAt d M (s, track d M y a s) :=
  (radial_good d M).finish h

lemma deriv (h : Runs d M y a s) :
    HasDerivAt (track d M y a) (radialField d M (s, track d M y a s)) s :=
  (radial_good d M).hasDerivAt h

lemma sub (h : Runs d M y a s) (ht : t ∈ uIcc y s) : Runs d M y a t :=
  (radial_good d M).uIcc_life h ht

lemma x_deriv (h : Runs d M y a s) :
    HasDerivAt (fun t ↦ x (place (track d M y a t))) (powJac M s) s := by
  have hx := place.hasFDerivAt.comp_hasDerivAt s h.deriv
  rw [← show dxRate (track d M y a s) _ = powJac M s from h.at_end.dxRate_field]
  exact (differentiableAt_x h.at_end.depth).hasFDerivAt.comp_hasDerivAt s hx

lemma constraint (h : Runs d M y a s) (hx : x (place a) = y ^ M) :
    x (place (track d M y a s)) = s ^ M := by
  let f t := x (place (track d M y a t)) - t ^ M
  have hd t (ht : Runs d M y a t) : HasDerivAt f 0 t := by
    simpa only [sub_self] using! ht.x_deriv.sub (pow_deriv M t)
  have hg := radial_good d M
  have hc := (hg.isOpen_life y a).is_const_of_deriv_eq_zero (hg.isPreconnected_life y a)
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) h (h.sub left_mem_uIcc)
  exact sub_eq_zero.mp (hc.trans (by simp [f, track, Evolution.flow_self, hx]))

end Runs

lemma polar_OK (u : Aug) (hx : x (place u.2) = u.1 ^ M) (h : x (place u.2) < 2) :
    Scri.OK M (polarIn u) :=
  ⟨place_space u.2 ▸ x_lt_iff.mp h, hx ▸ h⟩

lemma polar_eq (u : Aug) (hx : x (place u.2) = u.1 ^ M) :
    Scri.projects M (polarIn u) = place u.2 := by
  have e := polar_repr (place u.2)
  rw [hx, ang, place_space] at e
  exact e

/-! ### Specialization to a cylinder -/

variable {c : Cyl} {k : ℕ}

lemma one_le_k (hc : c.Good k M) : (1 : ℕ∞ω) ≤ k := by
  exact_mod_cast (show 1 ≤ 2 from by decide).trans hc.order

lemma legField_eq (hc : c.Good k M) (h : place a ∈ c.dom) (hp : a.2.2 ≠ 0) :
    legField (cfg c) a = field c.g a :=
  jetField_eq ((hc.smooth _ h).base.differentiableAt one_ne_zero)
    (hc.sliced_near _ h).self_of_nhds hp

section

variable (u : Aug) (hc : c.Good k M)
    (hx : x (place u.2) = u.1 ^ M) (h : place u.2 ∈ c.dom) (hp : u.2.2.2 ≠ 0)
include hc hx h hp

lemma radialRaw_eq : radialRaw (cfg c) M u = (1, field c.g u.2) := by
  rw [radialRaw, polar_eq u hx, ← legField_eq hc h hp]
  rfl

lemma place_raw :
    place (radialRaw (cfg c) M u) = tang (c.g (place u.2)) u.2.2.2 := by
  rw [radialRaw_eq u hc hx h hp]
  rfl

lemma field_eq :
    (radialField (cfg c) M u).2 = (radialField (cfg c) M u).1 • field c.g u.2 := by
  rw [radialField, perX, radialRaw_eq u hc hx h hp, smul_smul]
  simp

lemma radialRaw_cd : ContDiffAt ℝ k (radialRaw (cfg c) M) u := by
  have hbase := (hc.smooth _ h).power (polarIn u)
    (polar_OK u hx (h.2.2.trans_lt hc.w_lt)) (polar_eq u hx)
  have hi : ContDiffAt ℝ k polarIn u := contDiffAt_snd.fst.prodMk
    (contDiffAt_snd.snd.fst.prodMk contDiffAt_fst)
  have hj := (hbase.comp u hi).prodMk contDiffAt_snd.snd.snd
  have hs : Sliced ((Scri.gw c.g ∘ Scri.projects M) (polarIn u)).1 := by
    rw [Function.comp_apply, polar_eq u hx]
    exact (hc.sliced_near _ h).self_of_nhds
  have cd := (cd_jetField hs hp).comp u hj
  exact contDiffAt_const.prodMk cd

lemma radial_at (hw : x (place u.2) < c.w)
    (hneg : fderiv ℝ x (place u.2) (tang (c.g (place u.2)) u.2.2.2) < 0) :
    RadialAt (cfg c) M u where
  cd := (radialRaw_cd u hc hx h hp).of_le (one_le_k hc)
  neg := by rwa [speed, dxRate, place_raw u hc hx h hp]
  depth := hw.trans hc.w_lt
  width := hw
  mom := hp

end

end EngineSection

/-!
## Passing from the radial ODE to a ray

Here we record rays in terms of pairs of states. For later first variations,
we will also need that truncating just before the endpoint gives an interior
pair of states joined by a ray.

On the constraint, the radial path restricted to nonnegative y can be
reparametrized by cylinder time. The derivative vanishes at the endpoint,
but we can see that the ray law holds up to that time by writing it in
integral form.
-/

section PassSection

/-- Reparametrize by a clock. The field in clock time pulls back to a
continuous function of the parameter; no nonvanishing derivative needed. -/
private lemma clock_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b c d : ℝ} {τ τ' : ℝ → ℝ} {w v : ℝ → E} (hab : a < b) (hcd : c ≤ d)
    (ht : BijOn τ (Icc a b) (Icc c d)) (hd : ∀ s ∈ Icc a b, HasDerivAt τ (τ' s) s)
    (hv : ContinuousOn v (Icc a b))
    (hw : ∀ s ∈ Icc a b, HasDerivAt w (τ' s • v s) s) :
    ∃ f : ℝ → E, ∀ s ∈ Icc a b, f (τ s) = w s ∧ HasDerivAt f (v s) (τ s) := by
  have ht' : Continuous (ht.equiv τ) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn τ (Icc a b) from fun s hs ↦
        (hd s hs).continuousAt.continuousWithinAt)).subtype_mk _
  let e := ht'.homeoOfEquivCompactToT2
  let u t := v (e.symm (projIcc c d hcd t))
  have hu : Continuous u :=
    hv.domRestrict.comp (e.symm.continuous.comp continuous_projIcc)
  have eqn s (hs : s ∈ Icc a b) : u (τ s) = v s := by
    simp only [u, projIcc_of_mem _ (ht.mapsTo hs)]
    exact congrArg (fun z : Icc a b ↦ v z) (e.symm_apply_apply ⟨s, hs⟩)
  let f t := w a + ∫ y in τ a..t, u y
  have df s (hs : s ∈ Icc a b) : HasDerivAt f (v s) (τ s) := by
    rw [← eqn s hs]
    exact (hu.integral_hasStrictDerivAt _ _).hasDerivAt.const_add _
  have dd s (hs : s ∈ Icc a b) : HasDerivAt (f ∘ τ) (τ' s • v s) s :=
    (df s hs).scomp s (hd s hs)
  have eq : EqOn (f ∘ τ) w (Icc a b) := by
    refine (convex_Icc a b).eqOn_of_fderivWithin_eq
      (fun s hs ↦ (dd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hw s hs).differentiableAt.differentiableWithinAt)
      (uniqueDiffOn_Icc hab) ?_ (left_mem_Icc.mpr hab.le) (by simp [f])
    intro s hs
    have hun := uniqueDiffOn_Icc hab s hs
    rw [(dd s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin hun,
      (hw s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin hun]
  exact ⟨f, fun s hs ↦ ⟨eq hs, df s hs⟩⟩

variable {c : Cyl} {k M : ℕ} {a b : State4} {y : ℝ}

/-- There is a ray starting at a and passing through the marked states,
ending at the one marked zero. -/
def Pass (c : Cyl) (a : State4) (y : ℝ) (mark : ℝ → State4) : Prop :=
  ∃ f : ℝ → Phase,
    c.Ends ⟨a.1, (mark 0).1, f⟩ ∧ f a.1 = a.2 ∧ f (mark 0).1 = (mark 0).2 ∧
    ∀ s ∈ Ioc 0 y, (mark s).1 ∈ Ico a.1 (mark 0).1 ∧ f (mark s).1 = (mark s).2

lemma pass_of_profile (mark rate : ℝ → State4) (hy : 0 < y)
    (hd : ∀ s ∈ Icc 0 y, HasDerivAt mark (rate s) s)
    (hfield : ∀ s ∈ Icc 0 y, (rate s).2 = (rate s).1 • field c.g (mark s))
    (hc : ContinuousOn (fun s ↦ field c.g (mark s)) (Icc 0 y))
    (ha : StrictAntiOn (fun s ↦ (mark s).1) (Icc 0 y))
    (hm : ∀ s ∈ Icc 0 y, place (mark s) ∈ c.dom ∧ (mark s).2.2 ≠ 0)
    (hx : ∀ s ∈ Ioc 0 y, 0 < x (place (mark s)))
    (hz : x (place (mark 0)) = 0) :
    Pass c (mark y) y mark := by
  have hl := left_mem_Icc.mpr hy.le
  have hr := right_mem_Icc.mpr hy.le
  have lt := ha hl hr hy
  have bij := ha.injOn.bijOn_image
  have cont : ContinuousOn (fun s ↦ (mark s).1) (Icc 0 y) := fun s hs ↦
    (hd s hs).continuousAt.fst.continuousWithinAt
  rw [cont.image_Icc_of_antitoneOn hy.le ha.antitoneOn] at bij
  obtain ⟨f, hf⟩ := clock_change (w := fun s ↦ (mark s).2) hy lt.le bij
    (fun s hs ↦ (hd s hs).fst) hc (fun s hs ↦ hfield s hs ▸ (hd s hs).snd)
  refine ⟨f, ?_, (hf y hr).1, (hf 0 hl).1, fun s hs ↦ ?_⟩
  · let r : Ray := ⟨(mark y).1, (mark 0).1, f⟩
    have pos s (hs : s ∈ Icc 0 y) : r.pos (mark s).1 = place (mark s) := by
      change tx _ (f _).1 = _
      rw [(hf s hs).1]
      rfl
    change c.Ends r
    exact {
      le := lt.le
      lt := lt
      maps := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := bij.surjOn ht
        rw [pos s hs]; exact (hm s hs).1
      mom_ne := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := bij.surjOn ht
        change (f _).2 ≠ 0
        rw [(hf s hs).1]; exact (hm s hs).2
      deriv := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := bij.surjOn ht
        change HasDerivWithinAt f (field _ (_, f _)) _ _
        rw [(hf s hs).1]
        exact (hf s hs).2.hasDerivWithinAt
      positive := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := bij.surjOn (Ico_subset_Icc_self ht)
        rw [pos s hs]
        have ne : s ≠ 0 := fun he ↦ ht.2.ne (he ▸ rfl)
        exact hx s ⟨lt_of_le_of_ne hs.1 (Ne.symm ne), hs.2⟩
      dst := by
        change x (r.pos (mark 0).1) = 0
        rwa [pos 0 hl] }
  · have h := Ioc_subset_Icc_self hs
    exact ⟨⟨(bij.mapsTo h).1, ha hl h hs.1⟩, (hf s h).1⟩

section Radial

attribute [local irreducible] radial radialField

variable {start : ℝ}
local notation "m" => track (cfg c) M start a

lemma pass_of_runs
    (hc : c.Good k M) (hy : 0 < y)
    (hl : ∀ s ∈ Icc 0 y, Runs (cfg c) M start a s)
    (hx : x (place a) = start ^ M)
    (ht : (m y).1 ∈ c.times) :
    Pass c (m y) y m := by
  have ha : StrictAntiOn (fun s ↦ (m s).1) (Icc 0 y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun s hs ↦ (hl s hs).deriv.continuousAt.fst.continuousWithinAt)
    intro s hs
    have h := hl s (interior_subset hs)
    have hh : HasDerivAt (fun s ↦ (m s).1) (radialField (cfg c) M (s, m s)).1 s := h.deriv.fst
    rw [hh.deriv]
    rw [interior_Icc] at hs
    exact h.at_end.field_neg hc.pos hs.1
  have hx' := fun s hs ↦ (hl s hs).constraint hx
  have hm s (hs : s ∈ Icc 0 y) : place (m s) ∈ c.dom := by
    have he := ha.antitoneOn hs (right_mem_Icc.mpr hy.le) hs.2
    exact ⟨hc.up he ht, by rw [hx' s hs]; exact pow_nonneg hs.1 _,
      (hl s hs).at_end.width.le⟩
  have hp := fun s hs ↦ (hl s hs).at_end.mom
  refine pass_of_profile m (fun s ↦ radialField (cfg c) M (s, m s)) hy (fun s hs ↦ (hl s hs).deriv)
    (fun s hs ↦ field_eq (s, m s) hc (hx' s hs) (hm s hs) (hp s hs)) ?_ ha
    (fun s hs ↦ ⟨hm s hs, hp s hs⟩) ?_ ?_
  · have hh : ContinuousOn (fun s ↦ (radialRaw (cfg c) M (s, m s)).2) (Icc 0 y) :=
      fun s hs ↦ (((hl s hs).at_end.cd.continuousAt.comp (f := fun s ↦ (s, m s))
        (continuousAt_id.prodMk (hl s hs).deriv.continuousAt)).snd).continuousWithinAt
    refine hh.congr fun s hs ↦ ?_
    change field c.g (m s) = (radialRaw _ _ (s, m s)).2
    rw [radialRaw_eq (s, m s) hc (hx' s hs) (hm s hs) (hp s hs)]
  · intro s hs
    rw [hx' s (Ioc_subset_Icc_self hs)]; exact pow_pos hs.1 _
  · rw [hx' 0 (left_mem_Icc.mpr hy.le), zero_pow hc.pos.ne']

lemma Runs.pass (h : Runs (cfg c) M y a 0)
    (hc : c.Good k M) (hy : 0 < y)
    (hx : x (place a) = y ^ M) (ht : a.1 ∈ c.times) :
    Pass c a y (track (cfg c) M y a) := by
  have e : track (cfg c) M y a y = a := Evolution.flow_self ..
  have hh := pass_of_runs hc hy (fun s hs ↦ h.sub (by rwa [uIcc_of_ge hy.le]))
    hx (by rwa [e])
  rwa [e] at hh

end Radial

variable {mark : ℝ → State4}

lemma Pass.mem (h : Pass c a y mark) {s} (hs : s ∈ Icc 0 y) :
    place (mark s) ∈ c.dom := by
  obtain ⟨f, he, -, hend, hall⟩ := h
  have ⟨ht, hf⟩ : (mark s).1 ∈ Icc a.1 (mark 0).1 ∧ f (mark s).1 = (mark s).2 := by
    rcases eq_or_lt_of_le hs.1 with rfl | h
    · exact ⟨right_mem_Icc.mpr he.le, hend⟩
    · obtain ⟨ht, hf⟩ := hall s ⟨h, hs.2⟩
      exact ⟨Ico_subset_Icc_self ht, hf⟩
  have hm := he.maps ht
  change tx _ (f _).1 ∈ _ at hm
  rwa [place_def, ← hf]

/-- State along an interior leg from slice zero. -/
def stageAt (d : Config) (e : Phase) (t : ℝ) : State4 :=
  (t, (leg d).flow 0 e t)

abbrev Stays (d : Config) (e : Phase) := (leg d).Lives 0 e

namespace Stays

variable {d : Config} {e : Phase} {t s : ℝ}

lemma at_end (h : Stays d e t) : LegAt d (stageAt d e t) := (leg_good _).finish h

lemma sub (h : Stays d e t) (hs : s ∈ Icc 0 t) : Stays d e s :=
  (leg_good _).uIcc_life h (Icc_subset_uIcc hs)

lemma mem (h : Stays (cfg c) e t) (hc : c.Good k M) (hz : 0 ∈ c.times) (ht : 0 ≤ t) :
    place (stageAt (cfg c) e t) ∈ c.dom :=
  ⟨hc.up ht hz, h.at_end.depth.le, h.at_end.width.le⟩

lemma pass (h : Stays (cfg c) e t) (hc : c.Good k M) (hz : 0 ∈ c.times) (ht : 0 ≤ t)
    (hp : Pass c (stageAt (cfg c) e t) y mark) :
    Pass c (0, e) y mark := by
  obtain ⟨g, ge, start, stop, gps⟩ := hp
  let t' := (mark 0).1
  have ht' : t < t' := ge.lt
  let R := ode {a | place a ∈ c.dom ∧ a.2.2 ≠ 0 ∧ (a.1 < t' → 0 < x (place a))} (field c.g)
  have sh : R.Sheaf := ode_sheaf
  let f := (leg (cfg c)).flow 0 e
  have hf : R.Sol f (Icc 0 t) := by
    intro s hs
    have hl := h.sub hs
    have hm := hl.mem hc hz hs.1
    refine ⟨⟨hm, hl.at_end.mom, fun _ ↦ hl.at_end.depth⟩, ?_⟩
    change HasDerivWithinAt _ (field _ (stageAt (cfg c) e s)) _ _
    rw [← legField_eq hc hm hl.at_end.mom]
    exact ((leg_good _).hasDerivAt hl).hasDerivWithinAt
  have hg : R.Sol g (Icc t t') := fun s hs ↦
    ⟨⟨ge.maps hs, ge.mom_ne s hs, fun lt ↦ ge.positive s ⟨hs.1, lt⟩⟩, ge.deriv s hs⟩
  let r s := if s ≤ t then f s else g s
  have left : EqOn r f (Icc 0 t) := fun _ hs ↦ ite_eq_left hs.2
  have right : EqOn r g (Icc t t') := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with he | he
    · subst s; exact (left (right_mem_Icc.mpr ht)).trans start.symm
    · exact ite_eq_right he.not_ge
  have hr := sh.union isClosed_Icc isClosed_Icc (sh.congr hf left) (sh.congr hg right)
  rw [Icc_union_Icc_eq_Icc ht ht'.le] at hr
  have endeq := right (right_mem_Icc.mpr ht'.le)
  have hlt := ht.trans_lt ht'
  refine ⟨r, {
    le := hlt.le
    lt := hlt
    maps := fun s hs ↦ (hr s hs).1.1
    mom_ne := fun s hs ↦ (hr s hs).1.2.1
    deriv := fun s hs ↦ (hr s hs).2
    positive := fun s hs ↦ (hr s (Ico_subset_Icc_self hs)).1.2.2 hs.2
    dst := ?_
  }, (left (left_mem_Icc.mpr ht)).trans (Evolution.flow_self ..), endeq.trans stop, ?_⟩
  · change x (place (t', r t')) = 0
    rw [endeq]; exact ge.dst
  · intro s hs
    obtain ⟨hs', eq⟩ := gps s hs
    exact ⟨⟨ht.trans hs'.1, hs'.2⟩, (right (Ico_subset_Icc_self hs')).trans eq⟩

end Stays

end PassSection

/-!
## Routes and uniqueness

* A route is an interior leg to some time τ followed by a radial
  leg to y=0. It gives a launch with specified terminal state.
* Conversely, given an ending ray we can splice close to the endpoint.
  Indeed, by transversality the radial ODE is defined at the terminal
  state, so starting close to it we can continue in the radial parameter
  to 0. The ray so produced must agree with the original by forward
  uniqueness. With the outflow condition the interior leg is defined,
  so we have a route.
* The same description of the tail gives backward uniqueness even
  without outflow: radial flow back to some small y, then interior-regular
  flow.
-/

section RouteSection

variable {c : Cyl} {d : Config} {k M : ℕ} {a b : State4} {t τ y : ℝ}
  {e : Phase} {mark : ℝ → State4} {r r' : Ray}

/-- Depth root. -/
def liftY (M : ℕ) (a : State4) : ℝ :=
  x (place a) ^ (M : ℝ)⁻¹

lemma liftY_pos (M) (hx : 0 < x (place a)) : 0 < liftY M a := Real.rpow_pos_of_pos hx _

lemma liftY_eq (hm : 0 < M) (hx : 0 ≤ x (place a)) : x (place a) = liftY M a ^ M :=
  (Real.rpow_inv_natCast_pow hx hm.ne').symm

lemma liftY_cd (M : ℕ) (hx : 0 < x (place a)) (hp : x (place a) < 2) {k : ℕ∞ω} :
    ContDiffAt ℝ k (liftY M) a :=
  ((Scri.contDiffAt_raises M hx hp).comp a place.contDiff.contDiffAt).snd.snd

section
variable (d M τ e)

/-- Starting depth parameter of the radial leg. -/
def aperture : ℝ := liftY M (stageAt d e τ)

/-- Feasibility of both legs. -/
structure Route : Prop where
  nonneg : 0 ≤ τ
  stays : Stays d e τ
  runs : Runs d M (aperture d M τ e) (stageAt d e τ) 0

/-- State as a function of y on the radial leg. -/
def view : ℝ → State4 := track d M (aperture d M τ e) (stageAt d e τ)
end

lemma Route.pos (h : Route d M τ e) : 0 < aperture d M τ e :=
  liftY_pos _ h.stays.at_end.depth

lemma Route.lift (h : Route d M τ e) (hm : 0 < M) :
    x (place (stageAt d e τ)) = aperture d M τ e ^ M :=
  liftY_eq hm h.stays.at_end.depth.le

lemma Route.pass (h : Route (cfg c) M τ e) (hc : c.Good k M) (hz : 0 ∈ c.times) :
    Pass c (0, e) (aperture (cfg c) M τ e) (view (cfg c) M τ e) :=
  h.stays.pass hc hz h.nonneg
    (h.runs.pass hc h.pos (h.lift hc.pos) (hc.up h.nonneg hz))

/-! ### States on a ray -/

def state (r : Ray) (t : ℝ) : State4 := (t, r.f t)

def finish (r : Ray) := state r r.b

lemma state_eq : state r t = a ↔ t = a.1 ∧ r.f t = a.2 := Prod.ext_iff

lemma first (h : c.Launched e r) : state r r.a = (0, e) := by
  rw [h.a, state, h.start]

lemma finish_same (h : r.Same r') (l : r.a ≤ r.b) :
    finish r = finish r' := by
  rw [finish, state, h.f (right_mem_Icc.mpr l), h.b]
  rfl

lemma Pass.report (h : Pass c a y mark) :
    ∃ r, c.Ends r ∧ state r r.a = a ∧ finish r = mark 0 ∧
      ∀ s ∈ Ioc 0 y, (mark s).1 ∈ Ico r.a r.b ∧ state r (mark s).1 = mark s := by
  obtain ⟨f, hr, ha, hb, hall⟩ := h
  exact ⟨_, hr, state_eq.mpr ⟨rfl, ha⟩, state_eq.mpr ⟨rfl, hb⟩,
    fun s hs ↦ ⟨(hall s hs).1, state_eq.mpr ⟨rfl, (hall s hs).2⟩⟩⟩

lemma interior_sol (hc : c.Good k M) (hr : c.Ends r) :
    (rays c.g).Sol r.f (Ico r.a r.b) := by
  intro t ht
  have ht' := Ico_subset_Icc_self ht
  exact ⟨⟨hc.regular (hr.maps ht') (hr.positive _ ht), hr.mom_ne t ht'⟩,
    (hr.deriv t ht').mono Ico_subset_Icc_self⟩

/-- Any positive mark on the pass is on the same interior flow as a. -/
lemma Pass.on_ray (h : Pass c a y mark) (hc : c.Good k M) {s} (hs : s ∈ Ioc 0 y) :
    Lives c.g a.1 a.2 (mark s).1 ∧ ray c.g a.1 a.2 (mark s).1 = (mark s).2 := by
  obtain ⟨f, hr, ha, -, hall⟩ := h
  obtain ⟨ht, eq⟩ := hall s hs
  have sol := interior_sol hc hr
  have hl := left_mem_Ico.mpr hr.lt
  rw [← ha, ← eq]
  exact ⟨(good _).lives_of_sol isPreconnected_Ico sol hl ht,
    (good _).eq_of_sol isPreconnected_Ico sol hl ht⟩

/-! ### Launch agreement -/

/-- State output at a hit. -/
def result (c : Cyl) (e : Phase) := finish (c.shoot e)

lemma slice_zero (h : c.Hit e) : 0 ∈ c.times :=
  let r := c.shoot_spec h
  r.a ▸ (show (c.shoot e).a ∈ c.times from r.src_mem.1)

variable [Cyl.API]

lemma unique (hc : c.Good k M) (hr : c.Ends r) (hs : c.Ends r')
    (e : state r r.a = state r' r'.a) : r.Same r' :=
  hr.unique hc hs (congrArg place e) (congrArg (fun a ↦ a.2.2) e)

lemma agree (hc : c.Good k M) (hr : c.Launched e r) : (c.shoot e).Same r := by
  have hs := c.shoot_spec ⟨_, hr⟩
  exact unique hc hs.toEnds hr.toEnds ((first hs).trans (first hr).symm)

lemma Pass.hit (h : Pass c (0, e) y mark) (hc : c.Good k M) :
    c.Hit e ∧ result c e = mark 0 := by
  obtain ⟨r, hr, ha, hb, -⟩ := h.report
  obtain ⟨ha : r.a = 0, eq⟩ := state_eq.mp ha
  rw [ha] at eq
  have hl : c.Launched e r := ⟨hr, ha, eq⟩
  exact ⟨⟨_, hl⟩, (finish_same (agree hc hl).symm hr.le).symm.trans hb⟩

lemma tip (hc : c.Good k M) (hr : c.Ends r) : c.Tip r.dst (c.endCov r) :=
  ⟨hr.endCov_gen hc, (hr.endCov_wav hc).null⟩

lemma spec (hc : c.Good k M) (hr : c.Launched e r) : c.ShootSpec e r := by
  have h : c.Hit e := ⟨_, hr⟩
  have hs := c.shoot_spec h
  have hu := agree hc hr
  have unit : rad (c.hit e) = 1 := hc.rad_label hs.dst_mem
  have face : c.face 0 (c.time e) (c.hit e) = r.dst :=
    (hc.face_label (slice_zero h) hs.dst_mem hs.dst).trans (hu.dst hs.le)
  exact {
    pos := hs.a ▸ hs.lt
    time := hu.b
    unit := unit
    face := face
    weight _ := hu.weight hs.le c
    weight_pos _ := hs.weight_pos hc
    slope β := congrArg (c.slope β _) (hu.endCov hs.le c)
    chart β hb := by
      change c.face 0 (c.time e) (sph.param β (sph.proj β (c.hit e))) = _
      rw [sph.param_proj β _ hb, face]
      rw [← rad_sq, unit, one_pow] }

/-! ### Splicing an ending ray -/

/-- We can run the tail radially from a splice near the endpoint. -/
lemma splice (hc : c.Good k M) (hr : c.Ends r) :
    ∃ t ∈ Ico r.a r.b, Runs (cfg c) M (liftY M (state r t)) (state r t) 0 := by
  have hend : RadialAt (cfg c) M (0, finish r) := radial_at _ hc
    (show x r.dst = 0 ^ M by rw [hr.dst, zero_pow hc.pos.ne'])
    hr.dst_mem (hr.mom_ne _ hr.right)
    (show x r.dst < c.w by rw [hr.dst]; exact hc.w_pos)
    (hr.transverse hc)
  let l := 𝓝[<] r.b
  have hi : ∀ᶠ t in l, t ∈ Ico r.a r.b := Ico_mem_nhdsLT hr.lt
  have hle : l ≤ 𝓝[Icc r.a r.b] r.b := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (hi.mono fun _ h ↦ Ico_subset_Icc_self h))
  have hs : Tendsto (state r) l (𝓝 (finish r)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      ((hr.continuousOn _ hr.right).tendsto.mono_left hle)
  have hy : Tendsto (fun t ↦ liftY M (state r t)) l (𝓝 0) := by
    have he : liftY M (finish r) = 0 := by
      change x r.dst ^ _ = _
      rw [hr.dst]
      exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hc.pos.ne'))
    rw [← he]
    have cd : ContinuousAt (liftY M) (finish r) :=
      ((Scri.continuousAt_raises M (show x (place (finish r)) < 2 from
        hc.depth_lt hr.dst_mem)).comp
        place.continuous.continuousAt).snd.snd
    exact cd.tendsto.comp hs
  have hg := radial_good (cfg c) M
  have hev := (hy.prodMk_nhds (hs.prodMk_nhds tendsto_const_nhds)).eventually
    (hg.isOpen_flowSet.mem_nhds (hg.lives_refl hend))
  exact (hi.and hev).exists

lemma leg_sol (hc : c.Good k M) (hOut : c.Outflow) (hr : c.Ends r) :
    (leg (cfg c)).Sol r.f (Ico r.a r.b) := by
  intro t ht
  have ht' := Ico_subset_Icc_self ht
  have hm : place (state r t) ∈ c.dom := hr.maps ht'
  have hp : (state r t).2.2 ≠ 0 := hr.mom_ne _ ht'
  have hx := hr.positive _ ht
  refine ⟨⟨?_, hx, hr.not_wall hc hOut ht', hp⟩, ?_⟩
  · have hj := (hc.smooth _ hm).interior hc.pos hx (hc.depth_lt hm)
    have cd := (hj.comp (state r t) place.contDiff.contDiffAt).prodMk contDiffAt_snd.snd
    exact ((cd_jetField (j := Scri.gw c.g _) (hc.sliced hm) hp).comp (state r t) cd).of_le
      (one_le_k hc)
  · change HasDerivWithinAt r.f (legField _ (state r t)) _ _
    rw [legField_eq hc hm hp]
    exact (hr.deriv t ht').mono Ico_subset_Icc_self

lemma route (hc : c.Good k M) (hOut : c.Outflow) (h : c.Hit e) :
    ∃ τ, Route (cfg c) M τ e := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨τ, ht, hl⟩ := splice hc hr.toEnds
  have sol := leg_sol hc hOut hr.toEnds
  have hz := left_mem_Ico.mpr hr.lt
  have hg := leg_good (cfg c)
  have h1 := hg.lives_of_sol isPreconnected_Ico sol hz ht
  have h2 := hg.eq_of_sol isPreconnected_Ico sol hz ht
  rw [hr.a, hr.start] at h1 h2
  exact ⟨τ, hr.a ▸ ht.1, h1, by rwa [aperture, stageAt, h2]⟩

/-- Winding back from the terminal state recovers the ending ray. -/
lemma tail (hc : c.Good k M) (hr : c.Ends r) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      let a := track (cfg c) M 0 (finish r) s
      a.1 ∈ Ico r.a r.b ∧ r.f a.1 = a.2 := by
  obtain ⟨t, ht, hl⟩ := splice hc hr
  let a := state r t
  let y := liftY M a
  let mark := track (cfg c) M y a
  have hx : 0 < x (place a) := hr.positive t ht
  have hy := liftY_pos M hx
  have hp : Pass c a y mark :=
    hl.pass hc hy (liftY_eq hc.pos hx.le) (hr.maps (Ico_subset_Icc_self ht)).1
  obtain ⟨r', hr', ha, hb, hall⟩ := hp.report
  have u := unique hc hr' (hr.sub ht) ha
  have send : finish r = mark 0 := (finish_same u hr'.le).symm.trans hb
  filter_upwards [Ioc_mem_nhdsGT hy] with s hs
  have eq : track (cfg c) M 0 (finish r) s = mark s := by
    rw [send]
    exact (radial_good _ _).flow_flow hl
      (hl.sub (by rw [uIcc_of_ge hy.le]; exact Ioc_subset_Icc_self hs))
  rw [eq]
  obtain ⟨ht', ha'⟩ := hall s hs
  exact ⟨⟨(le_trans (u.a.symm ▸ ht.1) ht'.1), ht'.2.trans_eq u.b⟩,
    (u.f (Ico_subset_Icc_self ht')).symm.trans (state_eq.mp ha').2⟩

lemma backward_phase (hc : c.Good k M) (hr : c.Ends r) (hs : c.Ends r')
    (he : finish r = finish r') (ht : t ∈ Icc r.a r.b) (ht' : t ∈ Icc r'.a r'.b) :
    r.f t = r'.f t := by
  have eb : r.b = r'.b := congrArg Prod.fst he
  rcases eq_or_lt_of_le ht.2 with rfl | htlt
  · exact (congrArg Prod.snd he).trans (congrArg r'.f eb.symm)
  have h1 := tail hc hr
  rw [he] at h1
  obtain ⟨s, ⟨hu, eq⟩, hu', eq'⟩ := (h1.and (tail hc hs)).exists
  have h := (good _).eq_of_sol isPreconnected_Ico (interior_sol hc hr) hu ⟨ht.1, htlt⟩
  have h' := (good _).eq_of_sol isPreconnected_Ico (interior_sol hc hs) hu'
    ⟨ht'.1, htlt.trans_eq eb⟩
  rw [← h, ← h', eq, eq']

def normalize (c : Cyl) (r : Ray) := r.scale (c.weight r)⁻¹

lemma normalized (hc : c.Good k M) (hr : c.Ends r) :
    c.Ends (normalize c r) ∧
    finish (normalize c r) = (r.dst 0, sp r.dst, sp (c.endCov r)) := by
  refine ⟨hr.scale hc (inv_pos_of_pos (hr.weight_pos hc)), ?_⟩
  rw [Cyl.endCov, Cyl.wave, sp_smul, sp_wav, Ray.dst, r.sp_pos]
  rfl

lemma backward (hc : c.Good k M) (hr : c.Ends r) (hs : c.Ends r')
    (hd : r.dst = r'.dst) (he : c.endCov r = c.endCov r')
    (t) (ht : t ∈ Icc r.a r.b) (ht' : t ∈ Icc r'.a r'.b) : r.pos t = r'.pos t := by
  obtain ⟨h1, eq1⟩ := normalized hc hr
  obtain ⟨h2, eq2⟩ := normalized hc hs
  have e := backward_phase hc h1 h2 (by rw [eq1, eq2, hd, he]) ht ht'
  exact congrArg (fun p ↦ tx t p.1) e

end RouteSection

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Shoot
