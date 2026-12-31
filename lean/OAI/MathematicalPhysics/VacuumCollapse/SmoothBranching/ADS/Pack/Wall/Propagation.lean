module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Wall.Horizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice

/-!
# Packet recovery at the wall

Final stages for the packet theorem, culminating in `Wall.wallTheory`.
Sections:

* Front propagation
* Inversion and response
* Family inversion

# Front propagation

ADS qpackwall (ellipticity of transverse wall trace). Builds on
`Wall.Horizon`: we know the kernel exactly at the horizon time, and
use that at arbitrary radiation times by shifting the packet first.
Here propagate to the actual mark by a small-error evolution.

For a fixed observation in the front (`target` retarded time σ), flow
from parameter 0 to 1, turning on wall propagation by time r·uσ and
turning off the packet retardation −(1−r)σ. Compact-energy minus
radiation-energy gives net generator, of order u². Importantly it uses
only three other packets in the same tube (with polynomial coefficients
in r,σ). So Picard approximation shows both price-closeness to the
leading ray operator and exact membership in the target tube. No
general FIO machinery needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Wall

set_option autoImplicit false

-- Internal lemmas for WallTheory. Often used together with these deps available.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open Matrix Set Filter KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

variable {p a U : ℝ} {x : Rad} {s : RayRow} {q u σ r t : K}
variable [TubeTheory] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

/-! ## The velocity polynomials -/

def Dz (v : Sp) (x : Rad) : Rad := fun z => difZ x z v
def transported (t : K) (T : Rad → Rad) (x : Rad) : Rad :=
  rshift (-t) (T (rshift t x))
def Dt (v : Sp) (t : K) := transported t (Dz v)
def basis (i : Fin 4) : Sp := Pi.single i 1
def lap (x : Rad) : Rad := fun z => ∑ i, Dz (basis i) (Dz (basis i) x) z

def node : Fin 3 → K := arr3 0 1 (-1)
def coef (t : K) : Fin 3 → K :=
  arr3 (1-t*t) ((1/2) * (t*t+t)) ((1/2) * (t*t-t))

def nextPacket (i : Fin 3) : Rad → Rad := transported (node i) lap

theorem node_price (i : Fin 3) : Price 0 (node i) := by
  fin_cases i
  · exact Price.zero
  · exact Price.one
  · exact Price.one.neg

theorem next_tube (hs : RowGood p s) (hx : Tube p s x) (i : Fin 3) :
    Tube p s (nextPacket i x) := by
  have hs' := hs.shift (node_price i)
  have h := (hs'.tubeRules.lap (hx.rshift hs _)).rshift hs' (-(node i))
  rwa [show (s.shift (node i)).shift (-(node i)) = s by simp [RayRow.shift]] at h

theorem basis_price (i : Fin 4) : Price 0 (basis i) := by
  intro j
  rw [basis, Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem lap_price (hx : Band p x) (px : Price a x) : Price (a-2*p) (lap x) := by
  intro z
  exact Price.sum fun i _ => ((hx.difZ _).price_difZ (hx.price_difZ px (basis_price i))
    (basis_price i) z).mono (by linarith only)

theorem next_price (hp : 0 < p) (hx : Band p x) (px : Price a x) (i : Fin 3) :
    Price (a-2*p) (nextPacket i x) :=
  (tight_rshift (node_price i).neg).price
    (lap_price ((tight_rshift (node_price i)).band hp.le hx)
      ((tight_rshift (node_price i)).price px))

theorem soft_Dt (hx : SoftZ x) (v t) : SoftZ (Dt v t x) :=
  (rshift_laws _).soft (((rshift_laws _).soft hx).difZ _)

theorem Dt_apply (hx : SoftZ x) (v t z) :
    Dt v t x z = Dz v x z + t • (KC.I * (2 * spDot z v : K)) • x z := by
  unfold Dt transported Dz rshift
  beta_reduce
  rw [(((HasDifZ.const t).mul (hasDifZ_erg z v)).phase.smul' (hx.hasDifZ z v)).difZ,
    zero_mul,zero_add, neg_mul,smul_add,smul_smul,smul_smul]
  have e : KC.phase (-(t * erg z)) * KC.phase (t * erg z) = 1 := by
    rw [←KC.phase_add, neg_add_cancel, KC.phase_zero]
  rw [e,one_smul,add_comm,←mul_assoc,←mul_assoc,e,one_mul,←smul_assoc,KC.smul_def,
    KC.ofK_mul, mul_left_comm KC.I]

theorem Dt_aff (hx : SoftZ x) (v t) :
    Dt v t x = (1-t) • Dt v 0 x + t • Dt v 1 x := by
  funext z
  simp only [Pi.add_apply,Pi.smul_apply, Dt_apply hx]
  module

theorem Dt_mix {y : Rad} (hx : SoftZ x) (hy : SoftZ y) (v t) (a b : K) :
    Dt v t (a • x + b • y) = a • Dt v t x + b • Dt v t y := by
  have r : rshift t (a • x + b • y) = fun z => a • rshift t x z + b • rshift t y z := by
    funext z
    rw [rshift, Pi.add_apply, Pi.smul_apply,Pi.smul_apply, smul_add,
      smul_comm _ a, smul_comm _ b]
    rfl
  unfold Dt transported
  rw [r]
  funext z
  rw [rshift, Dz, ((((rshift_laws t).soft hx).hasDifZ z v).const_smul a |>.add
      ((((rshift_laws t).soft hy).hasDifZ z v).const_smul b)).difZ, smul_add,
      smul_comm _ a,smul_comm _ b]
  rfl

theorem Dt_quad (hx : SoftZ x) (v t) :
    Dt v t (Dt v t x) = (1-t) • ((1-t) • Dt v 0 (Dt v 0 x) + t • Dt v 1 (Dt v 0 x))
       + t • ((1-t) • Dt v 0 (Dt v 1 x) + t • Dt v 1 (Dt v 1 x)) := by
  rw [Dt_aff hx v t, Dt_mix (soft_Dt hx ..) (soft_Dt hx ..)]
  rw [Dt_aff (soft_Dt hx v 0) v t,Dt_aff (soft_Dt hx v 1) v t]

theorem Dt_nodes (hx : SoftZ x) (v t) :
    Dt v t (Dt v t x) = ∑ i, coef t i • Dt v (node i) (Dt v (node i) x) := by
  simp only [Fin.sum_univ_three, node, coef, arr3_0,arr3_1,arr3_2]
  rw [Dt_quad hx v t, Dt_quad hx v (-1)]
  module

theorem lap_Dt (x : Rad) (t) :
    transported t lap x = ∑ i, Dt (basis i) t (Dt (basis i) t x) := by
  simp only [Dt,transported, ←rshift_add, add_neg_cancel,rshift_zero]
  funext z
  rw [rshift, lap, Finset.smul_sum, Finset.sum_apply]
  rfl

theorem lap_nodes (hx : SoftZ x) (t) :
    lap (rshift t x) = ∑ i, coef t i • rshift t (nextPacket i x) := by
  have e : transported t lap x = ∑ i, coef t i • nextPacket i x := by
    rw [lap_Dt]
    simp_rw [nextPacket, lap_Dt, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Dt_nodes hx _ _
  replace e := congrArg (rshift t) e
  rw [transported,←rshift_add,add_neg_cancel,rshift_zero] at e
  rw [e]
  funext z
  rw [rshift,Finset.sum_apply, Finset.smul_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ (coef t i) _

/-! ## Radiation retardation and its strong derivative -/

def lag (σ r : K) := (r-1)*σ
def run (σ : K) (x : Rad) (r : K) := rshift (lag σ r) x

theorem lag_price (ps : target p σ) (pr : Price 0 r) : target p (lag σ r) :=
  ((pr.sub Price.one).mul ps).mono (by rw [zero_add])

theorem run_price (px : Price a x) (σ r) : Price a (run σ x r) :=
  fun z => ((Price.phase _).smul (px.apply z)).mono (by rw [zero_add])

theorem run_rad (hp : 0 < p) (hx : RadBand p x) (ps : target p σ) (pr : Price 0 r) :
    RadBand (10*p) (run σ x r) := by
  have w : p ≤ 10*p := by linarith
  have e := (rshift_laws (lag σ r)).ess hx.ess
  have n (z) (h : run σ x r z ≠ 0) : x z ≠ 0 := fun hz => h (by rw [run,rshift,hz,smul_zero])
  refine ⟨⟨e.1.lifts, fun z h => (hx.band.support _ (n z h)).mono (neg_le_neg w), ?_⟩,
    e.2, fun z h => (hx.annular z (n z h)).mono w⟩
  intro z v av dv
  by_cases h : ∀ t ∈ delta, run σ x r (v t) = 0
  · exact (Arc.const 0).congr fun t ht => (h t ht).symm
  push Not at h
  obtain ⟨t₀,ht₀,h₀⟩ := h
  have b := hx.band.support _ (n _ h₀)
  -- Bound erg on a much larger disc to control increments.
  have d (t) (ht : t ∈ delta) : v t ∈ disc (-p) (v t₀) :=
    disc_anti (show -p ≤ 10*p by linarith only [hp]) (by rw [disc_eq (dv ht₀)]; exact dv ht)
  have hb (y) (hy : y ∈ disc (-p) (v t₀)) : Price (2*(-p)) (erg y) := by
    have by' := (High.price hy).add b
    rw [sub_add_cancel] at by'
    exact price_erg.mpr by'
  refine ((Arc.const (lag σ r)).mul (arc_erg av) |>.phase ?_).smul'
    (hx.band.hol z av (fun _ ht => disc_anti w (dv ht)))
  intro t ht
  rw [← mul_sub]
  have near : v t ∈ disc (10*p) (v 0) := by rw [disc_eq (dv zero_mem_delta)]; exact dv ht
  exact ((lag_price ps pr).mul ((hol_erg.mono (subset_univ _)).price_sub_disc hb
    (d _ ht) (d _ zero_mem_delta) (High.price near))).mono (by linarith only [hp])

theorem run_hol (hx : Band p x) (ps : target p σ) (z r) :
    Hol (fun t => run σ x t z) (disc (6*p) r) := by
  intro v av dv
  refine (arc_rshift (q := fun t => lag σ (v t)) (x := fun _ => x) (fun _ _ => hx)
    ?_ ((av.sub (.const 1)).mul (.const σ)) (.const x)).apply z
  intro t ht
  rw [lag,lag,←sub_mul, sub_sub_sub_cancel_right]
  have h : High (6*p) (v t - v 0) :=
    mem_disc.mp (by rw [disc_eq (dv zero_mem_delta)]; exact dv ht)
  exact (h.mul_price ps).mono (by linarith only)

def vel (σ : K) (y : Rad) : Rad := (KC.I * σ) • rEnergy 0 y

theorem flat (y : Rad) (z : Sp) : rEnergy 0 y z = erg z • y z := by simp [rEnergy]

theorem run_point (σ : K) (x : Rad) (r h z) :
    difZ (fun t => run σ x t z) r h = h • vel σ (run σ x r) z := by
  unfold run rshift lag
  rw [(((((HasDifZ.id (x := r) (v := h)).sub (.const 1)).mul
      (.const σ)).mul (.const (erg z))).phase.smul' (.const (x z))).difZ,
      vel, Pi.smul_apply, flat, mul_zero, mul_zero, add_zero, add_zero, sub_zero,
      smul_zero, add_zero]
  rw [←smul_assoc (erg z), smul_smul, ←smul_assoc h]
  congr 1
  simp only [KC.ofK_mul,KC.smul_def]
  ring

theorem run_hasDifZ (hx : Band p x) (px : Price a x) (ps : target p σ) (r) :
    HasDifZ (run σ x) r 1 (vel σ (run σ x r)) := by
  intro b
  refine ⟨max (6*p+1) (b+12*p-a), ?_⟩
  intro h ph nh
  rw [smul_eq_mul,mul_one]
  obtain ⟨c,e⟩ := exists_exact nh
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (e.price_iff.mp ph)
  intro z
  have hb := (run_hol hx ps z r).price_sub_difZ_disc (fun t _ => run_price px σ t z)
    (add_mem_disc (e.price.high (by linarith only [h₁]))) (q := c)
    (by rw [add_sub_cancel_left]; exact e.price)
  rw [run_point,add_sub_cancel_left] at hb
  have he := e.inv.price.smul hb
  rw [smul_sub,inv_smul_smul₀ nh] at he
  exact he.mono (by linarith only [h₂])

variable [InstallTheory] [WallMotionTheory] [TT.KTheory] [Diamond.ZoomAPI]

theorem vel_rad (hx : RadBand p x) (σ) : RadBand p (vel σ x) :=
  (energy_laws.rad hx 0).smul _

theorem slice_hol {f : WallFn} (hf : RegularZ p f univ) (n : KS2) (t : K) :
    Hol (fun y => f (y,n)) (disc p t) :=
  fun _ av dv => hf.hol (t,n) trivial (av.pair (.const n))
    (fun _ ht => by obtain ⟨b,h,g⟩ := dv ht; exact ⟨b,h,g,KClose.refl ..⟩)

def aim (q u σ : K) (n : KS2) (r : K) : KCyl := (clock q u (σ * r),n)

theorem fixed_path {f : WallFn} (hf : SmoothZ f univ) (q u σ) (n) (r) :
    HasDifZ (fun t => f (aim q u σ n t)) r 1
      ((u*σ) • wdt f (aim q u σ n r)) := by
  obtain ⟨a,h⟩ := hf
  have s := HolAt.hasDifZ ⟨a,slice_hol h n (clock q u (σ*r))⟩ 1
  refine (s.dir_smul (u*σ)).congr_line (Eventually.of_forall fun t => ?_)
  have e : clock q u (σ * r) + t • (u*σ) • (1:K) = clock q u (σ*(r+t • 1)) := by
    simp only [smul_eq_mul,clock]
    ring
  rw [e]
  rfl

theorem drift_path {f : K → WallFn} {v : WallFn}
    (d : HasDifZ f r 1 v) (hf : SmoothZ (f r) univ) (hv : SmoothZ v univ)
    (q u σ n) :
    HasDifZ (fun t => f t (aim q u σ n t)) r 1
      ((v + (u*σ) • wdt (f r)) (aim q u σ n r)) := by
  let y := aim q u σ n
  have h : LimZ (puncturedZ (0:K))
      (fun t => (t⁻¹ • (f (r+t • 1) - f r)) (y (r+t • 1))) (v (y r)) := by
    intro b
    filter_upwards [d.limZ b,(fixed_path hv q u σ n r).limZ_value b] with t h₁ h₂
    have hh := (h₁.apply (y (r+t • 1))).add h₂
    rwa [Pi.sub_apply,sub_add_sub_cancel] at hh
  refine hasDifZ_iff_limZ.mpr ((h.add (fixed_path hf q u σ n r).limZ).congr
    (Eventually.of_forall fun t => ?_))
  beta_reduce
  rw [Pi.smul_apply,Pi.sub_apply, ←smul_add,sub_add_sub_cancel]

namespace Cell
variable (c : Cell p U u)
include c

theorem wide : Narrow (100 * (10*p)) U u :=
  c.toNarrow.mono (by linarith only [c.hp])

theorem wide_pos : 0 < 10*p := by linarith only [c.hp]

theorem run_mark (hx : RadBand p x) (ps : target p σ) (pr : Price 0 r) (q) :
    HasDifZ (fun t => mark q u (run σ x t)) r 1 (mark q u (vel σ (run σ x r))) := by
  obtain ⟨a,px⟩ := hx.band.exists_price
  have d := run_hasDifZ hx.band px ps r
  have br := run_rad c.hp hx ps pr
  have bv := vel_rad br σ
  have L := mark_lin q c.pos
  intro b
  obtain ⟨d',h⟩ := d (b + 2*U + 100*(10*p))
  refine ⟨max d' 0, ?_⟩
  intro t pt ne
  have bt := run_rad c.hp hx ps (pr.add (show Price 0 (t • (1:K)) from by
    rw [smul_eq_mul,mul_one]; exact pt.mono (le_max_right ..)))
  have slope := (bt.sub br).smulK t⁻¹
  rw [←L.sub bt.ess.1 br.ess.1, ←L.smulK (bt.sub br).ess.1, ←L.sub slope.ess.1 bv.ess.1]
  exact (mark_price c.wide_pos c.wide (slope.sub bv)
    (h t (pt.mono (le_max_left ..)) ne) q).mono (by linarith only)
end Cell

/-! ## Front velocity -/

def rate (u σ r : K) (i : Fin 3) : KC :=
  KC.I * σ * (u^2/4 : K) * (coef (lag σ r) i)

theorem net_rate (hx : SoftZ x) (u σ r) :
    vel σ (run σ x r) - (KC.I * σ) • rEnergy u (run σ x r) =
      ∑ i, rate u σ r i • run σ (nextPacket i x) r := by
  have e (y : Rad) : rEnergy 0 y - rEnergy u y = (u^2/4) • lap y := by
    funext z
    rw [Pi.sub_apply,flat,rEnergy,sub_sub_cancel]
    rfl
  rw [vel,←smul_sub,e,run,lap_nodes hx, Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [run,rate,mul_smul,mul_smul]
  rw [← IsScalarTower.algebraMap_smul KC (u^2/4), ←IsScalarTower.algebraMap_smul KC (coef _ _)]
  rw [mul_smul,mul_smul]
  rfl

theorem mark_three (hu : 0 < u) (q : K) (y : Fin 3 → Rad) (hy : ∀ i, SoftZ (y i)) (c : Fin 3 → KC) :
    mark q u (∑ i, c i • y i) = ∑ i, c i • mark q u (y i) := by
  have L := mark_lin q hu
  have b (i) : SoftZ (c i • y i) := (hy i).const_smul (c i)
  have b' : SoftZ (c 0 • y 0 + c 1 • y 1) := (b 0).add (b 1)
  rw [Fin.sum_univ_three, Fin.sum_univ_three,L.add b' (b 2), L.add (b 0) (b 1)]
  simp only [L.smul (hy _)]

theorem net (hu : 0 < u) (q) {y : Rad} (hy : RadBand p y) (σ) :
    mark q u (vel σ y) + (u*σ) • wdt (mark q u y) =
      mark q u (vel σ y - (KC.I * σ) • rEnergy u y) := by
  have L := mark_lin q hu
  have b := (energy_laws.rad hy u)
  rw [L.sub (vel_rad hy σ).ess.1 (b.smul _).ess.1,L.smul b.ess.1,
    wdt_mark q hu hy.ess.1, ←smul_assoc, KC.smul_def, KC.ofK_mul]
  have n : (u:KC) ≠ 0 := by exact_mod_cast hu.ne'
  rw [show (u:KC) * σ * (-KC.I/u) = -(KC.I * σ) by field_simp, neg_smul,sub_eq_add_neg]

theorem wall_net (hu : 0 < u) (hs : RowGood p s) (hx : Tube p s x)
    {b : ℝ} (hy : RadBand b (run σ x r)) (q) :
    mark q u (vel σ (run σ x r)) + (u*σ) • wdt (mark q u (run σ x r)) =
      ∑ i, rate u σ r i • mark q u (run σ (nextPacket i x) r) := by
  rw [net hu q hy,net_rate hx.ess.1]
  exact mark_three hu q _ (fun i => (rshift_laws _).soft (next_tube hs hx i).ess.1) _

/-! ## Volterra form -/

theorem half_price : Price 0 ((1:K)/2) := by
  have h := (ExactPrice.real (show (1:ℝ)/2 ≠ 0 by norm_num)).price
  simpa only [map_div₀,map_one,map_ofNat] using h

theorem coef_price (hp : 0 < p) (ht : target p t) (i : Fin 3) :
    Price (-8*p) (coef t i) := by
  have b := ht.mul ht
  have ht' := ht.mono (show -4*p+-4*p ≤ _ by linarith)
  fin_cases i
  · exact ((Price.one.mono (by linarith)).sub b).mono (by linarith only)
  · exact (half_price.mul (b.add ht')).mono (by linarith only)
  · exact (half_price.mul (b.sub ht')).mono (by linarith only)

theorem Cell.rate_price (c : Cell p U u) (ps : target p σ) (pr : Price 0 r) (i) :
    Price (2*U - 12*p) (rate u σ r i) :=
  (((ExactPrice.I.price.mul ps.ofK).mul (((c.uprice.pow 2).div four_cost.low).ofK)).mul
    (coef_price c.hp (lag_price ps pr) i).ofK).mono (by push_cast; linarith only)

theorem rate_lifts (u σ : K) (i) : Lifts (fun r => rate u σ r i) := by
  have a : Lifts (fun r => lag σ r) := (LiftsOn.id.sub (.const 1)).mul (.const σ)
  refine (LiftsOn.const _).mul (LiftsOn.ofK ?_)
  fin_cases i
  · exact (LiftsOn.const 1).sub (a.mul a)
  · exact (LiftsOn.const _).mul ((a.mul a).add a)
  · exact (LiftsOn.const _).mul ((a.mul a).sub a)

theorem rate_arc {z : K → K} (az : Arc z) (u r) (i) : Arc (fun t => rate u (z t) r i) := by
  have a : Arc (fun t => lag (z t) r) := (Arc.const _).mul az
  refine (((Arc.const KC.I).mul az.ofK).mul (.const _)).mul (Arc.ofK ?_)
  fin_cases i
  · exact (Arc.const 1).sub (a.mul a)
  · exact (Arc.const _).mul ((a.mul a).add a)
  · exact (Arc.const _).mul ((a.mul a).sub a)

abbrev Reels := Rad → K → Film

def flow (R : KS3) (q u : K) : Reels := fun x r y =>
  u^2 • P (polarUnit R y.2.1 y.2.2)
    (mark q u (run y.1 x r) (aim q u y.1 (lon R y.2.1 y.2.2) r))

def rhs (u : K) (g : Reels) : Reels := fun x r y =>
  ∑ i, rate u y.1 r i • g (nextPacket i x) r y

def seed (R : KS3) (u : K) (x : Rad) : Film :=
  lead R (x + u^4 • exchange x)

def step (R : KS3) (u : K) (g : Reels) : Reels := fun x r y =>
  seed R u x y + ∫ᶻ t, rhs u g x t y ∂boxZ 0 r

variable {y : Polar}

theorem lifts_rhs {g : Reels} {T : Set K} (h : ∀ i, LiftsOn (fun t => g (nextPacket i x) t y) T) (u) :
    LiftsOn (fun t => rhs u g x t y) T :=
  LiftsOn.sum fun i _ => ((rate_lifts u y.1 i).mono (subset_univ _)).smul (h i)

theorem reach (pr : Price 0 r) : uIcc 0 r ⊆ {t | Price 0 t} := by
  intro t h
  apply pr.of_abs_le
  rcases mem_uIcc.mp h with h|h
  · exact (abs_le_max_abs_abs h.1 h.2).trans (max_le (by simp) le_rfl)
  · exact (abs_le_max_abs_abs h.1 h.2).trans (max_le le_rfl (by simp))

theorem reached (pr : Price 0 r) : (boxZ 0 r).set ⊆ {t | Price 0 t} :=
  (boxZ_set_k ..).symm ▸ reach pr

variable [PolarTheory] [KIPTheory]

namespace Cell
variable (c : Cell p U u)
include c

theorem Up : 0 < U := lt_of_lt_of_le (by have := c.hp; positivity) c.big

theorem flow_price (hx : RadBand p x) (px : Price a x) (ps : target p y.1)
    (pr : Price 0 r) (R q) :
    Price (a - 1000*p) (flow R q u x r y) := by
  have b := mark_price c.wide_pos c.wide (run_rad c.hp hx ps pr) (run_price px _ _) q
  exact ((c.uprice.pow 2).smul (price_P (dot_polarUnit ..) (b.apply _))).mono
    (by push_cast; linarith only)

omit c in
private theorem movie_eval {T : Set K} {m : K → WallFn} {v : K → KCyl}
    (h : LiftPacket m T) (a : LiftsOn v T) :
    LiftsOn (fun t => m t (v t)) T :=
  h.comp (LiftsOn.id.pair a) (fun _ ht => ht)

theorem flow_lifts (hx : RadBand p x) (ps : target p y.1) (R q) :
    LiftsOn (fun t => flow R q u x t y) {t | Price 0 t} := by
  let T := {t : K | Price 0 t}
  have l : LiftPacket (run y.1 x) T :=
    (((LiftsOn.id.fst.sub (.const 1)).mul (.const y.1)).mul (LiftsOn.id.snd.post lifts_erg)
      |>.phase).smul (LiftsOn.id.snd.post hx.band.lifts)
  have m := mark_lifts (fun _ _ => ⟨c.pos,c.uprice.mono (by linarith only [c.Up]),c.exactPrice.inv.price⟩)
    (fun _ ht => run_rad c.hp hx ps ht) (.const q) (.const u) l
  have a : LiftsOn (aim q u y.1 (lon R y.2.1 y.2.2)) T :=
    ((LiftsOn.const _).add ((LiftsOn.const _).mul ((LiftsOn.const _).mul .id))).pair (.const _)
  unfold flow
  exact (LiftsOn.const (u^2)).smul (lifts_P (.const _) (movie_eval m a))

theorem flow_rhs_lifts (hs : RowGood p s) (hx : Tube p s x) (ps : target p y.1) (q) :
    LiftsOn (fun t => rhs u (flow s.r q u) x t y) {t | Price 0 t} :=
  lifts_rhs (fun i => c.flow_lifts ((next_tube hs hx i).rad hs) ps _ q) u

theorem flow_velocity (hs : RowGood p s) (hx : Tube p s x)
    (ps : target p y.1) (pr : Price 0 r) (q) :
    HasDifZ (fun t => flow s.r q u x t y) r 1 (rhs u (flow s.r q u) x r y) := by
  have b := hx.rad hs
  have br := run_rad c.hp b ps pr
  have d := drift_path (c.run_mark b ps pr q) (mark_smooth c.pos br q)
    (mark_smooth c.pos (vel_rad br y.1) q) q u y.1 (lon s.r y.2.1 y.2.2)
  rw [wall_net c.pos hs hx br, Finset.sum_apply] at d
  let v := polarUnit s.r y.2.1 y.2.2
  refine ((d.linear ((P v).restrictScalars K)).const_smul (u^2)).congr_value ?_
  rw [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,LinearMap.restrictScalars_apply, map_smul,smul_comm]
  rfl

theorem flow_seed (H : Horizon) (hs : RowGood p s) (hx : Tube p s x) (q) :
    flow s.r q u x 0 = seed s.r u x := by
  funext y
  rw [flow, run,lag,zero_sub,neg_one_mul, aim,mul_zero,clock,mul_zero,add_zero]
  exact H hs hx c.pos q _ _ _

theorem flow_eq (H : Horizon) (hs : RowGood p s) (hx : Tube p s x)
    (ps : target p y.1) (pr : Price 0 r) (q) :
    flow s.r q u x r y = step s.r u (flow s.r q u) x r y := by
  rw [step, ← c.flow_seed H hs hx q]
  rw [integralZ_eq_sub ((c.flow_lifts (hx.rad hs) ps s.r q).mono (reach pr))
    ((c.flow_rhs_lifts hs hx ps q).mono (reach pr))
    (fun t ht => c.flow_velocity hs hx ps (reach pr ⟨ht.1.le, ht.2.le⟩) q),
    add_sub_cancel]

theorem photo_flow (q) (x : Rad) (R) (ps : target p y.1) :
    photo R q u (mark q u x) y = flow R q u x 1 y := by
  obtain ⟨σ,φ,z⟩ := y
  rw [photo_apply, c.weight_eq ps,flow,run,lag,sub_self,zero_mul,rshift_zero,aim,mul_one]
end Cell

/-! ## Picard iterate and tube control -/

structure Looks (p : ℝ) (s : RayRow) (f : Film) : Prop where
  off : ∀ y, ¬ strip p s y.1 y.2.2 → f y = 0
  hol : FilmHol p s 1 s.F f

theorem looks_screen {f : Film} (h : ScreenTube p s f) : Looks p s f :=
  ⟨fun _ no => by_contra fun e => no (h.support _ _ _ e), h.hol⟩

namespace Looks
variable {f g : Film}

theorem add (hf : Looks p s f) (hg : Looks p s g) : Looks p s (f+g) where
  off y h := by rw [Pi.add_apply,hf.off y h,hg.off y h,add_zero]
  hol := hf.hol.add hg.hol

theorem rhs_step {m : Reels} (h : ∀ i, Looks p s (m (nextPacket i x) r)) (u) :
    Looks p s (rhs u m x r) where
  off y n := Finset.sum_eq_zero fun i _ => by rw [(h i).off y n,smul_zero]
  hol := by
    intro z v av dv
    simp only [rhs,Finset.smul_sum]
    exact Arc.sum fun i _ => ((rate_arc av.fst u r i).smul' ((h i).hol z av dv)).congr
      fun _ _ => smul_comm _ _ _

theorem primitive {m : K → Film} (h : ∀ t, Looks p s (m t)) (l : ∀ y, Lifts (fun t => m t y)) (r) :
    Looks p s (fun y => ∫ᶻ t, m t y ∂boxZ 0 r) where
  off y n := (integralZ_congr (fun t _ => (h t).off y n)).trans (integralZ_zero _)
  hol := by
    intro z v av dv
    simp only [← integralZ_csmul]
    apply arc_integralZ (fun t _ => (h t).hol z av dv)
    exact fun w _ => ((LiftsOn.const _).smul ((l (v w)).mono (subset_univ _))).integrableZ

theorem limit {m : ℕ → Film} (h : ∀ n, Looks p s (m n))
    (l : ∀ y, LimZ atTop (fun n => m n y) (f y)) : Looks p s f where
  off y no := (l y).uniq ((LimZ.const 0).congr (Eventually.of_forall fun n => ((h n).off y no).symm))
  hol := by
    intro z v av dv
    exact arc_of_limZ (Eventually.of_forall fun n => (h n).hol z av dv)
      (fun t _ => (l (v t)).const_smul _)
end Looks

def reel (R : KS3) (u : K) (n : ℕ) : Reels := (step R u)^[n] 0

theorem reel_succ (R u n) : reel R u (n+1) = step R u (reel R u n) :=
  Function.iterate_succ_apply' ..

theorem reel_lifts (R u n x y) : Lifts (fun t => reel R u n x t y) := by
  induction n generalizing x with
  | zero => exact LiftsOn.const _
  | succ n ih =>
    rw [reel_succ]
    refine (LiftsOn.const _).add (liftsOn_boxZ (.const 0) .id ?_)
    exact LiftsOn.id.snd.post (lifts_rhs (fun i => ih _) u)

theorem reel_one (R u x r y) : reel R u 1 x r y = seed R u x y := by
  rw [reel_succ]
  change step R u 0 x r y = _
  simp [step,rhs,integralZ_zero]

variable [ExpandedTheory]

theorem seed_screen (hs : RowGood p s) (hx : Tube p s x) (u) :
    ScreenTube p s (seed s.r u x) :=
  tube_lead hs (hx.add ((exchange_tube hs hx).smulK _))

theorem reel_looks (hs : RowGood p s) (hx : Tube p s x) (u n r) :
    Looks p s (reel s.r u n x r) := by
  induction n generalizing x r with
  | zero => exact looks_screen ScreenTube.zero
  | succ n ih =>
    rw [reel_succ]
    exact (looks_screen (seed_screen hs hx u)).add (Looks.primitive
      (fun t => Looks.rhs_step (fun i => ih (next_tube hs hx i) t) u)
      (fun y => lifts_rhs (fun _ => reel_lifts _ _ n _ y) u) r)

/-! ## Convergence -/

namespace Cell
variable (c : Cell p U u) (H : Horizon)
include c

theorem gain : 0 < 2*U - 14*p := by linarith only [c.hp,c.big]

theorem rhs_error {g g' : Reels}
    (ps : target p y.1) (pr : Price 0 r)
    (h : ∀ i, Price a (g (nextPacket i x) r y - g' (nextPacket i x) r y)) :
    Price (a + 2*U - 12*p) (rhs u g x r y - rhs u g' x r y) := by
  rw [rhs,rhs,←Finset.sum_sub_distrib]
  exact Price.sum fun i _ => by
    rw [←smul_sub]
    exact ((c.rate_price ps pr i).smul (h i)).mono (by linarith only)

include H

theorem reel_price (hs : RowGood p s) (hx : Tube p s x)
    (px : Price a x) (ps : target p y.1) (pr : Price 0 r) (q : K) (n : ℕ) :
    Price (a - 1000*p + n*(2*U-14*p)) (reel s.r u n x r y - flow s.r q u x r y) := by
  induction n generalizing x r a with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact Price.zero.sub (c.flow_price (hx.rad hs) px ps pr s.r q)
  | succ n ih =>
    rw [reel_succ,c.flow_eq H hs hx ps pr q,step,step,add_sub_add_left_eq_sub, ← integralZ_sub]
    have m : Price 0 (boxZ 0 r).mass := by rw [boxZ_mass_k,sub_zero]; exact pr
    rw [← zero_add (_ + _)]
    apply price_integralZ_finite m
    · exact ((lifts_rhs (fun _ => reel_lifts s.r u n _ y) u).mono (subset_univ _)).sub
        ((c.flow_rhs_lifts hs hx ps q).mono (reached pr))
    intro t ht
    have pt : Price 0 t := reached pr ht
    exact (c.rhs_error ps pt (fun i => ih (next_tube hs hx i)
      (next_price c.hp (hx.rad hs).band px i) pt)).mono (by rw [Nat.cast_add,Nat.cast_one]; linarith only)

theorem endpoint_price (hs : RowGood p s) (hx : Tube p s x)
    (px : Price a x) (q : K) (n : ℕ) :
    Price (a - 1000*p + n*(2*U-14*p))
      (reel s.r u n x 1 - photo s.r q u (mark q u x)) := by
  intro y
  rw [Pi.sub_apply]
  by_cases ps : target p y.1
  · rw [c.photo_flow q x s.r ps]
    exact c.reel_price H hs hx px ps Price.one q n
  have no : ¬ strip p s y.1 y.2.2 := fun h => ps (h.target hs c.hp)
  have f := c.front_mark (hx.rad hs) q
  rw [(reel_looks hs hx u n 1).off y no,show photo s.r q u (mark q u x) y = 0 from
    by_contra fun e => ps (f.photo_support e), sub_zero]
  exact .zero

theorem endpoint_limit (hs : RowGood p s) (hx : Tube p s x) (q : K) :
    LimZ atTop (fun n => reel s.r u n x 1) (photo s.r q u (mark q u x)) := by
  obtain ⟨a,px⟩ := hx.ess.1.exists_price
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const c.gain).eventually
    (eventually_ge_atTop (b - (a-1000*p)))] with n hn
  exact (c.endpoint_price H hs hx px q n).mono (sub_le_iff_le_add'.mp hn)

theorem exposure (hs : RowGood p s) (hx : Tube p s x) (q : K) :
    ScreenTube p s (photo s.r q u (mark q u x)) := by
  have g := Looks.limit (fun n => reel_looks hs hx u n 1)
    (fun y => (c.endpoint_limit H hs hx q).apply y)
  refine ⟨lifts_photo _ _ _ (c.front_mark (hx.rad hs) q).lifts,
    periodic_photo _ _ _ _, ?_, g.hol⟩
  intro t φ z h
  exact by_contra fun n => h (g.off _ n)

theorem mark_grid (hs : RowGood p s) (hx : Tube p s x) (q : K) :
    grid q u p s (mark q u x) :=
  c.grid_photo hs (c.front_mark (hx.rad hs) q) (c.exposure H hs hx q)

theorem mark_tube {s' : RayRow} (rr : RowPair p s s') (hx : BlendTube p s s' x) (q : K) :
    MarkTube q u p s s' (mark q u x) := by
  have f := c.front_mark (hx.rad rr) q
  refine ⟨f.periodic,f.parity,f.atf,?_⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := hx
  rw [(mark_lin q c.pos).add hx.ess.1 hy.ess.1]
  intro i j
  exact ⟨fun t n => mark q u x (t,n) i j, fun t n => mark q u y (t,n) i j,
    c.mark_grid H rr.fst hx q i j, c.mark_grid H rr.snd hy q i j, rfl⟩

theorem close_single (hs : RowGood p s) (hx : Tube p s x) (px : Price a x) (q) :
    Price (a + 2*U - 1014*p) (lead s.r x - photo s.r q u (mark q u x)) := by
  have h := c.endpoint_price H hs hx px q 1
  rw [funext (reel_one _ _ _ _),seed,map_add,add_sub_right_comm] at h
  rw [←add_sub_cancel_right (_ - _) (lead s.r (u^4 • exchange x))]
  exact (h.mono (by rw [Nat.cast_one]; linarith only)).sub
    ((price_lead_single hs ((exchange_tube hs hx).smulK _)
      ((c.uprice.pow 4).smul (price_exchange hs hx px))).mono
      (by push_cast; linarith only [c.hp,c.Up]))

theorem close {s' : RayRow} (rr : RowPair p s s') (hh : BlendTube p s s' x) (px : Price a x) (q) :
    Price (a + 2*U - 1022*p) (lead s.r x - photo s.r q u (mark q u x)) := by
  obtain ⟨x,y,hx,hy,b,d,rfl⟩ := split_blend rr hh px
  have h := c.close_single H rr.snd hy d q
  rw [←rr.frame] at h
  rw [map_add,(mark_lin q c.pos).add hx.ess.1 hy.ess.1,map_add,add_sub_add_comm]
  exact ((c.close_single H rr.fst hx b q).add h).mono (by linarith only)

end Cell
end

/-!
# Inversion and response

ADS qpackwall. Unitary leading map plus strict contraction gives
exact inversion. Pairing and leading symbol of the response.
-/

section

open Matrix Set Filter KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

variable [TubeTheory] [ExpandedTheory] [ArcTheory] [ElemTheory]
variable [GenericTheory] [IntegrationTheory] [KIPTheory] [PolarTheory]
variable [Diamond.ZoomAPI] [TT.KTheory] [WallMotionTheory] [InstallTheory]
variable {a b p U : ℝ} {q u : K} {s s' : RayRow} {x y : Rad} {f g : WallFn}

/-! ## Positive packet inversion -/

def backProject (R : KS3) (q u : K) : WallFn →ₗ[KC] Rad :=
  (unlead R).comp (photo R q u)

def refineOnce (R : KS3) (q u : K) (f : WallFn) (x : Rad) :=
  backProject R q u f + (x - backProject R q u (mark q u x))

namespace Cell
variable (c : Cell p U u) (H : Horizon) (rr : RowPair p s s')
include c rr

theorem regular (hf : MarkTube q u p s s' f) : RegularZ (U+2*p) f univ := by
  apply RegularZ.matrix
  intro i j
  obtain ⟨l,r,hl,hr,e⟩ := hf.tube i j
  have eq : (fun z => f z i j) = fun z => l z.1 z.2 + r z.1 z.2 :=
    funext fun z => congrFun (congrFun e z.1) z.2
  rw [eq]
  exact (hl.regular rr.fst c.exactPrice c.Up.le).add (hr.regular rr.snd c.exactPrice c.Up.le)

theorem back_tube (hf : MarkTube q u p s s' f) : BlendTube p s s' (backProject s.r q u f) :=
  blend_unlead rr (c.photo_screen rr hf)

theorem back_lead (hf : MarkTube q u p s s' f) :
    lead s.r (backProject s.r q u f) = photo s.r q u f :=
  lead_unlead rr (c.photo_screen rr hf)

theorem linear (q) : CLinOn (BlendTube p s s') (mark q u) :=
  ⟨mark_0 _ _, fun hx hy => (mark_lin q c.pos).combo (hx.rad rr).ess.1 (hy.rad rr).ess.1⟩

include H

theorem back_mark (hx : BlendTube p s s' x) (q) :
    BlendTube p s s' (backProject s.r q u (mark q u x)) :=
  c.back_tube rr (c.mark_tube H rr hx q)

theorem back_close (hx : BlendTube p s s' x) (px : Price a x) (q) :
    Price (a + 2*U - 1027*p) (x - backProject s.r q u (mark q u x)) := by
  have b := c.close H rr hx px q
  rw [← c.back_lead rr (c.mark_tube H rr hx q), ← map_sub] at b
  exact (price_of_lead rr (hx.sub (c.back_mark H rr hx q)) b).mono (by linarith only)

theorem refine_lip (q f) : PriceLip U (refineOnce s.r q u f) (BlendTube p s s') := by
  intro x hx y hy a px
  change BlendTube _ _ _ _ at hx hy
  rw [refineOnce,refineOnce,add_sub_add_left_eq_sub,sub_sub_sub_comm, ←map_sub, ←(c.linear rr q).sub hx hy]
  exact (c.back_close H rr (hx.sub hy) px q).mono (by linarith only [c.hp,c.big])

theorem basin (hf : MarkTube q u p s s' f) :
    BasinZ (refineOnce s.r q u f) (BlendTube p s s') where
  nonempty := ⟨0,BlendTube.zero⟩
  complete := CompleteZ.of_closed fun _ _ hm h => closed_blendTube rr fun a =>
    let ⟨n,pn⟩ := (h.limZ a).exists
    ⟨_,hm n,pn.sub_symm⟩
  finite _ hx _ hy := ((BlendTube.sub hx hy).rad rr).band.exists_price
  mapsTo _ hx := (c.back_tube rr hf).add (BlendTube.sub hx (c.back_tube rr (c.mark_tube H rr hx q)))
  contraction := ⟨_,c.Up,c.refine_lip H rr q f⟩

theorem inverse_solution (hf : MarkTube q u p s s' f) :
    BlendTube p s s' (markInv q u f) ∧ mark q u (markInv q u f) = f ∧ markInv q u (wconj f) = 0 := by
  obtain ⟨z,hz,e⟩ : ∃ z, BlendTube p s s' z ∧ refineOnce s.r q u f z = z := ⟨_,(c.basin H rr hf).spec⟩
  rw [refineOnce, ←add_sub_assoc, sub_eq_iff_eq_add, add_comm _ z, add_right_inj] at e
  have d := congrArg (lead s.r) e
  rw [c.back_lead rr hf, c.back_lead rr (c.mark_tube H rr hz q)] at d
  rw [c.photo_inj (c.front_markTube rr hf) (c.front_mark (hz.rad rr) q) d, c.inverse_mark q (hz.rad rr)]
  exact ⟨hz,rfl,c.inverse_bar q (hz.rad rr)⟩

theorem pull (hf : MarkTube q u p s s' f) :
    ∃ x, BlendTube p s s' x ∧ f = mark q u x :=
  ⟨_,(c.inverse_solution H rr hf).1,(c.inverse_solution H rr hf).2.1.symm⟩

theorem inverse_fixed (hf : MarkTube q u p s s' f) :
    refineOnce s.r q u f (markInv q u f) = markInv q u f := by
  rw [refineOnce,(c.inverse_solution H rr hf).2.1, add_sub_cancel]

theorem back_price (hf : MarkTube q u p s s' f) :
    Price a (markInv q u f) ↔ Price a (backProject s.r q u f) := by
  have ba := c.basin H rr hf
  rw [← ba.eq (c.inverse_solution H rr hf).1 (c.inverse_fixed H rr hf),
    ← sub_zero (fixedZ (refineOnce s.r q u f) (BlendTube p s s')), ba.price_fixed_iff BlendTube.zero,
    sub_zero, refineOnce, mark_0, map_zero, sub_zero, add_zero]

theorem back_iff (hx : BlendTube p s s' x) (q) :
    Price a x ↔ Price a (backProject s.r q u (mark q u x)) := by
  rw [← c.back_price H rr (c.mark_tube H rr hx q), c.inverse_mark q (hx.rad rr)]

theorem inverse_price (hf : MarkTube q u p s s' f) (pf : Price a f) :
    Price (a+U) (markInv q u f) := by
  rw [c.back_price H rr hf]
  exact (price_unlead rr (c.photo_screen rr hf) (c.photo_price q s.r pf)).mono
    (by linarith only [c.hp,c.big])

theorem inverse_linear (q) : CLinOn (MarkTube q u p s s') (markInv q u) where
  zero := c.inverse_zero q
  combo hf hg a b := by
    obtain ⟨x,hx,rfl⟩ := c.pull H rr hf
    obtain ⟨y,hy,rfl⟩ := c.pull H rr hg
    rw [← (c.linear rr q).combo hx hy,
      c.inverse_mark q (hx.rad rr),c.inverse_mark q (hy.rad rr)]
    exact c.inverse_mark q (((hx.smul a).add (hy.smul b)).rad rr)

end Cell

/-! ## Cubed energy -/

theorem energy_blend (rr : RowPair p s s') (hx : BlendTube p s s' x) (u) :
    BlendTube p s s' (rEnergy u x) :=
  hx.map _ (fun _ h => energy_laws.tube rr.fst h _)
    (fun _ h => energy_laws.tube rr.snd h _)
    (fun _ _ h g => (energy_laws.lin u).add h.ess.1 g.ess.1)

def iterateH (u : K) (n : ℕ) (x : Rad) := (rEnergy u)^[n] x

theorem iterate_succ (u n x) : iterateH u (n+1) x = rEnergy u (iterateH u n x) :=
  Function.iterate_succ_apply' ..

theorem iterate_blend (rr : RowPair p s s') (hx : BlendTube p s s' x) (u n) :
    BlendTube p s s' (iterateH u n x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ]; exact energy_blend rr ih u

theorem iterate_rad (hx : RadBand p x) (u n) : RadBand p (iterateH u n x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ]; exact energy_laws.rad ih u

theorem iterate_flat (x z n) :
    iterateH 0 n x z = erg z ^ n • x z := by
  induction n with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ n ih => rw [iterate_succ,flat,ih,smul_smul,pow_succ']

theorem iterate_price (hx : RadBand p x) (px : Price a x) (pu : Price 0 u) (n : ℕ) :
    Price (a - 2*n*p) (iterateH u n x) := by
  induction n with
  | zero => simpa [iterateH]
  | succ n ih =>
    rw [iterate_succ]
    exact (energy_laws.price (iterate_rad hx u n).band pu ih).mono (by push_cast; linarith only)

theorem iterate_error (hx : RadBand p x) (px : Price a x) (hu : 0 ≤ U) (pu : Price U u) (n : ℕ) :
    Price (a + 2*U - 2*n*p) (iterateH u n x - iterateH 0 n x) := by
  induction n with
  | zero =>
    change Price _ (x-x)
    rw [sub_self]; exact .zero
  | succ n ih =>
    have p0 := pu.mono hu
    have hu := iterate_rad hx u n
    have hz := iterate_rad hx 0 n
    have d := energy_laws.price_error hu.band pu (iterate_price hx px p0 n)
    have e (y : Rad) : mADens 1 y = rEnergy 0 y := by
      funext z; rw [flat,mADens,Pi.one_apply,one_smul]
    rw [e] at d
    rw [iterate_succ,iterate_succ]
    refine (d.mono (by push_cast; linarith only)).sub_trans ?_
    rw [← (energy_laws.lin 0).sub hu.ess.1 hz.ess.1]
    exact (energy_laws.price (hu.sub hz).band Price.zero ih).mono (by push_cast; linarith only)

theorem cubic_weight (x y : Rad) :
    kip2 (load x) (load y) = (loadSq : KC) * kip2 x (iterateH 0 3 y) := by
  rw [kip2,kip2, ← integralZ_const_mul_c]
  refine integralZ_congr fun z _ => ?_
  rw [load_apply,load_apply,iterate_flat,kip_smul_left,kip_smul_right,←mul_assoc,load_sq,
    kip_real_left,kip_real_right,kip_real_right,smul_smul,
    ←mul_pow, ←sq, K.sq_sqrt (erg_nonneg z)]

namespace Cell
variable (c : Cell p U u)
include c

theorem pay_energy (hx : RadBand p x) (px : Price a (rEnergy u x)) : Price (a-2*p) x := by
  have high := c.uprice.high (show 2*p < U by linarith only [c.hp,c.big])
  obtain ⟨y,hy,e,_,t,_⟩ := energy_laws.inv c.hp.le high High.zero (energy_laws.rad hx u)
  rw [zero_smul,add_zero] at e
  have h := energy_laws.ker c.hp.le high High.zero (hx.sub hy)
    (by rw [zero_smul,add_zero,(energy_laws.lin u).sub hx.ess.1 hy.ess.1,e,sub_self])
  rw [sub_eq_zero.mp h]
  exact t _ px

theorem pay_iterate (hx : RadBand p x) {n : ℕ} (px : Price a (iterateH u n x)) :
    Price (a - 2*n*p) x := by
  induction n generalizing a with
  | zero => simpa [iterateH] using px
  | succ n ih =>
    rw [iterate_succ] at px
    exact (ih (c.pay_energy (iterate_rad hx u n) px)).mono (by push_cast; linarith only)

theorem derived (hx : RadBand p x) (q n) :
    wdt^[n] (mark q u x) = mark q u ((-KC.I/u)^n • iterateH u n x) := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    have b := iterate_rad hx u n
    have d := energy_laws.rad b u
    rw [Function.iterate_succ_apply', ih, wdt_mark q c.pos (b.smul _).ess.1,
      (energy_laws.lin u).smul b.ess.1,
      ←(mark_lin q c.pos).smul (d.smul _).ess.1, smul_smul,pow_succ', iterate_succ]

theorem derived_cube (hx : RadBand p x) (q) :
    wdt (wdt (wdt (mark q u x))) = mark q u ((KC.I/(u:KC)^3) • iterateH u 3 x) := by
  have t := c.derived hx q 3
  rwa [div_pow, pow_succ (-_), pow_two, neg_mul_neg,KC.I_mul_I, neg_mul_neg, one_mul] at t
end Cell

/-! ## Norm recovery and the bilinear principal symbol -/

variable [KAreaSym] [KAreaPolar] [KAreaRender]

theorem eight : ExactPrice 0 (8 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (show (8:ℝ) ≠ 0 by norm_num)

namespace Cell
variable (c : Cell p U u) (H : Horizon) (rr : RowPair p s s')
include c rr

theorem pairing_exact (hf : MarkTube q u p s s' f) (hg : MarkTube q u p s s' g) :
    u^3 • wwip f g =
      (8 : K) • kip2 (load (backProject s.r q u f)) (load (backProject s.r q u g)) := by
  rw [c.pair (c.front_markTube rr hf) (c.front_markTube rr hg) s.r,
    ← c.back_lead rr hf, ← c.back_lead rr hg,
    pair_lead rr (c.back_tube rr hf) (c.back_tube rr hg)]

theorem norm_exact (hf : MarkTube q u p s s' f) :
    knorm2 (load (backProject s.r q u f)) ^ 2 = 8⁻¹ * (u^3 * (wwnorm f)^2) := by
  have e := congrArg KC.re (c.pairing_exact rr hf hf)
  have l := (blend_load rr (c.back_tube rr hf)).rad rr
  rw [KC.smul_re,KC.smul_re,l.ess.1.integrableZ.kip2_self,KC.ofK_re] at e
  rw [norm_sq (c.front_markTube rr hf).lifts,e, inv_mul_cancel_left₀ eight.ne_zero]

include H

theorem packet_price (hx : BlendTube p s s' x) (pf : Price a (wwnorm (mark q u x))) :
    Price (a+3*U/2-5*p) x := by
  rw [c.back_iff H rr hx q]
  have h := eight.inv.price.mul ((c.uprice.pow 3).mul (pf.pow 2))
  rw [←c.norm_exact rr (c.mark_tube H rr hx q)] at h
  have bx := c.back_mark H rr hx q
  have z := h.sqrt
  rw [K.sqrt_sq] at z
  swap; · exact K.sqrt_nonneg _
  exact (price_of_load (bx.rad rr) (price_of_knorm ((blend_load rr bx).rad rr) z)).mono
    (by push_cast; linarith only)

theorem speed_price (hx : BlendTube p s s' x)
    (pf : Price a (wwnorm (wdt (wdt (wdt (mark q u x)))))) :
    Price (a+9*U/2-11*p) x := by
  rw [c.derived_cube (hx.rad rr)] at pf
  have y := c.packet_price H rr ((iterate_blend rr hx _ _).smul _) pf
  have m := ExactPrice.I.div (c.exactPrice.ofK.pow 3)
  have z := m.inv.price.smul y
  rw [inv_smul_smul₀ m.ne_zero] at z
  exact (c.pay_iterate (hx.rad rr) z).mono (by push_cast; linarith only)

/-- Pairing principal symbol. First replace `backProject` in both slots by identity
on marked packets. -/
theorem back_error {x : Rad} (hx : BlendTube p s s' x)
    (px : Price a x) (q) :
    Price (a + 2*U - 1030*p) (load x - load (backProject s.r q u (mark q u x))) := by
  rw [←map_sub]
  exact (price_load ((hx.sub (c.back_mark H rr hx q)).rad rr) (c.back_close H rr hx px q)).mono
    (by linarith only)

theorem pair_close (hx : BlendTube p s s' x) (hy : BlendTube p s s' y)
    (px : Price a x) (py : Price b y) (q) :
    Price (a+b+2*U-1037*p)
      (u^3 • wwip (mark q u x) (mark q u y) - (8:K) • kip2 (load x) (load y)) := by
  have dx := (blend_load rr hx).rad rr
  have dy := (blend_load rr hy).rad rr
  have ex := (blend_load rr (c.back_mark H rr hx q)).rad rr
  have ey := (blend_load rr (c.back_mark H rr hy q)).rad rr
  have l := price_pair (dx.sub ex) ey (c.back_error H rr hx px q)
    (price_load ((c.back_mark H rr hy q).rad rr) ((c.back_iff H rr hy q).mp py))
  have r := price_pair dx (dy.sub ey) (price_load (hx.rad rr) px) (c.back_error H rr hy py q)
  rw [kip2_sub_left] at l
  rw [kip2_sub_right] at r
  have e := r.sub_trans (l.mono (by linarith only))
  rw [c.pairing_exact rr (c.mark_tube H rr hx q) (c.mark_tube H rr hy q),← smul_sub]
  exact (eight.price.smul e.sub_symm).mono (by linarith only)

theorem principal (hx : BlendTube p s s' x) (hy : BlendTube p s s' y)
    (px : Price a x) (py : Price b y) (q) :
    Price (a+b+2*U-1037*p)
      (u^3 • wwip (mark q u x) (mark q u y) -
        (8:K) • ((loadSq : KC) * kip2 x (iterateH u 3 y))) := by
  apply (c.pair_close H rr hx hy px py q).sub_trans
  rw [cubic_weight, ←smul_sub, ←mul_sub, ← kip2_sub_right]
  have d := hy.rad rr
  have e := price_pair (hx.rad rr) ((iterate_rad d 0 3).sub (iterate_rad d u 3)) px
    (iterate_error d py c.Up.le c.uprice 3).sub_symm
  have b : Price 0 loadSq := Price.real _
  exact (eight.price.smul (b.ofK.mul e)).mono (by push_cast; linarith only [c.hp])

end Cell

/-! ## Symbolic response -/

def sharp (p : ℝ) (q u : K) (k : ℝ) (x z : Rad) : Prop :=
  ∀ w : Rad, RadBand p w →
    kip2 w z = 2 * KC.I * ↑(K.real k) * wwip (mark q u w) (mark q u x)

def fault (u : K) (k : ℝ) (x z : Rad) :=
  ((u:KC)^3) • z - (KC.I * ↑(K.real (responseCoeff k))) • iterateH u 3 x

theorem fault_blend (rr : RowPair p s s') {z : Rad}
    (hx : BlendTube p s s' x) (hz : BlendTube p s s' z) (u k) :
    BlendTube p s s' (fault u k x z) :=
  (hz.smul _).sub ((iterate_blend rr hx _ _).smul _)

theorem symbol_size (k : ℝ) :
    K.real (responseCoeff k) = 2 * K.real k * (8 * loadSq) := by
  unfold loadSq responseCoeff
  rw [map_mul,map_mul,map_ofNat,show (8:K) = K.real 8 by rw [map_ofNat], ←map_mul  K.real]
  congr 2
  ring

variable {k : ℝ} {z : Rad}

theorem fault_pair (d : sharp p q u k x z) (hy : RadBand p y) :
    kip2 y (fault u k x z) = (2 * KC.I * ↑(K.real k)) *
      (u^3 • wwip (mark q u y) (mark q u x) -
        (8:K) • ((loadSq : KC) * kip2 y (iterateH u 3 x))) := by
  rw [fault,kip2_sub_right,kip2_smul_right,kip2_smul_right,d y hy,
    symbol_size, KC.smul_def, KC.smul_def]
  push_cast
  ring

theorem fault_scale (hu : u ≠ 0) (k x z) :
    ((u:KC)^3)⁻¹ • fault u k x z =
      z - (K.real (responseCoeff k)) • (KC.I/(u:KC)^3) • iterateH u 3 x := by
  have h : (u:KC) ≠ 0 := by exact_mod_cast hu
  rw [fault,smul_sub,inv_smul_smul₀ (pow_ne_zero _ h), smul_smul,
    ←smul_assoc (K.real _) _ _, KC.smul_def]
  congr 2
  ring

namespace Cell
variable (c : Cell p U u) (H : Horizon) (rr : RowPair p s s')
include c H rr

theorem fault_price (hx : BlendTube p s s' x) (hz : BlendTube p s s' z)
    (d : sharp p q u k x z) (px : Price a x) :
    Price (a+2*U-1041*p) (fault u k x z) := by
  have he := fault_blend rr hx hz u k
  rw [show _ - 1041*p = (a + 2*U - 1037*p) - 4*p by ring]
  apply self_test (he.rad rr)
  intro b pb
  rw [fault_pair d (he.rad rr)]
  exact ((((Price.ofNat 2).mul ExactPrice.I.price).mul (Price.real k).ofK).mul
    (c.principal H rr he hx pb px q)).mono (by linarith only)

theorem response_mark (hx : BlendTube p s s' x) (hz : BlendTube p s s' z)
    (hk : k ≠ 0) (hd : DriveMatch k (mark q u x) (mark q u z)) :
    PacketResponse q u U k (mark q u x) (mark q u z) := by
  apply c.response hk (hz.rad rr) hd
  intro rel a dy
  have d : sharp p q u k x z := rel
  have e := c.fault_price H rr hx hz d (c.speed_price H rr hx dy)
  have y := (c.exactPrice.ofK.pow 3).inv.price.smul e
  have h := ((fault_blend rr hx hz u k).smul (((u:KC)^3)⁻¹)).rad rr
  have b := norm_price (c.front_mark h q).lifts (c.mark_bound h y q)
  have dx := (iterate_blend rr hx u 3).smul (KC.I/(u:KC)^3)
  have L := c.linear rr q
  rw [c.derived_cube (hx.rad rr), ←L.smulK dx,
    ← L.sub hz (dx.smulK _), ←fault_scale c.nonzero]
  exact b.mono (by push_cast; linarith only [c.hp,c.big])

theorem packets (q) : MarkPackets q u p U s s' where
  mark_tube hx := c.mark_tube H rr hx q
  inv_tube hf := (c.inverse_solution H rr hf).1
  inv_mark hx := c.inverse_mark q (hx.rad rr)
  mark_inv hf := (c.inverse_solution H rr hf).2.1
  inv_conj hf := (c.inverse_solution H rr hf).2.2
  mark_lin := c.linear rr q
  inv_lin := c.inverse_linear H rr q
  mark_even := c.even rr q
  mark_price hx _ px := (c.mark_bound (hx.rad rr) px q).mono (by linarith only [c.hp,c.big])
  inv_price hf _ pf := c.inverse_price H rr hf pf
  dt hf := by
    obtain ⟨x,hx,rfl⟩ := c.pull H rr hf
    rw [show wdt = wdt^[1] by rfl,c.derived (hx.rad rr)]
    exact c.mark_tube H rr ((iterate_blend rr hx _ _).smul _) _
  regular := c.regular rr
  pointwise hf _ pf := by
    obtain ⟨x,hx,rfl⟩ := c.pull H rr hf
    exact (c.mark_bound (hx.rad rr) (c.packet_price H rr hx pf) q).mono
      (by linarith only [c.hp,c.big])
  response hk hf hg hd := by
    obtain ⟨x,hx,rfl⟩ := c.pull H rr hf
    obtain ⟨z,hz,rfl⟩ := c.pull H rr hg
    exact c.response_mark H rr hx hz hk hd

end Cell
end

/-!
# Family inversion

ADS qpackwall. Inverse iteration is natural in the wall datum, with
no choices of row, frame, or even sign. Back-projection at positive
frequencies through the front extends by zero on conjugate packets,
so can iterate globally, preserving lifted and holomorphic families.
-/

section

open Matrix Set Filter KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

variable [TubeTheory] [ExpandedTheory] [ArcTheory] [ElemTheory]
variable [GenericTheory] [IntegrationTheory] [KIPTheory] [PolarTheory]
variable [Diamond.ZoomAPI] [TT.KTheory] [WallMotionTheory] [InstallTheory]

/-! ## Intrinsic back-projection -/

abbrev window (p : ℝ) := boxZ (-mon (-p)) (mon (-p))

def unitVector (z : Sp) := (2 * K.sqrt (erg z))⁻¹ • z

def scale (E : K) : KC := (K.sqrt (4*K.pi*E)) * loadAmp * (K.sqrt E ^ 3 : K)

def normalizer := (K.sqrt (2*K.pi))⁻¹

def sample (q u : K) (f : WallFn) (z : Sp) (t : K) : Hel :=
  u^2 • P (unitVector z) (f (clock q u t, dir z))

def probeTime (p : ℝ) (E : K) (g : K → Hel) : Hel :=
  normalizer • ∫ᶻ t, KC.phase (E*t) • g t ∂window p

def project (p : ℝ) (q u : K) (f : WallFn) : Rad :=
  fun z => (scale (erg z))⁻¹ • probeTime p (erg z) (sample q u f z)

section

variable {p b U : ℝ} {q u : K} {s s' : RayRow} {f : WallFn} {z : Sp}

theorem scale_zero : scale 0 = 0 := by simp [scale]

theorem scale_ne {E : K} (h : 0 < E) : scale E ≠ 0 := by
  have a := (K.sqrt_pos.mpr h).ne'
  have g := (K.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num : (0:K) < 4) K.pi_pos) h)).ne'
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast g) amp_ne) (by exact_mod_cast pow_ne_zero 3 a)

theorem witness (R : KS3) (hz : z ≠ 0) :
    ∃ φ v θ, z = phase θ (polarPt R (erg z,φ,v)) ∧ dir z = lon R φ v ∧
      unitVector z = phase θ (polarUnit R φ v) := by
  have h := polarWitness_spec R hz
  generalize polarWitness R z = w at h
  obtain ⟨⟨E,φ,v⟩,θ⟩ := w
  obtain ⟨(he : 0 < E),_,(hz : z = phase θ (polarPt R (E,φ,v)))⟩ := h
  have e : erg z = E := by rw [hz,erg_phase,erg_polarPt]; exact max_eq_left he.le
  refine ⟨φ,v,θ,by rw [e]; exact hz,by rw [hz, dir_phase, dir_polarPt _ he],?_⟩
  rw [unitVector,e,hz,polarPt,phase_eq_spC, spC_smul,
    inv_smul_smul₀ (mul_ne_zero two_ne_zero (K.sqrt_pos.mpr he).ne')]
  rfl

theorem window_price (t : K) (ht : t ∈ (window p).set) : Price (-p) t := by
  have m := mon_pos (-p)
  rw [window,boxZ_set_k, uIcc_of_le (neg_le_self m.le)] at ht
  exact (Price.mon _).of_abs_le (by rw [abs_of_pos m]; exact abs_le.mpr ht)

theorem Cell.restrict_band (c : Cell p U u) (hb : 0 < b) (bp : b ≤ p) : Cell b U u :=
  ⟨c.toNarrow.mono (by gcongr), hb⟩

theorem probe_apply (p E g i) :
    probeTime p E g i = (normalizer : KC) * ∫ᶻ t, KC.phase (E*t) * g t i ∂window p := by
  rw [probeTime,Pi.smul_apply,KC.smul_def,integralZ_apply]; rfl

theorem probe_phase (c : Cell p U u) (q f z) (R : KS3) (E φ v θ : K)
    (h : dir z = lon R φ v) (e : unitVector z = phase θ (polarUnit R φ v)) (i) :
    probeTime p E (sample q u f z) i =
      KC.phase (winding i * θ) * probeTime p E (fun t => photo R q u f (t,φ,v)) i := by
  rw [probe_apply,probe_apply,mul_left_comm (KC.phase _), ← integralZ_const_mul_c _ (KC.phase _)]
  congr 1
  refine integralZ_congr fun t ht => ?_
  rw [sample,e,h,photo_apply,c.weight_eq ((window_price t ht).mono (by linarith only [c.hp])),
    Pi.smul_apply,P_phase, Pi.smul_apply, mul_smul_comm, mul_left_comm]
  simp only [mul_smul_comm]

theorem probe_bar (p q u f z E i) :
    probeTime p E (sample q u (wconj f) z) i =
      conj (probeTime p (-E) (sample q u f z) i.rev) := by
  simp only [probe_apply,map_mul,KC.conj_ofK,conj_integralZ,KC.conj_phase,neg_mul,neg_neg,
    sample,wconj,Pi.smul_apply,P_conj, KC.smul_def]

theorem probe_photo (c : Cell b U u) (rr : RowPair b s s')
    (hf : MarkTube q u b s s' f) (hp : 0 < p) (E φ v) :
    probeTime p E (fun t => photo s.r q u f (t,φ,v)) =
      polar s.r (load (backProject s.r q u f)) (E,φ,v) := by
  have bx := ((blend_load rr (c.back_tube rr hf)).rad rr).nice
  have bf := c.photo_screen rr hf
  have l : Lifts (fun t => KC.phase (E*t) • photo s.r q u f (t,φ,v)) :=
    ((LiftsOn.const E).mul .id).phase.smul ((LiftsOn.id.pair (.const (φ,v))).post bf.lifts)
  have h : radiation s.r (load (backProject s.r q u f)) = photo s.r q u f := c.back_lead rr hf
  rw [polar_eq_fourier _ bx,h, cut_time l (fun t n => bf.time rr (fun e =>
    n (by rw [e, smul_zero]))) hp]
  rfl

theorem probe_eval (c : Cell p U u) (d : Cell b U u) (rr : RowPair b s s')
    (hf : MarkTube q u b s s' f) (hz : z ≠ 0) (i) :
    probeTime p (erg z) (sample q u f z) i = scale (erg z) * backProject s.r q u f z i := by
  obtain ⟨φ,v,θ,ez,h,e⟩ := witness s.r hz
  rw [probe_phase c q _ _ _ _ φ v θ h e, probe_photo d rr hf c.hp,
    polar, Pi.smul_apply, KC.smul_def, mul_left_comm]
  have b := (blend_load rr (d.back_tube rr hf)).rad rr
  rw [← b.helic,←ez,load_apply, Pi.smul_apply, Pi.smul_apply,KC.smul_def,smul_eq_mul,scale,
    ←mul_assoc, ←mul_assoc]

theorem probe_negative (c : Cell p U u) (d : Cell b U u) (rr : RowPair b s s')
    (hf : MarkTube q u b s s' f) (hz : z ≠ 0) (i) :
    probeTime p (erg z) (sample q u (wconj f) z) i = 0 := by
  obtain ⟨φ,v,θ,_,h,e⟩ := witness s.r hz
  have n : 4*K.pi * -erg z < 0 := mul_neg_of_pos_of_neg (mul_pos (by norm_num) K.pi_pos)
    (neg_lt_zero.mpr (erg_pos.mpr hz))
  have sq := le_antisymm (not_lt.mp (K.sqrt_pos.not.mpr (not_lt.mpr n.le))) (K.sqrt_nonneg _)
  rw [probe_bar, probe_phase c q _ _ _ _ φ v θ h e,probe_photo d rr hf c.hp, polar]
  simp only [sq,zero_smul,Pi.zero_apply,mul_zero,map_zero]

theorem project_origin (p q u f) : project p q u f 0 = 0 := by
  rw [project,show erg 0 = 0 by simp [erg],scale_zero,_root_.inv_zero,zero_smul]

theorem project_zero (p q u) : project p q u 0 = 0 := by
  funext z
  simp only [project,probeTime,sample,Pi.zero_apply,map_zero,smul_zero,integralZ_zero]

theorem project_back (c : Cell p U u) (d : Cell b U u) (rr : RowPair b s s')
    (hf : MarkTube q u b s s' f) :
    project p q u f = backProject s.r q u f := by
  funext z
  by_cases hz : z = 0
  · rw [hz,project_origin]
    exact (by_contra fun h => ((d.back_tube rr hf).rad rr).annular 0 h |>.ne_zero rfl).symm
  funext i
  rw [project,Pi.smul_apply,probe_eval c d rr hf hz,smul_eq_mul,
    inv_mul_cancel_left₀ (scale_ne (erg_pos.mpr hz))]

theorem project_bar (c : Cell p U u) (d : Cell b U u) (rr : RowPair b s s')
    (hf : MarkTube q u b s s' f) : project p q u (wconj f) = 0 := by
  funext z
  by_cases hz : z = 0
  · rw [hz,project_origin]; rfl
  funext i
  rw [project,Pi.smul_apply,probe_negative c d rr hf hz,smul_zero]
  rfl

end

/-! ## Intrinsic inverse iteration, for either sign -/

def scanOnce (p : ℝ) (q u : K) (f : WallFn) (x : Rad) :=
  project p q u f + (x - project p q u (mark q u x))

def scan (p : ℝ) (q u : K) (f : WallFn) (n : ℕ) := (scanOnce p q u f)^[n] 0

theorem scan_zero (p q u f) : scan p q u f 0 = 0 := rfl

theorem scan_succ (p q u f n) :
    scan p q u f (n+1) = scanOnce p q u f (scan p q u f n) :=
  Function.iterate_succ_apply' ..

def barMap : Ten →ₗ[K] Ten where
  toFun A := A.map conj
  map_add' A B := by ext i j : 1; exact map_add conj (A i j) (B i j)
  map_smul' r A := by
    ext i j : 1
    simp only [map_apply,Matrix.smul_apply,KC.smul_def,map_mul,KC.conj_ofK,RingHom.id_apply]

structure ScanOK (p U : ℝ) (q u : K) (f : WallFn) : Prop where
  regular : RegularZ (U+2*p) f univ
  base : RadBand p (project p q u f)
  stage (n) : RadBand p (scan p q u f n)
  allowed (n) : EitherMark p q u (mark q u (scan p q u f n))
  inv : RadBand p (markInv q u f)
  price {a} : Price a f → Price a (markInv q u f)
  error {a} (pn : Price a (markInv q u f)) (n : ℕ) :
    Price (a+n*p) (scan p q u f n - markInv q u f)

variable {p U : ℝ}

section
variable {q u : K} {f : WallFn}

theorem ScanOK.silent
    (hf : RegularZ (U+2*p) f univ) (hp : project p q u f = 0)
    (hi : markInv q u f = 0) : ScanOK p U q u f := by
  have e (n) : scan p q u f n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [scan_succ,ih,scanOnce,hp,mark_0,project_zero,sub_zero,add_zero]
  constructor
  · exact hf
  · rw [hp]; exact .zero
  · intro n; rw [e]; exact .zero
  · intro n; rw [e]; exact .inl (mark_0 ..)
  · rw [hi]; exact .zero
  · intro a h; rw [hi]; exact .zero
  · intro a pn n; rw [hi,e,sub_zero]; exact .zero

theorem Cell.scan_active (c : Cell p U u) (H : Horizon)
    {b s s'} (hb : 0 < b) (bp : b ≤ p) (rr : RowPair b s s')
    (hf : MarkTube q u b s s' f) : ScanOK p U q u f := by
  have d := c.restrict_band hb bp
  have ep := project_back c d rr hf
  have e (n) (hn : BlendTube b s s' (scan p q u f n)) :
      scan p q u f (n+1) = refineOnce s.r q u f (scan p q u f n) := by
    rw [scan_succ,scanOnce,ep,project_back c d rr (d.mark_tube H rr hn q)]
    rfl
  have mem (n) : BlendTube b s s' (scan p q u f n) := by
    induction n with
    | zero => exact BlendTube.zero
    | succ n ih => rw [e _ ih]; exact (d.basin H rr hf).mapsTo ih
  have i := (d.inverse_solution H rr hf).1
  refine ⟨(d.regular rr hf).weaken (by gcongr),?_, fun n => ((mem n).rad rr).mono bp, ?_,
    (i.rad rr).mono bp, fun pf => (d.inverse_price H rr hf pf).mono (by linarith only [c.Up]), ?_⟩
  · rw [ep]; exact ((d.back_tube rr hf).rad rr).mono bp
  · exact fun n => .inr ⟨_,_,_,hb,bp,rr,.inl (d.mark_tube H rr (mem n) q)⟩
  · intro a pn n
    induction n with
    | zero => simpa [scan_zero] using pn.neg
    | succ n ih =>
      rw [e _ (mem n), ←d.inverse_fixed H rr hf]
      exact ((d.refine_lip H rr q f).price (mem n) i ih).mono
        (by push_cast; linarith only [c.hp,c.big])

theorem Cell.scan_ok (c : Cell p U u) (H : Horizon)
    (hf : EitherMark p q u f) : ScanOK p U q u f := by
  rcases hf with rfl | ⟨b,s,s',hb,bp,rr,hh⟩
  · exact ScanOK.silent (RegularZ.const _) (project_zero ..) (c.inverse_zero _)
  rcases hh with hf | hf
  · exact c.scan_active H hb bp rr hf
  have d := c.restrict_band hb bp
  rw [← bar_bar f]
  exact ScanOK.silent (((d.regular rr hf).weaken (by gcongr)).linear barMap)
    (project_bar c d rr hf) (d.inverse_solution H rr hf).2.2

theorem ScanOK.limit (hp : 0 < p) (hf : ScanOK p U q u f) :
    LimZ atTop (scan p q u f) (markInv q u f) := by
  obtain ⟨a,pa⟩ := hf.inv.band.exists_price
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually
    (eventually_ge_atTop (b-a))] with n hn
  exact (hf.error pa n).mono (sub_le_iff_le_add'.mp hn)
end

/-! ## Lifted families -/

theorem lifts_unit : LiftsOn unitVector {z | z ≠ 0} :=
  (((LiftsOn.const 2).mul (lifts_erg.sqrt.mono (subset_univ _))).inv
    (fun _ h => mul_ne_zero two_ne_zero (K.sqrt_pos.mpr (erg_pos.mpr h)).ne')).smul .id

theorem lifts_scale : Lifts scale :=
  ((((LiftsOn.const (4*K.pi)).mul .id).sqrt.ofK).mul (.const _)).mul ((LiftsOn.id.sqrt.pow 3).ofK)

section
variable {X R : Type} [Reps X R] {S : Set X}

theorem lifts_sample {q u : X → K} {f : X → WallFn} {z : X → Sp} {t : X → K}
    (lq : LiftsOn q S) (lu : LiftsOn u S) (lf : LiftPacket f S)
    (lz : LiftsOn z S) (nz : ∀ x ∈ S, z x ≠ 0) (lt : LiftsOn t S) :
    LiftsOn (fun x => sample (q x) (u x) (f x) (z x) (t x)) S :=
  (lu.pow 2).smul (lifts_P (lifts_unit.comp lz (fun _ => nz _))
    (lf.comp (LiftsOn.id.pair (((lq.add (.const _)).add (lu.mul lt)).pair
      (liftsOn_dir.comp lz (fun _ => nz _)))) (fun _ h => h)))

variable (H : Horizon) {p V : ℝ} {q u : X → K} {f : X → WallFn}
  (cs : ∀ x ∈ S, ∃ U ≤ V, Cell p U (u x)) (lq : LiftsOn q S) (lu : LiftsOn u S)
  (hf : ∀ x ∈ S, EitherMark p (q x) (u x) (f x)) (lf : LiftPacket f S)

include H cs lq lu hf lf

theorem lifts_project : LiftPacket (fun x => project p (q x) (u x) (f x)) S := by
  refine LiftsOn.glue₂ (.high LiftsOn.id.snd p) (.ne LiftsOn.id.snd (.const 0)) ?_ ?_ ?_
  · intro x _
    by_cases h : x.2 = 0
    · exact .inl (h ▸ High.zero)
    · exact .inr h
  · refine (LiftsOn.const 0).congr ?_
    rintro ⟨x,z⟩ ⟨hx,h⟩
    obtain ⟨_,_,c⟩ := cs x hx
    exact (by_contra fun ne => (c.scan_ok H (hf x hx)).base.annular z ne h).symm
  · refine (((LiftsOn.id.snd.post lifts_erg).post lifts_scale).inv
      (fun x hx => scale_ne (erg_pos.mpr hx.2))).smul ?_
    refine (LiftsOn.const normalizer).smul (LiftsOn.integralZ_finite ?_)
    refine (((LiftsOn.id.fst.snd.post lifts_erg).mul LiftsOn.id.snd).phase).smul
      (lifts_sample (lq.comp LiftsOn.id.fst.fst (fun _ h => h.1.1))
        (lu.comp LiftsOn.id.fst.fst (fun _ h => h.1.1))
        (lf.comp (LiftsOn.id.fst.fst.fst.pair LiftsOn.id.snd) (fun _ h => h.1.1))
        LiftsOn.id.fst.snd (fun _ h => h.1.2) LiftsOn.id.snd)

omit H cs lq lu hf lf in
private theorem lifts_update {a b d : X → Rad} (ha : LiftPacket a S) (hb : LiftPacket b S)
    (hd : LiftPacket d S) :
    LiftPacket (fun x => a x + (b x - d x)) S :=
  ha.add (hb.sub hd)

theorem lifts_scan (n) : LiftPacket (fun x => scan p (q x) (u x) (f x) n) S := by
  induction n with
  | zero => exact LiftsOn.const _
  | succ n ih =>
    have hu (x) (hx : x ∈ S) : 0 < u x ∧ Price (-V) (u x) ∧ Price (-V) (u x)⁻¹ := by
      obtain ⟨U,h,c⟩ := cs x hx
      exact ⟨c.pos, c.uprice.mono (by linarith only [c.Up,h]), c.exactPrice.inv.price.mono (neg_le_neg h)⟩
    have ok x hx := ((cs x hx).choose_spec.2.scan_ok H (hf x hx))
    have m := mark_lifts hu (fun x hx => (ok x hx).stage n) lq lu ih
    simp only [scan_succ,scanOnce]
    exact lifts_update (lifts_project H cs lq lu hf lf) ih
      (lifts_project H cs lq lu (fun x hx => (ok x hx).allowed n) m)

theorem lifts_inverse (hp : 0 < p) {a : ℝ} (pf : ∀ x ∈ S, Price a (f x)) :
    LiftPacket (fun x => markInv (q x) (u x) (f x)) S := by
  apply LiftsOn.limit
  intro b
  obtain ⟨n,hn⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually
    (eventually_ge_atTop (b-a))).exists
  refine ⟨_,lifts_scan H cs lq lu hf lf n, ?_⟩
  rintro ⟨x,z⟩ hx
  obtain ⟨_,_,c⟩ := cs x hx
  have k := c.scan_ok H (hf x hx)
  exact ((k.error (k.price (pf x hx)) n).mono (sub_le_iff_le_add'.mp hn)).apply z
end

/-! ## Holomorphic families -/

def moving (f : K → WallFn) (q : K → K) : Prop :=
  Arc (fun t (y : KCyl) => f t (y.1 + q t, y.2))

section
variable (H : Horizon) {q u : K → K} {f : K → WallFn}
  (hp : 0 < p) (cs : ∀ t ∈ delta, Cell p U (u t))
  (hm : ∀ t ∈ delta, High (5*p) (u t / u 0 - 1))
  (au : Arc u)
  (hf : ∀ t ∈ delta, EitherMark p (q t) (u t) (f t))
  (af : moving f q)

include hp cs hm

theorem play_disc {r : K} (hr : r ∈ (window p).set) (q : K) {t} (ht : t ∈ delta) :
    clock q (u t) r ∈ disc (U+2*p) (clock q (u 0) r) := by
  have c := cs 0 zero_mem_delta
  rw [mem_disc,clock,clock,add_sub_add_left_eq_sub,← sub_mul,
    show u t - u 0 = (u t / u 0 - 1) * u 0 by rw [sub_mul,div_mul_cancel₀ _ c.nonzero,one_mul]]
  exact (((hm t ht).mul_price c.uprice).mul_price (window_price r hr)).mono (by linarith only [hp])

include H au hf af

theorem arc_sample (z : Sp) {r} (hr : r ∈ (window p).set) :
    Arc (fun t => sample (q t) (u t) (f t) z r) := by
  refine (au.pow 2).smul (arc_P (.const _) ?_)
  refine arc_diag (fun t v => f t (clock (q t) (u v) r, dir z)) ?_ ?_
  · intro t ht
    have g := slice_hol ((cs t ht).scan_ok H (hf t ht)).regular (dir z) (clock (q t) (u 0) r)
    exact g ((Arc.const _).add (au.mul (.const r))) (fun _ hv => play_disc hp cs hm hr _ hv)
  intro v _
  refine (Arc.apply af (K.pi/2 + u v * r, dir z)).congr ?_
  intro t _
  simp only [clock,base]
  rw [add_comm _ (q t), ← add_assoc]

theorem arc_project : Arc (fun t => project p (q t) (u t) (f t)) := by
  intro z
  refine (Arc.const _).smul' ((Arc.const _).smul ?_)
  apply arc_integralZ
  · exact fun r hr => (Arc.const _).smul' (arc_sample H hp cs hm au hf af z hr)
  intro t ht
  have l := ((cs t ht).scan_ok H (hf t ht)).regular.liftsOn
  exact (((LiftsOn.const _).mul .id).phase.smul
    ((LiftsOn.const _).smul (lifts_P (.const _)
      ((((LiftsOn.const _).add ((LiftsOn.const _).mul .id)).pair (.const _)).post l)))).integrableZ

theorem arc_scan (n) : Arc (fun t => scan p (q t) (u t) (f t) n) := by
  induction n with
  | zero => intro z; exact Arc.const _
  | succ n ih =>
    have ok t ht := (cs t ht).scan_ok H (hf t ht)
    have hu t ht : 0 < u t ∧ High (2*p) (u t / u 0 - 1) :=
      ⟨(cs t ht).pos, (hm t ht).mono (by linarith only [hp])⟩
    have m := mark_arc (q := q) hp hu (fun t ht => (ok t ht).stage n) au ih
    have b := arc_project H hp cs hm au (fun t ht => (ok t ht).allowed n) m
    simp only [scan_succ,scanOnce]
    intro z
    exact (arc_project H hp cs hm au hf af z).add ((ih z).sub (b z))

theorem arc_inverse : Arc (fun t => markInv (q t) (u t) (f t)) := by
  intro z
  exact arc_of_limZ (Eventually.of_forall fun n => arc_scan H hp cs hm au hf af n z)
    (fun t ht => (((cs t ht).scan_ok H (hf t ht)).limit hp).apply z)
end

end

open ZoomCalc

variable [TubeTheory] [ExpandedTheory] [ArcTheory] [ElemTheory]
variable [GenericTheory] [IntegrationTheory] [KIPTheory] [PolarTheory]
variable [Diamond.ZoomAPI] [TT.KTheory] [WallMotionTheory] [InstallTheory]
variable [Diamond.KernelAPI] [PhaseTheory] [RotateTheory] [SpinTheory]
variable [KAnnulus] [KAreaPolar] [KAreaSym] [KAreaRender]

theorem horizon [Zoom] : Horizon := horizon_of_axis Pole.axis

theorem wallTheory : WallTheory where
  mark_packets q _ hp hu rr := Cell.packets ⟨hu,hp⟩ horizon rr q
  wwnorm_price hf := norm_price hf.liftsOn
  wwnorm_smul b _ _ := norm_smul b _
  lifts_mark := mark_lifts
  arc_mark := mark_arc
  mark_zero := mark_0
  markInv_zero q _ _ _ hp hu := Cell.inverse_zero ⟨hu,hp⟩ q
  markAdj_zero q _ _ _ hp hu := Cell.adj_zero ⟨hu,hp⟩ q
  lifts_markInv hp hu hf bf lq lu lf := lifts_inverse horizon
    (fun t ht => (hu t ht).imp (fun _ g => ⟨g.1,g.2,hp⟩)) lq lu hf lf hp bf
  arc_markInv hp hu hm hf au af := arc_inverse horizon hp (fun t ht => ⟨hu t ht,hp⟩) hm au hf af

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Wall.wallTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Wall
