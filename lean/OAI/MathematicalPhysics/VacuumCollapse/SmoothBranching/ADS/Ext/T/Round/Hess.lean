module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Ingot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverBelt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BridgeLayout

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.ChartProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Frame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Naked metric: additional geometric checks near the gliders

On the glider scale and away from rings, the metric has controlled
second derivatives. The estimate must be sharp, not just a price.
So we subtract explicit logs, for which we compute that derivative;
on the remainder we can then use the usual (slightly lossy) Cauchy
estimate.

We allow for a further correction of order $h²$ varying slowly on
this scale. This will absorb the effect of changing screw frames.

We also show how to certify zero twist: one can connect to the
axis in vacuum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open ZoomCalc Ell
open scoped Matrix

variable [Request] [Design] [Block] [Ridge]

@[expose] public section
namespace Fine

/-- A point in the glider region. -/
structure Station (P : KV 4) : Prop where
  position : Price DVal (bot2 P)
  offset (j) : ∃ w, Shadows (DZ⁻¹ • (bot2 P - loc j)) w ∧ w ≠ 0

/-- Further corrections allowed. -/
structure Change (g g' : KFieldM) (X : KV 4) : Prop where
  hol : Hol g' (disc DVal X)
  price : Price (2*hVal) (g' X - g X)
  variation {Y} : Y ∈ disc DVal X →
    Price (2*hVal + εVal) (g' Y - g Y - (g' X - g X))

variable {P Q : KV 4}

lemma Station.domain (s : Station P) : P ∈ Atlas.domain :=
  (s.position.high (by price [])).shadows

lemma Station.low (s : Station P) (j) : Low DVal (bot2 P - loc j) := by
  obtain ⟨w, hw, w0⟩ := s.offset j
  intro h
  exact (hw.low w0) (by zprice [h])

variable [Atlas.Geometry]

lemma Station.belt (s : Station P) : Atlas.chart P ∈ kBelt :=
  tube_belt (Atlas.Geometry.chart_maps s.domain)

lemma Station.safe [AxK.Theory] (s : Station P) : Safe DVal (Atlas.chart P) :=
  (safe_chart (by price []) s.domain).mpr s.low

end Fine
end

namespace Fine

/-! ## Point-log Hessian -/

section
omit [Ridge]

def field (w : KV 2) (z : KV 4) :=
  (w 0 + z 2)^2 + (w 1 + z 3)^2

variable {w : KV 2} {a : V 2} {z : KV 4}

lemma sh_field (h : Shadows w a) (hz : z ∈ disc 0 0) :
    Shadows (field w z) (a ⬝ᵥ a) := by
  rw [dotProduct, Fin.sum_univ_two, ← sq, ← sq]
  have t := Shadows.zero.on_disc hz
  simpa using! ((((h.apply 0).add (t.apply 2)).pow 2).add
    (((h.apply 1).add (t.apply 3)).pow 2))

def response (w z) := -(field w z).log

lemma hol_response [ElemTheory] (h : Shadows w a) (ha : a ≠ 0) :
    Hol (response w) (disc 0 0) := by
  intro f af d
  have arc : Arc (fun t => field w (f t)) :=
    (((Arc.const _).add (af.apply 2)).pow 2).add
      (((Arc.const _).add (af.apply 3)).pow 2)
  have s := sh_field h (d zero_mem_delta)
  exact (arc.log (s.low (dotProduct_self_eq_zero.not.mpr ha))
    fun _ t => (sh_field h (d t)).price.sub s.price).neg

def charge (w : KV 2) (v z : KV 4) :=
  2*(w 0 + z 2)*v 2 + 2*(w 1 + z 3)*v 3

lemma dif_field (v) : HasDifZ (field w) z v (charge w v z) := by
  have s : HasDifZ (fun x => x) z v v := .id
  simpa [charge] using!
    ((((HasDifZ.const (w 0)).add (s.apply 2)).pow 2).add
      (((HasDifZ.const (w 1)).add (s.apply 3)).pow 2))

lemma dif_charge (u v) :
    HasDifZ (charge w v) z u (2*u 2*v 2+2*u 3*v 3) := by
  have s : HasDifZ (fun x => x) z u u := .id
  have two : HasDifZ (fun _ => (2 : K)) z u 0 := .const _
  simpa using!
    (((two.mul ((HasDifZ.const (w 0)).add (s.apply 2))).mul (.const (v 2))).add
      ((two.mul ((HasDifZ.const (w 1)).add (s.apply 3))).mul (.const (v 3))))

lemma second_response [ElemTheory] (h : Shadows w a) (ha : a ≠ 0)
    {v : Fin 2 → KV 4} (hv : Limited v) :
    Limited (iterZ 2 (response w) 0 v) := by
  have f := sh_field h mem_disc_self
  have nz := dotProduct_self_eq_zero.not.mpr ha
  have d := ((dif_charge (w := w) (z := 0) (v 0) (v 1)).div (dif_field _) (f.ne_zero nz)).neg
  rw [iterZ_succ, (d.congr _).difZ, div_eq_mul_inv]
  · have two : Limited (2 : K) := (Shadows.ofNat 2).limited
    have e (i j) := limited_pi_iff.mp (limited_pi_iff.mp hv i) j
    have c (i) : Limited (charge w (v i) 0) := by
      simpa [charge] using (((two.mul (h.apply 0).limited).mul (e i 2)).add
        ((two.mul (h.apply 1).limited).mul (e i 3)))
    exact ((((((two.mul (e 0 2)).mul (e 1 2)).add
      ((two.mul (e 0 3)).mul (e 1 3))).mul f.limited).sub
        ((c 1).mul (c 0))).mul ((f.pow 2).inv (pow_ne_zero _ nz)).limited).neg
  · filter_upwards [disc_mem_nhdsZ 0] with z hz
    rw [iterZ_one]
    exact ((dif_field (v 1)).log ((sh_field h hz).ne_zero nz)).neg.difZ.symm

end

/-! ## Inner model -/

def offset (P : KV 4) (j) := DZ⁻¹ • (bot2 P - loc j)

/-- Log sum in scaled coordinates. -/
def reply (P : KV 4) (M : Center → Hand → K) (z : KV 4) :=
  ∑ j, response (offset P j) z • Soft.duo (M j)

variable {P z : KV 4} {M : Center → Hand → K}

lemma hol_reply [ElemTheory] (s : Station P) : Hol (reply P M) (disc 0 0) :=
  Hol.sum (fun j _ => let ⟨_, h, n⟩ := s.offset j; (hol_response h n).smul (.const _))

omit [Ridge] in
lemma duo_limited {m : Hand → K} (h : Limited m) : Limited (Soft.duo m) := by
  rw [Soft.duo_diag, limited_matrix_iff]
  intro i j
  by_cases e : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]
    fin_cases i
    · exact limited_pi_iff.mp h 0
    · exact limited_pi_iff.mp h 1
    · exact Limited.zero
    · exact Limited.zero
  · rw [Matrix.diagonal_apply_ne _ e]
    exact Limited.zero

lemma second_reply [ElemTheory] [ArcTheory] (s : Station P) (m : Limited M)
    {v : Fin 2 → KV 4} (hv : Limited v) : Limited (iterZ 2 (reply P M) 0 v) := by
  have r (j) : HolAt (response (offset P j)) 0 :=
    let ⟨_, h, n⟩ := s.offset j; ⟨_, hol_response h n⟩
  unfold reply
  rw [HolAt.iterZ_sum _]
  · refine Finset.sum_induction _ Limited (fun _ _ => Limited.add) .zero (fun j _ => ?_)
    let A := LinearMap.toSpanSingleton K (KMat 4 4) (Soft.duo (M j))
    obtain ⟨_, h, n⟩ := s.offset j
    change Limited (iterZ 2 (fun z => A (response (offset P j) z)) 0 v)
    rw [(r j).iterZ_linear]
    exact (second_response h n hv).smul (duo_limited (limited_pi_iff.mp m j))
  · exact fun j _ => (r j).smul (.const _)

def drift (M : Center → Hand → K) := ∑ j, (-(DZ ^ 2).log) • Soft.duo (M j)

lemma log_model (s : Station P) (hz : z ∈ disc 0 0) :
    Soft.logModel M (bot2 (P + DZ • z)) = drift M + reply P M z := by
  rw [Soft.logModel, drift, reply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have d := (mon_pos DVal).ne'
  have e : bot2 (P + DZ • z) - loc j = DZ • (offset P j + bot2 z) := by
    rw [offset, smul_add, smul_inv_smul₀ d, sub_add_eq_add_sub,
      show bot2 (P + DZ • z) = bot2 P + DZ • bot2 z from ext2 rfl rfl]
  have t : (offset P j + bot2 z) ⬝ᵥ (offset P j + bot2 z) = field (offset P j) z := by
    rw [dotProduct, Fin.sum_univ_two, ← sq, ← sq]; rfl
  obtain ⟨_, h, n⟩ := s.offset j
  have u : field (offset P j) z ≠ 0 := (sh_field h hz).ne_zero (dotProduct_self_eq_zero.not.mpr n)
  rw [Soft.pointLog, e, smul_dotProduct, dotProduct_smul, t, smul_smul, smul_eq_mul, ← sq,
    K.log_mul (pow_ne_zero _ d) u, neg_add, add_smul, response]

/-! ## Chart and flat evaluations -/

open Atlas (chart chartJac)
open Atlas.Geometry

/-- Affine chart at P; units D. -/
def plane (P z : KV 4) := chart P + chartJac P *ᵥ DZ • z

omit [Ridge] in
lemma layer (P : KV 4) (hz : z ∈ disc 0 0) : P + DZ • z ∈ disc DVal P := by
  rw [mem_disc, sub_zero] at hz
  rw [mem_disc, add_sub_cancel_left]
  zprice [hz]

variable [Atlas.Geometry]

lemma plane_disc (s : Station P) (hz : z ∈ disc 0 0) :
    plane P z ∈ disc DVal (chart P) := by
  rw [mem_disc, sub_zero] at hz
  rw [plane, mem_disc, add_sub_cancel_left]
  zprice [hz, (chartJac_limited s.domain).price]

variable [ArcTheory]

omit [Atlas.Geometry] [ArcTheory] [Ridge] in
lemma hol_plane (P : KV 4) : Hol (plane P) (disc 0 0) :=
  (Hol.const _).add (((Hol.const DZ).smul Hol.id).linear (chartJac P).mulVecLin)

lemma plane_comparison (s : Station P) (hz : z ∈ disc 0 0) :
    Price (2*DVal) (plane P z - chart (P + DZ • z)) := by
  have l := layer P hz
  have t := ((chart_hol s.domain).sub (Hol.const (chart P))).price_sub_difZ_disc
    (fun _ h => (mem_disc.mp ((chart_disc le_rfl s.domain).mapsTo h)).price)
    (disc_anti (by price []) l) (mem_disc.mp l).price
  rw [((chart_hasDifZ s.domain _).sub (.const _)).difZ] at t
  apply Price.sub_symm
  simpa only [sub_self, sub_zero, sub_sub, add_sub_cancel_left, zero_add, plane] using t

variable [AxK.Theory] [KerrK.Theory] {θ : KV 2} {g g' : KFieldM}
variable {C : KMat 4 4}

omit [ArcTheory] [AxK.Theory] [KerrK.Theory] in
lemma disc_belt (s : Station P) {Y} (hy : Y ∈ disc 0 (chart P)) : Y ∈ kBelt :=
  tube_belt (tube_open (chart_maps s.domain) hy)

lemma flat_model (s : Station P) (a : Ink θ g M C) (hz : z ∈ disc 0 0) :
    Price εVal (drag (chartJac P) (stain g (plane P z)) -
      (C + drift M + reply P M z)) := by
  let Q := P + DZ • z
  have l : Q ∈ disc DVal P := layer P hz
  have d : 0 ≤ DVal := by price []
  have e : εVal ≤ DVal := by price []
  have q := domain_open s.domain (disc_anti d l)
  have m := (chart_disc d s.domain).mapsTo l
  have b := tube_belt (chart_maps q)
  have seen := (safe_chart d q).mp (s.safe.on_disc m)
  have u := (chartJac_limited s.domain).price
  rw [add_assoc, ← log_model s hz]
  have hol : Hol (stain g) (disc DVal (chart P)) :=
    (Hol.const _).smul ((a.far s.belt d (by price []) s.safe).sub
      ((hol_ref s.belt).mono (disc_anti d)))
  have t := hol.price_sub_disc
    (fun _ hy => a.toIngot.stain_price (disc_belt s (disc_anti d hy)))
    (plane_disc s hz) m (plane_comparison s hz)
  refine Price.sub_trans (b := drag (chartJac P) (stain g (chart Q))) ?_ ?_
  · rw [← map_sub]; exact drag_price u (t.mono (by price []))
  have v := (chartJac_hol s.domain).price_sub_disc
    (fun _ h => (chartJac_limited (domain_open s.domain h)).price)
    mem_disc_self (disc_anti d l) (mem_disc.mp l).price.sub_symm
  refine (drag_price_sub u (chartJac_limited q).price (a.toIngot.stain_price b)
    (v.mono (show εVal ≤ _ by price []))).sub_trans (a.chart_price ?_ seen)
  have n : Price DVal (bot2 Q - bot2 P) := by
    rw [price_pi_iff, Fin.forall_fin_two]
    exact ⟨(mem_disc.mp l).price.apply 2, (mem_disc.mp l).price.apply 3⟩
  simpa using (n.add s.position).mono e

lemma prepared (s : Station P) (a : Ink θ g M C) (h : Change g g' (chart P)) :
    ∃ B, ∀ z ∈ disc 0 0, Price εVal
      (stain g' (plane P z) - (B + drag (chartJac P)⁻¹ (reply P M z))) := by
  let S := stain g' (chart P) - stain g (chart P)
  refine ⟨S + drag (chartJac P)⁻¹ (C + drift M), fun z hz => ?_⟩
  rw [add_assoc, ← map_add, ← sub_sub]
  refine Price.sub_trans ?_ (drag_recover (chartJac_limited s.domain).price
    (chartJac_det_exact s.domain).low (flat_model s a hz))
  unfold S stain
  rw [sub_right_comm, ← smul_sub, ← smul_sub, ← smul_sub,
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  zprice [h.variation (plane_disc s hz)]

/-! ## Limited matrix calculations -/

section
omit [ArcTheory] [KerrK.Theory]

section
omit [AxK.Theory] [Atlas.Geometry] [Ridge]

lemma drag_limited {J A : KMat 4 4} (hj : Limited J) (ha : Limited A) :
    Limited (drag J A) := by
  have t : Limited Jᵀ :=
    limited_matrix_iff.mpr fun i j => limited_matrix_iff.mp hj j i
  exact (t.mul ha).mul hj

lemma send {J : KMat 4 4} {v} (hj : Limited J) (hv : Limited v) : Limited (J *ᵥ v) :=
  limited_pi_iff.mpr fun i => Finset.sum_induction (s := Finset.univ)
    (fun j => J i j * v j) Limited (fun _ _ => Limited.add)
    .zero (fun _ _ => (limited_matrix_iff.mp hj i _).mul (limited_pi_iff.mp hv _))

lemma lim_adj {J : KMat 4 4} (hj : Limited J) : Limited J.adjugate := by
  let S : Subring K :=
    { carrier := {x | Limited x}
      add_mem' := Limited.add
      neg_mem' := Limited.neg
      zero_mem' := Limited.zero
      mul_mem' := Limited.mul
      one_mem' := Limited.one }
  let T : Matrix (Fin 4) (Fin 4) S :=
    Matrix.of fun i j => ⟨J i j, limited_matrix_iff.mp hj i j⟩
  rw [show J = S.subtype.mapMatrix T from rfl, ← RingHom.map_adjugate]
  exact limited_matrix_iff.mpr fun i j => (T.adjugate i j).property

end

lemma Station.inverse (s : Station P) : Limited (chartJac P)⁻¹ := by
  obtain ⟨_, h, n⟩ := Atlas.chartJac_det_shadow s.domain
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.inv n).limited.smul (lim_adj (chartJac_limited s.domain))

end

omit [ArcTheory] [KerrK.Theory] in
lemma ref_limited (s : Station P) : Limited (Mer.refG (chart P)) := by
  rw [← drag_inv (chartJac_det_exact s.domain).low.ne_zero (Mer.refG (chart P))]
  apply drag_limited s.inverse
  rw [drag_apply, Mer.refG, metric_chart s.domain]
  change Limited (Soft.ref (bot2 P))
  have h : Price DVal (Soft.ref (bot2 P) - Frame.iso) := by
    refine ((Frame.ref_iso s.position).mono (by price [])).sub_trans ?_
    rw [add_smul, one_smul, add_sub_cancel_left]
    zprice [s.position, Frame.iso_price]
  have i : Limited Frame.iso := by
    rw [limited_matrix_iff]
    intro a b
    fin_cases a <;> fin_cases b <;> first | exact Limited.zero | exact Limited.one
  simpa using ((h.high (by price [])).shadows.limited.add i)

/-! ## Taking derivatives -/

omit [ArcTheory] [AxK.Theory] in
lemma stain_hol (s : Station P) (h : Change g g' (chart P)) :
    Hol (stain g') (disc DVal (chart P)) :=
  (Hol.const _).smul (h.hol.sub ((hol_ref s.belt).mono (disc_anti (by price []))))

variable [ElemTheory] [Ridge.Valid] [TransferTheory]

lemma second (s : Station P) (a : Ingot θ g) (h : Change g g' (chart P))
    {v : Fin 2 → KV 4} (hv : Limited v) :
    Limited ((DZ^2) • iterZ 2 (stain g') (chart P) v) := by
  obtain ⟨M, C, m⟩ := a.ink
  obtain ⟨B, b⟩ := prepared s m h
  let J := chartJac P
  let w i := J⁻¹ *ᵥ v i
  have p (i x) (t : K) : plane P (x + t • w i) = plane P x + t • (DZ • v i) := by
    unfold w J
    rw [plane, plane, smul_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr (chartJac_det_exact s.domain).low.ne_zero),
      Matrix.one_mulVec, smul_comm DZ, add_assoc]
  have z : plane P 0 = chart P := by simp [plane]
  have u : HolAt (stain g') (plane P 0) := z.symm ▸ ⟨_, stain_hol s h⟩
  rw [← z, ← u.iterZ_dir_const_smul, ← iterZ_change p]
  have l : Limited w := limited_pi_iff.mpr fun i => send s.inverse (limited_pi_iff.mp hv i)
  let f z := stain g' (plane P z)
  let e z := drag J⁻¹ (reply P M z)
  have hf : Hol f (disc 0 0) := (stain_hol s h).comp (hol_plane P) (fun _ => plane_disc s)
  have he : Hol e (disc 0 0) := (hol_reply s).linear _
  have t := (hf.sub ((Hol.const B).add he)).price_iterZ_disc' b mem_disc_self 2 l.price
  have fa : HolAt f 0 := ⟨_, hf⟩
  have ea : HolAt e 0 := ⟨_, he⟩
  rw [fa.iterZ_sub ((HolAt.const B).add ea), (HolAt.const B).iterZ_add ea,
    iterZ_const_succ, zero_add] at t
  have le : Limited (iterZ 2 e 0 w) := by
    have r : HolAt (reply P M) 0 := ⟨_, hol_reply s⟩
    unfold e
    rw [r.iterZ_linear]
    exact drag_limited s.inverse (second_reply s m.shadow.limited l)
  simpa [f] using (t.high (by price [])).shadows.limited.add le

public theorem controlled (s : Station P) (a : Ingot θ g) (h : Change g g' (chart P))
    {j : ℕ} (hj : j ≤ 2) {v : Fin j → KV 4} (hv : Limited v) :
    Limited ((DZ / hZ)^j • iterZ j g' (chart P) v) := by
  let X := chart P
  have ra : HolAt Mer.refG X := ⟨_, hol_ref s.belt⟩
  have da : HolAt (stain g') X := ⟨_, stain_hol s h⟩
  have p : ∀ Y ∈ disc DVal X, Price 0 (stain g' Y) := by
    intro Y hy
    have d : Price (2*hVal) (g' Y - g Y) := by
      simpa using ((h.variation hy).mono (by price [])).add h.price
    have t : Price (2*hVal) (g' Y - Mer.refG Y) :=
      d.sub_trans (a.close (disc_belt s (disc_anti (by price []) hy)))
    unfold stain; zprice [t]
  have e : g' = fun Y => Mer.refG Y + hZ^2 • stain g' Y := by
    funext Y
    rw [stain, smul_inv_smul₀ (pow_ne_zero _ (mon_pos hVal).ne'), add_sub_cancel]
  change Limited (_ • iterZ j g' X v)
  rw [e, ra.iterZ_add ((HolAt.const _).smul da), da.iterZ_const_smul, smul_add]
  have u := (hol_ref s.belt).price_iterZ_disc'
    (fun _ hy => price_ref (disc_belt s hy)) mem_disc_self j hv.price
  have t := (stain_hol s h).price_iterZ_disc' p mem_disc_self j hv.price
  unfold X
  apply Limited.add
  · interval_cases j
    · simpa using ref_limited s
    · exact High.shadows (by zprice [u]) |>.limited
    · exact High.shadows (by zprice [u]) |>.limited
  · interval_cases j
    · exact High.shadows (by zprice [t]) |>.limited
    · exact High.shadows (by zprice [t]) |>.limited
    · rw [smul_smul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (mon_pos hVal).ne')]
      exact second s a h hv

end Fine
end

/-! ## Twist criterion -/

section

open ZoomCalc Ell EE.Spot

variable [Zoom] {X : KV 4}

@[expose] public section

/-- The spherical caps accessible by moving toward the axis or using
rotations and reflections. -/
def crown (X : KV 4) : Set (KV 4) :=
  {Y | AxK.srad Y = AxK.srad X ∧ |X 3| ≤ |Y 3|}

/-- Region of stationary axisymmetric vacuum. -/
structure Shines (g : KV 4 → KMat 4 4) (w : ℝ) (U : Set (KV 4)) : Prop where
  open_disc {X : KV 4} : X ∈ U → disc w X ⊆ U
  metric {X : KV 4} : X ∈ U → IsMetricAt g X
  toric {X : KV 4} : X ∈ U → AxK.ToricAt g X
  vacuum {X : KV 4} : X ∈ U → ricci g X = 0
  hol {X : KV 4} : X ∈ U → Hol g (disc w X)
  lifts : LiftsOn g U

end

namespace Cap
open scoped KArith

def c (X : KV 4) (t : K) := X 3 ^ 2 + (1 - t ^ 2) * AxK.cylrad X ^ 2

def hemisphere (X : KV 4) : K := if X 3 < 0 then -1 else 1

def point (X : KV 4) (t : K) :=
  vec4 (X 0) (t * X 1) (t * X 2) (hemisphere X * (c X t).sqrt)

lemma start : point X 1 = X := by
  refine ext4 rfl (one_mul _) (one_mul _) ?_
  simpa [point, c, hemisphere, K.sqrt_sq_eq_abs] using
    (show (if X 3 < 0 then -1 else 1) * |X 3| = X 3 by
      split
      · rw [abs_of_neg ‹_›]; simp
      · rw [abs_of_nonneg (not_lt.mp ‹_›), one_mul])

lemma axis [AxK.Theory] : AxK.cylrad (point X 0) = 0 :=
  sq_eq_zero_iff.mp (by rw [AxK.cylrad_sq]; simp [point])

lemma reaches [AxK.Theory] {t} (h : t ∈ Set.Icc 0 1) : point X t ∈ crown X := by
  have q : X 3 ^ 2 ≤ c X t := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ h.1 h.2)) (sq_nonneg _))
  have e : point X t 3 ^ 2 = c X t := by
    rw [point, vec4_3, mul_pow, K.sq_sqrt ((sq_nonneg _).trans q),
      show hemisphere X ^ 2 = 1 by unfold hemisphere; split <;> norm_num, one_mul]
  refine ⟨?_, sq_le_sq.mp (e.symm ▸ q)⟩
  rw [← sq_eq_sq₀ (AxK.srad_nonneg _) (AxK.srad_nonneg _),
    AxK.srad_sq, AxK.srad_sq, e, c, AxK.cylrad_sq, point, vec4_1, vec4_2]
  karith

lemma tangent [ElemTheory] (e : AxK.cylrad X ≠ 0) {t} (ht : t ∈ Set.Ioo 0 1) :
    ∃ v, HasDifZ (point X) t 1 v := by
  have d : HasDifZ (fun u => u) t 1 1 := .id
  have n : 0 < c X t := add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos
    (sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by decide))) (sq_pos_of_ne_zero e))
  have a : ∃ v, HasDifZ (c X) t 1 v :=
    ⟨_, (HasDifZ.const _).add (((HasDifZ.const _).sub (d.pow 2)).mul (.const _))⟩
  obtain ⟨_, ha⟩ := a
  suffices h : ∀ i, ∃ v, HasDifZ (fun u => point X u i) t 1 v by
    choose v hv using h
    exact ⟨v, hasDifZ_pi_iff.mpr hv⟩
  intro i; fin_cases i
  · exact ⟨_, .const _⟩
  · exact ⟨_, d.mul (.const _)⟩
  · exact ⟨_, d.mul (.const _)⟩
  · exact ⟨_, (HasDifZ.const _).mul (ha.sqrt n)⟩

lemma lifts : LiftsOn (point X) (Set.Icc 0 1) := by
  apply LiftsOn.pi
  intro i; fin_cases i
  · exact .const _
  · exact LiftsOn.id.mul (.const _)
  · exact LiftsOn.id.mul (.const _)
  · have f : LiftsOn (c X) (Set.Icc 0 1) :=
      (LiftsOn.const _).add (((LiftsOn.const _).sub (LiftsOn.id.pow 2)).mul (.const _))
    exact (LiftsOn.const _).mul f.sqrt

end Cap

open Ell.AxisTwistTheory

public theorem Shines.circular [ArcTheory] [ElemTheory] [IntegrationTheory]
    [AxK.Theory] [AxisTwistTheory]
    {g w U} (h : Shines g w U) (hx : crown X ⊆ U) : Orbit.Z g X = 0 := by
  by_cases e : AxK.cylrad X = 0
  · exact axis_Z e
  have l : LiftsOn (Orbit.Z g) U :=
    lifts_Z w h.lifts fun _ hy => ⟨h.open_disc hy, h.hol hy, (h.metric hy).det_ne⟩
  funext a
  let f y := Orbit.Z g y a
  have d (t) (ht : t ∈ Set.Ioo 0 1) : HasDifZ (fun t => f (Cap.point X t)) t 1 0 := by
    obtain ⟨v, hv⟩ := Cap.tangent e ht
    have hy := hx (Cap.reaches ⟨ht.1.le, ht.2.le⟩)
    have z : HolAt f (Cap.point X t) := Cal.nice_zoom.mp (nice_Z (h.metric hy) a)
    have vac : ∀ᶠ y in Cal.hood (Cap.point X t),
        AxK.ToricAt g y ∧ ricci g y = (0 : K) • g y := by
      rw [Cal.hood_zoom]
      filter_upwards [disc_mem_nhdsZ w] with y m
      rw [zero_smul]
      exact ⟨h.toric (h.open_disc hy m), h.vacuum (h.open_disc hy m)⟩
    suffices k : difZ f (Cap.point X t) v = 0 from k ▸ hv.comp z
    have s : v = ∑ i, v i • Pi.single i (1 : K) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [s, z.difZ_dir_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [z.difZ_dir_smul, ← Cal.D_zoom]
    unfold f; rw [conserved_Z (h.metric hy) vac, smul_zero]
  obtain ⟨_, _, p⟩ := mean_valueZ (f' := fun _ => 0) zero_lt_one
    ((l.apply a).comp Cap.lifts (fun _ ht => hx (Cap.reaches ht))) d
  simpa [Cap.start, axis_Z Cap.axis] using p

end

/-! ## Covering the glider boxes -/

open ZoomCalc Glide Stage Ell
open scoped Matrix

variable [Request] [Design] [Block] [Ridge] {X Y : KV 4}

@[expose] public section

/-- Region at limiting photon radius, clear on the D scale. -/
def mantle := {X : KV 4 | Shadows (AxK.srad X) 3 ∧ Safe DVal X}

lemma mantle_belt (hx : X ∈ mantle) : X ∈ kBelt := by
  left
  rw [← real_decimal]
  exact ⟨((Shadows.real _).lt hx.1 (by norm_num)).le,
    (hx.1.lt (.ofNat 5) (by norm_num)).le⟩

lemma mantle_crown (hx : X ∈ mantle) : crown X ⊆ mantle := by
  rintro Y ⟨e, h⟩
  refine ⟨e.symm ▸ hx.1, fun j => (hx.2 j).of_abs_le ?_⟩
  rw [miss, miss, e, abs_of_nonneg (by positivity)]
  exact (add_le_add le_rfl h).trans (le_abs_self _)

lemma mantle_open [AxK.Theory] (hx : X ∈ mantle) : disc DVal X ⊆ mantle :=
  fun _ hy => ⟨hx.1.on_disc
    ((AxK.price_srad_sub (mem_disc.mp hy).price).high (by price [])), hx.2.on_disc hy⟩

lemma Fine.Station.mantle [Atlas.Geometry] [AxK.Theory]
    (s : Fine.Station X) : Atlas.chart X ∈ mantle :=
  ⟨(Atlas.Geometry.chart_maps s.domain).1, s.safe⟩

end

namespace Fine

variable [Loop] [Loop.Layout] {l : Lane}

section
omit [Request] [Design] [Block]

open Glide.Loop

lemma inner (i) : left i < Ridge.offset i ∧ Ridge.offset i < right i :=
  have t := mul_pos (by norm_num : (0 : ℝ) < 10) (Layout.L_pos (.disk i))
  ⟨sub_lt_self _ t, lt_add_of_pos_right _ t⟩

lemma outside {x} (hx : x ∈ box l) {j} (dj : j ≠ l.center) :
    r l + L l * x 0 < left j ∨ right j < r l + L l * x 0 := by
  have m : StrictMono fun t => r l + L l * t :=
    fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (Layout.L_pos l)) _
  cases l with
  | main =>
    rcases satellite dj with a | a
    · exact .inr ((a.trans_lt Layout.satellite_L).trans (m (hx.2.2 rfl).1))
    · exact .inl ((m (hx.2.2 rfl).2).trans (Layout.satellite_R.trans_le a))
  | disk i =>
    have h : |x 0| < 10 :=
      (norm_le_pi_norm x 0).trans_lt (hx.2.1.trans (by norm_num))
    rcases disks_apart dj with a | a
    · refine .inr (a.trans ?_)
      rw [left, mul_comm 10, sub_eq_add_neg, ← mul_neg]
      exact m (abs_lt.mp h).1
    · refine .inl (lt_trans ?_ a)
      rw [right, mul_comm 10]
      exact m (abs_lt.mp h).2

lemma avoid {x} (hx : x ∈ box l) (j) :
    vec2 (r l + L l * x 0 - Ridge.offset j) (L l * x 1) ≠ (0 : V 2) := by
  intro e
  have t : r l + L l * x 0 = Ridge.offset j := sub_eq_zero.mp (congrFun e 0)
  by_cases dj : j = l.center
  · subst j
    have a : L l * x 0 = 0 := add_left_cancel (t.trans (add_zero _).symm)
    have b : L l * x 1 = 0 := congrFun e 1
    have n := (Layout.L_pos l).ne'
    have h : x = 0 :=
      ext2 ((mul_eq_zero.mp a).resolve_left n) ((mul_eq_zero.mp b).resolve_left n)
    have u := hx.1
    rw [h, norm_zero] at u
    norm_num at u
  · rcases outside hx dj with a|a
    · exact (a.trans (inner j).1).ne t
    · exact ((inner j).2.trans a).ne t.symm

end

public lemma in_box {z} (hz : z ∈ (Belt.base l).box)
    {P} (h : bot2 P = (Belt.base l).x z) : Station P := by
  refine ⟨h.symm ▸ Frame.x_price hz, fun j => ?_⟩
  obtain ⟨x, hx, s⟩ := hz
  refine ⟨_, ?_, avoid hx j⟩
  rw [h, shadows_pi_iff, Fin.forall_fin_two]
  change Shadows (DZ⁻¹ * (DZ * K.real (Loop.r l) + DZ * K.real (Loop.L l) * z 0 -
    DZ * K.real (Ridge.offset j))) (Loop.r l + Loop.L l * x 0 - Ridge.offset j) ∧
    Shadows (DZ⁻¹ * (0 + DZ * K.real (Loop.L l) * z 1 - 0)) (Loop.L l * x 1)
  constructor
  · rw [mul_assoc DZ _ (z 0), ← mul_add, ← mul_sub, inv_mul_cancel_left₀ (mon_pos _).ne']
    exact ((Shadows.real _).add ((Shadows.real _).mul (s.apply 0))).sub (.real _)
  · rw [zero_add, sub_zero, mul_assoc DZ, inv_mul_cancel_left₀ (mon_pos _).ne']
    exact (Shadows.real _).mul (s.apply 1)

public lemma visit (hx : X ∈ (Belt.base l).area) : ∃ P, Station P ∧ Atlas.chart P = X := by
  obtain ⟨z, hz, t, y, rfl⟩ := hx
  refine ⟨stack2 (Atlas.frame⁻¹ *ᵥ vec2 t y) ((Belt.base l).x z),
    in_box hz (bot2_stack2 ..), ?_⟩
  rw [Belt.send, Belt.polar, Atlas.chart, Atlas.polar, top2_stack2, bot2_stack2,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ Atlas.frame_det_unit, Matrix.one_mulVec]
  rfl

public lemma area_mantle [Atlas.Geometry] [AxK.Theory]
    (hx : X ∈ (Belt.base l).area) : X ∈ mantle := by
  obtain ⟨P, s, rfl⟩ := visit hx
  exact s.mantle

end Fine

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
