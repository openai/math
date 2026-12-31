module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Sounding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllRoundAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Crest of the opening

For the stationary geometry of ADS. Passing the logarithmic expansion
to the polar continuation: project the expansion and use the rapid
decay of a through-width error. This leaves specifically the *ray
weight* intact.

This file also collects the belt geometry facts used here and elsewhere:
costs of slides, preservation of belt quality (including the symmetries),
and compatibility with polar coordinates. `width` is the price-width used
to construct the pilot. `Drift` describes an analytic motion on a disc
at a specified price-width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow KArith
open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

namespace Crest
open G.Aurora

def horizontal (i : Fin 4) : Bool := decide (i.val < 2)

variable [Request] [Design] [Block]

/-- Projection to circular form (time–longitude block decoupled). -/
def project : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun g := Matrix.of fun i j => if horizontal i = horizontal j then g i j else 0
  map_add' _ _ := Matrix.ext fun i j => by
    simp only [Matrix.of_apply, Matrix.add_apply]
    split
    · rfl
    · rw [add_zero]
  map_smul' c _ := Matrix.ext fun i j => by
    simp only [Matrix.of_apply, Matrix.smul_apply]
    split
    · rfl
    · rw [smul_zero]

private theorem entry (g : KMat 4 4) (i j : Fin 4) :
    project g i j = if horizontal i = horizontal j then g i j else 0 := rfl

theorem project_symm {g : KMat 4 4} (hg : g.IsSymm) : (project g).IsSymm :=
  Matrix.ext fun i j => by
    rw [Matrix.transpose_apply, entry, entry, hg.apply]
    cases horizontal i <;> cases horizontal j <;> rfl

theorem project_price {g : KMat 4 4} {p : ℝ} (hg : Price p g) : Price p (project g) :=
  price_matrix_iff.mpr fun i j => by
    rw [entry]
    split
    · exact price_matrix_iff.mp hg i j
    · exact .zero

private theorem project_matrix (a b c d e : K) :
    project (KerrK.polarMatrix a b c d e) = KerrK.polarMatrix a b c d e :=
  Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

private theorem project_weight (g : KMat 4 4) : rayWeight (project g) = rayWeight g := by
  have z2 : light 2 = 0 := rfl
  have z3 : light 3 = 0 := rfl
  simp only [rayWeight, dotProduct, Matrix.mulVec, Fin.sum_univ_four, z2, z3, zero_mul, mul_zero]
  rfl

private theorem signTF (i : Fin 4) :
    vec4 (-1:K) (-1) 1 1 i = if horizontal i then -1 else 1 := by
  fin_cases i <;> rfl

theorem twice_project (g : KMat 4 4) :
    (2:K) • project g = g + revTF * g * revTF := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.smul_apply, smul_eq_mul, entry, Matrix.add_apply, revTF,
    Matrix.mul_diagonal, Matrix.diagonal_mul, signTF i, signTF j]
  cases horizontal i <;> cases horizontal j <;> simp [two_mul]

theorem yard_radius {x : KV 4} (hx : x ∈ yard) :
    0.045*T.sZ ≤ x 2 - 3 ∧ x 2 - 3 ≤ 1.08*T.sZ :=
  ⟨(le_div_iff₀ (mon_pos _)).mp hx.1.1, (div_le_iff₀ (mon_pos _)).mp hx.1.2⟩

private theorem dist_price {x : KV 4} {r : K} (hx : x ∈ yard)
    (hr : |r - 3| ≤ 0.024*T.sZ) :
    Price 0 (distTo r x) := by
  obtain ⟨lo, hi⟩ := yard_radius hx
  have p : Price 0 (x 2 - r) := by
    have a : Price 0 (x 2 - 3) := by kgrow [lo, hi]
    rw [← sub_sub_sub_cancel_right (x 2) r 3]
    exact a.sub (by kgrow [hr])
  unfold distTo
  kgrow [p, hx.2]

variable [ArcTheory]

private theorem error_hol [ElemTheory]
    {g : Pot} {x : KV 4} {r : K} (hx : x ∈ yard)
    (hr : |r - 3| ≤ 0.024*T.sZ)
    (hg : HolAt g x) (hk : HolAt (KerrK.polarBL blackSpin) x) (L : KMat 4 4) :
    HolAt (error g r L) x := by
  have gap : 0 < x 2 - r := by
    karith [(yard_radius hx).1, (abs_le.mp hr).2, mon_pos T.sVal]
  let d := fun y : KV 4 => 3*(y 2 - r)^2 + 9*(y 3)^2
  have hd : HolAt d x :=
    .add (.mul (.const _) (((HolAt.id.apply _).sub (.const _)).pow _))
      (.mul (.const _) ((HolAt.id.apply _).pow _))
  have hd0 : 0 < d x := by
    unfold d
    karith [pow_pos gap 2, sq_nonneg (x 3)]
  have dn : distTo r x ≠ 0 := (K.sqrt_pos.mpr hd0).ne'
  have hi : HolAt (fun y => (distTo r y)⁻¹) x := by
    obtain ⟨_, h⟩ := exists_low hd0.ne'
    have hs : HolAt (distTo r) x :=
      HolAt.comp (g := K.sqrt) ⟨_, hol_sqrt h⟩ hd
    exact hs.inv dn
  obtain ⟨_, h⟩ := exists_low (inv_ne_zero dn)
  exact (hg.sub hk).sub (((HolAt.const _).mul
    (HolAt.comp (g := K.log) (x := x) ⟨_, hol_log h⟩ hi)).smul (.const _))

omit [ArcTheory] in
private theorem project_error (f g : Pot) (r : K) (L : KMat 4 4) :
    error g r (project L) = fun y =>
      project (error f r L y) + (g y - project (f y)) := by
  funext y
  have hk : project (KerrK.polarBL blackSpin y) = KerrK.polarBL blackSpin y :=
    project_matrix ..
  rw [error, error, map_sub, map_sub, hk, map_smul]
  abel

omit [ArcTheory] in
theorem width_pos : 0 < Harbor.width := by
  unfold Harbor.width
  eprice []

omit [ArcTheory] in
private theorem margin {j : ℕ} (hj : j ≤ 2) :
    2*T.hVal+s 280 ≤ 4*T.hVal+j*(0-Harbor.width) := by
  unfold Harbor.width
  eprice [hj]

private theorem decay {x : KV 4} {f : Pot} {d : K}
    (hf : Hol f (disc Harbor.width x))
    (hp : ∀ y ∈ disc Harbor.width x, Price (4*T.hVal) (f y))
    (hd : Price 0 d)
    {j : ℕ} (hj : j ≤ 2) {v : Fin j → KV 4} (hv : Price 0 v) :
    Price (2*T.hVal+s 280) (d^j • iterZ j f x v) := by
  have p := (hf.price_iterZ_disc' hp (y := x) (by simp) j hv).mono (margin hj)
  simpa only [mul_zero, zero_add] using (hd.pow j).smul p

/-- Log expansion through circularization. -/
theorem log_of_project [ElemTheory] {f g : Pot} (hf : Log f)
    (hk : ∀ x ∈ yard, HolAt (KerrK.polarBL blackSpin) x)
    (hf' : ∀ x ∈ yard, Hol f (disc Harbor.width x))
    (hg : ∀ x ∈ yard, Hol g (disc Harbor.width x))
    (hp : ∀ x ∈ yard, ∀ y ∈ disc Harbor.width x, Price (4*T.hVal) (g y - project (f y))) :
    Log g := by
  obtain ⟨r, L, H⟩ := hf
  have pass {x} (hx : x ∈ yard) {j : ℕ} (hj : j ≤ 2) {v} (hv : Price 0 v)
      {p} (hp' : p ≤ 2*T.hVal+s 280)
      (h : Price p (distTo r x^j • iterZ j (error f r L) x v)) :
      Price p (distTo r x^j • iterZ j (error g r (project L)) x v) := by
    have he := error_hol hx H.center ⟨_, hf' x hx⟩ (hk x hx) L
    have hd := (hg x hx).sub ((hf' x hx).linear project)
    rw [project_error f, (he.linear project).iterZ_add ⟨_, hd⟩, he.iterZ_linear, smul_add,
      ← map_smul]
    exact (project_price h).add
      ((decay hd (hp x hx) (dist_price hx H.center) hj hv).mono hp')
  refine ⟨r, project L, H.center, project_symm H.symm, project_price H.coeff,
    (project_weight L).symm ▸ H.pos, (project_weight L).symm ▸ H.low, ?_, ?_⟩
  · exact fun x hx j hj v hv => pass hx hj hv
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (H.rough x hx j hj v hv)
  · exact fun x hx hy j hj hj' v hv => pass hx hj hv le_rfl (H.sharp x hx hy j hj hj' v hv)

end Crest

/-! ### Moving between stationary frames -/

open Filter Set Cal

abbrev Move [Zoom] := KV 4 → KV 4

section
variable [Zoom]
variable {f f' : Move} {g g' : Pot} {x : KV 4}

theorem jac_congr (h : f =ᶠ[nhdsZ x] f') : Jac f x = Jac f' x :=
  Matrix.ext fun i _ => difZ_congr (h.mono fun _ e => congrFun e i) _

theorem chart_congr (h : f =ᶠ[nhdsZ x] f') (e : g (f x) = g' (f x)) :
    chart f g x = chart f' g' x := by
  unfold chart
  rw [jac_congr h, e, (mem_nhdsZ.mp h).mem]

theorem chart_comp [ZoomTheory]
    (h : HolAt f (f' x)) (h' : HolAt f' x) (g : Pot) :
    chart (fun y => f (f' y)) g x = chart f' (chart f g) x :=
  EE.Spot.pull_comp (niceV_zoom.mpr h) (niceV_zoom.mpr h') _

/-- Commuting square. Transports frame symmetries. -/
theorem chart_square [ZoomTheory] {α β : Move}
    (ha : HolAt α x) (hb : HolAt β (f x))
    (hf : HolAt f x) (hf' : HolAt f' (α x))
    (he : ∀ᶠ y in nhdsZ x, f' (α y) = β (f y))
    (hg : chart β g' (f x) = g (f x)) :
    chart α (chart f' g') x = chart f g x :=
  (chart_comp hf' ha _).symm.trans
    ((chart_congr he rfl).trans ((chart_comp hb hf g').trans (chart_congr .rfl hg)))

theorem chart_symm (hg : (g (f x)).IsSymm) : (chart f g x).IsSymm :=
  by
    unfold chart Matrix.IsSymm
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hg.eq, mul_assoc]

private theorem chart_transform_iff {J : KMat 4 4}
    (hf : Jac f x = J) (ha : Jᵀ * J = 1) (hb : J * Jᵀ = 1) :
    chart f g x = g x ↔ g (f x) = J * g x * Jᵀ := by
  change _ * g (f x) * _ = _ ↔ _
  rw [hf]
  constructor
  · intro h
    rw [← h, ← mul_assoc, ← mul_assoc, hb, one_mul, mul_assoc, hb, mul_one]
  · intro h
    rw [h, ← mul_assoc, ← mul_assoc, ha, one_mul, mul_assoc, ha, mul_one]

variable [AxK.Theory]

theorem toric_iff :
    ToricAt g x ↔ (∀ t, chart (shiftT t) g x = g x) ∧ (∀ z, chart (rot z) g x = g x) := by
  have e (t : K) : chart (shiftT t) g x = g (shiftT t x) := by
    unfold chart
    simp only [jac_shiftT, Matrix.transpose_one, one_mul, mul_one]
  simp only [e, fun z => chart_transform_iff (jac_rot z x) (g := g)
    (by rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero])
    (by rw [transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero])]
  exact ⟨fun h => ⟨h.time, h.axial⟩, fun h => ⟨h.1, h.2⟩⟩

theorem reversible_iff :
    ReversibleAt g x ↔ chart rev g x = g x := by
  rw [chart_transform_iff (jac_rev _), transpose_revM]
  · rfl
  · rw [transpose_revM, revM_mul_self]
  · rw [transpose_revM, revM_mul_self]

theorem even_iff :
    EvenAt g x ↔ chart parity g x = g x := by
  rw [chart_transform_iff (jac_parity _), transpose_parityM]
  · rfl
  · rw [transpose_parityM, parityM_mul_self]
  · rw [transpose_parityM, parityM_mul_self]
end

section
variable [Zoom]

def back (x : KV 4) : KV 4 := turn *ᵥ x

theorem back_eq (x : KV 4) :
    back x = vec4 (-x 0) (x 1) (-x 2) (x 3) := by
  funext i
  rw [back, turn, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

theorem back_as (x : KV 4) :
    back x = parity (rot K.pi (rev x)) := by
  rw [back_eq]
  unfold rot rev
  simp only [K.sin_pi, K.cos_pi, vec4_0, vec4_1, vec4_2, vec4_3, neg_mul, one_mul, zero_mul,
    sub_zero, zero_add, neg_neg]
  funext i
  fin_cases i
  · rfl
  · exact (neg_neg _).symm
  · rfl
  · exact (neg_neg _).symm

theorem parity_as (x : KV 4) :
    parity x = back (rot K.pi (rev x)) := by
  rw [back_eq]
  unfold rot rev
  simp only [K.sin_pi, K.cos_pi, vec4_0, vec4_1, vec4_2, vec4_3, neg_mul, one_mul, zero_mul,
    sub_zero, zero_add, neg_neg]
  funext i
  fin_cases i <;> rfl

theorem transpose_turn : turnᵀ = turn := Matrix.diagonal_transpose _

theorem turn_mul_self : turn * turn = 1 := by
  rw [turn, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr
  funext i
  fin_cases i <;> simp

theorem holMul (J : KMat 4 4) {x : KV 4} :
    HolAt (J.mulVec) x := HolAt.id.linear J.mulVecLin

theorem holBack {x : KV 4} : HolAt back x := holMul _

variable [ZoomTheory] [ArcTheory] {g : Pot} {x : KV 4}

theorem jac_mul (J : KMat 4 4) (x : KV 4) :
    Jac (J.mulVec) x = J := by
  refine Matrix.ext fun i j => ?_
  have t := HolAt.id.difZ_linear (x := x) J.mulVecLin (Pi.single j 1)
  rw [difZ_id] at t
  change difZ J.mulVec x _ = J *ᵥ _ at t
  rw [Jac, Matrix.of_apply, ← (niceV_zoom.mpr (holMul J)).difZ_D, t, Matrix.mulVec_single_one]
  rfl

theorem jac_back (x : KV 4) : Jac back x = turn := jac_mul _ _

theorem turn_iff :
    TurnAt g x ↔ chart back g x = g x := by
  rw [chart_transform_iff (jac_back _), transpose_turn]
  · rfl
  · rw [transpose_turn, turn_mul_self]
  · rw [transpose_turn, turn_mul_self]

variable [AxK.Theory]

private theorem reversed_rotated (hr : ReversibleAt g x) (ht : ToricAt g (rev x)) {α : Move}
    (ha : HolAt α (rot K.pi (rev x)))
    (he : chart α g (rot K.pi (rev x)) = g (rot K.pi (rev x))) :
    chart (fun y => α (rot K.pi (rev y))) g x = g x := by
  have hv := (hol_rot_const K.pi).atZ (x := rev x) .univ
  rw [chart_comp (ha.comp hv) (hol_rev.atZ .univ)]
  refine (chart_congr .rfl ?_).trans (reversible_iff.mp hr)
  rw [chart_comp ha hv]
  exact (chart_congr .rfl he).trans ((toric_iff.mp ht).2 _)

theorem even_of_turn (hr : ReversibleAt g x) (ht : ToricAt g (rev x))
    (h : TurnAt g (rot K.pi (rev x))) : EvenAt g x := by
  rw [even_iff, funext parity_as]
  exact reversed_rotated hr ht holBack (turn_iff.mp h)

theorem turn_of_even (hr : ReversibleAt g x) (ht : ToricAt g (rev x))
    (h : EvenAt g (rot K.pi (rev x))) : TurnAt g x := by
  rw [turn_iff, funext back_as]
  exact reversed_rotated hr ht (hol_parity.atZ .univ) (even_iff.mp h)
end

section
variable [Zoom] [AxK.Theory]

theorem back_polar (x : KV 4) :
    back (polar x) = polar (vec4 (-x 0) (-x 1) (x 2) (x 3)) := by
  rw [back_eq, polar_eq, polar_eq]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3, K.sin_neg, K.cos_neg, mul_neg]

theorem back_orbit (x : KV 4) :
    ∃ z t : K, back x = rot z (shiftT t x) := by
  rcases (cylrad_nonneg x).eq_or_lt with h | h
  · have a := cylrad_sq x
    rw [← h] at a
    have e : x 2 = 0 :=
      sq_eq_zero_iff.mp (by karith [a, sq_nonneg (x 1), sq_nonneg (x 2)])
    refine ⟨0, -(x 0) - (x 0), ?_⟩
    rw [rot_zero, back_eq]
    funext i
    fin_cases i
    · change -x 0 = x 0 + (-x 0 - x 0)
      rw [add_sub_cancel]
    · rfl
    · change -x 2 = x 2
      rw [e, neg_zero]
    · rfl
  · obtain ⟨q, _, rfl⟩ := exists_polar h
    refine ⟨-(q 1) - q 1, -(q 0) - q 0, ?_⟩
    rw [back_polar, ← polar_shiftT, ← polar_shiftZ]
    congr 1
    unfold AxK.shiftZ
    change _ = vec4 (q 0 + _) (q 1 + _) (q 2) (q 3)
    rw [add_sub_cancel, add_sub_cancel]

theorem rev_as (x : KV 4) :
    rev x = rot (-K.pi) (parity (back x)) := by
  rw [back_as, parity_parity, rot_neg_rot]
end

/-! ### Covariance on a belt -/

section
variable [Zoom] {U : Set (KV 4)} {p : ℝ}

structure Cove (p : ℝ) (U : Set (KV 4)) : Prop where
  thick : ∀ ⦃x⦄, x ∈ U → disc p x ⊆ U
  time (t : K) : MapsTo (shiftT t) U U
  axial (z : K) : MapsTo (rot z) U U
  flip : MapsTo parity U U

namespace Cove
variable (c : Cove p U)
include c

theorem near {x} (hx : x ∈ U) : NearZ x U := ⟨_, c.thick hx⟩

theorem eventually {x} (hx : x ∈ U) : ∀ᶠ y in nhdsZ x, y ∈ U :=
  mem_nhdsZ.mpr (c.near hx)

theorem slide_mem (s : Shift) : MapsTo (slide s) U U :=
  fun _ hx => c.axial _ (c.time _ hx)

variable [AxK.Theory]

theorem behind : MapsTo back U U := by
  intro x hx
  obtain ⟨_, _, e⟩ := back_orbit x
  rw [e]
  exact c.axial _ (c.time _ hx)

theorem reverse : MapsTo rev U U := by
  intro x hx
  rw [rev_as]
  exact c.axial _ (c.flip (c.behind hx))

variable [ZoomTheory] {f : Move} {g : Pot} {x : KV 4}

omit [AxK.Theory] in
private theorem commutes (hx : x ∈ U) (α : Move) (ha : ∀ y, HolAt α y)
    (hf : ∀ y ∈ U, HolAt f y) (hm : MapsTo α U U)
    (he : ∀ y ∈ U, f (α y) = α (f y))
    (hg : chart α g (f x) = g (f x)) :
    chart α (chart f g) x = chart f g x :=
  chart_square (ha x) (ha _) (hf _ hx) (hf _ (hm hx)) ((c.eventually hx).mono he) hg

theorem toric (hx : x ∈ U)
    (hf : ∀ y ∈ U, HolAt f y)
    (ht : ∀ t, ∀ y ∈ U, f (shiftT t y) = shiftT t (f y))
    (he : ∀ z, ∀ y ∈ U, f (rot z y) = rot z (f y))
    (hg : ToricAt g (f x)) :
    ToricAt (chart f g) x := by
  rw [toric_iff] at hg ⊢
  constructor
  · have ha (t y) : HolAt (shiftT t) y := by
      exact (hol_shiftT.comp ((Hol.const t).pair Hol.id) (mapsTo_univ _ _)).atZ .univ
    exact fun t => c.commutes hx _ (ha t) hf (c.time t) (ht t) (hg.1 t)
  · exact fun z => c.commutes hx _ (fun _ => (hol_rot_const z).atZ .univ)
      hf (c.axial z) (he z) (hg.2 z)

theorem reversible (hx : x ∈ U)
    (hf : ∀ y ∈ U, HolAt f y)
    (he : ∀ y ∈ U, f (rev y) = rev (f y))
    (hg : ReversibleAt g (f x)) :
    ReversibleAt (chart f g) x :=
  reversible_iff.mpr (c.commutes hx _ (fun _ => hol_rev.atZ .univ) hf c.reverse he
    (reversible_iff.mp hg))

theorem even (hx : x ∈ U)
    (hf : ∀ y ∈ U, HolAt f y)
    (he : ∀ y ∈ U, f (parity y) = parity (f y))
    (hg : EvenAt g (f x)) :
    EvenAt (chart f g) x :=
  even_iff.mpr (c.commutes hx _ (fun _ => hol_parity.atZ .univ) hf c.flip he
    (even_iff.mp hg))
end Cove

/-- A shift compatible with the stationary symmetries. -/
structure SymShift (U : Set (KV 4)) (s : Shift) : Prop where
  time (t : K) : ∀ ⦃x⦄, x ∈ U → s (shiftT t x) = s x
  axial (z : K) : ∀ ⦃x⦄, x ∈ U → s (rot z x) = s x
  odd : ∀ ⦃x⦄, x ∈ U → s (parity x) = - s x

namespace SymShift
variable {s : Shift} (h : SymShift U s) {x : KV 4}
include h

theorem neg : SymShift U (-s) :=
  ⟨fun t _ hx => congrArg Neg.neg (h.time t hx),
   fun z _ hx => congrArg Neg.neg (h.axial z hx),
   fun _ hx => congrArg Neg.neg (h.odd hx)⟩

theorem moved (c : Cove p U) (hx : x ∈ U) (r : Shift) :
    s (slide r x) = s x :=
  (h.axial _ (c.time _ hx)).trans (h.time _ hx)

variable [AxK.Theory]

theorem behind (c : Cove p U) (hx : x ∈ U) : s (back x) = s x := by
  obtain ⟨_, _, e⟩ := back_orbit x
  rw [e, h.axial _ (c.time _ hx), h.time _ hx]

theorem reverse (c : Cove p U) (hx : x ∈ U) : s (rev x) = -s x := by
  rw [rev_as, h.axial _ (c.flip (c.behind hx)), h.odd (c.behind hx), h.behind c hx]

theorem slide_time (t : K) (x) (hx : x ∈ U) :
    slide s (shiftT t x) = shiftT t (slide s x) := by
  rw [slide, slide, h.time t hx, ← shiftT_add, add_comm, shiftT_add, rot_shiftT]

theorem slide_axial (z : K) (x) (hx : x ∈ U) :
    slide s (rot z x) = rot z (slide s x) := by
  rw [slide, slide, h.axial z hx, ← rot_shiftT, ← rot_add, add_comm, rot_add]

theorem slide_rev (c : Cove p U) (x) (hx : x ∈ U) :
    slide s (rev x) = rev (slide s x) := by
  rw [slide, slide, h.reverse c hx, rev_rot, rev_shiftT]
  rfl

theorem slide_cancel (c : Cove p U) (hx : x ∈ U) :
    slide (-s) (slide s x) = x := by
  rw [slide, h.neg.moved c hx]
  simp only [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]
  rw [slide, ← rot_shiftT (s x).2, rot_neg_rot, ← shiftT_add, neg_add_cancel, shiftT_zero]
end SymShift
end

section Width
variable [Zoom] {U V : Set (KV 4)} {p q : ℝ} {f : Move} {g : Pot}

theorem Cove.shell (c : Cove p U) : kThick p U ⊆ U :=
  fun _ ⟨_, hx, hy⟩ => c.thick hx hy

variable [ArcTheory]

theorem holJac {x} (h : Hol f (disc p x)) : Hol (Jac f) (disc p x) :=
  by
    intro _ e r i j
    unfold Jac
    simp only [Matrix.of_apply, D_zoom]
    exact (h.apply i).hol_difZ_const (.disc p x) _ e r

theorem holChart {x} (hf : Hol f (disc p x)) (hg : Hol g V)
    (hm : MapsTo f (disc p x) V) :
    Hol (chart f g) (disc p x) :=
  ((holJac hf).transposeZ.matMulZ (hg.comp hf hm)).matMulZ (holJac hf)

variable [TransferTheory] [FilterTheory]

theorem regJac (h : RegularZ p f U) : RegularZ p (Jac f) U := by
  refine ⟨.matrix (fun i j => ?_), fun x hx => holJac (h.hol x hx)⟩
  have sub (x) (hx : x ∈ kThick p U) : disc p x ⊆ kThick p U := by
    obtain ⟨_, hy, e⟩ := hx
    exact fun z hz => ⟨_, hy, kBall_trans (show z ∈ kBall p x from hz) e⟩
  unfold Jac
  simp only [Matrix.of_apply, D_zoom]
  have t := (h.lifts.apply i).difZ_local (fun x hx => ⟨sub x hx, (h.thick.hol x hx).apply i⟩)
  have t' := t.comp ((LiftsOn.id (U := kThick p U)).pair (.const (Pi.single j 1)))
    (fun _ hx => ⟨hx, trivial⟩)
  exact t'

theorem regChart (hf : RegularZ p f U) (hg : RegularZ q g V)
    (hm : MapsTo f U V)
    (hd : ∀ x ∈ U, MapsTo f (disc p x) (disc q (f x))) :
    RegularZ p (chart f g) U := by
  refine ⟨?_, fun x hx => holChart (hf.hol x hx) (hg.hol _ (hm hx)) (hd x hx)⟩
  have J := (regJac hf).lifts
  have J' : LiftsOn (fun x => (Jac f x)ᵀ) (kThick p U) := .matrix (fun i j => J.entry j i)
  exact (J'.mul (hg.comp hf hm hd).lifts).mul J

end Width

section Slide
variable [Zoom] {s s' : Shift} {x : KV 4} {p q : ℝ}

theorem slide_cost [AxK.Theory] (hx : Price 0 (srad x)) (hp : Price p (s x - s' x)) :
    Price p (slide s x - slide s' x) := by
  have hk := price_srad_iff.mp hx
  have h1 : Price 0 (x 1) := hk.apply 0
  have h2 : Price 0 (x 2) := hk.apply 1
  have hz : Price p ((s x).2 - (s' x).2) := hp.snd
  have a := hz.cos_sub
  have b := hz.sin_sub
  apply price_pi_iff.mpr
  intro i
  fin_cases i
  · change Price p (x 0 + (s x).1 - (x 0 + (s' x).1))
    rw [add_sub_add_left_eq_sub]
    exact hp.fst
  · change Price p ((s x).2.cos * x 1 - (s x).2.sin * x 2 -
        ((s' x).2.cos * x 1 - (s' x).2.sin * x 2))
    rw [sub_sub_sub_comm, ← sub_mul, ← sub_mul]
    simpa only [add_zero] using (a.mul h1).sub (b.mul h2)
  · change Price p ((s x).2.sin * x 1 + (s x).2.cos * x 2 -
        ((s' x).2.sin * x 1 + (s' x).2.cos * x 2))
    rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
    simpa only [add_zero] using (b.mul h1).add (a.mul h2)
  · change Price p (x 3 - x 3)
    rw [sub_self]
    exact .zero

theorem slide_zero [AxK.Theory] : slide 0 = fun x => x := by
  funext x
  change rot 0 (shiftT 0 x) = x
  rw [rot_zero, shiftT_zero]

theorem slide_self_cost [AxK.Theory] (hx : Price 0 (srad x)) (hp : Price p (s x)) :
    Price p (slide s x - x) := by
  have t := slide_cost (s := s) (s' := 0) hx
    (by simpa only [Pi.zero_apply, sub_zero] using hp)
  rwa [slide_zero] at t

theorem jac_id [AxK.Theory] (x : KV 4) : Jac (fun x => x) x = 1 := by
  rw [← funext shiftT_zero, jac_shiftT]

theorem chart_id [AxK.Theory] (g : Pot) : chart (fun x => x) g = g := by
  funext x
  simp only [chart, jac_id, Matrix.transpose_one, one_mul, mul_one]

theorem jac_cost [ArcTheory] {f f' : Move} (hf : Hol f (disc q x)) (hf' : Hol f' (disc q x))
    (hp : ∀ y ∈ disc q x, Price p (f y - f' y)) :
    Price (p-q) (Jac f x - Jac f' x) := by
  apply price_matrix_iff.mpr
  intro i j
  rw [Matrix.sub_apply, Jac, Jac, Matrix.of_apply, Matrix.of_apply, D_zoom, D_zoom,
    ← HolAt.difZ_sub ⟨_, hf.apply i⟩ ⟨_, hf'.apply i⟩]
  rw [← add_zero p]
  refine ((hf.apply i).sub (hf'.apply i)).price_difZ_disc
    (fun y hy => (hp y hy).apply i) mem_disc_self (price_pi_iff.mpr (fun k => ?_))
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

omit [Zoom] in
theorem price_of_diff {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] {a b : A}
    (h : Price p (a-b)) (hb : Price p b) : Price p a :=
  sub_add_cancel a b ▸ h.add hb

theorem low_det_stable [ArcTheory] {A B : KMat 4 4}
    (hb : Price 0 B) (hd : Low 0 B.det) (h : High 0 (A-B)) : Low 0 A.det := by
  have g : Hol Matrix.det (disc 0 B) := Hol.id.detZ
  have t := g.high_sub_disc (fun z hz => show Price 0 z.det by
    simpa only [mul_zero] using (price_of_diff (mem_disc.mp hz).price hb).detZ)
    (mem_disc.mpr h) mem_disc_self h
  simp only [add_zero, sub_zero] at t
  rw [← add_sub_cancel B.det A.det]
  exact hd.add t

/-- Small analytic motion on a disc. -/
structure Drift (q p : ℝ) (f : Move) (x : KV 4) : Prop where
  gap : q < p
  hol : Hol f (disc q x)
  cost : ∀ y ∈ disc q x, Price p (f y - y)

namespace Drift
variable {f : Move} (d : Drift q p f x)
include d

theorem self_cost : Price p (f x - x) := d.cost x mem_disc_self

theorem inside : f x ∈ disc q x := d.self_cost.high d.gap

theorem maps : MapsTo f (disc q x) (disc q (f x)) :=
  fun y hy => ((d.cost y hy).high d.gap).sub_trans
    ((mem_disc.mp hy).sub_trans (mem_disc.mp d.inside).sub_symm)

variable [ArcTheory] [AxK.Theory]

theorem jac_cost : Price (p-q) (Jac f x - 1) := by
  rw [← jac_id x]
  exact Harbor.jac_cost d.hol Hol.id d.cost

theorem jac_high : High 0 (Jac f x - 1) :=
  d.jac_cost.high (sub_pos.mpr d.gap)

theorem jac_price : Price 0 (Jac f x) :=
  price_of_diff d.jac_high.price .one

theorem low : Low 0 (Jac f x).det :=
  low_det_stable .one (by rw [Matrix.det_one]; exact ExactPrice.one.low) d.jac_high

theorem isChart : EE.Spot.IsChartAt f x :=
  ⟨niceV_zoom.mpr ⟨_, d.hol⟩, d.low.ne_zero⟩

end Drift

theorem drift_slide [AxK.Theory] (hq : 0 ≤ q) (hq' : q < p)
    (hx : Price 0 (srad x))
    (h : Hol s (disc q x))
    (hc : ∀ y ∈ disc q x, Price p (s y)) :
    Drift q p (slide s) x where
  gap := hq'
  hol := by
    have ht := hol_shiftT.comp (h.fst.pair Hol.id) (mapsTo_univ _ _)
    have r := (hol_rot 0).comp (h.snd.pair ht) fun y hy =>
      ⟨mem_disc.mpr (by
        rw [sub_zero]
        exact (hc y hy).snd.high (hq.trans_lt hq')), trivial⟩
    exact r
  cost y hy :=
    slide_self_cost (price_of_diff (price_srad_sub ((mem_disc.mp hy).price.mono hq)) hx) (hc y hy)

theorem lifts_slide [AxK.Theory] {U : Set (KV 4)} (h : LiftsOn s U) :
    LiftsOn (slide s) U := by
  have ht := model_shiftT.lifts.comp (h.fst.pair LiftsOn.id) (mapsTo_univ _ _)
  have t := model_rot.lifts.comp (h.snd.pair ht) (mapsTo_univ _ _)
  exact t

theorem chart_cost {f : Move} {g g' : Pot}
    (hj : Price 0 (Jac f x)) (hp : Price p (g (f x) - g' (f x))) :
    Price p (chart f g x - chart f g' x) := by
  unfold chart
  simpa only [mul_sub, sub_mul, zero_add, add_zero]
    using (hj.transposeZ.mul hp).mul hj

theorem matrix_change {A A' B B' : KMat 4 4}
    (ha : Price 0 A) (hb : Price 0 B')
    (h : Price p (A-A')) (h' : Price p (B-B')) :
    Price p (A * B - A' * B') :=
  Price.sub_trans (b := A * B')
    (by simpa only [mul_sub, zero_add] using ha.mul h')
    (by simpa only [sub_mul, add_zero] using h.mul hb)

theorem chart_change {f f' : Move} {g g' : Pot}
    (hj : Price 0 (Jac f x)) (hj' : Price 0 (Jac f' x))
    (hg : Price 0 (g' (f' x)))
    (hd : Price p (Jac f x - Jac f' x))
    (hp : Price p (g (f x) - g' (f' x))) :
    Price p (chart f g x - chart f' g' x) := by
  unfold chart
  rw [mul_assoc, mul_assoc]
  refine matrix_change hj.transposeZ ?_ ?_ ?_
  · simpa only [add_zero] using hg.mul hj'
  · simpa only [Matrix.transpose_sub] using hd.transposeZ
  · exact (matrix_change hg hj hp.sub_symm hd.sub_symm).sub_symm

theorem Drift.chart_cost [ArcTheory] [AxK.Theory] {f : Move} (d : Drift q p f x)
    {g : Pot} (hg : Hol g (disc q x)) (hp : ∀ y ∈ disc q x, Price 0 (g y)) :
    Price (p - q) (chart f g x - g x) := by
  suffices Price (p - q) (chart f g x - chart (fun y => y) g x) by rwa [chart_id] at this
  exact chart_change d.jac_price (by rw [jac_id]; exact .one) (hp x mem_disc_self)
    (by rw [jac_id]; exact d.jac_cost)
    (by simpa only [zero_add] using
      hg.price_sub_disc hp d.inside mem_disc_self d.self_cost)

theorem chart_vacuum [ZoomTheory] [EE.Theory] {f : Move} {g : Pot} (hg : EE.Spot.IsMetricAt g (f x))
    (hf : EE.Spot.IsChartAt f x) (hv : EE.Spot.ricci g (f x) = 0) :
    EE.Spot.ricci (chart f g) x = 0 := by
  have e := hf.ricci_pull hg
  rw [EE.Spot.pull, hv, EE.pull, mul_zero, zero_mul] at e
  exact e
end Slide

/-- Common bundle of background calculus. Independent even of
price-request choices. -/
class Gear : Prop where
  axial : AxK.Theory
  kerr : KerrK.Theory
  arcs : ArcTheory
  cal : Cal.ZoomTheory
  tensor : EE.Theory
  lifts : TransferTheory
  renders : FilterTheory
  special : ElemTheory
  round : RoundTheory

theorem gear [AxK.Theory] [KerrK.Theory] [ArcTheory] [Cal.ZoomTheory]
    [EE.Theory] [TransferTheory] [FilterTheory] [ElemTheory] [RoundTheory] : Gear := by
  constructor <;> infer_instance

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Harbor.gear

namespace Gear
attribute [scoped instance] axial kerr arcs cal tensor lifts renders special round
end Gear

open scoped Gear

variable [Request] [Design] [Block]

theorem spin_price : ExactPrice T.sVal spinRef := by
  unfold spinRef
  kgrow []

theorem spin_small : |spinRef| ≤ 1/2 := by
  have h := spin_price.price.high (show 0 < T.sVal by eprice [])
  exact (h.abs_lt (show Low 0 ((1:K)/2) by kgrow [])).le.trans (abs_of_nonneg (by karith)).le

theorem height_price_pos : 0 < 2*T.hVal := by eprice []

variable {U : Set (KV 4)} {g : Pot} {x : KV 4}

section
variable [Gear]

theorem kerr_price (hx : 2.1 ≤ srad x) : Price 0 (kerr x) :=
  KerrK.price_bl spin_small hx

theorem kerr_hol (hx : 2.1 ≤ srad x) : Hol kerr (disc 0 x) :=
  by
    have h : MapsTo (fun y => (spinRef, y)) (disc 0 x) (disc 0 (spinRef, x)) := fun _ hy =>
      high_prod_iff.mpr ⟨show High 0 (spinRef - spinRef) from (by rw [sub_self]; exact .zero), hy⟩
    have t := (KerrK.hol_bl spin_small hx).comp ((Hol.const spinRef).pair Hol.id) h
    exact t

theorem kerr_outer (hx : 2.1 ≤ srad x) : (spinRef, x) ∈ KerrK.outer :=
  ⟨spin_small.trans_lt (by karith),
    (KerrK.rplus_le spinRef).trans_lt (show 2 < srad x by karith [hx])⟩

theorem kerr_turn (hx : 2.1 ≤ srad x) : TurnAt kerr x :=
  turn_of_even (KerrK.rev_bl (kerr_outer hx))
    (KerrK.toric_bl (kerr_outer (by rwa [srad_rev])))
    (KerrK.even_bl (kerr_outer (by rwa [srad_rot, srad_rev])))

theorem kerr_low (hx : 2.1 ≤ srad x) : Low 0 (kerr x).det := by
  have h : (kerr x).det ≠ 0 := (KerrK.metric_bl (kerr_outer hx)).det_ne
  have hp : Price 0 (kerr x)⁻¹ := KerrK.price_inv_bl spin_small hx
  simpa only [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_inv, mul_zero, neg_zero]
    using hp.detZ.inv (by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero h)

end

/-- Common belt geometry, besides symmetry & vacuum hypotheses. -/
structure Lagoon (U : Set (KV 4)) : Prop extends Cove width U where
  lower : ∀ ⦃x⦄, x ∈ U → 2.1 ≤ srad x
  upper : ∀ ⦃x⦄, x ∈ U → Price 0 (srad x)

namespace Belt

theorem reg (h : Belt U g) (c : Lagoon U) : RegularZ width g U :=
  ⟨h.lifts.mono c.toCove.shell, h.hol⟩

theorem restrict {V} (h : Belt U g) (hv : V ⊆ U) : Belt V g where
  symm _ hx := h.symm _ (hv hx)
  toric _ hx := h.toric _ (hv hx)
  rev _ hx := h.rev _ (hv hx)
  lifts := h.lifts.mono hv
  hol _ hx := h.hol _ (hv hx)
  close _ hx := h.close _ (hv hx)
  vacuum _ hx := h.vacuum _ (hv hx)

variable [Gear] (h : Belt U g) (c : Lagoon U)
include h c

theorem cheap (hx : x ∈ U) : Price 0 (g x) :=
  price_of_diff ((h.close _ hx).mono height_price_pos.le) (kerr_price (c.lower hx))

theorem metric (hx : x ∈ U) : EE.Spot.IsMetricAt g x :=
  ⟨niceM_zoom.mpr ⟨_, h.hol x hx⟩, (c.eventually hx).mono h.symm,
    (low_det_stable (kerr_price (c.lower hx)) (kerr_low (c.lower hx))
      ((h.close x hx).high height_price_pos)).ne_zero⟩

end Belt

def twin (g : Pot) (x : KV 4) : KMat 4 4 :=
  g x + turn * g (back x) * turn

theorem twin_turn (h : TurnAt g x) : twin g x = (2:K) • g x := by
  rw [twin, back, h, ← mul_assoc, ← mul_assoc, turn_mul_self, one_mul, mul_assoc, turn_mul_self,
    mul_one, two_smul]

theorem price_turn : Price 0 turn := by
  apply price_matrix_iff.mpr
  intro i j
  rw [turn, Matrix.diagonal_apply]
  split
  · fin_cases i
    · exact Price.one.neg
    · exact .one
    · exact Price.one.neg
    · exact .one
  · exact .zero

theorem twin_cost {f : Pot} {p} (h : Price p (f x - g x))
    (h' : Price p (f (back x) - g (back x))) :
    Price p (twin f x - twin g x) := by
  rw [twin, twin, add_sub_add_comm, ← sub_mul, ← mul_sub]
  exact h.add (by simpa only [zero_add, add_zero] using (price_turn.mul h').mul price_turn)

theorem price_half {v : KMat 4 4} {p} (h : Price p ((2:K) • v)) : Price p v := by
  have a : Price 0 (2:K)⁻¹ := by kgrow []
  simpa only [inv_smul_smul₀ (two_ne_zero (α := K)), zero_add] using a.smul h

namespace ShiftGood
variable {s : Shift} (h : ShiftGood U g s)
include h

theorem twin_cost_shift (hx : x ∈ U) :
    Price (4*T.hVal) ((2:K) • shifted s g x - twin g x) := by
  rw [twin, ← sub_sub]
  exact h.schur _ hx

theorem sym : SymShift U s :=
  ⟨fun t _ hx => h.sta _ hx t, fun z _ hx => h.axial _ hx z, fun _ hx => h.odd _ hx⟩

variable (c : Lagoon U)
include c

theorem reg : RegularZ width s U :=
  ⟨h.lifts.mono c.toCove.shell, h.hol⟩

omit h c in
private theorem gap : width < 2*T.hVal-width := by
  unfold width
  eprice []

variable [Gear]

theorem drift (hx : x ∈ U) : Drift width (2*T.hVal-width) (slide s) x :=
  drift_slide Crest.width_pos.le gap (c.upper hx) (h.hol _ hx)
    (fun _ hy => h.small _ (c.thick hx hy))

theorem drift_neg (hx : x ∈ U) : Drift width (2*T.hVal-width) (slide (-s)) x :=
  drift_slide Crest.width_pos.le gap (c.upper hx) (h.hol _ hx).neg
    (fun _ hy => (h.small _ (c.thick hx hy)).neg)

theorem cancel (hx : x ∈ U) : chart (slide s) (shifted s g) x = g x := by
  have e : (fun y => slide (-s) (slide s y)) =ᶠ[nhdsZ x] fun y => y :=
    (c.eventually hx).mono fun _ hy => h.sym.slide_cancel c.toCove hy
  rw [shifted, ← chart_comp ⟨_, (h.drift_neg c (c.slide_mem _ hx)).hol⟩
    ⟨_, (h.drift c hx).hol⟩, chart_congr e (g' := g) rfl, chart_id]

/-- Circularization preserves belt quality, in particular the
full price of the perturbation despite coarser bounds for the coordinate
change. -/
theorem belt (b : Belt U g) : Belt U (shifted s g) := by
  have f : RegularZ width (slide (-s)) U :=
    ⟨lifts_slide ((h.reg c).lifts.neg), fun _ hx => (h.drift_neg c hx).hol⟩
  have r := regChart f (b.reg c) (c.slide_mem _) (fun _ hx => (h.drift_neg c hx).maps)
  have hol (y) (hy : y ∈ U) : HolAt (slide (-s)) y := ⟨_, f.hol _ hy⟩
  exact {
    symm := fun _ hx => chart_symm (b.symm _ (c.slide_mem _ hx))
    toric := fun _ hx => c.toric hx hol h.sym.neg.slide_time h.sym.neg.slide_axial
      (b.toric _ (c.slide_mem _ hx))
    rev := fun _ hx => c.reversible hx hol (h.sym.neg.slide_rev c.toCove)
      (b.rev _ (c.slide_mem _ hx))
    lifts := r.liftsOn
    hol := r.hol
    vacuum := fun _ hx => chart_vacuum (b.metric c (c.slide_mem _ hx))
      (h.drift_neg c hx).isChart (b.vacuum _ (c.slide_mem _ hx))
    close := fun _ hx => price_half (by
      rw [smul_sub, ← twin_turn (kerr_turn (c.lower hx))]
      exact ((h.twin_cost_shift hx).mono (by eprice [])).sub_trans
        (twin_cost (b.close _ hx) (b.close _ (c.behind hx))))
  }

theorem even (b : Belt U g) (hx : x ∈ U) : EvenAt (shifted s g) x :=
  even_of_turn ((h.belt c b).rev _ hx) ((h.belt c b).toric _ (c.reverse hx))
    (h.circular _ (c.axial _ (c.reverse hx)))

end ShiftGood

/-! ### Polar symmetries and logarithmic projection -/

section
open G.Aurora

def reflectTF : Move := revTF.mulVec

theorem reflectTF_eq (x : KV 4) :
    reflectTF x = vec4 (-x 0) (-x 1) (x 2) (x 3) := by
  funext i
  rw [reflectTF, revTF, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

def reflectY : Move := revY.mulVec

theorem reflectY_eq (x : KV 4) :
    reflectY x = vec4 (x 0) (x 1) (x 2) (-x 3) := by
  funext i
  rw [reflectY, revY, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

private theorem tf_transpose : revTFᵀ = revTF := Matrix.diagonal_transpose _

private theorem tf_mul_self : revTF * revTF = 1 := by
  rw [revTF, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr
  funext i
  fin_cases i <;> simp

private theorem y_transpose : revYᵀ = revY := Matrix.diagonal_transpose _

private theorem y_mul_self : revY * revY = 1 := by
  rw [revY, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr
  funext i
  fin_cases i <;> simp

variable [Gear]

theorem reflectTF_polar (x : KV 4) :
    polar (reflectTF x) = back (polar x) := by
  rw [reflectTF_eq, back_polar]

theorem reflectY_polar (x : KV 4) :
    polar (reflectY x) = rev (back (polar x)) := by
  rw [← reflectTF_polar, ← polar_polarRev, reflectY_eq, reflectTF_eq]
  simp [polarRev]

theorem polar_holAt (x : KV 4) : HolAt polar x := ⟨_, hol_polar x⟩

theorem polar_shift_time (h : ToricAt g (polar x)) (t : K) :
    chart polar g (shiftT t x) = chart polar g x := by
  have hk : ∀ y, HolAt (shiftT t) y := fun _ =>
    (hol_shiftT.comp ((Hol.const t).pair Hol.id) (mapsTo_univ _ _)).atZ .univ
  have v := chart_square (hk x) (hk _) (polar_holAt x) (polar_holAt _)
    (.of_forall (polar_shiftT t)) ((toric_iff.mp h).1 t)
  rw [chart, jac_shiftT] at v
  simpa only [Matrix.transpose_one, one_mul, mul_one] using v

theorem polar_shift_long (h : ToricAt g (polar x)) (z : K) :
    chart polar g (AxK.shiftZ z x) = chart polar g x := by
  have hk : HolAt (AxK.shiftZ z) x :=
    (hol_shiftZ.comp ((Hol.const z).pair Hol.id) (mapsTo_univ _ _)).atZ .univ
  have v := chart_square hk ((hol_rot_const z).atZ .univ) (polar_holAt x) (polar_holAt _)
    (.of_forall (polar_shiftZ z)) ((toric_iff.mp h).2 z)
  rw [chart, jac_shiftZ] at v
  simpa only [Matrix.transpose_one, one_mul, mul_one] using v

theorem polar_indep (c : Lagoon U) (hx : polar x ∈ U) (h : ∀ y ∈ U, ToricAt g y)
    (t φ : K) :
    chart polar g (vec4 t φ (x 2) (x 3)) = chart polar g x := by
  rw [← polar_shift_time (h _ hx) (t - x 0), ← polar_shift_long
    (h _ (show polar (shiftT (t-x 0) x) ∈ U from
      (polar_shiftT ..).symm ▸ c.time _ hx)) (φ - x 1)]
  congr 1
  unfold AxK.shiftZ
  change _ = vec4 (x 0 + _) (x 1 + _) (x 2) (x 3)
  rw [add_sub_cancel, add_sub_cancel]

private theorem polar_back :
    chart reflectTF (chart polar g) x = chart polar (chart back g) x :=
  chart_square (holMul _) holBack (polar_holAt _) (polar_holAt _)
    (.of_forall reflectTF_polar) rfl

theorem polar_tf (h : TurnAt g (polar x)) :
    chart polar g (reflectTF x) = revTF * chart polar g x * revTF := by
  let f := chart polar g
  have t : chart reflectTF f x = f x :=
    polar_back.trans (chart_congr .rfl (turn_iff.mp h))
  rw [reflectTF, chart_transform_iff (jac_mul revTF x), tf_transpose] at t
  · exact t
  · rw [tf_transpose, tf_mul_self]
  · rw [tf_transpose, tf_mul_self]

theorem polar_y (ht : TurnAt g (polar x)) (hr : ReversibleAt g (back (polar x))) :
    chart polar g (reflectY x) = revY * chart polar g x * revY := by
  have h : HolAt rev (back (polar x)) := hol_rev.atZ .univ
  have t : chart reflectY (chart polar g) x = chart polar g x :=
    chart_square (holMul _) (h.comp holBack) (polar_holAt _) (polar_holAt _)
      (.of_forall reflectY_polar)
      ((chart_comp h holBack _).trans ((chart_congr .rfl (reversible_iff.mp hr)).trans
        (turn_iff.mp ht)))
  rw [reflectY, chart_transform_iff (jac_mul revY x), y_transpose] at t
  · exact t
  · rw [y_transpose, y_mul_self]
  · rw [y_transpose, y_mul_self]

private theorem polar_twin (c : Lagoon U) (hx : polar x ∈ U)
    (h : ∀ y ∈ U, ToricAt g y) :
    (2:K) • Crest.project (chart polar g x) = chart polar (twin g) x := by
  have ex : chart polar g (reflectTF x) = chart polar g x := by
    rw [reflectTF_eq]
    exact polar_indep c hx h ..
  have t := polar_back (g := g) (x := x)
  have j : Jac reflectTF x = revTF := jac_mul _ _
  rw [chart, j, ex] at t
  simp only [tf_transpose] at t
  rw [Crest.twice_project, t]
  simp only [chart, twin, jac_back, transpose_turn, mul_add, add_mul]

theorem project_cost (c : Lagoon U) (hx : polar x ∈ U) (h : ∀ y ∈ U, ToricAt g y)
    (hj : Price 0 (Jac polar x)) {f : Pot} {p}
    (hp : Price p ((2:K) • f (polar x) - twin g (polar x))) :
    Price p (chart polar f x - Crest.project (chart polar g x)) := by
  apply price_half
  rw [smul_sub, polar_twin c hx h]
  unfold chart
  simpa only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, zero_add, add_zero]
    using ((hj.transposeZ).mul hp).mul hj

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
