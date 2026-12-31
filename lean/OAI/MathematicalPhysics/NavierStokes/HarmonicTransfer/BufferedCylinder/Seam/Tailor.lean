module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.ReadingSnapshotsInPlayCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Seam.Rectangle.SeamPrimitive
public import OAI.Analysis.AsymptoticField.ConormalBounds.Extras
import OAI.Analysis.AsymptoticField.SpatialIntegral.Embedding
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Wire issuance

In the seam of II §RT we need two transfers, at visits to a loop
(compensating changes of twist at tiny clock) and at the actual
launch to the deep tail. Here: produce the basic packet in the
generality of the former, with horizontal frame translation and no
symmetry hypothesis. Relate to the centered formulas of the launch.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

open OAI.Analysis

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Seam

open AsymptoticField Raw.Proof
open Set Metric Filter Function Matrix
open scoped Topology FastCol Matrix.Norms.Elementwise

variable [AsymptoticField.Scale]

variable {T : Tube} {x : AsymptoticField.AsymptoticVector3}

/-! ## Support geometry -/

variable [Params]

lemma R_one (h : T.Ready) : 1 ≤ AsymptoticField.fixed T.R :=
  AsymptoticField.fixed_one (𝕜 := ℝ) ▸ AsymptoticField.fixed_le.mpr h.large

lemma wide (h : T.Ready) : 1 ≤ edge T :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (R_one h)

omit [Params] in
lemma edge_norm (T : Tube) : ‖edge T‖ ≤ 1 := by
  rw [edge, norm_mul]
  exact ProductBound.le_one (by norm_num) (norm_nonneg _) (AsymptoticField.norm_fixed_le _)

omit [Params] in
lemma near_coord {x y : AsymptoticField.AsymptoticVector3}
    (h : ‖y - x‖ < 1) (i) : |y i| < |x i| + 0.1 := by
  rw [← sub_lt_iff_lt_add']
  have hn : ‖|y i| - |x i|‖ < 1 :=
    ((norm_abs_sub_abs ..).trans (norm_le_pi_norm (y - x) i)).trans_lt h
  exact AsymptoticField.col_lt (by norm_num) (hn.trans_eq (by norm_num))

lemma slot (h : T.Ready) {x y : AsymptoticField.AsymptoticVector3} (hx : x ∈ T.marked)
    (hxy : ‖y - x‖ < 1) (hz : y 2 = x 2) :
    y ∈ Rectangle.box (edge T - 0.1) := by
  have he : AsymptoticField.fixed T.R + 0.1 ≤ edge T - 0.1 := by
    rw [le_sub_iff_add_le, add_assoc, ← le_sub_iff_add_le', edge, ← sub_one_mul,
      show (1.2 : 𝓡) - 1 = 0.1 + 0.1 by norm_num]
    exact le_mul_of_one_le_right (by norm_num) (R_one h)
  have hi (i) (hi : x i ^ 2 ≤ radSq x) : |y i| ≤ edge T - 0.1 :=
    (near_coord hxy i).le.trans ((add_le_add_left (abs_le_of_sq_le_sq
      (hi.trans hx.1.2) (zero_le_one.trans (R_one h))) _).trans he)
  exact ⟨hi _ (by rw [radSq_eq]; exact le_add_of_nonneg_right (sq_nonneg _)),
    hi _ (by rw [radSq_eq]; exact le_add_of_nonneg_left (sq_nonneg _)),
    by rw [hz]; exact hx.1.1⟩

omit [Params] in
lemma inset {e : 𝓡} : Rectangle.box (e - 0.1) ⊆ Rectangle.box e :=
  let he := (Rectangle.gap e).le
  fun _ hx => ⟨hx.1.trans he, hx.2.1.trans he, hx.2.2⟩

lemma fits (h : T.Ready) (hx : |x 0| ≤ edge T + 0.1)
    (hy : |x 1| ≤ edge T + 0.1) : radSq x ≤ (2 * AsymptoticField.fixed T.R) ^ 2 := by
  have he : edge T + 0.1 ≤ 1.3 * AsymptoticField.fixed T.R := by
    rw [← le_sub_iff_add_le', edge, ← sub_mul, show (1.3 : 𝓡) - 1.2 = 0.1 by norm_num]
    exact le_mul_of_one_le_right (by norm_num) (R_one h)
  rw [radSq_eq]
  apply (add_le_add (sq_le_sq.mpr ((hx.trans he).trans (le_abs_self _)))
    (sq_le_sq.mpr ((hy.trans he).trans (le_abs_self _)))).trans
  rw [mul_pow, mul_pow, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

lemma box_subset (h : T.Ready) : Rectangle.box (edge T) ⊆ Wire.box T :=
  let hu : edge T ≤ edge T + 0.1 := le_add_of_nonneg_right (by norm_num)
  fun _ hx => ⟨hx.2.2, fits h (hx.1.trans hu) (hx.2.1.trans hu)⟩

/-! ## Normalization by radius -/

private lemma len_pos' (x) : 0 < radSq x + dscale (-250) ^ 2 :=
  add_pos_of_nonneg_of_pos (radSq_nonneg _) (pow_pos (AsymptoticField.cpowN_pos _) _)

lemma len_pos (x) : 0 < Wire.length x := AsymptoticField.csqrt_pos.mpr (len_pos' x)

lemma len_norm (x) : ‖Wire.length x‖ = max ‖hor x‖ (dn (-250)) := by
  rw [Wire.length, AsymptoticField.norm_csqrt (len_pos' x).le,
    AsymptoticField.norm_add_of_nonneg (radSq_nonneg _) (sq_nonneg _),
    norm_pow, norm_radSq, show ‖dscale (-250)‖ = dn (-250) from AsymptoticField.norm_cpowN _,
    Real.sqrt_monotone.map_max, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

lemma length_disc {y : 𝓡 → AsymptoticField.AsymptoticVector3} (hy : Disc y)
    (hb : ∀ z, ‖z‖ < 1 → ‖hor (y z)‖ ≤ ‖Wire.length (y 0)‖) :
    Disc (fun z => Wire.length (y z)) ∧ Disc (fun z => (Wire.length (y z))⁻¹) := by
  have bd (z) (hz : ‖z‖ < 1) : ‖Wire.length (y z)‖ ≤ ‖Wire.length (y 0)‖ := by
    rw [len_norm]
    exact max_le (hb z hz) (by rw [len_norm]; exact le_max_right ..)
  have d : Disc (fun z => Wire.length (y z)) := by
    apply Disc.csqrt _ (len_pos' _)
    · intro z hz
      simpa only [Wire.length, AsymptoticField.norm_csqrt (len_pos' _).le,
        Real.sqrt_le_sqrt_iff (norm_nonneg _)] using bd z hz
    · simp only [radSq_eq]
      exact (((hy.apply _).pow 2).add ((hy.apply _).pow 2)).add (Disc.const _)
  exact ⟨d, d.inv_of_norm_le bd⟩

omit [Params] in
lemma dress_disc {r : 𝓡 → Raw}
    {p : 𝓡 → AsymptoticField.AsymptoticVector3 → AsymptoticField.AsymptoticVector3}
    {k g : 𝓡 → AsymptoticField.AsymptoticVector3 → 𝓡} {x : 𝓡 → AsymptoticField.AsymptoticVector3}
    (hr : Disc (fun z => r z (x z))) (hp : Disc (fun z => p z (x z)))
    (hk : Disc (fun z => k z (x z)) ∧ Disc (fun z => (k z (x z))⁻¹))
    (hg : Disc (fun z => g z (x z))) :
    Disc (fun z => (Wire.dress (r z) (p z) (k z) (g z)).pack (x z)) :=
  hr.prodMk (hp.prodMk (((hr.snd.snd.pow 2).mul hk.1).prodMk
    ((hk.2.smul hr.snd.fst).prodMk (((Disc.const _).sub hg).sub (Disc.const _)))))

/-! ## A fixed state -/

/-- A state at a valid phase, with an associated wire. -/
structure Snapshot where
  tube : Tube
  s : Straight
  X : State
  δ : 𝓡
  good : State.Good tube s X
  phase : δ ∈ phases

namespace Snapshot

variable (q : Snapshot)

abbrev f := still q.tube q.X q.δ
abbrev raw := view q.tube q.X q.δ
def impulse := Rectangle.momentum (edge q.tube) q.raw.ω

/-- Undo the frame shift; identity elsewhere. -/
def back (x : AsymptoticField.AsymptoticVector3) := x -
    q.tube.space.indicator (fun y => inj2 (q.f.C y)) x

def k (x) := Wire.length (q.back x)
def g (x) := q.s.g (q.back x)

def wire := Wire.dress q.raw q.impulse q.k q.g

/-! ## Undoing the section shift -/

lemma ready : q.tube.Ready := q.good.ready
lemma hs : q.s.Good q.tube := q.good.straight

lemma dom (hx : x ∈ q.tube.space) : (q.δ, x) ∈ q.tube.dom := ⟨q.phase, hx⟩

lemma S_axial (x) : q.f.S x 2 = x 2 := by
  change x 2 + inj2 _ 2 = _
  simp

lemma back_eq (hx : x ∈ q.tube.space) :
    q.back x = x - inj2 (q.f.C x) := by
  rw [back, indicator_of_mem hx]

lemma holds (hx : q.back x ∈ q.tube.marked) : x ∈ q.tube.space := by
  by_contra hn
  rw [back, indicator_of_notMem hn, sub_zero] at hx
  exact hn (Tube.marked_subset hx)

lemma k_pos (y) : 0 < q.k y := len_pos _

variable [FarApart]

lemma fg : Dynamics.FG q.f q.s := still_good q.good q.phase

lemma S_near (hx : x ∈ q.tube.space) : ‖q.f.S x - x‖ < 1 := by
  change ‖x + inj2 (q.f.C x) - x‖ < 1
  simpa using q.fg.C_lt hx

lemma left (hx : x ∈ q.tube.space) : q.back (q.f.S x) = x :=
  (q.back_eq (q.fg.shift_mem hx)).trans (q.fg.unshift hx)

lemma inverse (hx : x ∈ q.tube.space) :
    q.back x ∈ q.tube.space ∧ q.f.S (q.back x) = x := by
  have h : x ∈ q.f.S '' q.tube.space := q.fg.bij_shiftX.surjOn hx
  obtain ⟨y, hy, rfl⟩ := h
  rw [q.left hy]
  exact ⟨hy, rfl⟩

lemma sits : q.f.S '' q.tube.marked ⊆ Rectangle.box (edge q.tube - 0.1) := by
  rintro _ ⟨x, hx, rfl⟩
  exact slot q.ready hx (q.S_near (Tube.marked_subset hx)) (q.S_axial x)

lemma J_norm (hx : x ∈ q.tube.space) (v : AsymptoticField.AsymptoticVector3) :
    ‖q.f.J x *ᵥ v‖ = ‖v‖ :=
  (q.fg.shift_ortho hx).mat v

lemma J_axial (hx : x ∈ q.tube.space) (v : AsymptoticField.AsymptoticVector3) :
    (q.f.J x *ᵥ v) 2 = v 2 := by
  change (AsymptoticField.jacobianWithin univ q.f.shiftX x *ᵥ v) 2 = _
  rw [AsymptoticField.jacobianWithin_mulVec, q.fg.shift_dirDerivWithin hx]
  simp

lemma floor (hx : x ∈ q.tube.marked) : dn (-250) ≤ q.tube.radius x :=
  (show dn (-250) ≤ dn (-200) by tfast).trans (q.ready.ell_lb (Tube.marked_subset hx).1)

lemma k_norm (hx : x ∈ q.tube.marked) : ‖q.k (q.f.S x)‖ = q.tube.radius x := by
  rw [k, q.left (Tube.marked_subset hx),
    len_norm, hx.2.2, max_eq_left (q.floor hx)]

variable [PhysicalAPI]

/-! ## The packet and its impulse -/

lemma bounds : q.f.Bounds := still_bounds q.good q.phase
lemma window : q.raw.Window (dn 500) := q.bounds.window

lemma active (h : ¬ (q.raw x = 0 ∧ q.g x = 0)) :
    x ∈ q.f.S '' q.tube.marked := by
  by_cases hg : q.g x = 0
  · exact q.bounds.support (fun hr => h ⟨hr, hg⟩)
  · have hm := q.hs.g.support hg
    exact ⟨_, hm, (q.inverse (q.holds hm)).2⟩

lemma input : Rectangle.Input (edge q.tube) q.raw.ω where
  wide := wide q.ready
  bound := edge_norm q.tube
  support _ hn := q.sits (q.bounds.support (fun h => hn (congrArg Prod.fst h)))
  reg := q.window.reg.fst
  div := q.window.div

lemma support_mom : support q.impulse ⊆ Rectangle.box (edge q.tube) :=
  q.input.support_mom

lemma support_wire : support q.wire.pack ⊆ Wire.box q.tube := by
  intro x hx
  apply box_subset q.ready
  by_cases hm : q.impulse x = 0
  · apply inset (q.sits (q.active _))
    rintro ⟨hr, hg⟩
    apply hx
    simp [wire, Wire.pack, Wire.dress, Raw.a, Raw.W, hr, hm, hg]
  · exact q.support_mom hm

/-! ## Pointwise estimates -/

lemma raw_S (hx : x ∈ q.tube.space) :
    q.raw (q.f.S x) = (q.f.J x *ᵥ q.f.w x, q.f.J x *ᵥ q.f.m x, q.f.a x) :=
  q.bounds.raw_S hx

lemma raw_norm (y) : ‖q.raw y‖ ≤ dn 1e-22 := by
  by_cases h : q.raw y = 0
  · rw [h, norm_zero]; exact (Real.exp_pos _).le
  obtain ⟨x, hx, rfl⟩ := q.bounds.support h
  have hs := Tube.marked_subset hx
  rw [q.raw_S hs, Prod.norm_def, Prod.norm_def, q.J_norm hs, q.J_norm hs]
  exact (q.fg.st.jet (q.dom hs)).snd.norm

lemma safe (y) (ha : q.raw.a y ≠ 0) :
    dn (-250) ≤ ‖q.raw.W y‖ ∧ 1 - q.g y = 0 := by
  obtain ⟨x, hx, rfl⟩ := q.bounds.support (show q.raw y ≠ 0 from
    fun h => ha (congrArg (fun p => p.2.2) h))
  have hs := Tube.marked_subset hx
  rw [Raw.a, q.raw_S hs] at ha
  rw [Raw.W, q.raw_S hs, q.J_norm hs, g, q.left hs]
  have g := q.fg.guard hs ha
  exact ⟨(q.floor hx).trans_eq (q.fg.m_eq hs g).symm, sub_eq_zero.mpr g.symm⟩

lemma normalized (y) : max ‖q.wire.tangent y‖ ‖q.wire.guard y‖ = 1 := by
  change max ‖(q.k y)⁻¹ • q.raw.W y‖ ‖1 - q.g y‖ = _
  by_cases h : q.raw y = 0 ∧ q.g y = 0
  · simp [Raw.W, h.1, h.2]
  obtain ⟨x, hx, rfl⟩ := q.active h
  have hs := Tube.marked_subset hx
  have hr := q.ready.radius_pos hs
  rw [g, q.left hs]
  rw [norm_smul, norm_inv, q.k_norm hx, Raw.W, q.raw_S hs, q.J_norm hs]
  rcases (q.hs.guard x).eq_or_lt with e | e
  · have hm : ‖q.f.m x‖ = q.tube.radius x := q.fg.st.tangent_eq (q.dom hs) e
    rw [hm, inv_mul_cancel₀ hr.ne', max_eq_left (AsymptoticField.um_sub norm_one.le e.le)]
  · rw [AsymptoticField.um_sub_eq_left (e.trans_eq norm_one.symm), norm_one, max_eq_right]
    rw [inv_mul_le_iff₀ hr, mul_one]
    exact q.fg.st.tangent_le (q.dom hs)

lemma shallow {y} (hy : y ∈ q.tube.space) :
    ‖q.raw.ω y 2‖ ≤ Wire.slope q.tube y ∧
    ‖q.wire.tangent y 2‖ ≤ Wire.slope q.tube y := by
  have hc : 0 ≤ q.tube.depthCost y :=
    mul_nonneg (zero_le_one.trans (q.ready.charge_lb hy.1)) (Real.sqrt_nonneg _)
  change _ ∧ ‖(q.k y)⁻¹ • q.raw.W y 2‖ ≤ _
  by_cases h : q.raw y = 0
  · have hs : 0 ≤ Wire.slope q.tube y :=
      div_nonneg (Real.exp_pos _).le hc
    simpa [Raw.ω, Raw.W, h] using hs
  obtain ⟨x, hx, rfl⟩ := q.bounds.support h
  have hs := Tube.marked_subset hx
  have hr := q.ready.radius_pos hs
  have e : q.tube.depthCost (q.f.S x) = q.tube.depthCost x := by
    simp only [Tube.depthCost, Tube.depth, q.S_axial]
  rw [e] at hc
  have hl : dn (-0.04) ≤ dn (-0.002) := by tfast
  rw [Wire.slope, e, norm_smul, norm_inv, q.k_norm hx, Raw.ω, Raw.W, q.raw_S hs]
  dsimp only
  rw [q.J_axial hs, q.J_axial hs, inv_mul_le_iff₀ hr, ← mul_div_assoc]
  exact ⟨(q.fg.strip_w hs).vert.trans (div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (Real.exp_pos _).le (q.ready.ell_le hs.1)).trans hl) hc),
    (q.fg.strip_m hs).vert.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl hr.le) hc)⟩

lemma weight (y) : ‖q.wire.weight y‖ ≤ dn 5 := by
  change ‖(q.raw.a y) ^ 2 * q.k y‖ ≤ _
  by_cases h : q.raw y = 0
  · simpa [Raw.a, h] using (Real.exp_pos _).le
  have hr : ‖q.raw.a y‖ ≤ dn 1e-22 :=
    (norm_snd_le _).trans ((norm_snd_le _).trans (q.raw_norm y))
  obtain ⟨x, hx, rfl⟩ := q.bounds.support h
  rw [norm_mul, norm_pow, q.k_norm hx]
  exact (mul_le_of_le_one_right (sq_nonneg _)
    (q.ready.ell_le (Tube.marked_subset hx).1)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hr _).trans (by tfast))

/-! ## Jet bounds from analyticity -/

lemma wire_ni : AsymptoticField.NearlyInternal q.wire.pack := by
  have hb : AsymptoticField.NearlyInternalOn q.back q.tube.space :=
    (NearlyInternalOn.id.sub (q.fg.field_C.slice.ni.clm inj2)).congr
      (fun _ hx => q.back_eq hx)
  have hk : AsymptoticField.NearlyInternalOn q.k q.tube.space :=
    ((ni_radSq.add (.const _)).csqrt).after hb
  have hg : AsymptoticField.NearlyInternalOn q.g q.tube.space := q.hs.g.reg.ni.after hb
  have hr := q.window.reg.ni.onSet (S := q.tube.space)
  have hp := q.input.regMom.ni.onSet (S := q.tube.space)
  refine (IsChange.spaceable_of_support q.tube.openRep_space (kSet_cylinder ..)
    (Wire.box_space _) ?_ q.support_wire).ni
  exact hr.prod (hp.prod (((hr.snd.snd.pow 2).mul hk).prod
    (((hk.inv (fun y _ => (q.k_pos y).ne')).smul hr.snd.fst).prod
      (((NearlyInternalOn.const _).sub hg).sub (.const _)))))

abbrev P := {v : AsymptoticField.AsymptoticVector3 | ‖v‖ ≤ dn (-1000)}

omit [FarApart] [PhysicalAPI] in
private lemma region : DiscRegion 𝓡 univ P := .univ_norm (Real.exp_pos _)

lemma raw_disc : DiscMap 𝓡 univ P q.raw (dn 1e-22) := by
  have h : P ⊆ closedBall 0 (dn 500)⁻¹ := fun _ hv =>
    mem_closedBall_zero_iff.mpr (le_trans hv (by tfast))
  exact (DiscMap.of_cjet region q.window.reg
    (fun x _ => (q.window.jetNorm x).mono_set h)).rebind region fun x _ => q.raw_norm x

lemma raw_jet (x) : AsymptoticField.JetBound P q.raw x (dn 1e-22) :=
  q.raw_disc.cjet region q.window.reg.ni (mem_univ _)

lemma mom_jet (x) : AsymptoticField.JetBound P q.impulse x (dn 1e-22) :=
  q.input.jet (by tfast) (fun y => (q.raw_jet y).fst) x

lemma pack_norm (y) : ‖q.wire.pack y‖ ≤ dn 5 := by
  have hs : dn 1e-22 ≤ dn 5 := by tfast
  have hl : 1 ≤ dn 5 := by tfast
  obtain ⟨ht, hg⟩ := max_le_iff.mp (q.normalized y).le
  have hm : ‖q.wire.guard y - 1‖ ≤ 1 := AsymptoticField.um_sub hg norm_one.le
  exact max_le ((q.raw_norm _).trans hs)
    (max_le ((q.mom_jet _).norm.trans hs)
      (max_le (q.weight _) (max_le (ht.trans hl) (hm.trans hl))))

variable {v : AsymptoticField.AsymptoticVector3}

section
omit [PhysicalAPI]

/-- The back shift itself preserves tiny plots by the isometry of the frame shift. -/
private lemma back_disc (hx : x ∈ q.tube.space) (hv : v ∈ P) :
    WDisc (q.back x) (dn (-300)) (fun z => q.back (x + z • v)) := by
  have h : ‖v‖ ≤ dn (-300) := le_trans hv (by tfast)
  have hx' := WDisc.line x h
  have hy z (hz : ‖z‖ < 1) : x + z • v ∈ q.tube.space :=
    Tube.space_near hx ((hx'.width hz).trans_lt (by tfast))
  refine ⟨by simp, ?_, ?_⟩
  · have hp : ‖((0 : 𝓡), v)‖ ≤ dn (-300) := max_le (by rw [norm_zero]; tfast) h
    have d := Dynamics.tame_line q.fg.field_C.tame (q.dom hx) hp
    simp only [Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero] at d
    exact (hx'.disc.sub (d.map inj2)).congr fun z hz => (q.back_eq (hy z hz)).symm
  · intro z hz
    obtain ⟨a, e⟩ := q.inverse hx
    obtain ⟨b, f⟩ := q.inverse (hy z hz)
    have eq : ‖q.f.S _ - q.f.S _‖ = _ := q.fg.shift_iso b a
    rw [← eq, f, e]
    exact hx'.width hz

/-- Evaluate the initial multiplier along such plots. -/
private lemma guard_disc (hx : x ∈ q.tube.space)
    {p} (d : WDisc x (dn (-300)) p) : Disc (fun z => q.s.g (p z)) := by
  have hr : 0 < dn (-300) := Real.exp_pos _
  refine DiscMap.rigOn_ball (A := 1) ?_ hr d.disc fun z hz =>
    mem_ball_iff_norm.mpr (d.lt hr hz)
  intro y hy v hv
  have hm := Tube.space_near hx ((mem_ball_iff_norm.mp hy).trans (by tfast))
  exact Dynamics.tame_map q.hs.g.tame (fun _ _ => q.hs.guard _) (q.dom hm)
    (v := (0, v)) (mem_closedBall_zero_iff.mpr (max_le (norm_zero.trans_le hr.le) hv))

end

private lemma local_disc (hx : x ∈ q.tube.space) (hv : v ∈ P) :
    Disc (fun z => q.wire.pack (x + z • v)) := by
  let y (z : 𝓡) := x + z • v
  have dm : Disc (fun z => q.impulse (y z)) :=
    (DiscMap.of_cjet region q.input.regMom (fun x _ => q.mom_jet x) (mem_univ x) hv).disc
  let p z := q.back (y z)
  have dp : WDisc _ _ p := q.back_disc hx hv
  refine dress_disc (x := y) (k := fun _ => q.k) (g := fun _ => q.g)
    (r := fun _ => q.raw) (p := fun _ => q.impulse)
    (q.raw_disc (mem_univ x) hv).disc dm (length_disc dp.disc ?_) ?_
  · intro z h
    change ‖hor (p z)‖ ≤ ‖Wire.length (p 0)‖
    rw [len_norm, dp.center]
    exact AsymptoticField.um_pass (by
      rw [← map_sub]
      exact le_max_of_le_right ((norm_hor_le _).trans ((dp.width h).trans (by tfast))))
      (le_max_left ..)
  · exact q.guard_disc (q.inverse hx).1 dp

lemma pack_disc : DiscMap 𝓡 univ P q.wire.pack (dn 5) := by
  intro x _ v hv
  refine Disc.bdisc ?_ (fun _ _ => q.pack_norm _)
  by_cases hx : x ∈ q.tube.space
  · exact q.local_disc hx hv
  apply (Disc.const 0).congr
  intro z hz
  symm
  by_contra hn
  apply hx
  refine Tube.space_near (Wire.box_space _ (q.support_wire hn)) ?_
  rw [norm_sub_rev]
  exact ((WDisc.line x hv).width hz).trans_lt (by tfast)

theorem wire_good : q.wire.Good q.tube where
  reg := q.pack_disc.regOn region q.wire_ni
  support := q.support_wire
  jet x := (q.pack_disc.cjet region q.wire_ni (mem_univ x)).mono_set
    (fun _ => mem_closedBall_zero_iff.mp)
  curl := q.input.curl
  compatible x := by
    simp [wire, Wire.dress, smul_smul, (q.k_pos x).ne']
  nonneg x := mul_nonneg (sq_nonneg _) (q.k_pos x).le
  safe := q.safe
  inactive x h := by
    change (q.wire.raw.a x) ^ 2 * _ = _
    simp [h]
  norm := q.normalized
  omega x := (q.raw_jet x).fst.norm.trans (by tfast)
  mom x := (q.mom_jet x).norm.trans (by tfast)
  shallow_omega h := (q.shallow h).1
  shallow_tangent h := (q.shallow h).2

/-! ## Centered formula -/

lemma impulse_eq (σ : Symmetric q.tube q.X) (x) :
    q.impulse x = ![0, 0, Wire.axialPotential q.tube q.raw x] :=
  Rectangle.Input.horizontal (fun x => (σ.horizontal q.good q.phase x).1) x

omit [FarApart] [PhysicalAPI] in
lemma dress_eq (σ : Symmetric q.tube q.X) :
    q.wire = Wire.dress q.raw q.impulse Wire.length q.s.g := by
  have eb (x) : q.back x = x := by
    by_cases hx : x ∈ q.tube.space
    · have he : q.f.C x = 0 := σ.center q.good q.phase hx
      rw [q.back_eq hx, he, map_zero, sub_zero]
    · rw [back, indicator_of_notMem hx, sub_zero]
  have ek : q.k = Wire.length := by funext x; rw [k, eb]
  have eg : q.g = q.s.g := by funext x; rw [g, eb]
  rw [wire, ek, eg]

lemma centered (σ : Symmetric q.tube q.X) :
    q.wire = Wire.centered q.tube q.s q.raw := by
  rw [q.dress_eq σ, funext (q.impulse_eq σ)]
  rfl

end Snapshot

end HarmonicTransfer.BufferedCylinder.Seam

end

end OAI.MathematicalPhysics.NavierStokes
