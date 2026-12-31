module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.LocalizedIterationEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxialFourierMultipliers
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Flat-wall vacuum construction

The flat reduced potential is a multiplier `Flat.wall` in z, applied per
label to the primitive flat flux, and with carrier normalization (a factor
`cr⁻¹` on input and on output). For the exterior raw (not reduced)
potential, the multiplier is just `Flat.amp`, applied to the raw flux.
We use this to build the vacuum operators and verify the hypotheses of the
graph iteration. We also pursue global bounds in coarse norms, without
using any carrier structure. This both furnishes the bounds part of
those hypotheses and allows insertion of startup weights.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ExteriorPotential

open Analysis.AsymptoticField Filter Set Topology Packet
open scoped FastPack

section
variable [Scale] [ExRad]

open Axial (OrderZero line regular_line dirDerivWithin_line)
open Label (cr m)

namespace Op

abbrev wall (s : Side) (i : Label) := Flat.wall s ExRad.R Λ (m i)
abbrev raw (i : Label) := Flat.amp .outer ExRad.R Λ (m i) (1 / 2)

theorem wall_order (s i) : OrderZero (wall s i) (if m i = 0 then ‖Λ‖ else 1) :=
  .of_jet (Flat.test_wall good s (m i)) fun k =>
    (Flat.cjet_wall_crude good s (m i) k).mono_set
      fun _ hv => le_trans hv (Flat.norm_le_width ..)

theorem outer_amp_jet (m : ℤ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ Flat.width .outer ExRad.R k}
      (Flat.amp .outer ExRad.R Λ m (1 / 2)) k 1 :=
  (Flat.cjet_amp good .outer m (good.wall .outer) k).right fun _ hv =>
    ⟨by rw [mem_ofPred, norm_zero, Flat.reach]; positivity, hv⟩

theorem raw_order (i) : OrderZero (raw i) 1 :=
  .of_jet ((Flat.testOn_amp good .outer (m i)).test (good.wall .outer)) fun k =>
    (outer_amp_jet _ k).mono_set fun _ hv => le_trans hv (Flat.norm_le_width ..)

variable {τ : Tile 𝓡}

def phi (s : Side) (i : Label) : TrigonometricField
    (τ.prod zTile) →L[𝓒] TrigonometricField (τ.prod zTile) :=
  ((cr i)⁻¹) ^ 2 • (wall_order s i).clm

def psi (i : Label) : TrigonometricField
    (τ.prod zTile) →L[𝓒] TrigonometricField (τ.prod zTile) := (raw_order i).clm

theorem phi_eq (s i) (f : TrigonometricField (τ.prod zTile)) :
    phi s i f = ((cr i)⁻¹) ^ 2 • (wall_order s i).clm f := rfl

theorem norm_phi (s i) (f : TrigonometricField (τ.prod zTile)) : ‖phi s i f‖ ≤ ‖Λ‖ * ‖f‖ := by
  have h : (if m i = 0 then ‖Λ‖ else 1) ≤ ‖Λ‖ := by split; exact le_rfl; trop []
  rw [phi_eq]
  trop [h, (wall_order s i).norm_clm f, Label.one_le_norm_cr i]

theorem norm_psi (i) (f : TrigonometricField (τ.prod zTile)) :
    ‖psi i f‖ ≤ 1 * ‖f‖ := (raw_order i).norm_clm f

theorem phi_apply (s i) (f : TrigonometricField (τ.prod zTile)) {t} (ht : t ∈ τ.dom) (z) :
    phi s i f (t, z) = ((cr i)⁻¹) ^ 2 * cmul (wall s i) (line t f) z := by
  rw [phi_eq, TrigonometricField.smul_apply, (wall_order s i).clm_apply f (x := (t, z)) ⟨ht, trivial⟩]
  rfl

theorem psi_apply (i) (f : TrigonometricField (τ.prod zTile)) {t} (ht : t ∈ τ.dom) (z) :
    psi i f (t, z) = cmul (raw i) (line t f) z :=
  (raw_order i).clm_apply f (x := (t, z)) ⟨ht, trivial⟩

theorem build : ∃ _ : Vacuum, MulAPI := by
  let p {τ : Tile 𝓡} (s) : Sheet τ →L[𝓒] Sheet τ :=
    Pack.diag (phi s) (norm_nonneg _) (norm_phi s)
  let q {τ : Tile 𝓡} : Sheet τ →L[𝓒] Sheet τ :=
    (Pack.diag psi zero_le_one norm_psi).comp red
  let : Vacuum := ⟨p, q⟩
  exact ⟨inferInstance,
    (fun {_} s f i {_} ht z => phi_apply s i (f i) ht z),
    (fun {_} f i {_} ht z => psi_apply i (red f i) ht z)⟩

section
variable [Vacuum] [MulAPI]

theorem flatPot_eq (s) (f : Sheet τ) (i) : flatPot s f i = phi s i (f i) :=
  TrigonometricField.ext fun x hx =>
    (flatPot_apply s f i hx.1 x.2).trans (phi_apply s i (f i) hx.1 x.2).symm

theorem flatPotOut_eq (f : Sheet τ) (i) : flatPotOut f i = psi i (red f i) :=
  TrigonometricField.ext fun x hx =>
    (flatPotOut_apply f i hx.1 x.2).trans (psi_apply i (red f i) hx.1 x.2).symm

end

/-! ## Exterior reduction -/

private theorem wall_dzz {i} (hi : m i = 0) (k : 𝓡) :
    cI * (↑(1 : 𝓡) : 𝓒) * k * (cI * ↑(1 : 𝓡) * k * raw i k) = wall .outer i k := by
  rw [raw, wall, hi, Flat.wall_outer_mean good]
  simp only [map_one, mul_one]
  rw [← mul_assoc, ← sq, mul_pow, cI_sq, neg_one_mul]

private theorem cmul_raw_dzz {i} (hi : m i = 0) (f : TrigonometricField (τ.prod zTile)) {t}
    (ht : t ∈ τ.dom) :
    cmul (raw i) (line t (TrigonometricField.dz (TrigonometricField.dz f))) =
      cmul (wall .outer i) (line t f) := by
  have hm := (raw_order i).test
  have hm' : Test (fun k : 𝓡 => cI * ↑(1 : 𝓡) * k * raw i k) := by
    simp only [mul_assoc (cI * _) _ _]
    exact hm.x_mul.const_mul _
  rw [← dirDerivWithin_line ht, cmul_dirDerivWithin hm
    (regular_line ht _), ← dirDerivWithin_line ht, cmul_dirDerivWithin hm' (regular_line ht _)]
  simp only [wall_dzz hi]

private theorem mean_reduce {i} (hi : m i = 0) (f : TrigonometricField (τ.prod zTile)) :
    (cr i)⁻¹ • TrigonometricField.dz
      (psi i ((cr i)⁻¹ • TrigonometricField.dz f)) = phi .outer i f := by
  have hdz : TrigonometricField.dz (psi i (TrigonometricField.dz f)) =
    psi i (TrigonometricField.dz (TrigonometricField.dz f)) :=
    (raw_order i).pd_clm _ _
  rw [map_smul, map_smul, hdz, smul_smul, ← sq]
  refine TrigonometricField.ext ?_
  rintro ⟨t, z⟩ hx
  rw [TrigonometricField.smul_apply, psi_apply _ _ hx.1, phi_apply _ _ _ hx.1, cmul_raw_dzz hi f hx.1]
  rfl

private theorem pane_reduce {i} (hi : m i ≠ 0) (f : TrigonometricField (τ.prod zTile)) :
    psi i f = phi .outer i f := by
  have hc : cr i = 1 := by simp [cr, hi]
  have he : wall .outer i = raw i := funext (Flat.wall_nonzero_mode good .outer hi)
  refine TrigonometricField.ext ?_
  rintro ⟨t, z⟩ hx
  rw [psi_apply _ _ hx.1, phi_apply _ _ _ hx.1, he, hc, inv_one, one_pow, one_mul]

private theorem red_psi [Vacuum] [MulAPI] (f : Sheet τ) :
    red (flatPotOut f) = flatPot .outer f := by
  refine Pack.ext fun i => ?_
  rw [red_apply, flatPotOut_eq, flatPot_eq, red_apply]
  split
  · exact mean_reduce ‹_› _
  · exact pane_reduce ‹_› _

/-! ## Reality and bounds -/

private theorem star_phi (s i) (f : TrigonometricField (τ.prod zTile)) :
    phi s i (star f) = star (phi s (-i) f) := by
  have he : (fun k => star (wall s i (-k))) = wall s (-i) := by
    funext k
    rw [wall, Flat.star_wall, wall, map_neg, ← Flat.wall_symm _ _ _ _ (-k), neg_neg]
  rw [phi_eq, phi_eq, (wall_order s i).clm_star (wall_order s (-i)).toSafe (congrFun he)]
  simp

private theorem star_psi (i) (f : TrigonometricField (τ.prod zTile)) :
    psi i (star f) = star (psi (-i) f) := by
  have he : (fun k => star (raw i (-k))) = raw (-i) := by
    funext k
    rw [raw, Flat.star_amp, raw, map_neg, ← Flat.amp_symm _ _ _ _ _ (-k), neg_neg]
  exact (raw_order i).clm_star (raw_order (-i)).toSafe (congrFun he) f

end Op
end

/-! ## Coarse weighted estimates -/

variable [Scale]

namespace Coarse

def scope (τ : Tile 𝓡) (v : 𝓡 × 𝓡 → Wt) : Scope τ where
  R := univ
  w := v
  admits _ := True
  closure := by constructor <;> intros <;> trivial

variable {τ : Tile 𝓡}

abbrev E (v) := (scope τ v).Bnd

/-- A startup weight compatible with coarse differentiation. We
allow general time weights on the standard slab by interpolation
at the field cap. On more general time tiles use weight one. -/
structure Weight (τ : Tile 𝓡) (v : 𝓡 × 𝓡 → Wt) : Prop where
  time : WeightOK v
  pd {f : Sheet τ} {a : ℝ} {d} :
    WOver f v univ (.const a) → K⁻¹ • d ∈ (τ.prod zTile).cap →
      WOver (Packet.pd d f) v univ (.const (‖K‖ * a))

theorem Weight.one : Weight τ 1 where
  time := weightOK_one
  pd hf hd := WOver.one_iff.mpr (.of_norm
    ((pd_bound_of_cap _ (cpowN_pos _).ne' hd _).trans
      (mul_le_mul_of_nonneg_left hf.norm_const (norm_nonneg _))))

theorem standard {v} (hv : WeightOK v) : Weight timeTile v where
  time := hv
  pd hf hd := hf.pd_t hv .univ (cpowN_pos _).ne' hd

variable {v} (hv : Weight τ v) {f : Sheet τ} {a : ℝ}

private theorem introE (h : WOver f v univ (.const a)) : E v f a :=
  ⟨trivial, (norm_nonneg _).trans h.norm_const, h⟩

private theorem atE (h : E v f a) {x} (hx : x ∈ (τ.prod zTile).dom) (i) :
    ‖f i x‖ ≤ (v x).eval i * a := by
  rw [← Cost.eval_const i a]
  exact h.bound _ hx trivial i

include hv

private theorem deriv (h : E v f a) {d} (hd : K⁻¹ • d ∈ (τ.prod zTile).cap) :
    E v (pd d f) (‖K‖ * a) := introE (hv.pd h.bound hd)

section
variable [FrameCap (τ.prod zTile)]

private theorem axial (h : E v f a) : E v (dz f) (‖K‖ * a) :=
  deriv hv h (FrameCap.ez_cap (norm_inv _).le)

private theorem gz_cost (h : E v f a) : E v (gz f) (‖K‖ * a) := by
  apply introE
  intro x hx _ i
  rw [Cost.eval_const, gz_apply]
  split
  · rw [TrigonometricField.smul_apply, norm_smul, mul_left_comm]
    exact mul_le_mul (Label.norm_cr_le i) (atE h hx i) (norm_nonneg _) (norm_nonneg _)
  · exact atE (axial hv h) hx i

private theorem reduction (h : E v f a) : E v (red f) (‖K‖ * a) := by
  apply introE
  intro x hx _ i
  rw [Cost.eval_const, red_apply]
  split

  · rw [TrigonometricField.smul_apply, norm_smul, norm_inv]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (Label.one_le_norm_cr i))).trans (atE (axial hv h) hx i)
  · exact atE (h.mono (le_mul_of_one_le_left h.nonneg (by tfast))) hx i

private theorem transport (h : E v f a) :
    E v (dt f + (U : 𝓒) • dz f) (‖K‖ * a) := by
  have hu : ‖(U : 𝓒)‖ ≤ 1 := by rw [norm_algebraMap, norm_one, mul_one]; tfast
  refine (deriv hv h (FrameCap.et_cap (norm_inv _).le)).add ?_
  simpa only [one_mul] using (axial hv h).smul (by simp) hu

end

private theorem line (h : E v f a) {x} (hx : x ∈ (τ.prod zTile).dom) (i z) :
    ‖f i (x.1, z)‖ ≤ (v x).eval i * a := by
  rw [← Prod.eta (p := x), weight_slice hv.time x.1 x.2 z]
  exact atE h (x := (x.1, z)) ⟨hx.1, trivial⟩ i

variable [ExRad] [Vacuum] [MulAPI]

omit hv in
theorem commute (s) (f : Sheet τ) (d) : flatPot s (pd d f) = pd d (flatPot s f) :=
  Pack.ext fun i => by
    rw [Op.flatPot_eq, Op.phi_eq, pd_apply, pd_apply, Op.flatPot_eq, Op.phi_eq,
      map_smul, Axial.Safe.pd_clm]

open Label

private theorem phi_cost (h : E v f a) (s) {x} (hx : x ∈ (τ.prod zTile).dom) (i) :
    ‖cr i‖ * ‖flatPot s f i x‖ ≤
      (if m i = 0 then ‖Λ‖ else 1) * ((v x).eval i * a) := by
  have hc := one_le_norm_cr i
  rw [← Prod.eta (p := x), flatPot_apply _ _ _ hx.1, norm_mul, norm_pow, norm_inv, sq,
    mul_assoc, mul_inv_cancel_left₀ (zero_lt_one.trans_le hc).ne']
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hc)).trans
    (norm_cmul_le (Op.wall_order s i).test (Axial.regular_line hx.1 (f i))
      (Op.wall_order s i).jet (line hv h hx i) _)

private theorem phi (h : E v f a) (s) : E v (flatPot s f) (‖Λ‖ * a) := by
  apply introE
  intro x hx _ i
  rw [Cost.eval_const, mul_left_comm]
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_cr i)).trans
    ((phi_cost hv h s hx i).trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg ((v x).nonneg_eval i) h.nonneg)))
  split; exact le_rfl; tfast

variable [FrameCap (τ.prod zTile)]

private theorem gz_phi (h : E v f a) (s) : E v (gz (flatPot s f)) (‖Λ‖ * a) := by
  apply introE
  intro x hx _ i
  rw [Cost.eval_const, gz_apply]
  split
  · rw [TrigonometricField.smul_apply, norm_smul, mul_left_comm]
    simpa only [ite_eq_left ‹_›] using phi_cost hv h s hx i
  · have hi := phi_cost hv (axial hv h) s hx i
    rw [dz, commute, pd_apply, ite_eq_right ‹_›, one_mul] at hi
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_cr i)).trans (hi.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by tfast) h.nonneg)
        ((v x).nonneg_eval i)))

private theorem raw (h : E v f a) : E v (flatPotOut f) (‖K‖ * a) := by
  apply introE
  rintro ⟨t, z⟩ hx _ i
  rw [flatPotOut_apply _ _ hx.1, Cost.eval_const]
  exact (norm_cmul_le (Op.raw_order i).test (Axial.regular_line hx.1 _)
    (Op.raw_order i).jet (line hv (reduction hv h) hx i) z).trans (one_mul _).le

private theorem control (s) : (scope τ v).Control s ‖K‖ ‖Λ‖ where
  k1 := by tfast
  kup := le_rfl
  m1 := by tfast
  mup := le_rfl
  axial := axial hv
  gz := gz_cost hv
  flat h d := by
    cases d
    · exact gz_phi hv h s
    · exact (phi hv h s).da
    · exact (reduction hv h).mono (mul_le_mul_of_nonneg_right (by tfast) h.nonneg)

variable {y : Sheet τ}

theorem incidents {p w : Sheet τ} (hy : WOver (y - half) v univ (.const (Real.exp (-0.30))))
    (hp : WOver p v univ (.const a)) (hw : WOver w v univ (.const a)) :
    IncOutputs fun g => WOver (g y p w) v univ (.const (Real.exp 10 * a)) := by
  have c := control hv .inner
  have h : (scope τ v).Height y (Real.exp (-0.30)) := ⟨hy.norm_const, le_rfl, introE hy⟩
  let b := ‖K‖ * a
  have hp' := c.lift (introE hp)
  have hb : 0 ≤ b := hp'.nonneg
  have sp : (scope τ v).Speed (inc p w) b := by
    intro d
    cases d
    · exact c.gz (introE hp)
    · exact hp'.da
    · exact c.lift (introE hw)
  have hi := c.prim h sp
  have hi' d := (hi d).mono (mul_le_of_le_one_left hb h.le_one)
  have hi'' : ‖K‖ * (Real.exp (-0.30) * b) ≤ b := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left hb (c.ratio h)
  have step {f : Sheet τ} (hf : E v f b) : WOver f v univ (.const (Real.exp 10 * a)) :=
    (hf.mono (mul_le_mul_of_nonneg_right (by tfast) (introE hp).nonneg)).bound

  exact {
    incVel d := step (c.val h sp d)
    incInt d := step (hi' d)
    incPot := step (hp'.add ((reduction hv (hi .w)).mono hi''))
    incCorr := step (((c.gz (hi .z)).mono hi'').add (hi' .a).da)
  }

theorem global [WallLaws] {a' : ℝ} (ha : 1 ≤ a') (hl : a ≤ a')
    (hy : WOver (y - half) v univ (.const (Real.exp (-0.30))))
    (hf : WOver f v univ (.const a)) :
    Outputs fun g => WOver (g y f) v univ (.const (Real.exp 10 * (a * a'))) := by
  have h : (scope τ v).Height y (Real.exp (-0.30)) := ⟨hy.norm_const, le_rfl, introE hy⟩
  have hf' := introE hf
  have ha0 := hf'.nonneg
  let b' := ‖Λ‖ * a'
  let b := ‖Λ‖ * a
  have c := control hv
  have hk : ‖K‖ * a ≤ b := mul_le_mul_of_nonneg_right (by tfast) ha0
  have ha' : a ≤ b := le_mul_of_one_le_left ha0 (by tfast)
  have hb0 := ha0.trans ha'
  have hb : 1 ≤ b' := ha.trans (le_mul_of_one_le_left (zero_le_one.trans ha) (by tfast))
  have hbb' : b ≤ b' := mul_le_mul_of_nonneg_left hl (norm_nonneg _)
  have hb' : b ≤ b * b' := le_mul_of_one_le_right hb0 hb
  have hi'' : ‖K‖ * (Real.exp (-0.30) * b) ≤ b := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left hb0 ((c .inner).ratio h)

  have sp s := (c s).flat hf'
  have hg s := (c s).cvt h hf'
  have vel' s := (c s).vel h (sp s)
  have hi s := (c s).intVel h (sp s)
  have hi' s d := (hi s d).mono (mul_le_of_le_one_left hb0 h.le_one)

  have hp s : E v (pot s y f) b := by
    rw [pot_eq]
    exact (phi hv (hg s) s).add ((reduction hv (hi s .w)).mono hi'')
  have ho : E v (potOut y f) b := by
    rw [potOut_eq]
    exact ((raw hv (hg .outer)).mono hk).add (hi' .outer .w)
  have hn s : E v (bern s y f) (b * b') := by
    have hy' := (transport hv h.bound).mono
      (show ‖K‖ * 1 ≤ b' from mul_le_mul (by tfast) ha zero_le_one (norm_nonneg _))
    have sq' d : E v (vel s y f d ^ 2)
      (b * b') := by rw [sq]; exact (vel' s d).mul ((vel' s d).mono hbb')
    exact (((vel' s .w).mul hy').sub
      ((Scope.Bnd.half.mul (sq' .z)).mono (one_mul _).le)).sub
      ((h.bound.mul ((sq' .a).add (sq' .w))).mono (one_mul _).le)

  have he : ‖K‖ * (b * b') ≤ Real.exp 10 * (a * a') := by
    unfold b b'
    rw [mul_mul_mul_comm ‖Λ‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) (mul_nonneg ha0 (zero_le_one.trans ha))
  have he' := (le_mul_of_one_le_left (mul_nonneg hb0 (zero_le_one.trans hb)) (c .inner).k1).trans he
  have step {g : Sheet τ} (h' : E v g b) : WOver g v univ (.const (Real.exp 10 * (a * a'))) :=
    (h'.mono (hb'.trans he')).bound
  exact {
    cvt s := step ((hg s).mono ha')
    vel s d := step (vel' s d)
    intVel s d := step (hi' s d)
    pot s := step (hp s)
    potOut := step ho
    bern s := ((hn s).mono he').bound

    pressure s := by
      rw [pressure_eq]
      exact (((transport hv ((hp s).mono hb')).neg.add (reduction hv (hn s))).mono he).bound
    pressureOut := by
      rw [pressureOut_eq]
      exact (((transport hv (ho.mono hb')).neg.add
        ((c .outer).lift (hn .outer))).mono he).bound
    flatPot s := step (phi hv hf' s)
    flatPotOut := step ((raw hv hf').mono hk)
    flatVel s d := step (sp s d)
  }

end Coarse

namespace Op

variable [ExRad] [Vacuum] [MulAPI]

open Coarse
theorem seed : WallLaws where
  red_flatPotOut := red_psi
  norm_flatVel s f d :=
    (control Weight.one s |>.flat
      (introE (WOver.one_iff.mpr (.of_norm (le_refl ‖f‖)))) d).bound.norm_const
  flatPot_star s f := Pack.ext fun i => by
    rw [flatPot_eq, Pack.star_apply, Pack.star_apply, flatPot_eq, star_phi]
  flatPotOut_star f := Pack.ext fun i => by
    rw [flatPotOut_eq, Pack.star_apply, flatPotOut_eq, red_star, Pack.star_apply, star_psi]

theorem properties : Global where
  toWallLaws := seed
  all_bound_mul {_ _ _ f} h hf := by
    have := seed
    exact (global Weight.one le_rfl hf (WOver.one_iff.mpr (.of_norm h))
      (WOver.one_iff.mpr (.of_norm (le_refl ‖f‖)))).imp fun _ g => by simpa using g.norm_const

end Op

end HarmonicTransfer.ExteriorPotential

end

end OAI.MathematicalPhysics.NavierStokes
