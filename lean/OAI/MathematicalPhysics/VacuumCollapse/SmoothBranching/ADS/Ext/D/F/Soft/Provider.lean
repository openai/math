module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Proof of soft solution and recovery

We first work out the pocket geometry. Then: the scoring of
the linearized equation; solution by Neumann series; recovery
by radial integration.

-/

/-!
# Pocket geometry in the soft calculation

ADS demit. The venue metric, pulled to pocket coordinates. It will
provide coefficients for our linear operators. We show that they
work for width tests and have low cost.

Use closeness to Minkowski to see that the inverse also has bounded
entries and its depth-depth entry is near 1, so we will be solving
a noncharacteristic evolution problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc T.Glide

open Ultra Set Filter
open Raw (PriceOn)
open scoped ComplexConjugate

-- We keep common section assumptions rather than pruning in each lemma.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Forecast] [Zoom]

variable (p : Frame)

/-- Pocket background. -/
abbrev stage : MF := Pouch.pull p.b (venue p)

abbrev measure (u) := Raw.vol (stage p) u

/-- Inverse principal coefficient (radial norm squared). -/
abbrev knob (u : K4) : KC := ((stage p u)⁻¹ 2 2)⁻¹

/-- A generous cost per geometric coefficient. -/
abbrev tax : ℝ := 1e4 * geo p.y

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [PouchTheory] [PocketTheory]
variable {p} [Live p] {u d : K4}

/-! ## The metrics -/

open Cal

theorem sound (h : u ∈ zone p) : Pouch.Sound p.b u :=
  Pouch.sound (regular p) (zone_band h)

private theorem tube (h : u ∈ zone p) : p.b.pocketChart u ∈ p.b.tube :=
  (regular p).toCharted.into (zone_band h)

private theorem det_map (m : KMat 4 4) : (m.map KC.ofK).det = m.det :=
  ((algebraMap K KC).map_det m).symm

theorem venue_det (h : u ∈ zone p) : (venue p (p.b.pocketChart u)).det.re < 0 := by
  rw [venue, det_map, KC.ofK_re]
  exact (regular p).cart_det (tube h)

theorem venue_metric (h : u ∈ zone p) :
    EE.Spot.IsMetricAt (venue p) (p.b.pocketChart u) where
  nice := niceM_zoom.mpr ⟨_, fun _ a m i j =>
    ((regular p).cart_reg.hol _ (tube h) a m i j).ofK⟩
  det_ne := fun e => (venue_det h).ne (by rw [e, KC.zero_re])
  eventually_isSymm := by
    rw [hood_zoom]
    obtain ⟨f, -, hf⟩ := Stitch.thread (regular p) le_rfl
      ((shallow h).mono (by linarith only [p.geo_pos]))
    refine (eventually_mem_set.mpr (disc_mem_nhdsZ (6 * geo p.y))).mono fun X hx => ?_
    rw [← (hf X hx).2.1]
    exact ((regular p).cart_symm
      ((regular p).toCharted.into (hf X hx).1)).map KC.ofK

theorem stage_metric (h : u ∈ zone p) : EE.Spot.IsMetricAt (stage p) u :=
  (sound h).pull_metric (venue_metric h)

theorem stage_det (h : u ∈ zone p) : (stage p u).det.re < 0 :=
  (sound h).pull_det (venue_det h)

theorem stage_eq (h : u ∈ zone p) : stage p u = (p.b.gPocket u).map KC.ofK :=
  (sound h).pull_cart

theorem stage_inv (h : u ∈ zone p) : (stage p u)⁻¹ = ((p.b.gPocket u)⁻¹).map KC.ofK := by
  rw [stage_eq h]
  exact EE.Spot.inv_map_field (algebraMap K KC) _

theorem stage_move (e : Move p d) (h : u ∈ zone p) :
    stage p u = stage p (u+d) := by
  rw [stage_eq h, stage_eq (e.zone h)]
  obtain ⟨d₂, t, k, d₃⟩ := e
  have eq : u + d = slide (d 0) (d 1) u + Pi.single 3 (p.b.a * t) := by
    funext i
    fin_cases i <;> simp [slide, d₂, d₃] <;> rfl
  have band : slide (d 0) (d 1) u ∈ p.b.pocketBand := by
    change p.b.Wide (p.b.atDepth (u 2 + 0))
    rw [add_zero]
    exact zone_band h
  rw [eq, (regular p).pocket_deck band k, (regular p).pocket_slide (zone_band h)]

/-! ## Entry bounds by near-flatness -/

private theorem diag_bound (i j) : |keta 4 i j| ≤ 1 := by
  simp only [keta, Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem inv_close (m : KMat 4 4) (ne : m.det ≠ 0)
    (h : ∀ i j, |m i j - keta 4 i j| ≤ 1 / 10000)
    (i j) : |m⁻¹ i j - keta 4 i j| ≤ 1 / 100 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun k => |m⁻¹ k j|)
    Finset.univ_nonempty
  have err (s) : |m⁻¹ s j - keta 4 s j| ≤ 4 * (1 / 10000 * |m⁻¹ k j|) := by
    calc
      _ = |((keta 4 - m) * m⁻¹) s j| := by
        rw [sub_mul, Matrix.mul_nonsing_inv _ ne.isUnit, keta, Matrix.diagonal_apply,
          Matrix.sub_apply, Matrix.diagonal_mul, Matrix.one_apply]
        split_ifs <;> simp only [neg_mul, one_mul, sub_zero, abs_neg]
        rw [← abs_neg (m⁻¹ s j - -1), neg_sub]
        congr 1
        ring
      _ ≤ ∑ t, |(keta 4 - m) s t * m⁻¹ t j| := by
        rw [Matrix.mul_apply]
        exact Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _ : Fin 4, 1 / 10000 * |m⁻¹ k j| := Finset.sum_le_sum fun t ht => by
        rw [abs_mul, Matrix.sub_apply, abs_sub_comm]
        exact mul_le_mul (h _ _) (hk t ht) (abs_nonneg _) (by norm_num)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  apply (err i).trans
  linarith only [err k, abs_sub_abs_le_abs_sub (m⁻¹ k j) (keta 4 k j), diag_bound k j]

private theorem pocket_det (h : u ∈ zone p) : (p.b.gPocket u).det < 0 := by
  have d := stage_det h
  rwa [stage_eq h, det_map, KC.ofK_re] at d

private theorem cheap {x : K} {i j} (h : |x - keta 4 i j| ≤ 1 / 100) : Price 0 (x : KC) :=
  ((show Price 0 (2 : K) by zprice []).of_abs_le (by
    rw [abs_of_pos (by norm_num : (0:K)<2)]
    linarith only [h, abs_sub_abs_le_abs_sub x (keta 4 i j), diag_bound i j])).ofK

theorem stage_cheap (h : u ∈ zone p) : Price 0 (stage p u) := by
  rw [stage_eq h]
  exact fun i j => cheap (((regular p).close (zone_band h) i j).trans (by norm_num))

theorem inv_cheap (h : u ∈ zone p) : Price 0 (stage p u)⁻¹ := by
  rw [stage_inv h]
  exact fun i j => cheap (inv_close _ (pocket_det h).ne ((regular p).close (zone_band h)) i j)

theorem depth_low (h : u ∈ zone p) : Low 0 ((stage p u)⁻¹ 2 2) := by
  have c := abs_le.mp (inv_close _ (pocket_det h).ne ((regular p).close (zone_band h)) 2 2)
  rw [show keta 4 2 2 = 1 by simp [keta]] at c
  rw [stage_inv h]
  exact ((show Low 0 (1 / 2 : K) by zprice []).of_abs_le
    (by rw [abs_of_pos (by norm_num : (0:K)<1/2)]
        exact le_trans (by linarith only [c.1]) (le_abs_self _))).ofK

theorem det_exact (h : u ∈ zone p) : ExactPrice 0 (-(stage p u).det) := by
  have d := (inv_cheap h).detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_zero] at d
  have k := d.inv (inv_ne_zero (stage_metric h).det_ne)
  rw [inv_inv, neg_zero] at k
  have m := (stage_cheap h).detZ
  rw [mul_zero] at m
  exact ⟨m.neg, k.neg⟩

private theorem right (h : u ∈ zone p) : 0 < (-(stage p u).det).re :=
  by rw [KC.neg_re]; exact neg_pos.mpr (stage_det h)

theorem measure_exact (h : u ∈ zone p) : ExactPrice 0 (measure p u) := by
  have k := det_exact h
  simpa only [zero_div] using
    (show ExactPrice (0/2) (measure p u) from
      ⟨k.price.csqrt (right h), k.low.csqrt (right h)⟩)

/-! ## Regularity at low cost -/

private theorem disc_band (h : u ∈ zone p) :
    disc (2 * geo p.y) u ⊆ p.b.pocketBand := by
  intro v hv
  apply Case.band (regular p)
  apply Case.of_high (regular p)
  have k : High (2*geo p.y) (v 2 - u 2) := (mem_disc.mp hv).apply 2
  simpa using k.add (shallow h)

private theorem bank {f : K4 → K} {g : K4 → KC}
    (r : Rate (geo p.y) p.b.pocketBand f)
    (e : ∀ u ∈ p.b.pocketBand, g u = f u) :
    Rate (2 * geo p.y) (zone p) g :=
  let s := (r.mono (show geo p.y ≤ 2*geo p.y by linarith only [p.geo_pos])).restrict
    (fun _ h => zone_band h)
  have k : Rate (2 * geo p.y) (zone p) (fun u => (f u : KC)) :=
    ⟨⟨s.lifts.ofK, fun _ m _ a k => (s.hol _ m a k).ofK⟩, fun _ m _ k => (s.val _ m _ k).ofK⟩
  k.congr (fun _ h _ m => (e _ (disc_band h m)).symm)

variable (p)

theorem stage_rate (i j) : Rate (2 * geo p.y) (zone p) (fun u => stage p u i j) :=
  bank ((regular p).pocket_reg.entry _ _) fun _ h =>
    congrArg (fun m => m i j) (Pouch.sound (regular p) h).pull_cart

theorem inv_rate (i j) : Rate (2 * geo p.y) (zone p) (fun u => (stage p u)⁻¹ i j) := by
  refine bank ((regular p).pocket_inv_reg.entry i j) fun u h => ?_
  have e : stage p u = _ := (Pouch.sound (regular p) h).pull_cart
  rw [e]
  exact congrArg (fun m => m i j) (EE.Spot.inv_map_field (algebraMap K KC) _)

variable {p} {a : ℝ} {f : K4 → KC}

private theorem flow_rate (r : Rate a (zone p) f) (ha : a ≤ p.dfee)
    {u t} (b : Trip p u t) : Flows p u t (fun _ => f) :=
  fun _ m => r.hol _ b.start m.arc (fun _ k => (m.high₀ b k).mono ha)

private theorem step_rate (r : Rate a (zone p) f) (h : 0 ≤ a) (i) :
    Rate (2*a) (zone p) (step i f) :=
  r.difZ_const cost_dir ⟨_, fun _ m => zone_disc m⟩ h

private theorem step_tone {b} (t : Tone p b f)
    (r : Rate a (zone p) f) (h : 0 ≤ a) (ha : 2*a ≤ p.dfee) (i) :
    Tone p (-(2*a)) (step i f) where
  real _ m :=
    let k := ((r.atZ m).hasDifZ (dir i)).linear (starLinearEquiv K).toLinearMap
    (k.congr ((zone_nearby m).mono fun _ => t.real _)).difZ.symm
  move {d} e u m :=
    difZ_congr_line (((limZ_line u (dir i)).tendsto.eventually (zone_nearby m)).mono
      fun _ n => (t.move e _ n).trans (congrArg _ (add_right_comm u _ d)))
  price _ m := (step_rate r h i).price m
  flow := flow_rate (step_rate r h i) ha
  lifts := (step_rate r h i).lifts

variable (p)

theorem tax_pos : 0 < tax p := mul_pos (by norm_num) p.geo_pos

theorem tone_stage (i j) : Tone p 0 (fun u => stage p u i j) where
  real u h := by rw [stage_eq h]; exact KC.conj_ofK _
  move e u h := by rw [stage_move e h]
  price _ h := stage_cheap h i j
  flow := flow_rate (stage_rate p i j) (by linarith only [geo_dfee p, p.geo_pos])
  lifts := (stage_rate p i j).lifts

theorem tone_dm k i j : Tone p (-tax p) (fun u => EE.Spot.dm (stage p) u k i j) :=
  (step_tone (tone_stage p i j) (stage_rate p i j) (by linarith only [p.geo_pos])
    (by linarith only [geo_dfee p, p.geo_pos]) k).mono (by unfold tax; linarith only [p.geo_pos])

theorem tone_ddm k l i j : Tone p (-tax p) (fun u => EE.Spot.ddm (stage p) u k l i j) :=
  (step_tone (tone_dm p l i j) (step_rate (stage_rate p i j) (by linarith only [p.geo_pos]) l)
    (by linarith only [p.geo_pos]) (by linarith only [geo_dfee p, p.geo_pos]) k).mono
      (by unfold tax; linarith only [p.geo_pos])

theorem tone_inv (i j) : Tone p 0 (fun u => (stage p u)⁻¹ i j) where
  real u h := by rw [stage_inv h]; exact KC.conj_ofK _
  move e u h := by rw [stage_move e h]
  price _ h := inv_cheap h i j
  flow := flow_rate (inv_rate p i j) (by linarith only [geo_dfee p, p.geo_pos])
  lifts := (inv_rate p i j).lifts

private theorem measure_eq {p} [Live p] (h : u ∈ zone p) :
    measure p u = K.sqrt (-(p.b.gPocket u).det) := by
  rw [measure, Raw.vol, stage_eq h, det_map, ← KC.ofK_neg, KC.sqrt_ofK (neg_pos.mpr (pocket_det h))]

theorem tone_measure : Tone p 0 (measure p) where
  real u h := by rw [measure_eq h]; exact KC.conj_ofK _
  move e u h := by unfold measure Raw.vol; rw [stage_move e h]
  price _ h := (measure_exact h).price
  flow k v m := by
    have v₀ := det_exact (m.zone k zero_mem_delta)
    have g : Arc (fun t => stage p (v t)) := fun i j => (tone_stage p i j).flow k v m
    exact g.detZ.neg.csqrt v₀.low
      (fun _ ht => (det_exact (m.zone k ht)).price.sub v₀.price)
      (fun _ ht => right (m.zone k ht))
  lifts :=
    ((((regular p).pocket_reg.det p.geo_pos.le).lifts.neg.sqrt.ofK).mono
      (fun _ h => zone_band h)).congr (fun _ h => (measure_eq h).symm)

theorem Tone.inv₀ {p} [Live p] (t : Tone p 0 f) (h : ∀ u ∈ zone p, Low 0 (f u)) :
    Tone p 0 (fun u => (f u)⁻¹) where
  real u m := by rw [map_inv₀, t.real u m]
  move e u m := by rw [t.move e u m]
  price u m := by simpa only [neg_zero] using (h u m).inv
  flow k v m := (t.flow k v m).inv (fun _ ht => t.price _ (m.zone k ht))
    (h _ (m.zone k zero_mem_delta))
  lifts := t.lifts.inv (fun _ m => (h _ m).ne_zero)

theorem tone_im : Tone p 0 (fun u => (measure p u)⁻¹) :=
  (tone_measure p).inv₀ (fun _ h => (measure_exact h).low)

theorem tone_knob : Tone p 0 (knob p) :=
  (tone_inv p 2 2).inv₀ (fun _ => depth_low)

theorem tone_cosm {Λ : KC} (r : conj Λ = Λ) (h : Price (-(geo p.y)) Λ) :
    Tone p (-tax p) (fun _ => Pouch.cosm p.b Λ) where
  real _ _ := by rw [Pouch.cosm, map_mul, map_pow, r, KC.conj_ofK]
  move _ _ _ := rfl
  price _ _ := by
    unfold Pouch.cosm tax
    zprice [(Pouch.rates (regular p)).unit.val, h, p.geo_pos]
  flow _ _ _ := Arc.const _
  lifts := LiftsOn.const _

end

/-!
# The linearized equation in soft scores

ADS demit. The operation taking an input jet to a linearized
Einstein density. And a pointwise partial inverse, for its top
radial coefficient.

We prove that these operations have good scores, in particular
preserve the probe/path width condition. For the equation itself,
to avoid unfolding the polynomial, bound it by expanding in
columns and running the polynomial on geometric coefficients.

-/

section

open ZoomCalc T.Glide

open Ultra Set Filter
open Raw (PriceOn)
open scoped ComplexConjugate

-- We keep common section assumptions rather than pruning in each lemma.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Forecast] [Zoom]

open scoped Matrix

variable (p : Frame)

/-- Linearized equation on a jet. We pass the *pocket* lambda. -/
abbrev pedal (z : KC) (u : K4) :=
  EE.linDensity z (measure p u) (stage p u) (stage p u)⁻¹
    (EE.Spot.dm (stage p) u) (EE.Spot.ddm (stage p) u)

/-- Depth covector. -/
abbrev bass : SW.Vec KC := Pi.single 2 1

/-- Invert the top term on tangential tests. Sign chosen so that
the equation is (tests of) L plus input equals zero. -/
def press (u : K4) (m : KM) : KM :=
  (measure p u)⁻¹ • SW.virtual (stage p u) bass bass (knob p u) m

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [PouchTheory] [PocketTheory]
variable {p} [Live p]

/-! ## Columns -/

theorem half_eq : (EE.half : KC) = (2 : KC)⁻¹ := by
  simp [EE.half]

theorem tone_half : Tone p 0 (fun _ => EE.half) := by
  rw [half_eq, ← KC.ofK_ofNat, ← KC.ofK_inv]
  apply Tone.const
  zprice []

/-- Geometry cost at degree n. -/
private def debit (p : Frame) (n : ℕ) := n * (-tax p)

/-- The first input here plays no role. -/
private def ledger (p : Frame) [Live p] : EE.Rel KC (K4 → KC) where
  r n _ := Tone p (debit p n)
  mono h le := h.mono <| mul_le_mul_of_nonpos_right (Nat.cast_le.mpr le)
    (neg_nonpos.mpr (tax_pos p).le)
  add h k := h.add k
  mul h k := (h.mul k).mono (by simp [debit, add_mul])
  neg h := h.neg
  zero := .zero
  one := .mono .one (by simp [debit])
  half := tone_half.mono (by simp [debit])

private theorem once {f} (t : Tone p (-tax p) f) : (ledger p).r 1 0 f :=
  t.mono (by simp [debit])

private abbrev Row := Option (Fin 4 × Option (Fin 4))
private abbrev Slot := Row × Fin 4 × Fin 4
private abbrev Pack := Slot → KC
private abbrev mat (w : Pack) (r : Row) : KM := Matrix.of fun i j => w (r, i, j)
private abbrev cell (k : Slot) : Pack := Pi.single k 1

private def pedals (p : Frame) (z : KC) (u : K4) : Pack →ₗ[KC] KM where
  toFun w := pedal p z u (mat w none) (fun i => mat w (some (i, none)))
    (fun i j => mat w (some (i, some j)))
  map_add' := by
    intro x y
    exact (EE.linDensity_linear ..).add (mat x none)
      (fun i => mat x _) (fun i j => mat x _) (mat y none)
      (fun i => mat y _) (fun i j => mat y _)
  map_smul' := by
    intro a x
    exact (EE.linDensity_linear ..).smul a (mat x none)
      (fun i => mat x _) (fun i j => mat x _)

variable {z : KC}

private theorem column (tz : Tone p (-tax p) (fun _ => z)) (k : Slot) (i j) :
    Tone p (-(11 * tax p)) (fun u => pedals p z u (cell k) i j) := by
  have m := (neg_nonpos.mpr (tax_pos p).le)
  have c (r) (i j) : (ledger p).r 1 0 (fun _ => mat (cell k) r i j) := by
    apply once
    simp only [mat, cell, Matrix.of_apply, Pi.single_apply]
    split
    · exact Tone.one.mono m
    · exact Tone.zero
  exact Tone.mono ((ledger p).linDensity_pi (g := 0) (u := 0) (dg := 0)
    (ddg := 0) (h := 0) (dh := 0) (ddh := 0)
    (once tz) (once ((tone_measure p).mono m))
    (fun _ _ => once ((tone_stage p _ _).mono m))
    (fun _ _ => once ((tone_inv p _ _).mono m))
    (fun _ _ _ => once (tone_dm p _ _ _))
    (fun _ _ _ _ => once (tone_ddm p _ _ _ _))
    (c none) (fun l => c (some (l, none))) (fun l r => c (some (l, some r))) i j)
    (by simp [debit])

private theorem expand (p : Frame) (z : KC) (u : K4) (w : Pack) (i j) :
    pedals p z u w i j = ∑ k, w k * pedals p z u (cell k) i j := by
  have e : w = ∑ k, w k • cell k := by funext k; simp [cell, Pi.single_apply]
  conv => lhs; rw [e]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

variable {a : ℝ}

theorem Grade.pedal {H : MF → MF} {D : Fin 4 → MF → MF} {Q : Fin 4 → Fin 4 → MF → MF}
    (tz : Tone p (-tax p) (fun _ => z))
    (h : Grade p a H) (d : ∀ k, Grade p a (D k)) (q : ∀ k l, Grade p a (Q k l)) :
    Grade p (a - 11 * tax p)
      (fun f u => pedal p z u (H f u) (fun k => D k f u) (fun k l => Q k l f u)) := by
  let w f u : Pack
    | (none, i, j) => H f u i j
    | (some (k, none), i, j) => D k f u i j
    | (some (k, some l), i, j) => Q k l f u i j
  have s (k) : Score p a (fun f u => w f u k) := by
    rcases k with ⟨(_|⟨k, _|l⟩), i, j⟩
    · exact h i j
    · exact d k i j
    · exact q k l i j
  intro i j
  change Score p _ (fun f u => pedals p z u (w f u) i j)
  rw [show (fun f u => pedals p z u (w f u) i j) = _ from funext fun f => funext fun u =>
    expand p z u (w f u) i j]
  exact Score.sum (fun k _ => (s k).mul (column tz k i j))

/-! ## The radial inverse -/

theorem proj_eq : SW.proj bass bass =
    Matrix.diagonal (fun i => if i = 2 then (0 : KC) else 1) := by
  ext i j : 1
  simp only [SW.proj, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, bass,
    Pi.single_apply, Matrix.diagonal_apply]
  split_ifs with h <;> simp_all

theorem test_eq (m : KM) : SW.test bass bass m = tt (SW.symm m) := by
  ext i j : 1
  rw [SW.test, proj_eq, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    tt, Matrix.of_apply]
  by_cases hi : i = 2
  · simp [hi]
  by_cases hj : j = 2 <;> simp [hi, hj]

theorem cut_eq (m : KM) : SW.cut bass bass m = SW.test bass bass m := by
  rw [SW.cut, SW.test, proj_eq, Matrix.diagonal_transpose]

theorem test_eq_tt {m : KM} (s : m.IsSymm) : SW.test bass bass m = tt m := by
  rw [test_eq, SW.symm, s.eq, ← two_smul KC m, smul_smul, half_eq,
    inv_mul_cancel₀ (by norm_num), one_smul]

theorem slice_iff (m : KM) :
    SW.Slice bass m ↔ m.IsSymm ∧ ∀ i, m i 2 = 0 := by
  simp [SW.Slice, bass, Matrix.mulVec_single, funext_iff]

theorem tt_slice {m : KM} (h : SW.Slice bass m) : tt m = m := by
  obtain ⟨s, k⟩ := (slice_iff m).mp h
  ext i j : 1
  rw [tt, Matrix.of_apply]
  split
  · next e =>
      rcases e with rfl|rfl
      · rw [← s.apply, k]
      · rw [k]
  · rfl

private theorem Score.right {c d} (s : Score p a c) (t : Tone p 0 d) :
    Score p a (fun f u => c f u * d u) :=
  (s.mul t).mono (add_zero a).ge

private theorem Score.left {c d} (s : Score p a c) (t : Tone p 0 d) :
    Score p a (fun f u => d u * c f u) :=
  (s.mul_left t).mono (add_zero a).ge

namespace Grade

variable {C : MF → MF} (h : Grade p a C)
include h

private theorem test_ : Grade p a (fun f u => SW.test bass bass (C f u)) := by
  simp_rw [test_eq]
  intro i j
  simp only [tt, Matrix.of_apply]
  split
  · exact .zero
  · exact ((h i j).add (h j i)).left tone_half

private theorem rev : Grade p a (fun f u =>
    EE.raise (stage p u) (C f u) -
      (EE.half * EE.pair (stage p u) (C f u)) • stage p u) := by
  have s : Score p a (fun f u => EE.half * EE.pair (stage p u) (C f u)) :=
    (Score.sum (fun i _ => Score.sum (fun j _ => (h i j).left (tone_stage p i j)))).left tone_half
  intro i j
  simp only [Matrix.sub_apply, EE.raise, Matrix.mul_apply, sub_eq_add_neg]
  exact (Score.sum fun k _ =>
    (Score.sum fun l _ => (h l k).left (tone_stage p i l)).right (tone_stage p k j)).add
      (s.right (tone_stage p i j)).neg

theorem press : Grade p a (fun f u => press p u (C f u)) := by
  simp only [Soft.press, SW.virtual, SW.virtualTop, cut_eq]
  exact fun i j => ((h.test_.rev.test_ i j).left (tone_knob p)).left (tone_im p)

end Grade

variable [SW.Theory] [Cal.ZoomTheory] {u : K4}

private theorem bass_dot : bass ⬝ᵥ bass = 1 := by simp [bass]

theorem press_slice (p : Frame) (u : K4) (m) : SW.Slice bass (press p u m) :=
  (SW.Theory.slice_virtual bass_dot _ _ m).smul _

theorem press_add (p : Frame) (u : K4) (m n) :
    press p u (m+n) = press p u m + press p u n := by
  unfold press
  rw [(SW.lin_virtual ..).map_add, smul_add]

/-- Vanishing of tangential tests for the full equation follows from
this relation between the full Hessian and a partial one. -/
theorem test_pedal (s : u ∈ zone p) {H D Q full f}
    (split : full = Q - EE.plane bass (press p u (f + pedal p z u H D Q))) :
    SW.test bass bass (pedal p z u H D full + f) = 0 := by
  have g := stage_metric s
  have r : SW.Setup (stage p u) (stage p u)⁻¹ bass bass :=
    ⟨g.isSymm, Matrix.mul_nonsing_inv _ g.det_ne.isUnit, bass_dot⟩
  have iv : knob p u * SW.sq (stage p u)⁻¹ bass = 1 := by
    simpa [knob, SW.sq, bass] using inv_mul_cancel₀ (depth_low s).ne_zero
  let m := f + pedal p z u H D Q
  have sy := (press_slice p u m).1
  let top := EE.symbol (stage p u) (stage p u)⁻¹ bass (press p u m)
  have full_eq : pedal p z u H D full = pedal p z u H D Q - measure p u • top := by
    rw [split]
    change pedal p z u H D (Q - EE.plane bass (press p u m)) = _
    nth_rw 1 [← sub_zero H, ← sub_zero D]
    unfold pedal
    rw [(EE.linDensity_linear ..).sub,
      EE.linDensity_plane _ _ _ g.isSymm.inv _ _ _ sy]
  have tested : SW.test bass bass top = top :=
    SW.Theory.test_symbol r.g_symm r.inv _ _ sy
  have solved : measure p u • top = SW.test bass bass m := by
    unfold top press
    rw [(EE.symbol_linear ..).map_smul, SW.Theory.symbol_virtual r iv,
      smul_inv_smul₀ (measure_exact s).low.ne_zero]
  rw [full_eq, add_comm, ← add_sub_assoc, (SW.lin_test bass bass).map_sub,
    (SW.lin_test ..).map_smul, tested, solved, sub_self]

end

/-!
# Soft inversion for emission

ADS demit. We solve for second radial derivative y, integrating twice
to form the field. The Hessian with the double-depth slot removed
involves only tangential derivatives of primitives. As a result, all
terms in the linearized equation except the pure radial symbol have
positive score.

This gives a Neumann series for y: apply the top radial inverse to
the sum of the input and the lower terms. Use scores throughout; in
particular this ensures upper-tail bounds and endpoint widths. Apply
the taper only after the iteration.

Thus the solution is in the tangential slice, satisfying tangential
tests where the taper is one. Recovery of complementary tests will
be a separate calculation.
-/

section

open ZoomCalc T.Glide

open Ultra Set Filter
open Raw (PriceOn)
open scoped ComplexConjugate

-- We keep common section assumptions rather than pruning in each lemma.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Forecast] [Zoom]

variable (p : Frame)

/-- Field from a prescribed radial acceleration. -/
def verse : MF → MF := note p ∘ note p

/-- Express its gradient without radial differentiation. -/
def chord (i : Fin 4) : MF → MF :=
  if i = 2 then note p else beat i ∘ verse p

/-- Hessian omitting double depth. -/
def barrette (i j : Fin 4) : MF → MF :=
  if i = 2 then
    if j = 2 then fun _ => 0
    else beat j ∘ note p
  else beat i ∘ chord p j

/-- The rest of the equation after the top term. -/
def rest (z : KC) (y : MF) (u : K4) :=
  pedal p z u (verse p y u) (fun i => chord p i y u) (fun i j => barrette p i j y u)

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [PouchTheory] [PocketTheory]
variable [Cal.ZoomTheory] [SW.Theory] [Live p]

/-! ## Lower terms -/

private theorem note_grade : Grade p p.len (note p) :=
  (Grade.id p).note.mono (zero_add _).ge

private theorem verse_grade : Grade p (p.len+p.len) (verse p) :=
  (note_grade p).note

private theorem chord_grade (i) : Grade p p.len (chord p i) := by
  unfold chord
  split
  · exact note_grade p
  · next e =>
      exact ((verse_grade p).beat e).mono (by linarith only [p.sizes.2.2.1])

private theorem barrette_grade (i j) : Grade p (p.len - p.tang) (barrette p i j) := by
  unfold barrette
  split
  · split
    · exact .zero
    · next e => exact (note_grade p).beat e
  · next e => exact (chord_grade p j).beat e

theorem gain_pos : 0 < gain p := by unfold gain; linarith only [p.sizes.2.2.1]

theorem rest_grade {z} (tz : Tone p (-tax p) (fun _ => z)) :
    Grade p (gain p) (rest p z) := by
  have d : gain p ≤ p.len - p.tang - 11*tax p := by
    have h := room p
    unfold gain at h
    unfold gain tax
    linarith only [h, p.geo_pos]
  exact (Grade.pedal tz ((verse_grade p).mono (by linarith only [p.len_pos, p.tang_pos]))
    (fun i => (chord_grade p i).mono (sub_le_self _ p.tang_pos.le))
    (barrette_grade p)).mono d

open Cal
variable {p} {u : K4} {y : MF}

private theorem Thin.nice (h : Thin p y) (hu : u ∈ zone p) : niceM y u :=
  niceM_zoom.mpr (h.hol hu)

private theorem verse_d (h : Thin p y) (hu : u ∈ zone p) :
    EE.Spot.dm (verse p y) u = fun i => chord p i y u := by
  funext i
  unfold chord
  split
  · next e =>
      subst i
      exact beat_note ((note_grade p).thin h) hu
  · rfl

private theorem verse_dd (h : Thin p y) (hu : u ∈ zone p) :
    EE.Spot.ddm (verse p y) u =
      (fun i j => barrette p i j y u) - EE.plane bass (y u) := by
  have d (i j) : EE.Spot.ddm (verse p y) u i j = beat i (chord p j y) u :=
    (congrFun (EE.Spot.dm_congr (((chord_grade p j).thin h).nice hu)
      ((zone_nearby hu).mono fun _ m => (congrFun (verse_d h m) j).symm)) i).symm
  funext i j
  rw [Pi.sub_apply, Pi.sub_apply]
  unfold barrette
  split
  · next e =>
      subst i
      rw [EE.Spot.ddm_comm (((verse_grade p).thin h).nice hu), d]
      rw [chord, ite_eq_left rfl]
      split
      · next e =>
          subst j
          simp [beat_note h hu, EE.plane, bass]
      · next e => simp [EE.plane, bass, e]
  · next e =>
      rw [d]
      simp [EE.plane, bass, e]

/-! ## Solving by iteration -/

def Sliced (p : Frame) (y : MF) : Prop := ∀ u ∈ zone p, SW.Slice bass (y u)

private theorem Sliced.note (h : Sliced p y) : Sliced p (note p y) := by
  intro u hu
  have m x (hx : x ∈ (boxZ (bar p) (u 2)).set) : SW.Slice bass (y (put u x)) := by
    rw [boxZ_set_k] at hx
    exact h _ (zone_put hu hx)
  refine (slice_iff _).mpr ⟨Matrix.ext fun i j => ?_, fun i => ?_⟩
  · exact integralZ_congr fun x hx => (m x hx).1.apply _ _
  · exact (integralZ_congr fun x hx => ((slice_iff _).mp (m x hx)).2 i).trans
      (integralZ_zero _)

variable {z : KC}

private theorem verse_solved {f : MF} (h : Thin p y)
    (eqn : ∀ u ∈ zone p, y u = press p u (f u + rest p z y u)) :
    Sliced p (verse p y) ∧ ∀ u ∈ zone p, (f u).IsSymm →
      tt (Raw.L z (stage p) (verse p y) u + f u) = 0 := by
  have s : Sliced p (verse p y) :=
    Sliced.note (Sliced.note (fun u hu => by rw [eqn u hu]; exact press_slice ..))
  refine ⟨s, fun u hu sym => ?_⟩
  have k : EE.Spot.IsSymmAt (verse p y) u :=
    ⟨((verse_grade p).thin h).nice hu, (zone_nearby hu).mono fun _ m => (s _ m).1⟩
  have l : (Raw.L z (stage p) (verse p y) u).IsSymm :=
    (stage_metric hu).isSymmAt.linDensity_isSymm _ _ k
  rw [← test_eq_tt (l.add sym), Raw.L, EE.Spot.linDensity, verse_d h hu]
  refine test_pedal hu (Q := fun i j => barrette p i j y u) ?_
  rw [verse_dd h hu, eqn u hu]
  rfl

/-- A seed for transport that has the desired equation wherever the
taper is one near the point. Formulate allowing any extension of the output. -/
private theorem seed_exists (tz : Tone p (-tax p) (fun _ => z)) :
    ∃ C, Seed p C ∧
      ∀ f g u, Thin p f → EqOn g (C f) (zone p) →
        u ∈ zone p → (f u).IsSymm → -(p.neg (u 3) / 2) ≤ u 2 →
        tt (Raw.L z (stage p) g u + f u) = 0 := by
  obtain ⟨Y, y, e⟩ := (Grade.id p).press.neumann (rest_grade p tz).press (gain_pos p)
  have eqn {f} (h : Thin p f) (u) (hu : u ∈ zone p) :
      Y f u = press p u (f u + rest p z (Y f) u) := by
    rw [press_add]
    exact e h hu
  have g : Grade p (gain p) (verse p ∘ Y) :=
    ((verse_grade p).comp y).mono (by
      unfold gain; linarith only [p.len_pos, p.tang_pos])
  refine ⟨_, ⟨g.ramp, ?_, ?_⟩, ?_⟩
  · intro f h u hu
    have s := (verse_solved (y.thin h) (eqn h)).1 u hu
    exact ⟨(s.smul _).1, tt_slice (s.smul _)⟩
  · intro f _ u _ a
    rw [p.ramp_zero (valid p) a, KC.ofK_zero, zero_smul]
  · intro f v u h hzero hu s a
    have r : verse p (Y f) =ᶠ[hood u] v :=
      ((zone_nearby hu).and (p.ramp_near_one (valid p) a)).mono (by
        intro w hw
        rw [hzero hw.1]
        dsimp only [Function.comp_apply]
        rw [hw.2, KC.ofK_one, one_smul])
    have t : Raw.L z (stage p) (verse p (Y f)) u = Raw.L z (stage p) v u :=
      (EE.Spot.linDensity_linear ..).congr ((g.thin h).nice hu) r
    rw [← t]
    exact (verse_solved (y.thin h) (eqn h)).2 u hu s

/-- Soft solver in the Cartesian description. -/
theorem solver [Geo.StaffTheory] [Geo.Locate] {Λ : KC}
    (r : conj Λ = Λ) (h : Price (-(geo p.y)) Λ) :
    ∃ sub, Works p Λ sub := by
  obtain ⟨C, s, e⟩ := seed_exists (tone_cosm p r h)
  refine ⟨_, s.works_port ?_⟩
  intro f u hf w a
  have hu : u ∈ zone p := by
    apply zone_of_work w
    apply (p.wake_iff (valid p)).mpr
    apply Fuzzy.of_le
    have le : p.neg (u 3) ≤ p.base (u 3) :=
      mul_le_mul_of_nonneg_right (by norm_num) (p.floor_pos (valid p) _).le
    linarith only [le, a, p.neg_pos (valid p) (u 3)]
  have g := s.fits_port hf
  have resp := (sound hu).pull_L Λ (venue_metric hu) (venue_det hu)
    (niceM_zoom.mpr (g.hol_cart hu)) (Eventually.of_forall g.symm)
  have step := e _ _ _ hf.thin (fun _ => s.pull hf) hu (hf.symm_in u) a
  rw [stage, resp] at step
  change tt (Case.den.fwd p.b u ((Raw.L _ _ _ + f) _)) = 0
  rw [Pi.add_apply, map_add]
  exact step

end

/-!
# Recovery and conclusion of the soft solver

ADS demit. To recover components if tangential tests have improved
and there is also some control on divergence, only the components
with a depth index are at issue. In the pocket chart, divergence
expresses a radial derivative of each such component by lower terms.
Integrate from the bar, gaining because of short length and the support
property. Again coordinate-transformation costs are acceptable.
-/

open ZoomCalc T.Glide

open Ultra Set Filter
open Raw (PriceOn)
open scoped ComplexConjugate

-- We keep common section assumptions rather than pruning in each lemma.

set_option linter.unusedSectionVars false

section

variable [Request] [Design] [Forecast] [Zoom]

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [PouchTheory] [PocketTheory]
variable {p : Frame} [Live p] {u : K4} {f : MF} {a : ℝ}

private theorem price_christ (h : u ∈ zone p) i j k :
    Price (-tax p) (EE.Spot.christ (stage p) u i j k) := by
  have d x y z := (tone_dm p x y z).price _ h
  simpa only [zero_add, EE.Spot.christ, EE.christ] using
    ((tone_half.price u h).mul (Price.sum (s := Finset.univ)
      (fun r _ => (inv_cheap h i r).mul (((d j k r).add (d k j r)).sub (d r j k)))))

private theorem price_div (hf : Fits p f) (h : u ∈ zone p)
    (k : Price a (Raw.div (venue p) f (p.b.pocketChart u))) :
    Price (a - tax p) (Raw.div (stage p) (inDen p f) u) := by
  have t := Pouch.rates (regular p)
  change Price _ (Raw.div (Pouch.pull p.b _) (Pouch.pullDen p.b _) _)
  rw [(sound h).pull_div (venue_metric h) (Cal.niceM_zoom.mpr (hf.hol_cart h))
    (Eventually.of_forall hf.symm)]
  exact ((t.volJac_rate.price (zone_domain h)).smul
      ((t.minv_rate.price (zone_domain h)).mulVec k)).mono
    (by unfold tax; linarith only [p.geo_pos])

variable {U : Set K4}

private theorem depth (t : Top p U) (hf : Fits p f)
    (k : PriceOn (U ∪ perch p) (a-tax p) (inDen p f))
    (div : ∀ u ∈ U, Price a (Raw.div (venue p) f (p.b.pocketChart u)))
    (i : Fin 4) :
    PriceOn (U ∪ perch p) (a-tax p-p.tang)
      (step 2 (fun v => inDen p f v 2 i)) := by
  rintro u (h|h)
  · have h' := t.zone h
    let G := EE.Spot.christ (stage p) u
    have lower : Price (a-tax p-p.tang)
        (∑ j, ∑ l, G i j l * inDen p f u j l) :=
      (Price.sum fun j _ => Price.sum fun l _ =>
        (price_christ h' i j l).mul (k u (.inl h) j l)).mono (by
          unfold tax; linarith only [floor_room p, p.geo_pos, dfee_tang p])
    have d := (price_div hf h' (div u h) i).mono (sub_le_self _ p.tang_pos.le)
    rw [Raw.div, EE.Spot.divDen, EE.divDen, ← Finset.add_sum_erase _ _ (Finset.mem_univ 2)] at d
    have tang : Price (a-tax p-p.tang)
        (∑ j ∈ Finset.univ.erase 2, EE.Spot.dm (inDen p f) u j j i) :=
      Price.sum fun j m =>
        (hf.thin.entry j i).price_step (Finset.mem_erase.mp m).1 t.tail
          (fun x hx => k x hx j i) u (.inl h)
    change Price _ (EE.Spot.dm (inDen p f) u 2 2 i)
    simpa only [G, add_sub_cancel_right] using (d.sub lower).sub tang
  · have e : (fun v => inDen p f v 2 i) =ᶠ[nhdsZ u] fun _ => 0 := by
      filter_upwards [disc_mem_nhdsZ (cap p)] with v hv
      rw [hf.perch_in (tile_perch h (coarse_cap p) (disc_tile p hv))]
      rfl
    rw [step, difZ_congr e, difZ_const]
    exact .zero

theorem recovery : Recover p := by
  intro f U q hf t src tests div u h
  have row i : Price (q + 2*gain p) (inDen p f u 2 i) := by
    have b := hf.thin.entry 2 i
    have l := price_play (lifts_step b 2) t.tail
      (depth t hf (hf.top_in t src) div i) u (.inl h)
    rw [play_step b (t.zone h)] at l
    change Price _ (inDen p f u 2 i - inDen p f _ 2 i) at l
    rw [hf.perch_in (perch_bar (t.zone h)), Matrix.zero_apply, sub_zero] at l
    refine l.mono ?_
    have r := room p
    unfold gain at r
    unfold gain tax
    linarith only [r, p.geo_pos]
  have all : Price (q + 2*gain p) (inDen p f u) := by
    intro i j
    by_cases hi : i = 2
    · rw [hi]; exact row j
    by_cases hj : j = 2
    · rw [hj, ← (hf.symm_in u).apply]; exact row i
    have a : Price _ (tt (inDen p f u) i j) := tests u h i j
    simpa [tt, hi, hj] using a
  have g := Case.den.price_back (regular p) (zone_domain (t.zone h)) all
  rw [inDen, Case.den.back_fwd (regular p) (zone_band (t.zone h))] at g
  exact g.mono (by linarith only [room p, p.geo_pos])

end

private theorem pick [Request] [Design] [Forecast] [ArcTheory] [ElemTheory] [GenericTheory]
    [IntegrationTheory] [TransferTheory] [FilterTheory] [PouchTheory] [PocketTheory]
    [Cal.ZoomTheory] [SW.Theory] [Geo.StaffTheory] [Geo.Locate] [Zoom]
    (p : Frame) (Λ : KC) :
    ∃ sub, p.Valid → conj Λ = Λ → Price (-(geo p.y)) Λ → Works p Λ sub := by
  by_cases h : p.Valid ∧ conj Λ = Λ ∧ Price (-(geo p.y)) Λ
  · let : Live p := ⟨h.1⟩
    exact (solver h.2.1 h.2.2).imp fun _ w _ _ _ => w
  · exact ⟨0, fun u v k => (h ⟨u, v, k⟩).elim⟩

@[no_expose, instance_reducible] def provide [Request] [Design] [Forecast] [Block]
    [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [TransferTheory] [FilterTheory] [PouchTheory] [PocketTheory]
    [Cal.ZoomTheory] [SW.Theory] [Geo.StaffTheory] [Geo.Locate] :
    Hand where
  sub p Λ := (pick p Λ).choose
  works := (pick ..).choose_spec
  recover := by
    intro _ q v
    let : Live q := ⟨v⟩
    intro f U a
    exact recovery (p := q)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Soft.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft
