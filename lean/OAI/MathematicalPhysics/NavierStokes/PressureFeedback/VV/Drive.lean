module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Rotor
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Seam.Collision
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Slant
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Panel
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.ChangeOfChart
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.VV
open Analysis.AsymptoticField Set Cadence BufferedCylinder LaunchDepth WindingPlacement LaunchLabels
open LaunchLabels.Address
open MovingDomain hiding disk
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale]

/-! ## Bias calculus -/

lemma shift_second (T) (p : AsymptoticVector3) : shift T p 2 = p 2 :=
  add_zero _

lemma shift_back (T) (p : AsymptoticVector3) : shift (-T) (shift T p) = p := by
  apply ext_hor
  · rw [shift, shift_second, shift]
    simp
  · rw [shift_second, shift_second]

lemma shift_forth (T) (p : AsymptoticVector3) : shift T (shift (-T) p) = p := by
  simpa only [neg_neg] using shift_back (-T) p

lemma push_err (T) : (Rotor.push T).err = fun _ => 0 := by
  funext p
  change hor (shift T p - p) - T (p 2) = _
  rw [shift, add_sub_cancel_left, hor_mk3, sub_self]

lemma push_hop (T) : (Rotor.push T).hop = fun _ => 0 := by
  funext p
  exact sub_eq_zero.mpr (shift_second T p)

section
variable [k : Params] [Day] [Act] [Address]
variable {P d : ℝ} {T : 𝓡 → AsymptoticVector2}

lemma Bias.null (h : 0 < P) (d0 : 0 < d) : Bias P d 0 where
  reg := .const 0
  zero _ := rfl
  jets _ := .zero (div_nonneg h.le (Real.exp_pos _).le)
  slopes {x} _ := by
    change ‖dirDerivWithin _ _ (fun _ => 0) x‖ ≤ _
    rw [dirDerivWithin_const, norm_zero]
    exact mul_nonneg h.le d0.le

lemma Bias.sub {T'} (h : Bias P d T) (h' : Bias P d T') :
    Bias P d (T - T') where
  reg := h.reg.sub h'.reg
  zero hp := sub_eq_zero.mpr ((h.zero hp).trans (h'.zero hp).symm)
  jets hx := (h.jets hx).sub_same (h'.jets hx)
  slopes {x} hx := by
    have a := (((h.jets hx).reg.cdat 1).sub ((h'.jets hx).reg.cdat 1)).eqn
    exact (congrArg norm a).trans_le (um_sub (h.slopes hx) (h'.slopes hx))

lemma Bias.neg (h : Bias P d T) (p : 0 < P) (d0 : 0 < d) : Bias P d (-T) := by
  simpa only [zero_sub] using (Bias.null p d0).sub h

lemma Bias.weaken {B D} (h : Bias P d T) (p : 0 < P) (d0 : 0 < d)
    (pb : P ≤ B) (deep : d ≤ D) :
    Bias B D T where
  reg := h.reg
  zero hx := h.zero hx
  jets hx := by
    have sub := inv_anti₀ (mul_pos p (pow_pos d0 2)) (mul_le_mul pb
      (pow_le_pow_left₀ d0.le deep _) (sq_nonneg _) (p.le.trans pb))
    exact ((h.jets hx).mono_set (fun _ hv => le_trans hv sub)).mono
      (div_le_div_of_nonneg_right pb (Real.exp_pos _).le)
  slopes hx := (h.slopes hx).trans (mul_le_mul pb deep d0.le (p.le.trans pb))

lemma Bias.holds (h : Bias P d T) : EqOn (shift T) id (disk ∩ active) := by
  intro p hp
  rw [shift, h.zero hp]
  simp

variable [Hall] [AddressOK]

lemma Bias.place (h : Bias P d T) : Place disk (shift T) := by
  have rt := h.reg.comp ((RegularOn.id (S := disk)).apply 2) (fun _ hp => AddressOK.axis hp)
  refine .build AddressOK.region (RegularOn.id.add (RegOn.mk3 rt (.const 0)))
    ((Function.LeftInverse.injective (shift_back T)).injOn) (fun p hp => ?_)
  have cd_shift (v : AsymptoticVector3) : dirDerivWithin univ v
    (shift T) p = v + mk3 (dirDerivWithin univ (v 2) T (p 2)) 0 :=
    (HasRegularDerivAlongAt.id.add (CDAt.mk3 (((h.jets (AddressOK.axis hp)).reg.cdat _).comp
      (f := fun x : AsymptoticVector3 => x 2) (HasRegularDerivAlongAt.id.apply 2)) (.const 0))).eqn
  simp [Matrix.det_fin_three, jacobianWithin_apply,
    cd_shift, asymptoticUnitVec, dirDerivWithin_zero_dir]

lemma Bias.maps (h : Bias P d T) (small : P / Real.exp rNeck ≤ Real.exp (-k.B 270)) :
    MapsTo (shift T) disk disk := by
  intro p hp
  apply AddressOK.margin hp
  rw [shift, add_sub_cancel_left, norm_mk3, norm_zero]
  exact max_le ((h.jets (AddressOK.axis hp)).norm.trans small) (Real.exp_pos _).le

lemma Bias.bij (h : Bias P d T) (small : P / Real.exp rNeck ≤ Real.exp (-k.B 270))
    (p : 0 < P) (d0 : 0 < d) : BijOn (shift T) disk disk :=
  InvOn.bijOn ⟨fun _ _ => shift_back .., fun _ _ => shift_forth ..⟩
    (h.maps small) ((h.neg p d0).maps small)

/-- Crude Lipschitz bound on bias slope (we spend the full second derivative). -/
lemma Bias.slope_move (h : Bias P d T) (width : 0 < (P * d ^ 2)⁻¹)
    {y z} (hz : z ∈ Address.axial) (small : ‖y - z‖ < 1) :
    ‖dirDerivWithin univ 1 T y - dirDerivWithin univ 1 T z‖ ≤
      ‖y - z‖ * ((P / Real.exp rNeck / (P * d ^ 2)⁻¹) / (P * d ^ 2)⁻¹) := by
  have op := axial_region.isOpen
  have hh : RegularOn (dirDerivWithin univ 1 T) Address.axial := h.reg.dir (.const 1) op
  refine hh.lip_of_cjet op ?_ width ?_
  · intro t ht
    apply AddressOK.axial_margin hz
    rw [add_sub_cancel_left]
    exact (um_smul_left (col_unit_le ht) le_rfl).trans_lt small
  · intro x hx
    have a := ((h.jets hx).mono_set
      (fun _ hv => mem_closedBall_zero_iff.mp hv)).dirDerivWithin_ball width 1
    rwa [norm_one, one_mul] at a

end

namespace Seam

/-! ## Vertical derivative surcharge -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Jet estimate with separate tag for first vertical derivative.
We will compose local errors with the incoming rotor. For that derivative
we can use larger local directions than we allow in the full composite jet. -/
def Tagged (Q : Set AsymptoticVector3) (p : AsymptoticVector3)
    (A B : ℝ) (f : AsymptoticVector3 → X) : Prop :=
  JetBound Q f p A ∧ ‖dirDerivWithin univ (asymptoticUnitVec 2) f p‖ ≤ B

namespace Tagged

variable {Q : Set AsymptoticVector3} {p : AsymptoticVector3} {A B : ℝ} {f g : AsymptoticVector3 → X}

lemma mono {A' B'} (h : Tagged Q p A B f) (ha : A ≤ A') (hb : B ≤ B') :
    Tagged Q p A' B' f :=
  ⟨h.1.mono ha, h.2.trans hb⟩

lemma zero [ModelVectorSpace X X₀] (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Tagged Q p A B (fun _ => (0 : X)) :=
  ⟨.zero ha, by rwa [dirDerivWithin_const, norm_zero]⟩

lemma add [ModelVectorSpace X X₀] (h : Tagged Q p A B f) (k : Tagged Q p A B g) :
    Tagged Q p A B (fun t => f t + g t) := by
  refine ⟨h.1.add_same k.1, ?_⟩
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  rw [((h.1.reg.cdat _).add (k.1.reg.cdat _)).eqn]
  exact um_add h.2 k.2

lemma comp [ModelVectorSpace X X₀] {Q'} {z : AsymptoticVector3 → AsymptoticVector3} {w : ℝ}
    (h : JetBound Q' f (z p) A) (m : PositiveOrderJetBound Q z p Q') (pos : 0 < w)
    (v : Geo.rod w • dirDerivWithin univ (asymptoticUnitVec 2) z p ∈ Q') :
    Tagged Q p A (A / w) (fun t => f (z t)) := by
  refine ⟨h.comp m, ?_⟩
  rw [((h.reg.cdat _).comp (m.reg.cdat _)).eqn]
  have eq := Geo.norm_rod pos
  have a := (h.dirDerivWithin_of_smul_mem (Geo.rod_ne _) v).norm
  rwa [eq] at a

end Tagged
end

variable [k : Params] [Day] [Act] [Address] [Hall] [AddressOK]
variable {r : Run} {H d D : ℝ} {T : 𝓡 → AsymptoticVector2}
section
variable [Separated k]

lemma Gear.bearing (g : Gear r H d) {z}
    (bias : Bias r.bill d z.bias)
    (place : Place disk z.send) (onto : BijOn z.send disk disk)
    (holds : EqOn z.send id (disk ∩ active))
    (err : ∀ p ∈ disk, Tagged (r.rates H) p (r.bill / d ^ 2) r.bill z.err)
    (hop : ∀ p ∈ disk, Tagged (r.rates H) p (r.bill / d ^ 4) (r.bill / d ^ 2) z.hop) :
    Bearing r d H z where
  bias := bias
  place := place
  onto := onto
  holds := holds
  err hp := (err _ hp).1
  hop hp := (hop _ hp).1
  err_z hp := (err _ hp).2
  hop_z hp := (hop _ hp).2
  movement hp := by
    rw [z.split, add_sub_cancel_left, norm_mk3]
    refine max_lt ((IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt ((bias.jets (AddressOK.axis hp)).norm.trans_lt ?_)
        ((err _ hp).1.norm.trans_lt ?_)))
      ((hop _ hp).1.norm.trans_lt ?_)
    all_goals trop [g.high, g.neck, g.b_pos]

omit [Day] [Address] [Hall] [AddressOK] in
lemma Gear.small (g : Gear r H d) :
    r.bill / Real.exp rNeck ≤ Real.exp (-k.B 270) :=
  (div_le_div_of_nonneg_right g.high (Real.exp_pos _).le).trans (by tfast)

lemma Gear.launch (g : Gear r H d) (b : Bias r.bill d T) :
    Bearing r d H (Rotor.push T) := by
  have c := g.b_pos.le
  have x := div_nonneg c (sq_nonneg d)
  refine g.bearing b b.place (b.bij g.small g.b_pos g.positive) b.holds
    (fun p _ => ?_) (fun p _ => ?_)
  · rw [push_err]; exact .zero x c
  · rw [push_hop]; exact .zero (div_nonneg c (pow_nonneg g.positive.le _)) x

lemma Gear.tail (g : Gear r H d) (b : Bias (r.P ^ 6) d T) :
    Crossing r H d (Rotor.push T) := by
  refine ⟨b, b.place, b.bij
    ((div_le_div_of_nonneg_right g.bill (Real.exp_pos _).le).trans g.small)
    (pow_pos g.p_pos _) g.positive, b.holds, fun _ => ?_, fun _ => ?_⟩
  · rw [push_err]
    exact .zero (div_nonneg (pow_nonneg g.p_pos.le _) (sq_nonneg _))
  · rw [push_hop]
    exact .zero (div_nonneg g.p_pos.le (pow_nonneg g.positive.le _))

end

omit [Day] [Address] [Hall] [AddressOK] in
lemma Gear.widen (g : Gear r H d) : (r.bill * r.depth ^ 2)⁻¹ ≤ width r d :=
  inv_anti₀ (mul_pos (pow_pos g.p_pos _) (pow_pos g.positive _))
    (mul_le_mul g.bill (pow_le_pow_left₀ g.positive.le g.long _)
      (sq_nonneg _) g.b_pos.le)

/-- Situation going into a seam. -/
structure Approach (r : Run) (H D d : ℝ) (ρ : Rotor) : Prop where
  gear : Gear r H d
  le : d ≤ D
  ratio : D ≤ d * r.P
  long : D ≤ r.depth
  bearing : Bearing r D H ρ

namespace Approach

variable {ρ : Rotor} (a : Approach r H D d ρ) {p : AsymptoticVector3}
include a

/-- Derivatives feed into the local seam window. -/
lemma maps (hp : p ∈ disk) :
    PositiveOrderJetBound (r.rates H) ρ.send p (probes r H d) := by
  have d0 := a.gear.positive.trans_le a.le
  have b0 := a.gear.b_pos
  have e := a.gear.ledger
  have fits := inv_anti₀ (mul_pos b0 (pow_pos d0 2)) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ d0.le a.long 2) b0.le)
  exact a.bearing.maps hp (inv_pos.mpr a.gear.h_pos).le
    (inv_pos.mpr (mul_pos b0 (pow_pos (d0.trans_le a.long) 2))).le
    (fits.trans_lt (by trop [e, a.le])) a.gear.widen le_rfl le_rfl fits
    (by trop [e, a.le, a.long]) (by trop [e, a.le]) (by trop [e, a.le])

/-- Vertical derivative of the incoming rotor, normalized at *local* width. -/
lemma tilt (hp : p ∈ disk) :
    Geo.rod (width r d) • dirDerivWithin univ (asymptoticUnitVec 2) ρ.send p ∈ probes r H d := by
  have z : asymptoticUnitVec (2 : Fin 3) 2 = 1 := by simp [asymptoticUnitVec]
  have w := Geo.norm_rod a.gear.width_pos
  have e := a.gear.ledger
  rw [a.bearing.dirDerivWithin_send hp, z]
  constructor
  · rw [map_smul, map_add, hor_asymptoticUnitVec_two, zero_add, hor_mk3]
    have m := um_add' (a.bearing.bias.slopes (AddressOK.axis hp)) (a.bearing.err_z hp)
    exact (norm_smul_le_of_le w.le m).trans (by trop [e, a.le, a.ratio])
  · rw [Pi.smul_apply, Pi.add_apply, z]
    apply um_smul_right w.le
    exact um_add norm_one.le ((a.bearing.hop_z hp).trans (by trop [e, a.le]))

variable [Separated k]

/-- Tilt error when accumulating biases as if vertical label were unchanged. -/
lemma bracket (b : Bias (r.P ^ 6) d T) (hp : p ∈ disk) :
    Tagged (r.rates H) p (r.bill / d ^ 2) r.bill
      (fun x => T (ρ.send x 2) - T (x 2)) := by
  have h := a.bearing
  have m := h.onto.mapsTo
  have g := a.gear
  have e := g.ledger
  have tiny {p} (hp : p ∈ disk) : ‖ρ.send p 2 - p 2‖ < 1 :=
    ((norm_le_pi_norm (ρ.send p - p) 2).trans_lt (h.movement hp)).trans (by tfast)
  constructor
  · -- Interpolate from value to retain the size of the difference.
    have sub : r.rates H ⊆ probes r H d := window_mono le_rfl g.widen
    have reg := b.reg.comp ((RegularOn.id (S := disk)).apply 2) (fun _ hx => AddressOK.axis hx)
    refine g.interp (g.widen.trans g.width_le) ((reg.comp h.place.reg m).sub reg)
      (fun x hx => ((lift H b (m hx)).comp (a.maps hx)).sub ((lift H b hx).mono_set sub))
      (fun x hx => (b.move (AddressOK.axis hx) (tiny hx)).trans ?_) p hp
    exact (mul_le_mul_of_nonneg_right (h.hop hx).norm
      (mul_nonneg (pow_nonneg g.p_pos.le _) g.positive.le)).trans (by trop [e, a.le])
  · have hz := AddressOK.axis hp
    have hy := AddressOK.axis (m hp)
    let u := dirDerivWithin univ (asymptoticUnitVec 2) ρ.hop p
    rw [(((b.jets hy).reg.cdat _).comp (f := fun x => ρ.send x 2)
      ((h.place.regAt hp).cdat _ |>.apply 2)).sub
      (((b.jets hz).reg.cdat _).comp (f := fun x : AsymptoticVector3 => x 2)
        (HasRegularDerivAlongAt.id.apply 2)) |>.eqn]
    rw [h.dirDerivWithin_send hp, Pi.add_apply, show asymptoticUnitVec
      (2 : Fin 3) 2 = 1 by simp [asymptoticUnitVec]]
    change ‖dirDerivWithin _ (1 + u) T _ - _‖ ≤ _
    rw [dirDerivWithin_add_dir, show u = u • 1 by simp, dirDerivWithin_smul_dir, add_sub_right_comm]
    refine um_add ?_ ?_
    -- Change in slope by the axial hop; slope times derivative of hop.
    · have width := g.width_pos
      refine (b.slope_move width hz (tiny hp)).trans ?_
      exact (mul_le_mul_of_nonneg_right (h.hop hp).norm (div_nonneg (div_nonneg
        (div_nonneg (pow_nonneg g.p_pos.le _) (Real.exp_pos _).le) width.le) width.le)).trans
          (by trop [e, a.le, g.high])
    · exact (norm_smul_le_of_le (h.hop_z hp) (b.slopes hy)).trans (by trop [e, a.le])

/-- Incorporate one crossing, coming from a deeper piece carrying
the target bias adjusted for this crossing. -/
lemma advance {z : Rotor} (c : Crossing r H d z)
    (b : Bias r.bill d T) (eq : ρ.bias = T - z.bias) :
    Bearing r d H ⟨T, z.send ∘ ρ.send⟩ := by
  have g := a.gear
  have h := a.bearing
  have e := g.ledger
  have m := h.onto.mapsTo
  have down (n : ℕ) := div_le_div_of_nonneg_left g.b_pos.le
    (pow_pos g.positive n) (pow_le_pow_left₀ g.positive.le a.le _)
  refine g.bearing b (c.place.comp h.place m) (c.onto.comp h.onto)
    (fun p hp => (congrArg z.send (h.holds hp)).trans (c.holds hp))
    (fun p hp => ?_) (fun p hp => ?_)
  · rw [show (Rotor.mk T (z.send ∘ ρ.send)).err = fun x =>
          (z.err (ρ.send x) + ρ.err x) + (z.bias (ρ.send x 2) - z.bias (x 2)) from by
      funext x
      simp only [Rotor.err, eq, Function.comp_apply, Pi.sub_apply, map_sub]
      abel]
    have new := Tagged.comp (c.err (m hp)) (a.maps hp) g.width_pos (a.tilt hp)
    refine Tagged.add (.add ?_ ⟨(h.err hp).mono (down _), h.err_z hp⟩) (a.bracket c.bias hp)
    exact new.mono (by trop [e]) (by trop [e])
  · rw [show (Rotor.mk T (z.send ∘ ρ.send)).hop = fun x =>
        z.hop (ρ.send x) + ρ.hop x from funext (fun _ => (sub_add_sub_cancel ..).symm)]
    have new := Tagged.comp (c.hop (m hp)) (a.maps hp) g.width_pos (a.tilt hp)
    refine Tagged.add ?_ ⟨(h.hop hp).mono (down _), (h.hop_z hp).trans (down _)⟩
    exact new.mono (by trop [e]) (by trop [e])

end Approach

/-! ## The tour -/

variable [Separated k] [Encore] [LaunchDepth.Cabinet] [GridOK] [Ready₂] [ArcOK] [Readout₂]
variable [NearlyInternal.ColKernelTheory]
variable {B : Type} [Nonempty B] {Y : ℕ → Pose B}

/-- Run to gate `j` with prescribed bias there. -/
lemma chain (drive : Drive r H Y) {j} (lo : r.start ≤ j) (hi : j ≤ r.stop)
    (b : Bias r.bill (R₂ j) T) :
    ∃ L : ℕ → Rotor, L r.start = Rotor.push (L r.start).bias ∧ (L j).bias = T ∧
      (∀ i, r.start ≤ i → i ≤ j → Bearing r (R₂ i) H (L i)) ∧
      (∀ i, r.start ≤ i → i < j → ∀ s ∈ gateOverlap i, ∀ β,
        EqOn (freeze (Y i β) s ∘ (L i).send) (freeze (Y (i + 1) β) s ∘ (L (i + 1)).send) disk) := by
  induction j, lo using Nat.le_induction generalizing T with
  | base =>
    refine ⟨fun _ => Rotor.push T, rfl, rfl, fun i le ge => ?_, fun _ le gt => (gt.not_ge le).elim⟩
    rw [le_antisymm ge le]
    exact (gear drive.pays ⟨le_rfl, hi⟩).launch b
  | succ i lo ih =>
    obtain ⟨z, c, meet⟩ := collision drive lo hi
    have g := gear drive.pays ⟨lo.trans (Nat.le_succ _), hi⟩
    have prev := (Nat.le_succ _).trans hi
    have old := gear drive.pays ⟨lo, prev⟩
    have step := ratio r (show i < t2.m from Nat.lt_of_succ_le (hi.trans (order r).2))
    -- Back-propagate bias.
    have left := (b.weaken g.b_pos g.positive le_rfl step.1).sub
      (c.bias.weaken (pow_pos g.p_pos _) g.positive g.bill step.1)
    obtain ⟨L, start, last, bearing, seam⟩ := ih prev left
    have a : Approach r H (R₂ i) (R₂ (i + 1)) (L i) :=
      ⟨g, step.1, step.2, old.long, bearing i lo le_rfl⟩
    -- Pass forward across this seam.
    let L' : ℕ → Rotor := fun n => if n ≤ i then L n else ⟨T, z.send ∘ (L i).send⟩
    have before {n} (h : n ≤ i) : L' n = L n := ite_eq_left h
    have at_end : L' (i + 1) = ⟨T, z.send ∘ (L i).send⟩ := ite_eq_right (Nat.not_succ_le_self _)
    refine ⟨L', by rwa [before lo], by rw [at_end], ?_, ?_⟩
    · intro n hn le
      rcases le.eq_or_lt with rfl | lt
      · rw [at_end]
        exact a.advance c b last
      · replace lt := Nat.le_of_lt_succ lt
        rw [before lt]
        exact bearing _ hn lt
    · intro n hn ni
      replace ni := Nat.le_of_lt_succ ni
      rw [before ni]
      rcases ni.eq_or_lt with e | l
      · subst n
        rw [at_end]
        exact fun s hs β _ hp => meet s hs β (a.bearing.onto.mapsTo hp)
      · rw [before l]
        exact seam _ hn l

lemma tour (drive : Drive r H Y) (b : Bias r.P (R₂ r.stop) T) :
    ∃ t, Rides r H Y T t := by
  have g := gear drive.pays ⟨(order r).1, le_rfl⟩
  have p6 := pow_pos g.p_pos 6
  have b6 := b.weaken g.p_pos g.positive
    (le_self_pow₀ g.one (by decide : 6 ≠ 0)) le_rfl
  obtain ⟨L, start, last, bearing, seam⟩ := chain drive (order r).1 le_rfl
    (b6.weaken p6 g.positive g.bill le_rfl)
  -- Tail: final virtual crossing which only unshifts terminal bias.
  have c := g.tail (b6.neg p6 g.positive)
  have a : Approach r H (R₂ r.stop) (R₂ r.stop) (L r.stop) :=
    ⟨g, le_rfl, le_mul_of_one_le_right g.positive.le g.one, g.long, bearing _ (order r).1 le_rfl⟩
  have tail := a.advance c (Bias.null g.b_pos g.positive)
    (show (L r.stop).bias = 0 - (-T) by simpa only [zero_sub, neg_neg] using last)
  exact ⟨⟨L, ⟨_, _⟩⟩, {
    bearing hi := bearing _ hi.1 hi.2
    start := start
    stop := last
    tail := tail
    tail_bias := rfl
    tail_shift := fun _ _ => shift_forth ..
    seam := fun h l => seam _ h l
  }⟩

end Seam

end

public theorem guide [NearlyInternal.ColKernelTheory] :
    WStep (AddressOK GridOK Ready₂ ArcOK Readout₂) (: Guide) := by
  filter_upwards [eventually_isSeparated] with k hk
  intros
  have positive (r : Run) : 0 < R₂ r.stop :=
    (Seam.gear (show r.pays r.maxRate from ⟨by cases r <;> tfast, le_rfl⟩)
      ⟨(Seam.order r).1, le_rfl⟩).positive
  exact {
    make drive _ b := Seam.tour drive b
    zero {r} := Bias.null (by cases r <;> tfast) (positive r)
    relay h := (h.bearing ⟨le_rfl, (Seam.order .first).1⟩).bias.weaken
      (by tfast) (positive .second) (by tfast) le_rfl
  }

end PressureFeedback.VV

end

end OAI.MathematicalPhysics.NavierStokes
