module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.TransportAndReversal

/-!
# The four-stroke scripts

Paper III, especially §§RO.r,v. E scripts for leading stress:
a prefix of strong strokes, then a terminal probe.
We allow length up to five (four strong strokes and one
probe) rather than four; in particular there's room to
arrange zero axial spin on arriving at a tilted probe.

A tag templates the strong strokes (possibly of zero strength)
and the probe key after all of them. Here we build and price
this chain; each **tier** is a potential insertion point,
with a definite frame on each of the long and short journeys.
We get matching substitutions on the two journeys:
see the spin and synchronization theorem `through`, and
`twin` for frame agreement on the common suffix.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback PolarPhase Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

open Journey Pulse Material Geo ClockAgreement
variable [Scale] [p : Params]

abbrev Tier := Fin 5
abbrev Step := Fin 4

/-- Script selector within one of the books. -/
structure Tag where
  fast : Bool
  index : 𝓡

def plain (j : 𝓡) : Key := ⟨j, 0⟩

section Template

variable [Plan]

namespace Tag
variable (d : Tag)

def Here := d.index ∈ (book d.fast).tags

def atom := (book d.fast).get d.index

def ending : Key := ⟨d.atom.probeKey, d.atom.tilt⟩

def stroke (i : Step) : Shear :=
  let w := plain (d.atom.key i)
  ⟨w, fun x => d.atom.rate i x / w.ν⟩

/-- Quotient for amplitude by the garden. -/
def trim (i : Step) (x) :=
  rpm d.fast i d.index x / (d.stroke i).key.ν

/-- Frame at the tier. -/
def F : Tier → PairHistory :=
  Fin.induction Journey.F
    (fun i G j => (d.stroke i).advance j (G j))

/-- Pull back a stress inserted at the tier. -/
def pull : Tier → Journey → History → History :=
  Fin.induction (fun _ => id)
    (fun i P j S => P j ((d.stroke i).pass j (d.F i.castSucc j) S))

/-- Single payment (with weight 1) at tier n. -/
def atomPay (n : Tier) (w : Key) : PairHistory :=
  fun j => d.pull n j (unitProbe (d.F n j) w)

/-- The intended atom payment of this tag. -/
def pulse := d.atomPay 4 d.ending

variable (j : Journey)

theorem pulse_eq (x) :
    d.pulse j x = d.atom.response grid x (E.frame x) j.start (j.F x) := rfl

theorem F_succ (i : Step) :
    d.F i.succ = fun j => (d.stroke i).advance j (d.F i.castSucc j) := by
  unfold F; rw [Fin.induction_succ]

theorem pull_succ (i : Step) :
    d.pull i.succ j = fun S =>
      d.pull i.castSucc j ((d.stroke i).pass j (d.F i.castSucc j) S) := by
  unfold pull; rw [Fin.induction_succ]

variable [Farm]

/-- Current axial spin. -/
def axle (n : Tier) (x) :=
  Reserve.spin x + ∑ i : Fin n.val,
    d.atom.rate (i.castLE (Nat.le_of_lt_succ n.isLt)) x

omit p in
theorem axle_zero (x) : d.axle 0 x = Reserve.spin x := by simp [axle]

end Tag

end Template

/-! ## Checks on strokes -/

theorem norm_keys {j} (h : j ∈ grid.keys) : ‖j‖ ≤ pr 329.5 :=
  (Lattice.key_norm h).trans grid_good.mesh.le

section
variable [Separated p]

namespace Key

theorem firm_keys {j} (h : j ∈ grid.keys) : (plain j).Firm :=
  ⟨⟨grid_good.unit h, .inl rfl⟩, rfl, Lattice.ratio h⟩

end Key

-- Frame price ladder. Full price after stroke 3;
-- before, enough to cover steps at the slow launch price.
namespace Tag.Here

private abbrev launch (i : Step) := if i = 3 then pr 328.1 else pr 325.1

private abbrev running (n : Tier) :=
  match n.val with
  | 0 => pr 325.2
  | 1 => pr 325.3
  | 2 => pr 325.4
  | 3 => pr 325.5
  | _ => roof

private theorem funds (i : Step) :
    running i.castSucc ≤ pr 325.8 ∧ running i.succ ≤ roof ∧
    running i.castSucc ^ 26 * launch i ≤ running i.succ := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> tfast

end Tag.Here

end

variable [Plan]

section Individual

variable [Farm] [Planned]
variable {d : Tag} {x : AsymptoticVector3}

namespace Tag.Here
variable (hd : d.Here)
include hd

theorem atom : d.atom.Valid grid := (Planned.valid d.fast).atoms _ hd

theorem amp (i) (hx : x ∈ Journey.W) : (d.stroke i).a x = gardenA x * d.trim i x := by
  show d.atom.rate i x / _ = _
  rw [Tag.atom, Planned.rates _ _ _ hd x hx, mul_div_assoc]; rfl

variable [Separated p]

theorem stroke (i) : (d.stroke i).key.Firm :=
  Key.firm_keys (hd.atom.keys i)

theorem ending : d.ending.Good :=
  ⟨grid_good.unit hd.atom.probe, hd.atom.tilt⟩

theorem rate (i x) : (d.stroke i).a x * (d.stroke i).key.ν = d.atom.rate i x :=
  div_mul_cancel₀ _ (hd.stroke i).ν_ne

theorem axle (i : Step) (x) :
    d.axle i.succ x = d.axle i.castSucc x + (d.stroke i).a x * (d.stroke i).key.ν := by
  erw [hd.rate, Tag.axle, Tag.axle, Fin.sum_univ_castSucc, ← add_assoc]
  rfl

theorem trim (i) :
    MovingDomain.LineExtensionBound (land (ball 405))
      (d.trim i) (pr (if d.fast then 328.1 else 325.1)) := by
  unfold Tag.trim
  simp only [div_eq_mul_inv]
  jets [(Planned.rate_price d.fast i).loan _ hd]
  trop [(hd.stroke i).ν]

private theorem wages (i) :
    MovingDomain.LineExtensionBound (land (ball 405))
      (d.stroke i).a (pr (if d.fast then 328.1 else 325.1)) :=
  ((Planned.garden.mul (hd.trim i)).mono (by rw [one_mul])).congr (fun _ hx => hd.amp i hx)

theorem strong (i) : Strong (d.stroke i) :=
  ⟨hd.stroke i, (hd.wages i).mono (by split <;> tfast)⟩

/-- Even on a fast script, the earlier strokes are inexpensive. -/
private theorem slow (i) (hk : ¬ (d.fast ∧ i = 3)) :
    MovingDomain.LineExtensionBound (land (ball 405)) (d.stroke i).a (pr 325.1) := by
  rcases d with ⟨_ | _, e⟩
  · exact hd.wages i
  have hr := Planned.fast e hd i (fun h => hk ⟨rfl, h⟩)
  exact ((LineExtensionBound.zero _).mono (Real.exp_pos _).le).congr (fun _ _ => by
    simp [Tag.stroke, Tag.atom, hr])

variable [Kit] [YardLaws]

private theorem mission {j} (trip : Trip j) (hj : Crosses j) (i) :
    MovingDomain.LineExtensionBound (land (ball 405))
      (d.stroke i).a (launch i) ∧ Sweep (d.stroke i) j d.fast := by
  by_cases fast : d.fast ∧ i = 3
  · obtain ⟨k, rfl⟩ := fast
    rcases d with ⟨_, e⟩
    cases k
    refine ⟨hd.wages 3, ?_⟩
    intro x hx t ht w hw
    rw [hd.rate]
    exact hj.clock e hd x hx t ht w hw
  · have amp := hd.slow i fast
    exact ⟨amp.mono (by unfold launch; split <;> tfast),
      trip.slow ⟨(hd.stroke i).toGood, amp⟩ d.fast⟩

variable [SectorTheory]

/-- Good frame prices and temporal sector control at every tier. -/
theorem track {j : Journey} (hj : Trip j) (hc : Crosses j) (n : Tier) :
    Track j d.fast (d.F n j) := by
  suffices TrackAt j d.fast (d.F n j) (running n) from this.full
  induction n using Fin.induction with
  | zero => exact hj.start _
  | succ i ih =>
    obtain ⟨low, high, gain⟩ := funds i
    rw [Tag.F_succ]
    obtain ⟨amp, sweep⟩ := hd.mission hj hc i
    exact ih.advance low (hd.stroke i) amp
      (by unfold launch; split <;> tfast) sweep high gain

theorem far (n) :
    Track long d.fast (d.F n long) :=
  hd.track long_trip Planned.long_cross n

end Tag.Here

/-! ## Clearance and synchronization -/

variable [Separated p] [Kit] [YardLaws]

theorem Key.Firm.angle {w : Key} (hw : w.Firm) (hx : x ∈ Journey.W) :
    AngleOK comparison (w.k x) := by
  refine ⟨hw.ne hx, ?_⟩
  have a := w.eval_y hx
  rw [dotProduct_hor, y_hor, mul_zero, add_zero] at a
  have b := norm_dotProduct_le (hor (w.k x)) (hor (E.frame x).y)
  rw [a, hw.ν] at b
  rw [← dotProduct_asymptoticUnitVec (w.k x), show asymptoticUnitVec 2 =
    (E.frame x).x from rfl, w.eval_x hx, norm_neg]
  change _ ≤ pr 403 ^ 3 * _
  trop [b, hw.mild, (norm_hor_le _).trans (y_lineExtensionBound.bound hx)]

theorem Strong.licensed {s : Shear} (hs : Strong s) (hx : x ∈ Journey.W) :
    Licensed comparison (s.key.k x) (s.a x • (E.frame x).kx) := by
  refine ⟨hs.key.angle hx, ?_, ?_⟩ <;>
    rw [Key.axial hx hs.key.straight]
  · rw [Pi.smul_apply, show Polar.D x 2 = 0 from d_hor _, smul_zero]
  · have h := (axis_lineExtensionBound Kit.axes.D_price).bound hx
    change _ ≤ pr 402
    trop [h, hs.amp.bound hx, hs.key.ν]

namespace Tag.Here
variable (hd : d.Here)
include hd

variable [SectorTheory]

/-- Axiality for the next clearance test; and agreement
in the form stable through more steps. -/
theorem through (hx : x ∈ Journey.W) (n : Tier) :
    Bearing long (d.F n long) x (d.axle n x) ∧
      Agreement comparison (128 - n.val) (d.axle n x • Polar.D x)
        (d.F n long x) (d.F n short x) := by
  induction n using Fin.induction with
  | zero => rw [Tag.axle_zero]; exact ⟨start_bearing hx, Planned.sync x hx⟩
  | succ i ih =>
    rw [show 128 - i.castSucc.val = 128 - i.succ.val + 1 by simp; omega] at ih
    have s := hd.stroke i
    rw [hd.axle, Tag.F_succ, Bearing, add_smul, ← Key.axial hx s.straight]
    exact ⟨ih.1.turned hx (hd.far _) s.toGood (.inl s.straight),
      (ih.2.flash ((hd.strong i).licensed hx)
        ((d.stroke i).key.clearance hx (.inl s.straight))).2.2⟩

theorem end_clear (hx : x ∈ Journey.W) :
    OpenKey long (d.F 4 long) x d.ending :=
  ⟨_, (hd.through hx 4).1,
    or_iff_not_imp_left.mpr (fun h => Planned.clears _ _ hd h x hx)⟩

theorem twin (n) :
    Twin d.fast (d.F n) :=
  ⟨hd.far n, hd.track short_trip Planned.short_cross n, fun _ hx _ ht =>
    (hd.through hx n).2.eq ht⟩

/-! ## The pulse through the four strokes -/

theorem pulls (n : Tier) {S A} (h : Matches d.fast S A) :
    Matches d.fast (fun j => d.pull n j (S j)) ((roof ^ 50) ^ n.val * A) := by
  induction n using Fin.induction generalizing S A with
  | zero => rw [Fin.val_zero, pow_zero, one_mul]; exact h
  | succ n ih =>
    simp only [Tag.pull_succ, Fin.val_succ, pow_succ _ n.val, mul_assoc]
    exact ih ((hd.twin n.castSucc).pass (hd.strong n) h)

theorem pulse : Matches d.fast d.pulse (pr 329) :=
  (hd.pulls 4 ((hd.twin 4).probe hd.ending)).mono (by tfast)

end Tag.Here

end Individual

/-! ## Joint regularity through tag families -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {D : Set X} {x : X → AsymptoticVector3}

/-- Family of tags in one book with NI dependence on the parameter. -/
structure Tags (D : Set X) where
  fast : Bool
  index : X → 𝓡
  ni : NearlyInternalOn index D
  maps : MapsTo index D (book fast).tags

namespace Tags
variable (d : Tags D)

def read (i : X) : Tag := ⟨d.fast, d.index i⟩

instance : CoeFun (Tags D) (fun _ => X → Tag) := ⟨read⟩

omit p in
theorem here (i) (hi : i ∈ D) : (d i).Here := d.maps hi

variable [Farm]

omit p in
theorem flow {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] (hx : Labels D x)
    {f : 𝓡 × AsymptoticVector3 → Y} (hf : NearlyInternalOn f ((book d.fast).tags ×ˢ Journey.W)) :
    NearlyInternalOn (fun i => f (d.index i, x i)) D :=
  hf.comp (d.ni.prod hx.ni) fun _ hi => ⟨d.maps hi, hx.mem hi⟩

variable [Planned] [Separated p]

theorem ending : KeyNI D (fun i => (d i).ending) :=
  ⟨(Planned.valid d.fast).probe.comp d.ni d.maps,
   (Planned.valid d.fast).tilt.comp d.ni d.maps,
   fun i hi => (d.here i hi).ending⟩

theorem key (n) : KeyNI D (fun i => ((d i).stroke n).key) :=
  ⟨((Planned.valid d.fast).key n).comp d.ni d.maps,
   .const _, fun i hi => ((d.here i hi).stroke n).toGood⟩

variable (hx : Labels D x)
include hx

theorem trim (n) : NearlyInternalOn (fun i => (d i).trim n (x i)) D :=
  (d.flow hx (Planned.rate_price d.fast n).ni).div
    (d.key n).ν (fun i hi => ((d.key n).good i hi).ν_ne)

theorem stroke (n) : ShearNI D x (fun i => (d i).stroke n) :=
  ⟨d.key n, ((Planned.garden.ni.comp hx.ni hx.mem).mul (d.trim hx n)).congr
    fun i hi => (d.here i hi).amp n (hx.mem hi)⟩

variable [Kit] {j : Journey} (hj : Trip j)
include hj

theorem frame (n) : FrameNI j D x (fun i => (d i).F n j) := by
  induction n using Fin.induction with
  | zero => exact hx.start hj
  | succ n ih =>
    simp only [Tag.F_succ]
    exact ih.advance (d.stroke hx n)

theorem pull (n) {S} (hS : PathsNI j D x S) :
    PathsNI j D x (fun i => (d i).pull n j (S i)) := by
  induction n using Fin.induction generalizing S with
  | zero => exact hS
  | succ n ih =>
    simp only [Tag.pull_succ]
    exact ih ((d.frame hx hj _).pass (d.stroke hx n) hS)

theorem atom_pay (n) {w} (hw : KeyNI D w) :
    PathsNI j D x (fun i => (d i).atomPay n (w i) j) :=
  d.pull hx hj n ((d.frame hx hj n).probe hw)

theorem pulse :
    PathsNI j D x (fun i => (d i).pulse j) :=
  d.atom_pay hx hj 4 d.ending

end Tags

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
