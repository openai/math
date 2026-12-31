module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Survey
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.IncidentEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAPI
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement
public import OAI.Analysis.AsymptoticField.Flow.Peano
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.LocalProgramKit
import OAI.Analysis.AsymptoticField.MovingDomain.SharpArcs
import OAI.Analysis.AsymptoticField.Flow.TwoWay
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Reciprocity
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.SpacetimeVolumeAndDivergence
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Leakage
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LocalProgram

open Analysis.AsymptoticField PressureLaw Set
open scoped FastCol FastVJet Matrix Matrix.Norms.Elementwise Quick
open Spool Moments Ports PressureFeedback Office Clock Slot

section Gauge

variable [Scale]

/-! ## Transport on an open interval -/

namespace Escapement
open Filter Topology

variable {A : 𝓡 → AsymptoticMatrix3} {s t : 𝓡} {B : ℝ}

abbrev mv (A : 𝓡 → AsymptoticMatrix3) (s) (x) := A s *ᵥ x

/-- Fundamental solution jet estimate by induction: include a
unit-jet coefficient matrix on the left of F. -/
lemma jet_ode {F : 𝓡 → AsymptoticMatrix3} {S : Set 𝓡} (h : ‖F t‖ ≤ B) (r : RegularAt F t)
    (j : ∀ d ∈ S, JetBound S (fun x => d • A x) t 1)
    (ode : ∀ᶠ x in 𝓝 t, dirDerivWithin univ 1 F x = A x * F x) :
    JetBound S F t B := by
  have bound vs (hv : ∀ d ∈ vs, d ∈ S) {G} (g : JetBound S G t 1) :
      ‖cds univ vs (fun x => G x * F x) t‖ ≤ B := by
    induction vs using List.reverseRecOn generalizing G with
    | nil =>
      exact (norm_matMul_le ..).trans
        ((mul_le_of_le_one_left (norm_nonneg _) g.norm).trans h)
    | append_singleton vs d ih =>
      rw [cds_append, cds_singleton]
      simp only [List.forall_mem_append, List.mem_singleton, forall_eq] at hv
      rw [cds_congr_nhds (g := fun x => (dirDerivWithin univ d G x + G x * (d • A x)) * F x) ?_]
      · exact ih hv.1 (((g.cd hv.2).add (g.matMul (j d hv.2))).mono (by simp))
      filter_upwards [r.eventually, g.reg.eventually, ode] with x f g' e
      rw [g'.cdr.dirDerivWithin_matMul f.cdr, add_mul, mul_assoc, smul_mul_assoc,
        dirDerivWithin_as_smul_deriv F, deriv_as_dirDerivWithin, e]
  exact ⟨r, fun vs
    hv => by simpa using bound vs hv ((JetBound.const (1 : AsymptoticMatrix3)).mono norm_one.le)⟩

variable {P : Box 𝓡}

/-- Control of the fundamental solution and its inverse. -/
lemma frames (g : P.grade = 0) (o : IsOpen P.U) (c : P.U.OrdConnected)
    (r : RegularOn A P.U) (hs : s ∈ P.U)
    (a : ∀ x ∈ P.U, ∀ y ∈ P.U, LinStable (mv A) x y B)
    (j : ∀ t ∈ P.U, t ∈ P.test → ∀ d ∈ P.thin t, JetBound (P.thin t) (fun x => d • A x) t 1) :
    ∃ U V, Tab P U B ∧ Tab P V B ∧
      (∀ t ∈ P.U, U t * V t = 1) ∧
      EqOn (dirDerivWithin univ 1 U) (fun t => -(A t)ᵀ * U t) P.U := by
  obtain ⟨F, R, w⟩ := fundamental r.ni c hs a
  have b := (a s hs s hs).nonneg
  have control {H X : 𝓡 → AsymptoticMatrix3} (h : RegularOn H P.U)
      (k : ∀ t ∈ P.U, t ∈ P.test → ∀ d ∈ P.thin t, JetBound (P.thin t) (fun x => d • H x) t 1)
      (w : CTraj (fun t M => H t * M) X P.U) (m : ∀ t ∈ P.U, ‖X t‖ ≤ B) :
      Tab P X B ∧ EqOn (dirDerivWithin univ 1 X) (fun t => H t * X t) P.U := by
    have e : RegularOn (fun p => H p.1) (P.U ×ˢ (univ : Set AsymptoticMatrix3)) :=
      h.comp RegularOn.id.fst fun _ ht => ht.1
    have v := w.reg (e.matMul RegularOn.id.snd)
    have d : EqOn (dirDerivWithin univ 1 X) (fun t => H t * X t) P.U :=
      fun x hx => dirDerivWithin_of_hasDerivAt ((w.deriv x hx).hasDerivAt (o.mem_nhds hx))
    exact ⟨Tab.of_cjet g v b (fun _ ht he =>
      jet_ode (m _ ht) (v.regAt (o.mem_nhds ht)) (k _ ht he)
        (d.eventuallyEq_of_mem (o.mem_nhds ht))), d⟩
  have f := control r j w.path w.bound
  have v := control r.transpose.neg
    (fun t ht he k hk => by simpa using (j t ht he k hk).transpose.neg) w.rev w.rev_bound
  exact ⟨_, _, v.1, f.1.transpose, w.inv, v.2⟩

end Escapement

/-! ## Gradient of the regular field at parcel

`vapor` = full ambient gradient, in labels
`wick` = regular field gradient at parcel

`Air.projection` identifies the projection of the vorticity system.
For the reimbursement equality, we need this to use self-adjointness
and then lift sampling. For pricing, we need this for estimates on
all direction scales.
-/

variable [p : Params] [Office] [Clock]

/-- Smooth-motion ambient history, composed into labels. -/
def skywind (h j : Line) (t) := incident h j t ∘ (smooth.shot t).Y

def vapor (h j) (q : Event) :=
  MovingDomain.jacAt (smooth.shot q.1).Y (skywind h j q.1) q.2

/-- Reference gradient (regular part). -/
def wick (h : Line) (t) := jacobianWithin univ (Slot.regField (h t)) (parcel t)

def breeze (t) := slice (PressureLaw.dot smooth.Y) t

def Air (h j : Line) : Prop :=
  ∀ t ∈ hoursOn, MovingDomain.Velocity Ω venue.R (smooth.shot t).Y (breeze t) (skywind h j t)

namespace Air

variable [Compare] [Velocity]

variable {t : 𝓡}

omit [Compare] in
theorem gradient (ht : t ∈ hoursOn) {x} (hx : x ∈ Ω) :
    (smooth.shot t x).A = MovingDomain.jacAt (smooth.shot t).Y (breeze t) x :=
  Velocity.strain (show (t, x) ∈ _ from ⟨ht, hx⟩)

variable [NearlyInternal.ColKernelTheory]
variable {h j} (w : Air h j)
include w

/-- The self-field accounts for the projection of each curl row. -/
theorem projection (ht : t ∈ hoursOn) {x} (hx : x ∈ Ω) (i) :
    smooth.leray Ω (fun q => smooth.B q i) (t, x) =
      (smooth.A (t, x) - vapor h j (t, x)).col i := by
  let s := smooth.shot t
  let J := MovingDomain.jacAt s.Y (breeze t)
  have e : EqOn (fun x => (s x).B i) (fun x => ((J x)ᵀ - J x) i) Ω :=
    fun _ hx => by dsimp only; rw [Spot.B, gradient ht hx]
  change s.leray Ω (fun x => (s x).B i) x = ((s x).A - _).col i
  rw [Shot.leray, (smooth_ok ht).push_congr (w t ht).place.op e, gradient ht hx]
  exact MovingDomain.Velocity.projected (w t ht) hx i

omit w [Compare] [NearlyInternal.ColKernelTheory] in
lemma vol_label (ht : t ∈ hoursOn) {E : Type} [NormedAddCommGroup E]
    {E₀ : ℕ → Type} [Model E E₀] [NormedSpace 𝓡 E] (f : AsymptoticVector3 → E) :
    (smooth.shot t).vol Ω f = labelIntegral Ω f := by
  refine labelIntegral_congr fun x hx => ?_
  have e : (smooth.shot t).density x = 1 := Velocity.det (show (t, x) ∈ _ from ⟨ht, hx⟩)
  rw [e, one_smul]

/-- Impulse reciprocity. The i-th integrated recoil sees only
column i of the ambient gradient. -/
theorem recoil (ht : t ∈ hoursOn) {m} (hm : Source Ω m) (i) :
    effect (smooth.shot t) Ω m i =
      (smooth.shot t).vol Ω (fun x => (vapor h j (t, x)).col i ⬝ᵥ m x) := by
  rw [effect, vol_label ht, vol_label ht]
  refine Eq.trans ?_ (MovingDomain.Velocity.reciprocity (w t ht) hm i)
  refine congrFun (labelIntegral_congr fun x hx => ?_) i
  rw [← gradient ht hx, Shot.tr, Matrix.mulVec_sub, sub_sub_eq_add_sub, Matrix.mulVec_mulVec,
    ← ((smooth_ok ht).spot x hx).vac_diff, Matrix.sub_mulVec, add_sub_cancel]
  rfl

section

/-! ## Applying to our lift -/

variable [VJet.ColFunctions] (k : Kit)

theorem sample (ht : t ∈ hoursOn) (z) (i) :
    (smooth.shot t).vol Ω (fun x => (vapor h j (t, x)).col i ⬝ᵥ k.force z (t, x)) =
      ((wick h t).col i ⬝ᵥ z) := by
  have hm := k.packed_force ht z
  have p : MovingDomain.put Ω (smooth.shot t).Y (slice (k.force z) t) = _ := hm.push
  rw [vol_label ht]
  refine MovingDomain.Velocity.probe (h := h t) (j := child j t) (t := t)
    (w t ht) hm.source ?_ ?_ i
  · exact p.symm ▸ k.lifted.regular z t ht
  by_cases e : 1 ≤ t
  · exact .inr (p.symm ▸ k.force_silent ht e z)
  · exact .inl (ite_eq_right e)

/-- Sample the regular ambient gradient at parcel by the recoil. -/
theorem net (ht : t ∈ hoursOn) (z) :
    effect (smooth.shot t) Ω (fun x => k.game.P (t, x) *ᵥ z) = (wick h t)ᵀ *ᵥ z := by
  simp_rw [k.mul_force]
  exact funext fun i => (w.recoil ht (k.packed_force ht z).source i).trans (w.sample k ht z i)

end

variable [Projection]
variable (k : Kit)

/-! ## Rates -/

/-- Recover the ambient matrix bills by Leray estimates. -/
theorem vapor_price {test P S L}
    (ht : test ⊆ wide) (hp : ∀ t ∈ test, P t ⊆ geometryPace t)
    (hs : S ⊆ ball (cost 545))
    (a : Tab ((Drum.temp test P S ∅ 0).box venue.b) smooth.A L) :
    Tab ((Drum.temp test P S ∅ 0).box venue.b) (vapor h j) L := by
  have v := venue_ok
  have d := Compare.matchup.day
  have b : Tab _ smooth.B L := (a.transpose.sub a).mono (max_le le_rfl le_rfl)
  have move : Movement Ω test (shifts (S ∪ ∅) P) smooth.Y := by
    rw [union_empty]
    intro t ht' x hx y hy
    exact JetBound.mono_set (d.move t (ht ht') x hx y hy)
      (union_subset_union (prod_mono subset_rfl hs) (prod_mono (hp t ht') subset_rfl))
  refine Tab.of_entry a.nonneg fun i l => ?_
  have r : venue.b.Packed (fun q => smooth.B q l) := by
    exact ⟨_, v.inner, v.core.trans (v.cover.trans v.workspace), fun t ht x hx ne =>
      d.support t ht x hx fun e => ne (congrFun e l)⟩
  have m := (d.vie.leray_vie v.board).tab move r (b.rowApply l)
  refine (((a.entry i l).sub (m.apply i)).mono (max_le le_rfl le_rfl)).congr v.board.isOpen ?_
  rintro ⟨t, x⟩ hq
  beta_reduce
  rw [w.projection hq.1 hq.2]
  exact (sub_sub_cancel _ _).symm

theorem dawn_vapor : Tab (pink.box venue.b) (vapor h j) PressureLaw.startup :=
  w.vapor_price (Icc_subset_Icc_right (hand_lt_finish (by trop)).le)
    (fun _ ht _ hd => .inl ⟨ht.2, hd⟩) (empty_subset _) Velocity.pink

variable [FarApart]

theorem sunny_vapor : Tab (plan.box venue.b) (vapor h j) (cost 545) :=
  (w.vapor_price subset_rfl (fun _ _ => subset_rfl) subset_rfl
    Compare.matchup.day.rate.A).restrict sunny_plan.box

variable [VJet.ColFunctions]

include k in
/-- Via the same sampling identity, price the regular part: leverage
matrix estimates tested on the translation sample. This avoids any direct
pricing assumption on the incident history. -/
theorem wick_price : Tab (clock venue) (wick h) (cost 547) := by
  refine Tab.of_entry (by trop) fun i l => ?_
  let m := k.force (asymptoticUnitVec i)
  let f (q) := (vapor h j q).col l ⬝ᵥ m q
  have a : Tab _ f _ := (w.sunny_vapor.col l).dot (k.price.col i)
  have r : venue.b.Packed f :=
    ⟨_, k.inset.1, k.inset.2, fun t ht x hx ne =>
      (k.packed_force ht (asymptoticUnitVec i)).inside x hx fun (e : m (t, x) = 0) =>
        ne (by dsimp only [f]; rw [e, dotProduct_zero])⟩
  have d := Compare.matchup.day
  have v := d.vie.tab_volume venue_ok.board zero_le_one
    (fun q hq => (Compare.smooth_space q ⟨venue_ok.wide hq.1, hq.2⟩).unit) r a
  refine (v.mono (by trop)).congr venue_ok.board.openU.isOpen ?_
  intro t ht
  exact Eq.trans (by simp [asymptoticUnitVec]) (w.sample k ht (asymptoticUnitVec i) l).symm

omit [Velocity] [Projection] [FarApart] [Compare] [NearlyInternal.ColKernelTheory] in
theorem wick_eval (ht : t ∈ hoursOn) (early : t < 1) {x}
    (hx : x ∈ Ω) (e : parcel t = smooth.Y (t, x)) :
    wick h t = vapor h j (t, x) := by
  have z : skywind h j t = Slot.regField (h t) ∘ (smooth.shot t).Y := by
    funext y
    simp [skywind, incident, exterior, child, early.not_ge, Slot.singFieldR]
  have v := w _ ht
  rw [wick, vapor, z, e]
  exact (v.place.jacAt_comp hx (Slot.pot_spread _ _ _).reg).symm

include k in
/-- Need unit cost for the *dimensionless* connections $d A$.
Early, the rates are stringent, and paying for lift bills might be too dear!
Use there that parcel follows a fixed label, and there is no singular part;
read off the ambient estimates directly. -/
theorem wick_fits (ht : t ∈ wide) (d) (hd : d ∈ plan.pace t) :
    JetBound (plan.pace t) (fun x => d • wick h x) t 1 := by
  have hv := venue_ok.wide ht
  rcases lt_or_ge low t with e | e
  · exact ((JetBound.const d).smul ((w.wick_price k).cjet hv ht)).mono (by trop [(top_late e hd).2.1])
  have ht' : t ∈ pink.span := ⟨ht.1, e.trans (hand_mono (by norm_num))⟩
  have hp : plan.pace t ⊆ pink.pace t := by
    intro d hd
    change ‖d‖ ≤ ‖margin‖
    rcases hd with h | h | h <;> trop [h.2]
  have b : ‖d‖ ≤ ‖margin‖ := hp hd
  refine ((JetBound.const d).smul ?_).mono (by trop : ‖d‖ * PressureLaw.startup ≤ _)
  obtain ⟨x, hx, eq⟩ := Velocity.fixed_label
  have j := w.dawn_vapor.cjet (x := (t, x)) ⟨hv, hx⟩ ht'
  refine (j.left (fun _ hd => .inr ⟨hp hd, rfl⟩)).congr ?_
  filter_upwards [venue_ok.board.openU.isOpen.mem_nhds hv, (OpenRep.Iio 1).isOpen.mem_nhds
    (show t < 1 from e.trans_lt (hand_lt_one (by trop)))] with s hs he
  exact w.wick_eval hs he hx (eq s hs)

open ReferenceMotion Escapement

theorem gauge (B) (b : B ≤ cost 539)
    (a : ∀ s ∈ hoursOn, ∀ t ∈ hoursOn, LinStable (mv (wick h)) s t B) :
    ∃ U V, Gauge venue smooth k.game U V := by
  have r := w.wick_price k
  have o := venue_ok.board
  obtain ⟨U, V, u, v, e, d⟩ := frames (P := clock venue) rfl o.openU.isOpen o.interval
    r.reg (span_on start_span) a (fun _ _ => w.wick_fits k)
  have bn := u.nonneg
  refine ⟨U, V, u.mono (by trop), ?_, v.mono (by trop), fun t ht => e t (span_on ht),
    fun t ht c => ?_⟩
  · exact ((r.transpose.neg.matMul u).congr o.openU.isOpen d).mono (by trop)
  · rw [w.net k (span_on ht), d (span_on ht), Matrix.mulVec_mulVec]
    simp [Matrix.neg_mulVec]

end Air

open ReferenceMotion

variable [FarApart] [Compare] [Velocity]
variable [Return.Baseline] [Repinning.Base] [Repinning.Profile] [Credit]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Plate] [Material.Farm] [Plate.Reserve] [Roots]

variable [NearlyInternal.ColKernelTheory] [Projection] [VJet.ColFunctions]

/-- Once we know stability of the trajectory ODE linearized
for the regular ambient part along parcel, we have our gauge.
Finish by verifying this stability from the propagator reserve. -/
theorem Kit.gauge (k : Kit) : ∃ U V, Gauge venue smooth k.game U V := by
  obtain ⟨d, z, hd, cheap, v⟩ := Credit.pack
  have w : Air z.model z.J := v
  obtain ⟨i, hz, hi, g, b⟩ := Roots.gate
  refine w.gauge k _ b ?_
  intro s hs t ht
  have l := (Repinning.Profile.report hd).model.val
  have a := cheap.bill.h.val
  have c := cheap.r.hist.val
  have hn : NearlyInternalOn z.model hours := l.ni.add (a.ni.sub c.ni)
  have sub := venue_ok.board.interval.uIcc_subset hs ht
  have sub' := sub.trans Compare.hours
  have e : Escapement.mv (wick z.model) =
      clin (fun r => Slot.regField (z.model r)) parcel := by
    funext r y
    rw [Escapement.mv, wick, jacobianWithin_mulVec, dirDerivWithin_univ]
    rfl
  obtain ⟨x, hx, trail⟩ := Roots.trail
  rw [e]
  refine Plate.Reserve.stable hz hi (sub.trans g) (parcel_reg.ni.mono sub) (hn.mono sub')
    x ?_ ?_ ?_
  · exact yard_band (by norm_num) hx
  · intro r hr
    trop [(trail r (sub hr)).1]
  · intro r hr
    left
    rw [Repinning.Pack.model, Pi.add_apply, add_sub_cancel_left]
    change ‖z.bill.1 r - z.r r‖ ≤ _
    trop [a.bound (sub' hr), c.bound (sub' hr)]

end Gauge

section
variable [Scale] [p : Params] {t : 𝓡}

/-! ## Signal and contests -/

section
/-- Propose a trace $β$ by broadcasting all its
coordinates sampled at the kick times. -/
def signal (β : Line) (i : Pin rays) := key i.2 (β (time i.1))

theorem signal_le [FarApart] {β d} (p : Play β d) (i : Pin rays) :
    ‖signal β i‖ ≤ d :=
  (ColCoords.norm_coord_le _ _).trans (p.size _ (time_span i.1))

open Index hiding count

theorem signal_ni {X : Type} {X₀ : ℕ → Type} [Model X X₀] {β : X → Line}
    (hb : NearlyInternal (Function.uncurry β)) :
    NearlyInternalOn (fun x => signal (β x.1) (decode x.2))
      (univ ×ˢ (Index.count (Pin rays)).idx) := by
  let S := (univ : Set X) ×ˢ (Index.count (Pin rays)).idx
  let i (x : X × 𝓡) : Pin rays := decode x.2
  let w x := β x.1 (time (i x).1)
  have hw : NearlyInternalOn w S :=
    hb.comp (NearlyInternalOn.id.fst.prod
      (time_pin.ni.comp NearlyInternalOn.id.snd (fun _ hx => hx.2)))
      (mapsTo_univ ..)
  have ks : Store univ (fun j => (key j : Jet → 𝓡)) :=
    .of_finite fun _ => RegularOn.id.clm _
  exact (ks.pull Change.id.snd).idx.ni.comp (f := fun x : X × 𝓡 => (x.2, w x))
    (NearlyInternalOn.id.snd.prod hw) fun _ hx => ⟨hx.2, trivial⟩

theorem signal_varies {β} (hb : NearlyInternal β) : Varies (signal β) :=
  Change.id.snd.select.branch (f := fun k i => key k (β (time i.1)))
    (fun k => (time_varies.pull Change.id.fst).comp (hb.clm (key k)) (fun _ => trivial))

@[implicit_reducible]
def aloft (ι : Type) [Index ι] : Switch := ⟨ι, inferInstance, Pin rays, inferInstance, signal⟩

theorem aloft_ok [FarApart] (ι : Type) [Index ι] :
    letI := aloft ι
    Switch.OK := by
  let := aloft ι
  change Switch.OK
  constructor
  · change ‖size (Node × Fin rays)‖ ≤ _
    rw [size_prod, size_fin, norm_mul, norm_natCast_col (NeZero.ne rays), mul_one]
    exact norm_size_node.trans (by trop)
  · exact fun hb => signal_varies hb
  · exact fun hb => signal_ni hb
  · intro β γ _ _
    funext i
    exact map_add (key i.2) (β (time i.1)) (γ _)
  · intro c β _
    funext i
    exact map_smul (key i.2) c (β (time i.1))
  · exact fun p => signal_le p

section
variable [Clock] [FarApart]

namespace Request

omit [FarApart] in
theorem rent_le_tolerance (R : Request) : rent R.atTime R.d ≤ R.tolerance := by
  unfold tolerance; split
  · exact le_rfl
  exact le_sup_right

variable (R : Request)

theorem minimum : (cost 598)⁻¹ * R.d ≤ R.tolerance := by
  refine le_trans ?_ R.rent_le_tolerance
  unfold rent
  split <;> trop [R.clean.actuator.nonneg]

theorem contest : (R.ask signal).OK where
  nonneg := R.clean.actuator.nonneg
  varies := signal_varies R.clean.actuator.reg.ni
  signal i := (signal_le R.clean.actuator i).trans
    (show _ ≤ cost 675 * R.d by trop [R.clean.actuator.nonneg])
  instant := R.instant
  tol := R.minimum
  active ha := by
    refine le_trans ?_ R.rent_le_tolerance
    rw [rent, ite_eq_left (show Active R.atTime from ha)]
    exact le_rfl

theorem outward (hs : R.side = .outward) :
    ‖(R.ask signal).target‖ ≤ R.tolerance ∧ cost 551 * R.m ≤ R.tolerance := by
  change ‖VJet.cform R.k R.target‖ ≤ _ ∧ _
  rw [target, tolerance, hs]
  simp only [map_zero, norm_zero]
  exact ⟨le_trans (by trop [R.clean.floor]) le_sup_left,
    le_trans (by trop [R.clean.floor]) le_sup_left⟩

end Request
end

end

section
variable [VJet.ColShiftBounds] [FarApart]

namespace Request
variable [Clock] (R : Request)

theorem wishing (ht : t ∈ span) (hz : -4 ≤ rise t) : ‖R.wish t‖ ≤ R.m := by
  unfold Request.wish
  rcases R.clean.price.eq_or_lt with e | e
  · rw [e]
    exact (um_sub_max ..).trans (max_le
      (R.clean.actuator.size t ht)
      ((R.clean.regular.lp_bound R.clean.actuator.nonneg ht hz).trans
        (by trop [R.clean.actuator.nonneg])))
  · rw [(R.clean.solo e).1, (R.clean.solo e).2]
    simpa using R.clean.floor

theorem wish_lip {u} (ht : t ∈ span) (hu : u ∈ span)
    (hz : -4 ≤ rise t) (hw : -4 ≤ rise u) (h : ‖t - u‖ ≤ ‖mesh‖) :
    ‖R.wish t - R.wish u‖ ≤ (cost 609)⁻¹ * R.d := by
  unfold Request.wish
  rw [sub_sub_sub_comm]
  exact (um_sub_max ..).trans
    (by trop [h, R.clean.actuator.nonneg, R.clean.actuator.lip u hu t ht,
      R.clean.regular.lp_lip hw hz])

end Request

end

/-! ## Testing the kit -/

lemma wrap_full {a} (h : 1 ≤ rise t + a) (f : Profile) : slice (wrap a f) t = slice f t := by
  funext x
  rw [slice, wrap, flap, cstep_one_of_one_le h, one_smul]
  rfl

namespace Kit

variable [Office] [Clock]
section
variable (R : Request) (k : Kit)

def aiming (k : Kit) (R : Request) := aim venue smooth k.game (R.ask signal) (R.team smooth)

theorem aiming_zero (i : Node) (hi : rise (time i) ≤ -2) : k.aiming R i = fun _ => 0 := by
  funext x
  unfold aiming aim
  apply Finset.sum_eq_zero
  intro j _
  rw [show k.game.cloak (i, j) x = 0 from gone hi, smul_zero]

variable [Compare] [FarApart] [VJet.ColFunctions]

/-- Pairs in labels against Q recover our two matched moments. -/
theorem Packed.pair_Q {k : Kit} {m f : AsymptoticVector3 → AsymptoticVector3} (h : k.Packed t m f)
    (R : Request) (ht : t ∈ span) :
    (smooth.shot t).pairs Ω m (slice (R.team smooth).Q t) =
      spaceIntegral (fun y => Slot.regField (R.h t) y ⬝ᵥ f y) +
      spaceIntegral (fun y => Slot.singFieldR t (R.j t) y ⬝ᵥ f y) := by
  have c := smooth_clear (span_on ht)
  rw [← h.push]
  refine Eq.trans ?_ ((c.shot.pairing venue_ok.board.openΩ).dot_two h.source
    (c.pull (Glass.regular (R.h t)).reg) (c.pull (Glass.singular (R.clean.off ht)).reg))
  refine (smooth.shot t).vol_congr fun x _ => ?_
  change _ = ((Slot.regField _ + Slot.singFieldR _ _) _) ⬝ᵥ _
  rw [← R.clean.supply_eq ht]
  exact dotProduct_comm ..

/-- Gauge condition on each impulse column. -/
theorem force_gauge (ht : t ∈ span) (z) :
    (smooth.shot t).pairs Ω (slice (k.force z) t) (slice (R.team smooth).Q t) = 0 := by
  rw [(k.packed_force (span_on ht) z).pair_Q R ht]
  unfold slice
  rw [(k.lifted.regular z _ (span_on ht)).test, R.clean.anchor t ht,
    zero_dotProduct, zero_add]
  rcases le_total 1 t with h | h
  · exact (k.force_silent (span_on ht) h z).test _
  simp [R.clean.jzero t ht h, Slot.singFieldR_zero]

/-! ## Hearing and aim fields -/

variable [Velocity]

theorem hear_slice {i : Pin rays} (hi : -4 ≤ rise (time i.1)) (ht : t ∈ span) :
    (smooth.shot t).pairs Ω (slice (k.game.hear i) t) (slice (R.team smooth).Q t) =
      key i.2 (LocalProgram.weight (time i.1) t • Slot.down t (R.h t)) := by
  have q := k.packed_ping (span_on ht) i.2
  change (smooth.shot t).vol Ω (fun x =>
    (LocalProgram.weight (time i.1) t • slice (k.ping i.2) t x) ⬝ᵥ _) = _
  simp only [smul_dotProduct]
  rw [map_smul, (smooth_ok (span_on ht)).vol_smul venue_ok.board.openΩ
      (q.source.dot_right (reg_slice R.smooth_reg (span_on ht)))]
  by_cases e : LocalProgram.weight (time i.1) t = 0
  · simp [e]
  have rise : -5 ≤ rise t := by linarith [weight_rise e]
  have w := light_of (span_on ht) (le_trans (by norm_num) rise)
  congr 1
  refine (q.pair_Q R ht).trans ?_
  rw [wrap_full (by linarith)]
  unfold slice
  rw [(k.sense _).regular _ w, (k.sense _).singular _ w, add_zero]

variable [VJet.ColShiftBounds]

/-- At each (relevant) node, the hearing coefficient reads
the corresponding coordinate of the low-pass trace. -/
theorem hearing {i : Pin rays} (hi : -4 ≤ rise (time i.1)) :
    pairs venue smooth (k.game.hear i) (R.team smooth).Q =
      key i.2 (lp R.h (time i.1)) := by
  rw [lp, ← intervalIntegral_clm]
  · exact intervalIntegral_congr fun _ h => k.hear_slice R hi
      ((uIcc_of_le start_lt_finish.le).subset h)
  · exact ((reg_weight (.const _) .id).smul
      (regular_down R.clean.regular.reg)).ni.mono (subset_univ _)

/-- Therefore aiming puts in the cloak of the requested
jet: signal minus heard. -/
theorem aiming_eq (i : Node) (hi : -4 ≤ rise (time i)) :
    k.aiming R i = slice (k.cloud (R.wish (time i))) (time i) := by
  funext x
  unfold aiming aim
  rewrite [← sum_bit (R.wish _), map_sum, slice, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rewrite [k.hearing R (i := (i, j)) hi, map_smul, Request.wish, map_sub]
  rfl

/-- The waypoints already fit the fine response sizing. -/
theorem aiming_tab (i : Node) : Tab ((plain 4).spatial Ω) (k.aiming R i) (cost 548 * R.m) := by
  rcases le_or_gt (-4) (rise (time i)) with hi | hi
  · rw [k.aiming_eq R i hi]
    exact plain_tab ((k.cloud_slice (time_span i) _).mono
      (by trop [R.wishing (time_span i) hi])) _
  rw [k.aiming_zero R i (by linarith)]
  exact Tab.zero.mono (by trop [R.clean.floor])

end

/-! ## Precise aiming (inward lock) -/

variable [Compare] [FarApart] [Velocity]

section
variable (R : Request) (k : Kit)

theorem cloud_lip {t u} (ht : t ∈ span) (hu : u ∈ span)
    (b) {x} (hx : x ∈ Ω) :
    ‖k.cloud b (t, x) - k.cloud b (u, x)‖ ≤ ‖t - u‖ * (‖b‖ * cost 546) := by
  have c := k.cloud_bill b
  rw [← interval_eq_sub venue_ok.board c.tab.reg (span_on hu) (span_on ht) hx (fun _ _ => rfl)]
  exact (c.slope.short_interval venue_ok.board venue_ok.design (span_wide hu) (span_wide ht)).norm
    hx trivial

variable [VJet.ColShiftBounds]

theorem cloud_near {t u} (ht : t ∈ span) (hu : u ∈ span)
    (hz : -4 ≤ rise t) (hw : -4 ≤ rise u) (h : ‖t - u‖ ≤ ‖mesh‖)
    {x} (hx : x ∈ Ω) :
    ‖k.cloud (R.wish t) (t, x) - k.cloud (R.wish u) (u, x)‖ ≤ (cost 607)⁻¹ * R.d := by
  rw [← sub_add_sub_cancel _ (k.cloud (R.wish u) (t, x))]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [← Pi.sub_apply, ← map_sub]
    exact ((k.cloud_bill _).tab.norm ⟨span_on ht, hx⟩ (span_wide ht)).trans
      (by trop [R.wish_lip ht hu hz hw h, R.clean.actuator.nonneg])
  exact (k.cloud_lip ht hu _ hx).trans
    (by trop [R.wishing hu hw, R.clean.price, h])

variable [VJet.ColFunctions]

omit [Velocity] [VJet.ColShiftBounds] in
theorem test_lip {m n} (hm : Source Ω m) (hn : Source Ω n)
    (b : ∀ x ∈ Ω, ‖m x - n x‖ ≤ (cost 607)⁻¹ * R.d) :
    ‖test venue (R.team smooth) m - test venue (R.team smooth) n‖ ≤ R.tolerance := by
  have d := R.clean.actuator.nonneg
  have g : Source Ω (m - n) := hm.sub hn
  rw [← venue_ok.test_sub R.smooth_probe.reg hm hn]
  exact (venue_ok.norm_test R.smooth_probe g (B := (cost 607)⁻¹ * R.d) (by trop) b).trans
    (le_trans (by trop) R.minimum)

/-- Precise aiming for the inward contests: an aim of neighboring time
still reads out accurately. -/
theorem lock (hs : R.side = .inward) :
    Lock venue smooth k.game (R.ask signal) (R.team smooth) := by
  have h := R.time
  rw [hs] at h
  have hu := cavity_rise h
  have on := span_on R.instant
  have hl := light_of on (by linarith)
  have c := smooth_clear on
  refine ⟨(hand_lt_one (by trop)).le.trans h.1, ?_, ?_⟩
  · -- cloak hits requested inward signal
    have q := k.packed_cloud on (R.wish R.atTime)
    have target : test venue (R.team smooth) (slice (k.cloud (R.wish R.atTime)) R.atTime) =
        (R.ask signal).target := by
      rw [c.test q.source, q.push, wrap_full (by linarith)]
      change spaceIntegral _ = VJet.cform R.k R.target
      rw [Request.profile, Request.target, hs]
      refine (k.cloak.singular _ _ hl _).trans ?_
      rw [Moments.target, map_smul, smul_apply, smul_eq_mul,
        mul_inv_cancel_left₀ (mul_ne_zero (pow_ne_zero _ Slot.Nscl_pos.ne')
          (pow_ne_zero _ Slot.rStar_pos.ne'))]
    -- near-node stability
    intro i w
    change ‖R.atTime - time i‖ ≤ _ at w
    have hi : -4 ≤ rise (time i) := by
      refine le_trans ?_ (rise_near (w.trans (by trop)))
      linarith
    change ‖test _ _ (k.aiming R i) - _‖ ≤ R.tolerance
    rw [k.aiming_eq R i hi, ← target]
    exact test_lip R (k.packed_cloud (span_on (time_span i)) _).source q.source
      (fun _ hx => k.cloud_near R (time_span i) R.instant hi (by linarith)
        ((norm_sub_rev ..).trans_le w) hx)
  · -- inward blind to lift
    intro z
    have q := k.packed_force on z
    simp_rw [slice, k.mul_force]
    change test _ _ (slice (k.force z) R.atTime) = _
    rw [c.test q.source, q.push, Request.profile, hs]
    exact (k.force_silent on h.1 z).test _

end

theorem trial
    [HarmCol] [VJet.ColShiftBounds] [HarmFrame] [HarmMomentTheory] (k : Kit) (R : Request) :
    Trial venue smooth k.game (R.ask signal) (R.team smooth) R.m where
  contest := R.contest
  sizes := ⟨R.clean.floor, R.clean.price.trans
    (show R.d ≤ cost 548 * R.d from by trop [R.clean.actuator.nonneg])⟩
  reg := R.smooth_reg
  harmonic := R.smooth_harmonic
  gauge t ht z := by
    simp_rw [k.mul_force]
    exact k.force_gauge R ht z
  integral := R.integral
  small := R.small
  aims := k.aiming_tab R
  probe := R.smooth_probe
  exterior := (smooth_clear (span_on R.instant)).reporter
  forecast := by
    cases e : R.side with
    | outward => exact .inl (R.outward e)
    | inward => exact .inr (k.lock R e)

end Kit

end

/-! ## Issue a program -/

open ReferenceMotion

public theorem issue [HarmCol] [HarmFrame] [HarmColShift] [HarmMomentTheory]
    [Moments.CompactAPI] [Moments.MomentAPI]
    [NearlyInternal.ColKernelTheory] [Projection] :
    WStep (HarmonicTransfer.FarApart Days YardLaws Plate.Room Plate.Static Plate.Reserve
      Repinning.Profile
      Compare Velocity Roots Belts Credit Spools CompilerLaw)
      (Switch Switch.OK Program Program.OK : Licensed) := by
  filter_upwards
  intros
  obtain ⟨_, _, t⟩ := trays
  obtain ⟨k⟩ := t.kit

  -- From the game to a single panel.
  obtain ⟨i, j, _, _, C, hC, hc⟩ := Spools.result Compare.matchup.day (k.game_ok k.gauge)
  obtain ⟨P, hP, hp⟩ := CompilerLaw.produce Compare.matchup C hC
  let := aloft (i ⊕ j)
  let : Program := ⟨P⟩
  refine ⟨inferInstance, aloft_ok (i ⊕ j), inferInstance, ⟨hP⟩, ?_⟩
  constructor
  intro _ _ R
  have t := k.trial R
  exact ⟨t.contest, hp _ _ _ t.contest (R.match_ok _) (hc _ _ _ t),
    R.sky_incident, R.sky_probe, (sky_clear (span_on R.instant)).reporter⟩

end PressureFeedback.LocalProgram

end

end OAI.MathematicalPhysics.NavierStokes
