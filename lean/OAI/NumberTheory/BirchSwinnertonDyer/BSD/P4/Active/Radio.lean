module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatchSignal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active.Normal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde.ScalarAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorScalar

/-!
# Reading sensor motions and the integral scalar seed

At an active window we wish to construct the integral slice motions,
on all charts. The calibration criterion will be their compatibility
with the finite sensor motions constructed above. We read them
via a sonde/gauge channel to each power sensor. We set up this criterion
and construct the scalar seed, by composing through the agreement
and reduction transactions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Active

open P2 P3 SharedCat Log Probe _root_.CategoryTheory CategoryTheory Limits
open SliceR Mask.Test

/-- Index a sensor power. -/
structure Power where
  p : Nat.Primes
  n : ℕ

abbrev Power.m (b : Power) := b.p.val^b.n

variable {C : Context} {W : WX C} {i : W.α}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}

structure Beam (_t : Mask.Test C.R A U) (W : WX C) (i : W.α) : Prop where
  axes : ∀ j, realAxis (W.k i j) ∈ A

theorem beam (a : Active t W i) : Beam t W i :=
  ⟨a.axes⟩

lemma validOne (W : WX C) : W.Valid 1 :=
  ModelPlan.Valid.one _ W.allows

lemma valid (a : Active t W i) (x : Word W) : W.Valid x :=
  W.valid_singleton a.one x

section
variable (W i U) (b : Power)

abbrev s := pin W i b.p b.n

abbrev sensor := (s W i b).sense

abbrev tw := (s W i b).tw W.dial

abbrev drop := Obj.change (modulo U b.m)

abbrev pick := (VP.eval i : House C.R W.b W.B ⥤ _) ⋙ C.R.gauge U 0

abbrev pickFin := C.R.gaugeOver U b.m (sensor W i b).support

def stripIso : pick W i U ⋙ modulo U b.m ≅ (s W i b).change ⋙ pickFin W i U b :=
  Functor.isoWhiskerLeft (VP.eval i) (C.R.gaugeMod U (dvd_zero b.m))

def radio : Channel (Filter W U i) (Fr U (sensor W i b))
    (Obj.change (s W i b).change) (drop U b) :=
  Channel.change (stripIso W i U b)

lemma tw_omatch (d e) :
    t.OMatch (sensor W i b) (tw W i b d) (tw W i b e) ↔ Match t W i d e :=
  (t.omatch_ofTT (sensor W i b) (d.eval i) (e.eval i)).trans
    ⟨fun ⟨r,s,q⟩ => ⟨r,s,q⟩,fun ⟨r,s,q⟩ => ⟨r,s,q⟩⟩

end

variable {x y : Word W} {d e : W.T}

lemma Match.small (h : Match t W i d e) (b : Power) :
    t.OMatch (sensor W i b) (tw W i b d) (tw W i b e) :=
  (tw_omatch ..).mpr h

variable (a : Beam t W i)

include a in
lemma Beam.lit (b : Power) : Ready A (sensor W i b) := a.axes

abbrev Beam.air (m : Paired t W i x y) (b : Power) :=
  t.signal (sensor W i b) (a.lit b) m

variable (i) in
abbrev wave (b : Power) (hx : W.Valid x) :=
  (W.station.scan hx).test (s W i b)

variable (i U) in
abbrev aerial (b : Power) (hx : W.Valid x) (d) :=
  (radio W i U b).atSec (wave i b hx) d

variable (W U i) in
abbrev panel (x : Word W) (d : W.T) :=
  (Filter W U i).obj ((Γ (W.station.X x)).obj d)

/-- One arrow realizes the sensor motions. -/
def Beam.Broadcast (hx : W.Valid x) (hy : W.Valid y)
    (m : Paired t W i x y) (h : Match t W i d e)
    (f : panel W i U x d ⟶ panel W i U y e) : Prop :=
  ∀ b, (aerial i U b hx d).Reads (aerial i U b hy e)
    f ((a.air m b).Γ.app _ _ (h.small b))

abbrev Broadcast (a : Active t W i) (m : Paired t W i x y) :=
  a.beam.Broadcast (d := d) (e := e) (a.valid x) (a.valid y) m

end BSD.P4.Active

namespace BSD.P4.Active.Beam

open P2 P3 SharedCat Log Probe _root_.CategoryTheory CategoryTheory Limits
open SliceR Mask.Test

variable {C : Context} {W : WX C} {i : W.α}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}
  (a : Beam t W i)

section
variable (W i)

private abbrev plateB := (W.B i).map phy
private abbrev plate := W.scalarAxes i

private abbrev stop : House C.R W.b W.B ⥤ RawOver (C.R.palette (plate W i).s) :=
  VP.evalOver (S := fun j => C.R.palette (plate W j).s) i

private instance : (stop W i).Additive :=
  inferInstanceAs (VP.evalOver (L := C.R.plot) (b := W.b) (S := fun j => C.R.palette (plate W j).s) i).Additive

private abbrev ticket :
    Txn (Obj.change (stop W i)) (Twist.evalMap W.b.u i) W.scalarMat (Xe C.R (plate W i)) :=
  C.R.frame.eval W.b W.scalarAxes i

variable (U) in
private def rail :
    Channel (Filter W U i) (Fe C.R U (plate W i))
      (Obj.change (stop W i)) (𝟭 _) :=
  Channel.strict (pick W i U)
    (RawOver.forget (C.R.palette (plate W i).s) ⋙ C.R.gauge U 0) (stop W i) rfl

abbrev Board := Twist W.I W.P W.S

private abbrev coord (d : Board W) := d.eval i

variable (t) in
private abbrev Fine (d e) := t.TMatch (plate W i).k (coord W i d) (coord W i e)

end

include a in
private lemma readyPlate : Lit A (plate W i).k := a.axes

variable (W i U) in
private abbrev flat (d : Board W) :=
  (Filter W U i).obj ((Γ W.scalarMat).obj d)

variable {d e : Board W}

private def basin :
    Across.One (Filter W U i) (Γ W.scalarMat) (Γ W.scalarMat) (Fine W i t) :=
  (rail W i U).back (ticket W i) (fun {_ _} k => k) (t.anchor (plateB W i) a.readyPlate)

private def barrel (h : Fine W i t d e) : flat W i U d ⟶ flat W i U e := a.basin.app _ _ h

private lemma ticket_see (h : Fine W i t d e) :
    (rail W i U).See (ticket W i) d e (a.barrel h)
      ((t.anchor (plateB W i) a.readyPlate).app _ _ h) :=
  (rail W i U).tracks_back (r := Fine W i t) (ticket W i) (fun {_ _} k => k)
    (t.anchor (plateB W i) a.readyPlate) d e h h

private lemma base_see (h : Fine W i t d e) (b : Power) :
    (radio W i U b).See (s W i b).beforeBase d e (a.barrel h)
      ((t.refined (sensor W i b) (a.lit b)).Γ.app _ _ ((rmatch_ofOrd ..).mpr h)) := by
  have p := Channel.chain_pre (s W i b).change (ticket_see (i := (s W i b).i) a h)
    (point_see t (sensor W i b) (a.lit b) _ _ h)
    rfl (stripIso W i U b) HEq.rfl
  exact p

open LegTwist

private lemma fine_iff (d e : Board W) :
    Fine W i t d e ↔ Match t W i (plain d) (plain e) :=
  ⟨fun h => ⟨rfl,rfl,h⟩, Match.match_twist⟩

private lemma via_scalar (b : Power) {h : Match t W i (plain d) (plain e)} :
    (radio W i U b).See (s W i b).scalarTest d e
      (a.barrel ((fine_iff ..).mpr h))
      ((a.air (paired_one ..) b).Γ.app _ _ (h.small b)) := by
  have k := (rmatch_ofOrd t (sensor W i b) _ _).mpr ((fine_iff ..).mpr h)
  have edge := t.base_sun_Γ (sensor W i b) (a.lit b) _ _ k (h.small b)
  rw [air, signal_one, Sonde.scalarTest_eq]
  refine Channel.appendIso (a.base_see ((fine_iff ..).mpr h) b) (sensor W i b).baseTxn ?_
  rw [Sense.baseTxn_app,Sense.baseTxn_app]
  exact edge

attribute [local instance] Vec.pushId

private lemma recording (r : W.Probe) (hx : W.Valid 1) :
    (W.scalar.txn.trans ((W.station.scan hx).test r) : Sonde.ScalarTest r) = r.scalarTest := by
  let dial := Dial.ord W.b W.I
  let plot := Plain.scan C.R W.b W.B
  refine Txn.ext_pt (F := Obj.change r.change) (r.rays_tw dial) ((plot.pmSense r).toIsWeak) plot.pm.spannedHigh ?_
  intro x
  exact (W.scalar.txn.pt_trans _ x).trans (by rw [PullSheet.txn_pt]; exact W.scan_scalar r x)

variable (W i U) in
private abbrev vent (d) : flat W i U d ≅ panel W i U 1 (plain d) :=
  (Filter W U i).mapIso (W.scalar.txn.app d)

private def seed (h : Fine W i t d e) : panel W i U 1 (plain d) ⟶ panel W i U 1 (plain e) :=
  (vent W i U d).inv ≫ a.barrel h ≫ (vent W i U e).hom

private lemma vent_seed (h : Fine W i t d e) :
    (vent W i U d).hom ≫ a.seed h = a.barrel h ≫ (vent W i U e).hom :=
  Iso.hom_inv_id_assoc ..

private lemma seed_broadcast (h : Match t W i (plain d) (plain e)) :
    a.Broadcast (validOne _) (validOne _) (paired_one ..) h (a.seed ((fine_iff ..).mpr h)) := by
  intro b
  have r := a.via_scalar b (h := h)
  rw [← recording _ (validOne _)] at r
  exact Channel.cancelPre W.scalar.txn (wave i b (validOne _)) r (a.vent_seed ((fine_iff ..).mpr h))

variable (W i U) in
private abbrev rootFlat : (reps _).obj (C.R.W.disc.over U) ⟶ flat W i U (Twist.base W.ref) :=
  (reps _).map (C.R.gaugeUnit U 0).inv ≫ (Filter W U i).map W.scalarUnit.val.hom

variable (W i) in
private local instance : Vec.Push (stop W i) :=
  inferInstanceAs (Vec.Push (VP.evalOver (L := C.R.plot) (b := W.b) (S := fun j => C.R.palette (plate W j).s) i))

variable (W i U) in
private lemma rootFlat_vent :
    rootFlat W i U ≫ (vent W i U _).hom = (unitCap W U i).hom := by
  have x : W.scalarUnit.val.hom ≫ (W.scalar.txn.app _).hom = (W.unitRep (.clear _)).iso.inv :=
    congrArg Vec.hom (eq_of_heq (Pt.mk.inj W.scalar_unit).2)
  rw [rootFlat, Category.assoc, vent, Functor.mapIso_hom]
  erw [← (Filter W U i).map_comp,x]
  rfl

private lemma barrel_unit (h : Fine W i t (Twist.base W.ref) (Twist.base W.ref)) :
    rootFlat W i U ≫ a.barrel h = (reps _).map t.mascot ≫ rootFlat W i U := by
  let f : C.R.W.disc.over U ⟶ (pick W i U).obj (vunit _) := (C.R.gaugeUnit U 0).inv
  let G := baseF C.R U (plate W i)
  let g := buoy C.R U (plate W i)
  have c : g ≫ G.map (Vec.pushIso (stop W i)).hom = g :=
    (congrArg (g ≫ ·) (G.map_id _)).trans (Category.comp_id _)
  exact Channel.normal_back (F := pick W i U) (G := G) (r := Fine W i t)
    (ticket W i) (fun {_ _} k => k)
    (t.anchor (plateB W i) a.readyPlate)
    f g _ W.scalarUnit rfl _
    (C.R.frame.eval_unit ..) (heq_of_eq c.symm)
    (t.anchored (plateB W i) a.readyPlate) h

theorem seed_unit :
    ∃ f, a.Broadcast (validOne _) (validOne _) (paired_one ..) (match_base t W i) f ∧
      (unitCap W U i).hom ≫ f = (reps _).map t.nom ≫ (unitCap W U i).hom := by
  let h : Fine W i t (Twist.base W.ref) (Twist.base W.ref) := (fine_iff ..).mpr (match_base ..)
  refine ⟨a.seed h, a.seed_broadcast (d := Twist.base W.ref) (e := Twist.base W.ref) (match_base ..), ?_⟩
  rw [← rootFlat_vent]
  erw [Category.assoc _ _ (a.seed h), a.vent_seed h,
    ← Category.assoc _ (a.barrel h), a.barrel_unit h, Category.assoc _ _ (vent W i U _).hom]

end BSD.P4.Active.Beam

namespace BSD.P4.Active

open P2 P3 SharedCat Log Probe _root_.CategoryTheory CategoryTheory Limits
open SliceR Mask.Test

variable {C : Context} {W : WX C} {i : W.α}
  {U : C.R.sat.C} {A : Finset ℝ} {t : Mask.Test C.R A U}
  (a : Active t W i)


open LegTwist

include a in
lemma no_leg (z : W.T) (hz : (z.eval i).leg = 0) :
    z = plain z.twist := by
  refine LegTwist.ext rfl ?_
  funext j; ext : 1; funext k
  rw [a.one.elim k i]
  exact congrFun hz j

/-- Single scalar seed, to initialize the lifting induction. -/
lemma seed_exists {d e} (h : Match t W i d e) :
    ∃ f, a.Broadcast (paired_one ..) h f := by
  obtain ⟨d,rfl⟩ : ∃ v, d = plain v := ⟨_,a.no_leg d h.src⟩
  obtain ⟨e,rfl⟩ : ∃ v, e = plain v := ⟨_,a.no_leg e h.tgt⟩
  exact ⟨_,a.beam.seed_broadcast h⟩


end BSD.P4.Active

end OAI.NumberTheory.BirchSwinnertonDyer
