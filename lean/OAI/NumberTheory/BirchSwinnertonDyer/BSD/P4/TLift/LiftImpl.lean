module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TLift.Record
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde.Extract
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Exists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchWeight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RankProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatrixBeacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TLift.Turn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsMacro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AwayImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

noncomputable section

/-!
# Geometry for integral matching

An arch-sector pin of modest positive mass for reading, another of huge mass
for anchoring; with room for a finite-place patch in between. Unary world.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.TLift
open _root_.CategoryTheory CategoryTheory P2 Log

open SharedCat BSD.Bound TopologicalSpace

def cx : Context := (Context.exists 1 zero_lt_one).choose

def b : Budget Unit := .basic 0
def axis : cx.model.axes := cx.model.continuum.some 0
def block : AxBlock ℝ Unit :=
  cx.model.block ⟨fun _ => axis.val, Function.injective_of_subsingleton _⟩
abbrev B : Unit → AxBlock ℝ Unit := fun _ => block
abbrev T := OTb b Unit
abbrev D := Dial.ord b Unit
abbrev S := cx.model.station b B
abbrev Tap := Sonde cx.R b B
abbrev tap (p : Nat.Primes) (n : ℕ) : Tap := ⟨(),p,n⟩

variable {L N : Type}

abbrev word (x : WW L) : Unit → Wrd Unit := fun _ => x.focus () 0
abbrev blank := (1 : WW Unit)

lemma valid (w : Wrd Unit) : cx.model.Valid b B (fun _ => w) :=
  cx.model.valid_point b (cx.model.allows_block fun _ => axis.prop) w

structure Patch where
  U : Clopens ArchSector
  time : Cut (Ctrl b.u ℝ)

namespace Patch

variable (P : Patch)

abbrev pole : Cut (Ctrl b.u Pole) := ArchPiece.pole P.time P.U
abbrev cut : Cut T := ArchPiece.cut () P.time P.U
abbrev cuts := [P.cut]
abbrev gate : Gate b Unit := .arch () P.time

lemma gate_slot (w : Wrd Unit) : S.Slot (P.gate.cuts D) (fun _ => w) :=
  cx.model.gate (valid w) trivial

lemma restr : S.Restr (P.gate.cuts D) P.cuts := by
  rw [gate, Station.arch_piece_top]
  exact Station.restr_shrink (ArchPiece.cut_le ..)

lemma slot (w : Wrd Unit) : S.Slot P.cuts (fun _ => w) := by
  have h := P.gate_slot w
  rw [gate, Station.arch_piece_top] at h
  exact h.shrink (ArchPiece.cut_le ..)

lemma slot_word (x : WW L) : S.Slot P.cuts (word x) := P.slot _

abbrev page (x : WW L) (d : T) := sheet S P.cuts (word x) d

def mass : ℝ := (P.pole.val ()).width

lemma exists_mass (U : Clopens ArchSector) (hU : Set.Nonempty (U : Set ArchSector)) (r : ℝ) :
    ∃ P : Patch, P.U = U ∧ r ≤ P.mass := by
  classical
  let a := Pole.sector (Place.infinite ratInf) (ArchPiece.asPlace U)
  have ha : 0 < a.width := by
    refine Pole.width_pos ((Pole.sector_nonneg _ _).lt_of_not_ge ?_)
    obtain ⟨x,hx⟩ := hU
    have h : ArchSector.toPlace x ∈ ArchPiece.asPlace U := by
      change _ ∈ U
      simpa
    intro le
    have := le (ArchSector.toPlace x).lab
    rw [Pole.sector_lab, ite_eq_left h] at this
    exact not_le_of_gt zero_lt_one this
  let c := max r 0 / a.width
  refine ⟨⟨U, ⟨.const _ c, fun _ => div_nonneg (le_max_right ..) ha.le⟩⟩, rfl, ?_⟩

  change r ≤ (c • a).width
  rw [Pole.width_smul, div_mul_cancel₀ _ ha.ne']
  exact le_max_left ..

def threshold (y : WW L) (e : T) : ℝ :=
  e.width () () + (valid (word y ())).margin () ()

lemma mono (y : WW L) (e : T) (h : threshold y e ≤ P.mass) :
    Mono (toSheet S P.cuts (word y) e) := by
  apply (P.slot_word y).reg.head.mono_sections
  refine Γ_zero_of_ge
    ((cx.model.frame (valid (word y ()))).lower (U := {()}) ?_) (by simp)
  rw [Twist.bigOn_singleton, neg_sub, Twist.width_sub]
  intro i
  cases i
  change _ ≤ (Twist.unary () P.pole.val).width () () - e.width () ()
  rw [Twist.width_unary, ite_eq_left rfl]
  exact le_sub_iff_add_le'.mpr h

private lemma pruning (s : Tap) :
    Sense.Pruning (s.cuts D P.cuts) ∅ P.mass := by
  change Sense.Pruning [(s.tw D).cut (D.cut (unaryCut () P.pole))] _ _
  rw [s.tw_cut_unaryCut, STw.ordPin_apply]
  have := Sense.Pruning.nil.pin (Finset.mem_univ ())
    ((TMap.ofHom (ordinary (P3.RefinedPole s.p))).cut (P.pole.atIndex s.i))
  erw [one_mul, show (Finset.univ.erase ()) = ∅ from by decide] at this
  change Sense.Pruning _ _ (P2.mass (ordinary _ _)) at this
  rw [RefinesPole.mass_ordinary] at this
  exact this

/-- Extraction on scalar readout. -/
lemma extract {d : T} (pos : 0 < P.mass)
    (rep : (reps _).essImage (P.page blank d))
    (f : P.page blank d ⟶ P.page blank d) :
    ∃ z : ℤ, ∀ (s : Tap) (k : ℤ),
      (Obj.change s.change).map f = k • 𝟙 _ →
        (z : ZMod (s.p.val ^ s.n)) = k := by
  obtain ⟨v,⟨r⟩⟩ := RepBy.exists_repBy rep
  refine (Sonde.extract (r.change (VP.eval ())) ?_ f).imp fun z hz s k h =>
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hz s.p s.n k h)
  let s := tap ⟨2,Nat.prime_two⟩ 1
  rw [s.rank_len _ _ (r.change _) _ (((P.slot_word blank).test s).app d) one_ne_zero,
    s.sense.len_slot_full _ one_ne_zero (P.pruning s)]
  exact div_pos (mul_pos (by change 0 < (Fintype.card Unit : ℝ); positivity) pos)
    (pow_pos cx.R.b_pos _)

end Patch

/-- Disjoint room, used to accommodate a finite-place fee. -/
structure Gap where
  pole : Cut (Ctrl b.u Pole)
  sep (P : Patch) : apart P.pole.val pole.val

namespace Gap

variable (G : Gap)

abbrev cut : Cut T := unaryCut () G.pole
abbrev up (d : T) := d + G.cut.val

lemma le (d : T) : d ≤ G.up d :=
  le_add_of_nonneg_right G.cut.prop

lemma iso (Q : Patch) (x : WW L) (d : T) :
    IsIso (raise S Q.cuts (word x) (G.le d)) := by
  have h := valid (word x ())
  have ac : SlotAcyclic (RΓ (S.X (word x))) [Q.cut, G.cut] :=
    (cx.model.frame h).cr () (G.sep Q)
  suffices ∀ a e, a = e - G.cut.val → ∀ le : a ≤ e,
      IsIso (raise S Q.cuts (word x) le) from
    this _ _ (add_sub_cancel_right d _).symm _
  rintro _ e rfl le
  have := (Q.slot_word x).reg.iso_of_mem (cx.model.isPMat h).toIsSheaf
    List.mem_cons_self ac e
  exact inferInstanceAs (IsIso ((sections Unit _).map (QSlot.inc _ _ _)))

end Gap

open Filter

structure Setup (x : WW L) (y : WW N) (G : Gap) where
  P : Patch
  Q : Patch
  d : T
  link : Bridge S P.cuts Q.cuts (word x) (word y) d (G.up d)
  inv : SplitMono (raise S Q.cuts (word blank) (G.le d))
  pos : 0 < Q.mass
  rep : (reps _).essImage (Q.page blank d)

/-- Build the geometric jig. -/
theorem setup (x : WW L) (y : WW N) (G : Gap) (U V : Clopens ArchSector)
    (hU : Set.Nonempty (U : Set ArchSector)) (hV : Set.Nonempty (V : Set ArchSector)) :
    ∃ c : Setup x y G, c.P.U = U ∧ c.Q.U = V := by
  obtain ⟨Q,rfl,pos⟩ := Patch.exists_mass V hV 1
  have epi : ∀ᶠ d in D.rays.high, IsSplitEpi (toSheet S Q.cuts (word x) d) :=
    (cx.model.isPMat (valid (word x ()))).splitEpi_high (Q.slot_word x).reg
  have rep := (Q.slot_word blank).scan.pm.repr_high
  have targ : ∀ᶠ d in D.rays.high, (reps _).essImage (sheet S [] (word y) (G.up d)) :=
    (D.rays.high_shift _).eventually (cx.model.isPMat (valid (word y ()))).repr_high
  obtain ⟨d,he,hr,ht⟩ := RayData.nonempty_high (epi.and (rep.and targ))
  obtain ⟨P,rfl,m⟩ := Patch.exists_mass U hU (Patch.threshold y (G.up d))
  have := P.mono y _ m
  have := (P.slot_word y).scan.pm.splitMono ht (toSheet S P.cuts (word y) (G.up d))

  have := G.iso Q blank d
  exact ⟨⟨P,Q,d,⟨Q.slot_word x,Q.slot_word y,
    IsSplitEpi.exists_splitEpi.some, IsSplitMono.exists_splitMono.some⟩,
    IsSplitMono.exists_splitMono.some, lt_of_lt_of_le zero_lt_one pos, hr⟩, rfl, rfl⟩

end BSD.P4.TLift

/-!
# Calibrating an anchor and readout

* Betti stamps on patches.
* Simultaneous readout.
-/

namespace BSD.P4.TLift
open _root_.CategoryTheory CategoryTheory P2 Log

open SharedCat BSD.Bound

variable {L N : Type}

def arc (l : Unit → GQ) := ArchSector.ofRep (l ())

namespace Patch

variable (P : Patch) (x : WW L) (y : WW N) (t : Matrix y.ι x.ι ℤ)

abbrev zone := ArchPiece.zone P.time P.U () ()

lemma accurate (s : Tap) :
    s.sense.Accurate P.zone.Fits (s.cuts D P.cuts) P.zone.Labels := by
  have hz := ArchPiece.zone_le P.time P.U () ()
  have wf : P.zone.WFAt s.p :=
    WZone.WFAt.of_le ((WKey.wfAt_zone ..).mpr (by simp)) hz (by simp)
  rw [cuts, cut, ArchPiece.cuts]
  exact s.sense.accurate_self wf

lemma labels {l} (h : P.zone.Labels l) : arc l ∈ P.U := ArchPiece.labels _ _ _ h

private abbrev white := (word x ()).bleach () 0

private lemma washed : (white x).length = 0 := by
  induction x <;> simp_all [white, word, WW.bleach_ins]

private lemma low : (word x ()).All (WW.Bleaching () 0) := by
  simp [word, WW.Bleaching]
  exact fun _ _ _ => trivial

private def ink (i : Unit) : WOp (word x i) (word y i) :=
  (WAtom.bleachOut _ () 0 (P.time.atIndex i)).op.comp
    ((WAtom.coeff (white x) (white y) t).op.comp
      (WAtom.bleachIn _ () 0 (P.time.atIndex i)).op)

private lemma has : S.Has P.cuts 0 (P.ink x y t) := by
  have hb := cx.model.bleachHas b B
  have hs : Slate (fun _ => 0) P.time.val :=
    ⟨P.time.val (), by rintro ⟨⟩; simp⟩
  have a := hb.bleachOut (valid (word x ())) () (.const _ 0) P.time hs
  have b' := hb.bleachIn (valid (word y ())) () (.const _ 0) P.time hs
  have c := (cx.model.uniform (valid (white x)) (valid (white y))
    (fun _ => .scalar (washed x) (washed y) t) (.const _)).qslot a.tgt b'.src
  have u := (a.comp (c.comp b')).res (P.slot_word x) (P.slot_word y) P.restr
  rw [add_zero, add_zero] at u
  exact u

/-- Written in Betti ink; restrict to the sector patch. -/
lemma stamp {d e : T} (le : d ≤ e) :
    ∃ f : P.page x d ⟶ P.page y e,
      ∀ s : Tap, Record s P.zone.Fits f
        (fun l => spin x.coeff y.coeff t s.p s.n (arc l).gal⁻¹) := by
  have fee : d + 0 ≤ e := by simpa
  refine ⟨(S.eval P.cuts 0 (P.ink x y t)).Γ.app _ _ fee, fun s => ?_⟩
  apply Record.ofShows
  have keys : ∀ l ∈ (P.ink x y t s.i).keys, P.zone.Fits l := by
    have h := WZone.fits_of_le (ArchPiece.zone_le P.time P.U () ())
    simp [ink]
    exact h
  have hs := (P.has x y t).shows s keys
  convert hs using 1
  funext l
  simp [WOp.testMat, ink, spin, turn]
  rw [WW.bleachMat_all _ _ _ _ _ (low y), WW.bleachMat_all _ _ _ _ _ (low x)]
  simp [word, arc]

end Patch

variable (x : WW L) (y : WW N) (t : Matrix y.ι x.ι ℤ)

/-- Sensor access to the constant matrix globally (not just on a patch),
with room paid from a finite-place gap. -/
def Reach (G : Gap) (s : Tap) : Prop :=
  ∃ c, c ≤ (s.tw D).lin G.cut.val ∧
    ∃ g : Sat (s.sense.X (word x ())) (s.sense.X (word y ())) c,
      s.sense.DisplayX g (t.castInt _)

namespace Setup

variable {x y} {G : Gap}
variable (c : Setup x y G) (γ : ArchSector)

def Ready (s : Tap) : Prop :=
  Reach x y t G s ∧ Calm x.coeff y.coeff t γ c.P.U c.Q.U s.p s.n

lemma constant :
    ∃ f : c.Q.page x c.d ⟶ c.Q.page y (G.up c.d),
      ∀ s : Tap, c.Ready t γ s →
        Record s c.Q.zone.Fits f (fun _ => t.castInt _) := by
  obtain ⟨a,ha⟩ := c.P.stamp x y t (G.le c.d)
  refine ⟨c.link.hop a, ?_⟩
  rintro s ⟨⟨cost,h,g,hg⟩,w⟩
  refine (ha s).hop c.link hg ?_ (c.P.accurate s) (fun l hl => w.fixed _ (c.P.labels hl))
  rw [Gap.up,(s.tw D).add]
  gcongr

/-- All ready sensors see (the reduction of) a common integer. -/
lemma entry (i : y.ι) (j : x.ι) :
    ∃ z : ℤ, ∀ s : Tap, c.Ready t γ s →
      spin x.coeff y.coeff t s.p s.n γ.gal i j = z := by
  obtain ⟨a,ha⟩ := c.Q.stamp blank x (Coord.col ℤ j) (le_refl c.d)
  obtain ⟨b,hb⟩ := c.constant t γ
  obtain ⟨r,hr⟩ := c.Q.stamp y blank (Coord.row ℤ i) (le_refl (G.up c.d))
  obtain ⟨z,hz⟩ := c.Q.extract c.pos c.rep ((a ≫ b ≫ r) ≫ c.inv.retraction)
  refine ⟨z, fun s h => ?_⟩
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective
    (spin x.coeff y.coeff t s.p s.n γ.gal i j)
  refine hk.symm.trans (hz s k ?_).symm
  refine ((ha s).comp ((hb s h).comp (hr s))).scalar c.inv.id (c.Q.accurate s) k ?_
  intro l hl
  exact sandwich x.coeff y.coeff t s.p i j s.n (arc l).gal k
    (by rw [h.2.constant _ (c.Q.labels hl), hk])

lemma readout :
    ∃ z : Matrix y.ι x.ι ℤ, ∀ s : Tap, c.Ready t γ s →
      spin x.coeff y.coeff t s.p s.n γ.gal = z.castInt _ := by
  choose z hz using c.entry t γ
  exact ⟨Matrix.of z, fun s h => Matrix.ext fun i j => hz i j s h⟩

end Setup

/-- Sensor access at one prime (all gap choices) and at
arbitrary prime-power tests (custom gap) implies matching. -/
theorem calibration (p : Nat.Primes)
    (hp : ∀ G m, Reach x y t G (tap p m))
    (hall : ∀ s, ∃ G, Reach x y t G s) :
    Matched x.coeff y.coeff t p := by
  intro γ U V hU hV ℓ n
  obtain ⟨G,hG⟩ := hall (tap ℓ n)
  obtain ⟨c,rfl,rfl⟩ := setup x y G U V hU hV
  obtain ⟨z,hz⟩ := c.readout t γ
  exact ⟨z, fun m h => hz (tap p m) ⟨hp G m,h⟩, fun h => hz (tap ℓ n) ⟨hG,h⟩⟩

end BSD.P4.TLift

/-!
# Access

Fixedness pays for free at one prime; at arbitrary sensors
pay by unary pin and finite-place clearance. Run the calibration.
-/

namespace BSD.P4.TLift
open _root_.CategoryTheory CategoryTheory P2 Filter Topology

variable {L N : Type}

lemma Fixed.local_spin {X Y : Coeff} {t : Matrix Y.ι X.ι ℤ} {p : Nat.Primes}
    (h : Fixed X Y t p) (g : GalAbs ℚ) :
    ∀ᶠ a in 𝓝 1, (Y.localRep p).act a * turn X Y t p g =
      turn X Y t p g * (X.localRep p).act a := by
  let j := (ratPlace p).loc
  have hc : Tendsto (fun a => j a * g) (𝓝 1) (𝓝 g) := by
    simpa using! (j.continuous.mul (continuous_const (y := g))).tendsto 1
  filter_upwards [hc.eventually (h.loc.eventually_eq g)] with a ha
  calc
    _ = turn X Y t p (j a * g) * X.act p (j a) := by
      rw [turn_mul, Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
      rfl
    _ = _ := by rw [ha]; rfl

variable (x : WW L) (y : WW N) (t : Matrix y.ι x.ι ℤ)

/-- As for `Keeps.geo`; here sector turns are not yet known rational. -/
lemma stays (p : Nat.Primes) (h : Fixed x.coeff y.coeff t p) :
    Keeps p (word x ()) (word y ()) t 0 := by
  refine Keeps.of_unary_zero () (x.focused_axes_here ..) (y.focused_axes_here ..) fun q => ?_
  rw [WW.maple_focus, WW.maple_focus, WW.atlas_transition]
  have hg := h.local_spin q.rep.g⁻¹
  simp only [turn, inv_inv] at hg
  exact (x.isFrame_diskBasis ..).descends_of_eventually (y.isFrame_diskBasis ..) hg

lemma free (G : Gap) (s : Tap) (h : Fixed x.coeff y.coeff t s.p) :
    Reach x y t G s := by
  let a := (WAtom.coeff (word x ()) (word y ()) t).op
  have one : a.Single .glob := by simp [a, WOp.Single]
  have u := one.displayX_glob ((stays x y t _ h).coeff_availAt.ready s.sense) 1
  have e : a.testMat s.p s.sense.n 1 = t.castInt _ := by
    ext
    simp [a,WOp.testMat]
    exact map_intCast (PadicInt.toZModPow s.n) _
  rw [e] at u
  exact ⟨_, by simpa [a] using map_nonneg (s.tw D).lin G.cut.prop, _, u⟩

lemma paid (s : Tap) : ∃ G, Reach x y t G s := by
  obtain ⟨r,f,hf⟩ := s.sense.displayX_paid
    (x.focused_axes_here () 0) (y.focused_axes_here () 0) none (t.castInt _)
  let v := Place.finite (ratPlace s.p)
  let d := WKey.duration v r
  have sep (P : Patch) (i : Unit) : apart (P.pole.val i) d.val := by
    have a : apart ((ArchPiece.pole P.time ⊤).val i) d.val := by
      rw [ArchPiece.top]
      exact RefinesPole.apart_pinCut Pole (show Place.infinite ratInf ≠ v by simp [v])
        (P.time.atIndex i) r
    exact fun z => (a z).imp_left fun h =>
      le_antisymm ((ArchPiece.le P.time P.U i z).trans_eq h) (P.pole.prop i z)
  let G : Gap := ⟨⟨.const _ d.val, fun _ => d.prop⟩, sep⟩
  exact ⟨G, _, (congrArg Subtype.val (s.tw_cut_unaryCut D () G.pole)).ge, f, hf⟩

public theorem global (p : Nat.Primes)
    (h : ∀ᶠ g in 𝓝 (1 : GalAbs ℚ),
      y.coeff.act p g * t.castInt ℤ_[p] = t.castInt ℤ_[p] * x.coeff.act p g) :
    ∃ f : Coeff.GeoMap x.coeff y.coeff, f.matrix = t :=
  bootstrap h (calibration x y t p
    (fun G m => free x y t G (tap p m) h) (paid x y t))

end BSD.P4.TLift

end OAI.NumberTheory.BirchSwinnertonDyer
