module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Concert
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Orchestra.Equipped.Venue
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Slice
import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.PiRank

/-!
# Activating the analytical service at a charged desk
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Gait

open Set _root_.Filter Scale Amp Concerto Studio
open scoped TargetRingTC ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {d : Desk K} {B : Braid D dye} {T : TanShift D.E}
  {J : Type} [Fintype J]

lemma desk_steady (v : d.Valid) (b : D.b = d.b) (e : B.Endorsed T)
    (r : Echo.Radar K J)
    (c : ∀ x y f k, T.target.Compact ((d.orchestra B T r).gear x y f k)) :
    (d.tactus B T r).Steady := by
  refine (d.orchestra B T r).steady d ?_ ?_ (fun _ _ _ k => (c _ _ _ k).stable) ?_
  · intro x
    constructor
    · intro j k le a h
      apply ACloud.pi_tame_finite _ .univ _ _ (by simp)
      exact fun i _ => e.cut_tame (v.snip_split b x le) (ACloud.pi_eval _ h i)
    · intro k a _
      funext
      exact v.snipper_refl b e x k _
    · intro i j k f g a _
      funext
      exact v.snipper_trans b e x f g _
  · intro x k
    change (ACloud.pi (fun _ : J => B.cloud T _)).rank ≠ ∞
    rw [ACloud.pi_rank]
    exact ENNReal.sum_ne_top.mpr (fun _ _ => by rw [e.rank]; exact ENNReal.ofReal_ne_top)
  · intro x y f _ _
    refine Eventually.of_forall fun k s t => ?_
    let C := d.concerto B T r
    let L := C.voice x k
    let R := C.voice y (C.lag (x:=x) (y:=y) f k)
    exact (L.stone.prod R.stone).inter (c x y f k)
      (L.stone.compact_prod R.stone (L.compact s) (R.compact t))

variable [DecidableEq J] {R : Rates K} {W : D.Swivel dye}
  {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {p : ℕ} [Fact p.Prime] {rot : Rotor K p J}
  [ContactMarginal K] [PrimeDistribution K] [R.Valid]
  (ch : Charged R W ℓ S) (sa : Sailing rot ℓ) (pl : d.Plays D S)
  (B : Braid D dye) (T : TanShift D.E)

include ch sa pl

omit sa [DecidableEq J] in
lemma at_desk : (d.tactus B T (rot.radar R S)).Steady := by
  let := Epoch.standard
  exact desk_steady pl.toValid pl.b.symm
    (B.endorsed T ch.equipped ch.ok) _ ((gait R).compact d B T _)

public theorem mighty {t} [Epoch t] (U : Zoom T.target)
    {I : Batch} (bat : Battery (W.aura (T.zoom U)) R ℓ S I) :
    (d.cascade B T U W R (rot.radar R S) (bat.fleet.roll rot)).Mighty
      (d.tactus B T (rot.radar R S)) := by
  have g := (gait R).journey ch sa pl B T U bat
  let O := d.orchestra B T (rot.radar R S)
  exact {
    toAlive := O.pedal_alive d _ _ (at_desk (rot:=rot) ch pl B T) g.assay pl.toValid
    digit_sub k := g.performs.sub k
    digit_smul k _ hu r := g.performs.smul k r hu
    digit_onto k a := g.performs.surj _ k a
    digit_zero_iff k := g.performs.ker k
    low_down k j le _ _ pos hu := by
      erw [d.stepDown B T U _ le]
      exact g.performs.rackDown_ice k j le pos hu
    digit_down k j le _ hu := by
      erw [d.stepDown B T U _ le]
      exact g.performs.lower k j le hu
    tint dr _ _ hu hv h r pos le := by
      obtain ⟨ne,e⟩ := (O.drive_iff d).mp dr
      exact g.performs.match_dose ne e hu hv h (by growth [pos,le])
    high dr hi _ _ hu hv h :=
      g.bearing.high ((O.drive_iff d).mp dr).1 ((O.drive_iff d).mp dr).2
        hi hu.relax hv.relax h
    probe dr pr _ _ hu hv h :=
      g.bearing.probe ((O.drive_iff d).mp dr).1 ((O.drive_iff d).mp dr).2
        pr hu.relax hv.relax h
    grow dr hi _ _ hu hv := g.bearing.grow ((O.drive_iff d).mp dr).1
      ((O.drive_iff d).mp dr).2 hi hu hv }

public theorem kit (pw : Powered R) :
    (d.orchestra B T (rot.radar R S)).Equipped d := by
  have st := at_desk (rot:=rot) ch pl B T
  refine ⟨st, ?_⟩
  intro t _ I
  obtain ⟨U⟩ := pw.zoom T.target
  obtain ⟨bat⟩ := pw.battery (A := W.aura (T.zoom U)) ⟨ch.fixture,ch.ok⟩ ch.face ch.taxed I
  have m := mighty ch sa pl B T U bat
  refine ⟨U,_,m,?_⟩
  exact Orchestra.pedal_flex _ d _ _
    ((gait R).journey ch sa pl B T U bat).bends st m.toFlowing
