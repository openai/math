module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Crossing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheets
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station.Switch
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Tides

/-! # Matching at zoom -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

open Scale Studio Gait Amp
open scoped TargetRingTC

variable {ep : Unit} [Epoch ep]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {R : Rates K}
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye} {d : Desk K}
  {B : Braid D dye} {T : TanShift D.E} {U : Zoom T.target}
  {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {I : Batch} {bat : Battery (W.aura (T.zoom U)) R ℓ S I}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]
  {L : Type} [Fintype L]
  {src : Rotor K p L}

open Fabric.Op

private theorem sum_digit {sh : (W.aura (T.zoom U)).Shines R}
    {t w} {bk : Braid.Backdrop T U W I t w}
    (dig : B.Digital T U W R I t w sh bk)
    {u : L → B.play T U I t}
    (hu : ∀ l, u l ∈ U.ice (B.troupe T I t) room) :
    B.digit T U W R I t w (∑ l, u l) = ∑ l, B.digit T U W R I t w (u l) := by
  classical
  induction (Finset.univ : Finset L) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, dig.zero]
  | @insert l s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h,
      dig.add (hu l) (Submodule.sum_mem _ fun i _ ↦ hu i), ih]

private theorem mix_emit (gt : Gait.API R) (pf : d.Performs B T U bat src)
    (pl : d.Plays D S)
    {M : Matrix J L ℝ} {x k} (hk : swift k) {a u}
    (sw : Swells U I (fun n ↦ B.cloud T (d.page x (k n))) M a u)
    (ia : a ∈ U.ice (d.rack B T I L x k) room) :
    d.emit B T U W R I x k u =
      mh (M.map (MUL.coefSteady (bat.a.coef I))) 1 (add_zero _).le
        (d.emit B T U W R I x k a) := by
  have bk : Braid.Backdrop T U W I (fun n ↦ d.page x (k n)) (d.Page I x k) :=
    pl.toValid.tableau_Page I pl.b.symm x hk
  have dig := gt.performing B T U W bat.a.toShines bk
  funext j
  rw [mh_apply]
  have ie := (U.decant_ice I L (fun n ↦ B.cloud T (d.page x (k n))) _ _).mpr ia
  unfold Desk.emit
  rw [sw.decant, sum_digit dig (fun l ↦ dose_std_ice (M j l) (ie l))]
  refine (map_sum _ _ _).trans ?_
  exact Finset.sum_congr rfl fun l _ ↦
    pf.codec_dose (d.neat_stripe I hk) bk (ie l) (M j l)

public theorem channel (gt : Gait.API R) : Crossing R := by
  constructor
  intro D dye W d B T U ℓ S I bat p _ J _ _ L _ _ src rot ch pl ss sr M inter x y ne l k dr
    a b u v swa swb ia ib mat
  obtain rfl := pl.seats
  have env := dr.envoy I d.S ne
  have jr := gt.journey ch ss pl B T U bat
  rw [mix_emit gt jr.performs pl dr.swift swa ia,
    mix_emit gt jr.performs pl dr.following_swift swb ib]
  exact mat.tides (jr.station.paid ne dr) (jr.station.strong env)
    (bat.works.intertwine sr.sound sr.lesser ss.sound ss.lesser inter _ _ _ _ env)

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
