module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.PipeJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Parcel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Frost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tinge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PortalAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Swatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree
import OAI.NumberTheory.BirchSwinnertonDyer.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Kindling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EffectiveBack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GridShot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice.White

/-!
# Feather columns on a zone

On a corner cut out by a root zone, the feather column only sees
phases in that zone. Consequently any local equality with the
global effective matrix column (or constant-linear combination
thereof) translates to Unison.

This computes the engraved column at the coefficient place as
the feather column with global effective matrix times local label:
* Read the equality on scalar Laurent bands (precomposing with
  the tap to get the desired arrow).
* Test there by precomposing with the idempotents ("spot") of
  place zones where the label entries are constant integers
  modulo the precision.
* Replacing a feather column by one equal on the zone does not
  affect this test, by Unison and `Recorded.spot`.
* For constant integer columns we have the equality even before
  the test: it says the identification of the portal in this
  cabin reads off the effective columns.

`key_feather`: as the column projection argument in Seed.Chord.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory _root_.MeasureTheory MeasureTheory
open scoped _root_.Matrix

namespace BSD.P4.Sense

open Common P2 P3 SharedCat LegTwist Surf Pin

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {x : I}
variable (A : Primary) (c : ℝ)

section support
variable {ps : List (Cut (SBase p I))} {s : Set (Phase p)}

lemma feather_vicinity (m : S.Moored (shallow ps) x)
    (ms : MeasurableSet s)
    {d : Cut (Duration p)} (hd : d.val.Supported s)
    (k : QSlot.Killed (S.pond ps) (durationPin x d))
    {u v : A.obj.ι → Spume p S.n}
    (e : ∀ i, ∀ᵐ θ : Phase p, θ ∈ s → u i θ = v i θ) (t) :
    (S.feather A c m u).app (plain t) = (S.feather A c m v).app (plain t) := by
  refine (S.tuft A c m t).π_ext fun i => ?_
  rw [feather_tuft,feather_tuft]
  have g := congrArg (TowerEnd.slot ps m.pond) (S.phaseActs.act_on x ms (e i))
  rw [map_mul,map_mul,S.phaseActs.event_slot_one x ms hd _ _ k,mul_one,mul_one] at g
  exact congrArg (_ ≫ ·) (NatTrans.congr_app g t)
end support

variable {ps : List (Cut (STw p I))}

lemma key_feather (m : S.Moored ps x) (j) :
    ((Keys.col S A x c j).qslot ps).nat =
      S.feather A c m (fun i => (A.obj.matRep p).globalShoot S.n c i j) := by
  refine (S.plume A c m).π_ext fun i => ?_
  erw [feather_π,Sat.nat_qslot,S.nat_evalX_effective A x c]
  apply ((S.eta (A.printAt x c)).strip x (S.unary_basis_ins _ _ _)).back0_π
  exact congrArg (fun M => M i j) (S.globalShoot_basis A x c)

end BSD.P4.Sense

namespace BSD.P3.Raw.Cabin

open P4 Surf Pin P2 SharedCat LegTwist

variable {C : Context} (b : Cabin C) (p : Nat.Primes) (n : ℕ)
variable (a : Spokes) (A : Primary) (c : ℝ)

abbrev reed (x : A.obj.ι → Spume p n) : b.Staves p n a (.finite p) 1 (A.pitch c) :=
  fun t => Functor.whiskerLeft _ (b.pipeTune a p n A c x t)

section
variable {b a} {D : Sheet C} (h : b.Covers D a)
namespace Covers

lemma recorded_pipe (x) :
    h.Recorded (b.reed p n a A c x) (h.pipeNote p n A c x) where
  fits := (h.tunes_pipeNote ..).fits
  played k l := (h.tunes_pipeNote ..).played (dialB (.finite p) k l)

lemma pipe_key (j) :
    h.pipeNote p n A c (fun i => (A.obj.matRep p).globalShoot n c i j) =
      (h.chime A c p n j).localMap (.finite p) := by
  let g : b.Tune p n a 1 (A.pitch c) :=
    fun t => (b.insParcel p n a (.finite p) t A c j).nat
  have r : h.Tunes g ((h.chime A c p n j).localMap (.finite p)) :=
    ⟨h.chime_fits A c p n j _,fun x => h.says_chime A c p n j x⟩
  exact (h.tunes_pipeNote ..).unique r fun _ =>
    ((b.radio p n).key_feather A c (b.anchor ..) j).symm

lemma pipe_vec (d : A.obj.ι → ℕ) :
    h.pipeNote p n A c ((A.obj.matRep p).globalShoot n c *ᵥ (fun i => ↑(d i))) =
      ∑ j, d j • (h.chime A c p n j).localMap (.finite p) := by
  have z : (A.obj.matRep p).globalShoot n c *ᵥ (fun i => ↑(d i)) =
      ∑ j, d j • (fun i => (A.obj.matRep p).globalShoot n c i j) := by
    funext i
    simp [Matrix.mulVec,dotProduct,mul_comm]
  simp only [z,map_sum,map_nsmul,pipe_key]

end Covers
end

variable (U : Zones (.finite p))

abbrev gleam (U : Zones (.finite p)) : Set (Phase p) :=
  {θ | θ.place ∈ U}

abbrev pulsePart (t : ℝ) : Cut (Duration p) :=
  (TMap.ofHom (RefinedPole.duration p)).cut (part _ U t)

private lemma ordinary_part (t : ℝ) :
    ordinary (RefinedPole p) (part _ U t).val =
      RefinedPole.ofDuration (pulsePart p U t).val := by
  have lo := _root_.map_nonneg (ordinary (RefinedPole p)) (part _ U t).2
  have hi := (ordinary (RefinedPole p)).monotone'
    (show (part _ U t).val ≤ _ from part_le _ U t)
  have hi := hi.trans_eq (RefinedPole.ordinary_uniform p (max t 0))
  exact RefinedPole.ext (le_antisymm hi.1 lo.1) rfl

lemma pulse_supported (t) : (pulsePart p U t).val.Supported (gleam p U) := by
  classical
  filter_upwards [RefinedPole.duration_ae p (part _ U t).val] with θ e he
  have h := Pole.sector_lab _ U θ.place
  rw [ite_eq_right he] at h
  exact e.trans (show max t 0 * _ = _ from mul_eq_zero_of_right _ h)

private lemma patch_pulse (t : ℝ) :
    b.patchCut p a (.finite p) t U = durationPin (b.dock a) (pulsePart p U t) := by
  ext1
  refine (SBase.ofOrd_unary p (b.dock a) (part _ U t).val).trans ?_
  rw [ordinary_part]
  rfl

lemma reed_unison {u v : A.obj.ι → Spume p n}
    (e : ∀ i, ∀ᵐ θ : Phase p, θ ∈ gleam p U → u i θ = v i θ) (t) :
    Unison U (b.reed p n a A c u t) (b.reed p n a A c v t) := by
  let r := b.restrict_patch p n a (.finite p) t U
  let step := (b.radio p n).res_feather A c (b.anchor p n a t) r
  refine NatTrans.ext (funext fun d =>
    (NatTrans.congr_app (step u) (plain d)).symm.trans
      (Eq.trans ?_ (NatTrans.congr_app (step v) (plain d))))
  rw [NatTrans.comp_app,NatTrans.comp_app]
  refine congrArg (_ ≫ ·) ((b.radio p n).feather_vicinity A c _
    (Phase.measurable_place U.isClopen.isOpen.measurableSet) (pulse_supported p U t) ?_ e d)
  erw [← patch_pulse b p a U t]
  exact QSlot.killed _ List.mem_cons_self

end BSD.P3.Raw.Cabin

/-! ## Sector patterns of a place-dependent integral column -/
namespace BSD.P4.Pin.Pattern
open P3 P2 Surf

variable (X : Coeff) (p : Nat.Primes) (n : ℕ)
variable (z : GQ → X.ι → Zp p)

abbrev stains (d : X.ι → ℕ) : flake p n ⟶ X.floe p n :=
  ∑ i, d i • Frost.column X p n i

lemma dart (x : X.ι → Zp p) :
    X.dart p n (Frost.vector X p n x) =
      stains X p n (fun i => (red p n (x i)).val) := by
  have eq (i) : (red p n (x i)).val • entry (unit₀ p n) (Frost.column X p n i) =
      Frost.vector X p n (Pi.single i (x i)) := by
    rw [← Frost.column_red]
    change _ • (Frost.column X p n i).hom _ = _
    erw [← map_nsmul,show _ • unit₀ p n = red p n (x i) from
      (nsmul_one _).trans (ZMod.natCast_zmod_val _)]
    rfl
  refine mono_flake (Eq.trans (X.dart_first ..) ?_)
  simp only [stains,map_sum,map_nsmul,eq]
  rw [← map_sum]
  congr
  funext
  simp [Pi.single_apply]

abbrev dyes (w : PhasePlace p) : X.ι → ℕ :=
  fun i => (red p n (z w.transport i)).val

lemma dyes_lc (hz : Continuous z) : IsLocallyConstant (dyes X p n z) := by
  have m : Continuous (fun (w : PhasePlace p) i => red p n (z w.transport i)) :=
    continuous_pi (fun i => (PadicInt.continuous_toZModPow n).comp
      ((continuous_apply i).comp (hz.comp PhasePlace.continuous_transport)))
  exact ((IsLocallyConstant.iff_continuous _).mpr m).comp (fun f i => (f i).val)

variable (loc : ∀ g (δ : GalAbs ℚ_[p]), z (g * (ratPlace p).loc δ) = z g)
include loc

lemma dyes_origin (g : GQ) :
    dyes X p n z (g • PlaceOver.origin (.finite p)) =
      fun i => (red p n (z g i)).val := by
  let w : PhasePlace p := g • PlaceOver.origin (.finite p)
  have h : (g⁻¹ * w.transport) • PlaceOver.origin (.finite p) = _ :=
    (mul_smul ..).trans ((congrArg (g⁻¹ • ·) (Phase.transport_smul_origin w)).trans (inv_smul_smul ..))
  obtain ⟨δ, e⟩ := PlaceOver.smul_origin_eq_iff.mp h
  change (ratPlace p).loc δ = _ at e
  change (fun i => (red p n (z w.transport i)).val) = _
  rw [show w.transport = g * (ratPlace p).loc δ by rw [e, mul_inv_cancel_left],loc]

lemma dart_dyes (g : GQ) :
    X.dart p n (Frost.vector X p n (z g)) =
      stains X p n (dyes X p n z (g • PlaceOver.origin (.finite p))) := by
  rw [dart,dyes_origin X p n z loc]

open Common Hodge
lemma phase_dyes (θ : Phase p) (i) :
    algebraMap _ (WInt p n) (z θ.rep.g i) = dyes X p n z θ.place i := by
  have e : θ.place = θ.rep.g • PlaceOver.origin (.finite p) := by
    conv_lhs => rw [← Phase.of_rep θ,Phase.place_of]
  rw [e,dyes_origin X p n z loc,
    ← map_natCast (algebraMap (Zpm p n) (WInt p n)),ZMod.natCast_zmod_val]
  exact (PadicInt.map_toZModPow ..).symm

end BSD.P4.Pin.Pattern

namespace BSD.P3.Raw.Cabin.Covers
open P4 Pin Surf Wide Band.Hom Pattern

variable {C : Context} {D : Sheet C} {b : Cabin C}
variable (p : Nat.Primes) (n : ℕ)
variable (a : Wheel C (.laur (.finite p)))

private lemma clip_fits : (clip D a p n).Fits 1 := D.fits_connect_hom a.val _ _

lemma flower_tap :
    flower D a.val p n = D.tap a (flake p n) ≫ (clip D a p n).mapL := by
  have jet :
      (glow D p n).hom ≫ sprout D a.val p n =
        D.kindling a.val (flake p n) (.finite p) ≫ (clip D a p n).mapJ ((clip_fits p n a).refl 0) := by
    refine Band.jet_ext _ fun l => ?_
    rw [Category.assoc, sprout_π D a.val p n a.valid,
      Category.assoc,mapJ_π _ _ ((clip_fits p n a).refl l)]
    erw [Sheet.connect_app]
    exact (D.kindling_eval a.val _ a.valid ..).symm
  rw [flower,← Category.assoc,jet,← Sheet.kindling_tap,Category.assoc,Category.assoc,
    ← jetι_mapL]

variable (h : b.Covers D a.val) (A : Primary) (c : ℝ)

include h in
private lemma enter_column (j) :
    (D.V a).map (Frost.column A.obj p n j) ≫ D.enter a A c p n =
      (clip D a p n).mapL ≫ ((h.chime A c p n j).localMap (.finite p)).mapL := by
  change _ ≫ (torch C (.finite p)).map (D.portal a.val A c p n) = _
  rw [Sheet.portal_eq_gate,D.gate_gantry h]
  have e := congrArg (torch C (.finite p)).map (h.gantry_column A c p n j)
  simp only [Functor.map_comp] at e
  exact e

abbrev glazeNote (x) := h.pipeNote p n A c ((A.obj.matRep p).globalShoot n c *ᵥ x)

lemma glaze_stain (d) :
    (clip D a p n).mapL ≫ (glazeNote p n a h A c (fun i => ↑(d i))).mapL =
      (D.V a).map (stains A.obj p n d) ≫ D.enter a A c p n := by
  rw [glazeNote,pipe_vec]
  have ns {X Y : Band (Curr C)} (k : ℕ) (f : X ⟶ Y) :
      (k • f).mapL = k • f.mapL :=
    map_nsmul (AddMonoidHom.mk' (fun g : X ⟶ Y => g.mapL) (fun f g => mapL_add f g)) k f
  erw [mapL_sum,stains,(D.V a).map_sum,Preadditive.comp_sum,Preadditive.sum_comp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  erw [ns,Preadditive.comp_nsmul,(D.V a).map_nsmul,Preadditive.nsmul_comp,enter_column p n a h]

private lemma glaze_unison (U : Zones (.finite p)) {x y : A.obj.ι → Spume p n}
    (e : ∀ θ : Phase p, θ.place ∈ U → ∀ i, x i θ = y i θ) :
    D.patchTest a _ U ≫ (clip D a p n).mapL ≫ (glazeNote p n a h A c x).mapL =
      D.patchTest a _ U ≫ (clip D a p n).mapL ≫ (glazeNote p n a h A c y).mapL := by
  refine (h.recorded_pipe ..).spot U (h.recorded_pipe ..) (b.reed_unison p n a.val A c U ?_)
  intro i
  refine Filter.Eventually.of_forall fun θ hθ => ?_
  change SimpleFunc.evalRingHom θ _ = SimpleFunc.evalRingHom θ _
  erw [RingHom.map_mulVec,RingHom.map_mulVec,show SimpleFunc.evalRingHom θ ∘ x =
    SimpleFunc.evalRingHom θ ∘ y from funext (e θ hθ)]

lemma glaze_dyes (d : PhasePlace p → A.obj.ι → ℕ)
    (lc : IsLocallyConstant d)
    (s : A.obj.ι → Spume p n)
    (e : ∀ θ : Phase p, ∀ i, s i θ = d θ.place i) :
    (clip D a p n).mapL ≫ (glazeNote p n a h A c s).mapL =
      D.tint a (stains A.obj p n ∘ d) ≫ D.enter a A c p n := by
  refine D.patchTest_ext a lc fun U w eq => ?_
  rw [D.patchTest_tint_assoc a (lc.comp (stains A.obj p n))
    (show ∀ x ∈ U, _ = stains A.obj p n (d w) from fun x hx => congrArg (stains A.obj p n) (eq x hx)),
    ← glaze_stain p n a h]
  exact glaze_unison p n a h A c U fun θ hθ i => by
    rw [e,eq _ hθ]
    simp

open Common P2
lemma pipeL_global (z : GQ → A.obj.ι → ℤ_[p])
    (hz : Continuous z)
    (loc : ∀ g (δ : GalAbs ℚ_[p]), z (g * (ratPlace p).loc δ) = z g)
    (s : A.obj.ι → Spume p n)
    (hs : ∀ θ : Phase p, ∀ i, s i θ = algebraMap _ _ (z θ.rep.g i)) :
    D.engrave a A c p n (fun t => ModPow.mk p n (z (t a.val.root))) =
        h.pipeL p n A c ((A.obj.matRep p).globalShoot n c *ᵥ s) := by
  have e := glaze_dyes p n a h A c _ (dyes_lc _ _ _ _ hz) s
    (fun θ i => (hs θ i).trans (phase_dyes _ _ _ _ loc θ i))
  rw [Sheet.engrave,Sheet.print,Category.assoc,pipeL,pipeJet_ι,flower_tap p n a,
    Category.assoc]
  erw [e]
  refine congrArg (fun f => _ ≫ D.act a f ≫ _) (funext fun x => ?_)
  exact dart_dyes A.obj p n z loc _

end BSD.P3.Raw.Cabin.Covers

end OAI.NumberTheory.BirchSwinnertonDyer
