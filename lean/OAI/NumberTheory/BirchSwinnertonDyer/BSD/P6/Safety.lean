module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.BeamInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Inflate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Portrait.Gaze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Fuse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessVia

/-!
# Safety of exterior extension

We first prove equivariance of the exact pin comparison on
chamber cuts at jointly lit gates. Then we lower the depth to
the single-stride depth after hard sampling—in that category
lowering from stride-or-threshold (whichever greater) is
reversible. This implies equivariance on plain actions; hence
on read actions since the exterior isomorphism is static.
-/

set_option maxHeartbeats 30000
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Vol P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Epoch Motion

namespace Exterior.Safety

variable {e : Epoch} {s t z : Finset ℝ}
variable {R : Ray e.R.W.arch} {hz : e.Covers R.G z} (D : SplitZone s t z)
variable {p : Motion.Place → End e.R.W.arch}
variable (X : e.Portrait R (hz.left D)) (Z : e.Portrait R hz)
variable (g : Splice X.home Z.home p)
variable {d h : Rise lamp} (x : X.Lit d h) (w : Z.Lit d h)

abbrev chamber : Splice X.scene Z.scene (p ∘ R.face) :=
  g.pull R.fundChange

abbrev pose :=
  (chamber D X Z g).allows D


lemma corner {m : Finset Bool} (hm : m.Nonempty) :
    (hz.edge lamp).Equivar ((pose D X Z g).corner x w hm).hom
      ((hz.tensor D lamp).edge (X.tint x hm) ((hz.right D).fuse lamp))
      (Z.tint w hm) := by
  let s := chamber D X Z g
  have eq : D.stackNT lamp (X.crest d h m) (reference e.R lamp t) = Z.crest d h m :=
    (e.emblem_joint ..).trans (congrArg (fun i => e.emblem i d h m) s.rx)
  have match_ := hz.theta_join (u := lamp) D (s.stitch D)
    (hz.fixedPair_two D X.still (s.peel D).toTwo X.scene.blank.valid)
    X.trayOK ⟨Still.one,fun _ h => nomatch h⟩ Z.trayOK
  exact match_.actAt (X.tm_hat ..) ((hz.right D).tm_mark lamp) (Z.tm_hat ..)
    eq _ (.inl (X.scene.conc_film x hm)) _ _ _

abbrev sail (d : Rise lamp) :=
  ((pose D X Z g).unit (d.cab R.t)).hom ≫
    (chamber D X Z g).pass.hom.cut (d.cab R.t) (d.cab R.t)

lemma lit :
    (hz.edge lamp).Equivar (sail D X Z g d)
      ((hz.tensor D lamp).edge (X.glint x) ((hz.right D).fuse lamp))
      (Z.glint w) := by
  have sh := (hz.tensor D lamp).square (X.glint_pin x)
    (.id _ ((hz.right D).fuse lamp))
  have := Tacks.tensorSplit (hz.zone.exactTensor D (mag lamp R.t))
    (X.scene.pin x) ((hz.right D).fuseObj lamp)
  apply sh.cancel_left.mp
  erw [sail,((pose D X Z g).pins_pass x w).square]
  exact (corner D X Z g x w _).comp (Z.glint_pin w)


lemma sail_shrink {j} (hj : j ≤ d) :
    (hz.zone.exactTensor D (mag lamp R.t)).map (X.scene.y.cutπ (j.cab R.t) (d.cab R.t))
        (𝟙 _) ≫ sail D X Z g d ≫ Z.scene.y.cutπ (d.cab R.t) (j.cab R.t) =
      sail D X Z g j := by
  have h := Rise.cab_le R.t hj
  rw [sail,Category.assoc]
  erw [(pose D X Z g).adds.unit_π_assoc X.scene.y _ _,
    PCat.cut_cutπ _ h, PCat.cutπ_cut _ h]
  rfl

lemma shrink {j} (hj : j ≤ d) :
    (hz.meterTensor D).map (X.dimπ j d) (𝟙 ((hz.right D).dim.obj ((hz.right D).fuseObj lamp))) ≫
      hz.dim.map (sail D X Z g d) ≫ Z.dimπ d j =
    hz.dim.map (sail D X Z g j) := by
  conv_rhs => rw [← sail_shrink D X Z g hj,Functor.map_comp,Functor.map_comp,hz.dim_tensor,
    CategoryTheory.Functor.map_id]
  rfl


set_option maxHeartbeats 60000 in
lemma atMeter (n : ℕ+) :
    hz.meter.Equivar (hz.dim.map (sail D X Z g (R.stride n)))
      ((hz.meterPair D).edge (X.gaze n)
        ((hz.right D).fade.edge ((hz.right D).fuse lamp)))
      (Z.gaze n) := by
  let d := X.reach n ⊔ Z.reach n
  let h := X.high d ⊔ Z.high d
  have hd : R.stride n ≤ d := le_sup_left.trans le_sup_left
  have x : X.Lit d h := X.lit (le_sup_right.trans le_sup_left) le_sup_left
  have w : Z.Lit d h := Z.lit (le_sup_right.trans le_sup_right) le_sup_right
  have sec : (hz.left D).meter.Equivar (X.dimπ (R.stride n) d)
      (X.gaze n) ((hz.left D).fade.edge (X.glint x)) := by
    have := X.dimπ_split hd
    apply (X.pulse_π x hd).cancel_left.mp
    have ha := X.ahead_reach false n
    have hb : (X.gauge false).Ahead ((Z.reach n).cab R.t) (R.charge n) := Z.ahead_reach false n
    have e : X.dimπ d (R.stride n) ≫ X.dimπ (R.stride n) d = 𝟙 _ :=
      (X.gauge false).hardπ_split _ (ha.sup_le hb)
    rw [e]
    exact .id ..
  have a := hz.fade.square (lit D X Z g x w)
  rw [hz.fade_tensor] at a
  rw [← shrink D X Z g hd]
  exact ((hz.meterPair D).square sec (.id ..)).comp (a.comp (Z.pulse_π w hd))


abbrev air := (hz.right D).zone.air

include g
lemma adds : (e.region s).Adds (air (hz := hz) D) (e.region z) p :=
  g.toGrows.adds _ D

abbrev whole :=
  (((e.region z).stage.toD).map g.pass.hom).cut
    (e.region z).stage.depth (e.region z).stage.depth

abbrev plain := (e.region z).hard.map (whole D X Z g)

lemma sample :
    hz.hardSample.map ((adds D X Z g).unitPlain X.home.y).hom ≫
      hz.hardSample.map (plain D X Z g) =
    hz.dim.map (sail D X Z g (R.stride 1)) := by
  rw [← Region.Adds.unitPlain_hard, sail,Functor.map_comp]
  rfl


lemma plain_safe :
    (R.plain (e.region z)).Equivar (plain D X Z g)
      (R.extend (adds D X Z g) X.pulse.on (hz.right D).fuseWire)
      Z.pulse.on := by
  apply (R.square_extend (adds D X Z g) X.pulse.on (hz.right D).fuseWire).cancel_left.mp
  apply (hz.meter_square_iff ..).mp
  rw [Functor.map_comp, sample]
  exact atMeter D X Z g 1


lemma plain_read :
    (e.region z).read g.forward =
      ((e.region z).static false).map (plain D X Z g) :=
  let b := (e.region z).stage
  b.Pos.cut_static (b.Pos_stable (g.forward.map b.toD)).ok (g.static.reindex b.canD)

lemma safe {v : R.Wire (hz.right D).zone.air} (hv : R.Inside v) :
    R.Safe (e.region z)
      (R.extend (adds D X Z g) X.pulse.on v)
      Z.pulse.on
      ((e.region z).read g.forward) := by
  rw [plain_read D X Z g, hv.ext_wire (hz.right D).fuseWire_inside]
  exact (R.embed (e.region z) false).square (plain_safe D X Z g)

end Exterior.Safety

namespace Epoch

variable (e : Epoch) {s t z : Finset ℝ}
variable {q r : ℝ → ℝ} {p : Motion.Place → End e.R.W.arch}
variable (g : e.Grows s Docking.plate q t Docking.plate r p)
variable (d : SplitZone s z t)
variable (R : Ray e.R.W.arch) (h : e.Covers R.G t)
variable (v : R.Wire (d.zoneR g.zone).air)


public theorem safe_port_impl (hv : R.Inside v) (A : Short s) :
    R.Safe (e.region t)
      (R.extend (g.adds _ d) (e.beam R (h.mono g.sub) q A).on v)
      (e.beam R h r (g.lift A)).on
      ((e.region t).read (e.port_forward Bgt.orb_plasma Bgt.orb_plasma g A)) := by
  have a := Make.splice e Bgt.orb_plasma Bgt.orb_plasma g A
  have p : (e.port Bgt.orb_plasma Bgt.orb_plasma g A).hom = a.pass.hom := by
    exact congrArg (fun P => (P.bound Bgt.orb_plasma Bgt.orb_plasma g A).gather.hom) (porter_eq e)
  rw [(e.region t).read_congr _ a.forward p]
  exact Exterior.Safety.safe (hz := h) d ⟨q A.val.root,A⟩ ⟨r A.val.root,g.lift A⟩ a hv

end Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
