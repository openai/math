module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Transmitter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Rect P3.Vol

variable {C : Context}

/-! ## Arithmetic coordinates -/

namespace Bead

variable (B : Bead C)

local notation "arch" => Place.infinite ratInf

abbrev aerial := (Backdrop.nominal C).ribbon B.scene

lemma reliable : B.aerial.Valid C :=
  (Backdrop.nominal C).ribbon_valid B.here

abbrev postbox (k) := ((B.aerial.tag 1).arch C).B 0 k

abbrev wireY (Y c) := (Backdrop.nominal C).wide Y B.scene c

abbrev prefixS (k) {a} (h : B.scalarWire.High a) (b : 0 ≤ -a arch) :
    B.scalarWire.E a ⟶ B.postbox k :=
  B.scalarWire.read arch k h b

variable (Y : Primary) {c : ℝ}

abbrev prefixY (j : Y.obj.ι) (k) {a} (h : (B.wireY Y c).High a) (b : 0 ≤ -a arch) :
    (B.wireY Y c).E a ⟶ B.postbox k :=
  let f := Ribbon.betaRow_fits B.reliable Y c j
  (B.wireY Y c).read arch k h b ≫ (Ribbon.betaRow C B.aerial Y c j).app (f.refl _) (f.refl _)

abbrev beamY (j : Y.obj.ι) (τ) (e : B.hi ≤ c) (a) :
    ((B.wireY Y c).E a).real ⟶ (B.S τ).real :=
  (B.readLegY Y τ e a).toReal ≫ B.psi Y j τ

end Bead

namespace WX

variable {W : WX C} {N : W.α → ℝ}

/-! ## Predictions in Ban -/

namespace Radio

abbrev ear (C : Context) := Ban.evalEnd C.R.W.arch
abbrev Stage (W : WX C) := W.α → Ban ℝ C.R.sat

abbrev Cost (W : WX C) {A B : Stage W} (w : W.α → ℝ) (f : ∀ i, A i ⟶ B i) :=
  ScaledWeight W.b.v W.b.T w f

section
variable {A B P S : Stage W}

variable (W) in
/-- The evaluation carries the family of messages to the reply family,
up to error weighted at −N. -/
def Predicts {A P S : Stage W} (N : W.α → ℝ) (v : ∀ i, P i ⟶ S i)
    (m : ∀ i, A i ⟶ P i) (r : ∀ i, A i ⟶ S i) : Prop :=
  Cost W (-N) (fun i => r i - m i ≫ v i)

namespace Predicts
variable {v : ∀ i, P i ⟶ S i} {m : ∀ i, A i ⟶ P i} {r : ∀ i, A i ⟶ S i}
  (h : Predicts W N v m r)
include h

lemma cost : Cost W (-N) (fun i => r i - m i ≫ v i) := h

lemma along {e : ∀ i, B i ⟶ A i} (k : Cost W 0 e) :
    Predicts W N v (fun i => e i ≫ m i) (fun i => e i ≫ r i) := by
  have q := k.comp h.cost
  simp only [Pi.zero_apply,zero_add] at q
  refine q.congr fun i => ?_
  rw [Preadditive.comp_sub,Category.assoc]

variable {n : ∀ i, A i ⟶ P i} {s : ∀ i, A i ⟶ S i}

lemma compare (k : Predicts W N v n s) (e : ∀ i, m i = n i) :
    Cost W (-N) (fun i => r i - s i) := by
  refine (h.cost.sub k.cost).congr fun i => ?_
  rw [e,sub_sub_sub_cancel_right]

lemma congr (e : ∀ i, m i = n i) (z : ∀ i, r i = s i) :
    Predicts W N v n s := by
  rwa [← funext e, ← funext z]

end Predicts
end

/-! ## From hard precision -/

variable {K L D : W.vpG (Glass.rat C.R)}

abbrev echo (m : W.RayHom K D) (i) :=
  (ear C).map (m.raw i)

lemma echo_comp (m : W.RayHom K L) (v : W.RayHom L D) (i) :
    echo (m ≫ v) i = echo m i ≫ echo v i :=
  (ear C).map_comp ..

lemma predicts (x : K.IsConcrete) (y : D.IsConcrete)
    {m : W.RayHom K L} {v : W.RayHom L D} {r : W.RayHom K D}
    (h : W.portray N (m ≫ v) = W.portray N r) :
    Predicts W N (echo v) (echo m) (echo r) := by
  have k := (VP.good_iff_concrete (W.toReal_concrete x) (W.toReal_concrete y) _).mp r.good
  have p : Cost W (-N) (fun i => (ear C).map (r.raw i - (m ≫ v).raw i)) :=
    Ban.scaledWeight_evalRaw k.col k.row ((W.portray_eq_iff N _ _ x y).mp h.symm)
  refine p.congr fun i => ?_
  rw [← echo_comp]
  exact (ear C).map_sub

end Radio

open Radio
variable {τ : ℕ}

/-! ## Scalar estimate -/

lemma Airwave.predicts (t : W.Airwave) (h : t.Tall 1) {v} (z : t.Voucher N τ v) :
    Predicts W N (echo v)
      (fun i => (ear C).map ((t.B i).prefixS (t.k i) (h i) (t.front i)).real)
      (fun i => (ear C).map ((t.B i).readLegS τ (t.a i)).toReal) :=
  (Radio.predicts (t.concrete h) (W.beadVP_concrete ..) (t.hearS h z)).congr
    (fun _ => rfl)
    (fun i => congrArg (ear C).map (congrArg Proj.Hom.toReal (t.readLegS_raw h τ i)))

/-! ## Primary estimate -/

namespace Transmitter

variable (t : W.Transmitter) (h : t.High) (j : t.Y.obj.ι)

abbrev pulse (i : W.α) : (t.page h).raw i ⟶ t.pin.raw i :=
  (t.B i).prefixY t.Y j (t.k i) (h i) (t.front i)

/-- Message in prefix-band coordinates. -/
lemma emit_raw (i) : (t.emit h j).raw i = t.pulse h j i := by
  have : Nonempty W.α := ⟨i⟩
  have x : t.p.Lays (fun r => (t.ribbon r).prim t.Y (t.q r)) := t.laysTag t.tag
  have y : t.p.Lays (fun r => (t.ribbon r).tag 1) := t.laysTag 1
  have row := x.onB_betaRow y j 0 t.k
  have e : (t.sense j).raw i =
      (Ribbon.betaRow C (t.ribbon i) t.Y (t.q i) j).app (row.start i) (row.stop i) := by
    -- Here the Γ on the row op is the `frostB` section map by definition.
    exact row.lifts.eq i
  exact congrArg ((t.feed h).raw i ≫ ·) e

abbrev beam (τ) := W.toReal.map (t.peel h τ) ≫ t.row τ j

lemma raw_beam (τ) (i) :
    (t.beam h j τ).raw i = (t.B i).beamY t.Y j τ (t.under i) (t.a i) :=
  congrArg₂ (· ≫ ·) (congrArg Proj.Hom.toReal (t.readLegY_raw h τ i)) (t.row_real τ j i)

lemma predicts (r : W.Radiant N) {v} (z : t.Voucher N τ v) :
    Predicts W N (echo v)
      (fun i => (ear C).map (t.pulse h j i).real)
      (fun i => (ear C).map ((t.B i).beamY t.Y j τ (t.under i) (t.a i))) :=
  (Radio.predicts (t.concrete h) (W.beadVP_concrete ..) (t.hear h r z j)).congr
    (fun i => congrArg (ear C).map (congrArg Proj.Hom.real (t.emit_raw h j i)))
    (fun i => congrArg (ear C).map (t.raw_beam h j τ i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Transmitter
