module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Rescale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach

/-! Preservation of tameness under rescaling. -/

@[expose] public section
noncomputable section

universe v u₀

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P4.Wide

variable {V I J : Type} {C : Type u₀} [Category.{v} C] [Preadditive C]

section
variable (d : Dilation)

@[instance_reducible] def Band.Frame.rescale {X : Band C} (F : X.Frame) : (X.rescale d).Frame where
  split hk hl := F.split (d.mono hk) (d.mono hl)

@[instance_reducible] def Frame.rescale {X : Wide V C} (F : X.Frame) : (X.rescale d).Frame where
  localBasis v := (F.band v).rescale d
  bump ha h := F.bump' ha.of_rescale (h.rescale d) (d.depth_pole ..) (d.depth_pole ..)
  detect ha hb h := F.detect' ha.of_rescale hb.of_rescale (h.rescale d)
    (d.depth_pole ..) (d.depth_pole ..)

end

structure Dilation.Soft (u : I → ℝ) (d : I → Dilation) : Prop where
  s : Moderate u (fun i => (d i).s)
  inv : Moderate u (fun i => (d i).s⁻¹)

variable {h : V → ℝ} {u : I → ℝ} {w : J → ℝ} {d e : I → Dilation}
variable {x : I → ℝ} {a : I → Pole V}

theorem SmallPole.smul (ma : SmallPole h u a) (mx : Moderate u x) :
    SmallPole h u (fun i => x i • a i) := by
  refine mk (ma.support.subset (fun _ => Finsupp.support_smul)) ?_
  simp only [Finsupp.smul_apply,smul_eq_mul]
  exact (mx.comp _).mul ((ma.comp _).eval _)

namespace Dilation.Soft

theorem one (u : I → ℝ) : Soft u (fun _ => 1) := ⟨Moderate.const .., Moderate.const ..⟩

variable (md : Soft u d)
include md

theorem reindex (r : J → I) (mw : Poly w (fun j => u (r j))) : Soft w (fun j => d (r j)) :=
  ⟨(md.s.comp _).mono mw, (md.inv.comp _).mono mw⟩

theorem val (mx : Moderate u x) : Moderate u (fun i => (d i).val (x i)) :=
  (md.s.mul mx).congr fun _ => (val_eq ..).symm

theorem down (mx : Moderate u x) : Moderate u (fun i => (d i).down (x i)) :=
  (mx.mul md.inv).congr fun _ => by simp [down_eq, div_eq_mul_inv]

theorem pole (ma : SmallPole h u a) : SmallPole h u (fun i => (d i).pole (a i)) :=
  (ma.smul md.s).congr fun _ => (pole_eq ..).symm

theorem pay (ma : SmallPole h u a) : SmallPole h u (fun i => (d i).fee.pay (a i)) :=
  (md.pole ma).congr fun _ => (fee_pay ..).symm

theorem invPay (ma : SmallPole h u a) : SmallPole h u (fun i => (d i).invFee.pay (a i)) :=
  (ma.smul md.inv).congr fun _ => (invFee_pay ..).symm


theorem fee (h : V → ℝ) : Fee.Tame h u (fun i => (d i).fee) :=
  fun _ _ r mw => ⟨(md.reindex r mw).pay, fun ma =>
    Fee.small_back ((md.reindex r mw).invPay ma) (by simp)⟩

theorem invFee (h : V → ℝ) : Fee.Tame h u (fun i => (d i).invFee) :=
  fun _ _ r mw => ⟨(md.reindex r mw).invPay, fun ma =>
    Fee.small_back ((md.reindex r mw).pay ma) (by simp)⟩

theorem toll : Toll.Tame u (fun i => (d i).toll) :=
  fun _ _ r mw => ⟨(md.reindex r mw).val, fun mx =>
    Toll.moderate_back ((md.reindex r mw).down mx) (by simp)⟩

theorem invToll : Toll.Tame u (fun i => (d i).invToll) :=
  fun _ _ r mw => ⟨(md.reindex r mw).down, fun mx =>
    Toll.moderate_back ((md.reindex r mw).val mx) (by simp)⟩

end Dilation.Soft

variable {T : TameSys C} (md : Dilation.Soft u d) (me : Dilation.Soft u e)

include md me in
theorem Fee.Tame.rescale {f} (hf : Fee.Tame h u f) :
    Fee.Tame h u (fun i => (f i).rescale (d i) (e i)) :=
  ((me.invFee h).mul hf).mul (md.fee h)

include md me in
theorem Toll.Tame.rescale {t} (ht : Toll.Tame u t) :
    Toll.Tame u (fun i => (t i).rescale (d i) (e i)) :=
  (me.invToll.mul ht).mul md.toll


include md

namespace Band

variable {X Y : I → Band C} {F : ∀ i, (X i).Frame} {m : ∀ i, X i ⟶ Y i}

theorem Test.rescale (hX : Test T u X) : Test T u (fun i => (X i).rescale (d i)) where
  B mk ml := hX.B (md.val mk) (md.val ml)
  tr mk ml mk' ml' _ _ := hX.tr (md.val mk) (md.val ml) (md.val mk') (md.val ml') _ _

theorem Frame.Test.rescale (hF : Frame.Test T u F) :
    Frame.Test T u (fun i => (F i).rescale (d i)) where
  obj := hF.obj.rescale md
  split mk ml mm _ _ := hF.split (md.val mk) (md.val ml) (md.val mm) _ _


include me in
theorem MapTest.rescale (hm : MapTest T u m) :
    MapTest T u (fun i => (m i).rescale (d i) (e i)) where
  app mk ml mk' ml' hk hl := hm.app (md.val mk) (md.val ml) (me.val mk') (me.val ml') hk hl

theorem Tame.rescale (hX : Tame T u X) : Tame T u (fun i => (X i).rescale (d i)) :=
  fun _ _ r mw => (hX r mw).rescale (md.reindex r mw)

theorem Frame.Tame.rescale (hF : Frame.Tame T u F) :
    Frame.Tame T u (fun i => (F i).rescale (d i)) :=
  fun _ _ r mw => (hF r mw).rescale (md.reindex r mw)

include me in
theorem MapTame.rescale (hm : MapTame T u m) :
    MapTame T u (fun i => (m i).rescale (d i) (e i)) :=
  fun _ _ r mw => (hm r mw).rescale (md.reindex r mw) (me.reindex r mw)

end Band

variable {X Y : I → Wide V C} {F : ∀ i, (X i).Frame} {m : ∀ i, X i ⟶ Y i}

theorem Test.rescale (hX : Test T h u X) :
    Test T h u (fun i => (X i).rescale (d i)) where
  ceil := md.down hX.ceil
  floor := md.down hX.floor
  E ma ha := hX.E (md.pole ma) (fun i => (ha i).of_rescale)
  band mv := (hX.band mv).rescale md
  inc ma mb _ _ := hX.inc (md.pole ma) (md.pole mb) _ _
  read mv ma mk ml _ _ := hX.read mv (md.pole ma) (md.val mk) (md.val ml) _ _

theorem Frame.Test.rescale (hF : Frame.Test T h u F) :
    Frame.Test T h u (fun i => (F i).rescale (d i)) where
  obj := hF.obj.rescale md
  band mv := (hF.band mv).rescale md
  bump mv ma mb _ _ := hF.bump' mv (md.pole ma) (md.pole mb) _ _
    (fun i => (d i).depth_pole ..) (fun i => (d i).depth_pole ..)
  detect mv ma mb _ _ _ := hF.detect' mv (md.pole ma) (md.pole mb) _ _ _
    (fun i => (d i).depth_pole ..) (fun i => (d i).depth_pole ..)

include me in
theorem MapTest.rescale [Nonempty V] (hm : MapTest T h u m) :
    MapTest T h u (fun i => (m i).rescale (d i) (e i)) where
  localMap mv := (hm.localMap mv).rescale md me
  onE ma mb _ _ _ := by
    simp only [Hom.rescale_onE]
    exact hm.onE (md.pole ma) (me.pole mb) _ _ _

theorem Tame.rescale (hX : Tame T h u X) : Tame T h u (fun i => (X i).rescale (d i)) :=
  fun _ _ r mw => (hX r mw).rescale (md.reindex r mw)

theorem Frame.Tame.rescale (hF : Frame.Tame T h u F) :
    Frame.Tame T h u (fun i => (F i).rescale (d i)) :=
  fun _ _ r mw => (hF r mw).rescale (md.reindex r mw)

include me in
theorem MapTame.rescale [Nonempty V] (hm : MapTame T h u m) :
    MapTame T h u (fun i => (m i).rescale (d i) (e i)) :=
  fun _ _ r mw => (hm r mw).rescale (md.reindex r mw) (me.reindex r mw)

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
