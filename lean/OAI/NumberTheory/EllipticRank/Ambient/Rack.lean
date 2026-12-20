module

public import OAI.NumberTheory.EllipticRank.Ambient.Gauge
public import OAI.NumberTheory.EllipticRank.Dense.GridOps

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth HX ScaleSeq FQ

set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape
  FQ.Input.reg FQ.Input.many Performance.rawWire snapshot

section Block

variable {z : Input} (I : NSA.Obj.{0}) [z.G.Small I] (A : z.knobs.Wire)

theorem block_id :
    Knobs.block (fun _ : I => Knobs.id A) = Knobs.id _ := by
  obtain ⟨a,h⟩ := A
  std_named [pa := z.packs (fun _ : I => ⟨a,h⟩)]
  rcases pa with ⟨_,rfl⟩
  ext; simp

theorem block_add (f g : z.knobs.Arr A A) :
    Knobs.block (fun _ : I => f + g) =
      Knobs.block (fun _ : I => f) + Knobs.block (fun _ : I => g) := by
  obtain ⟨a,h⟩ := A
  std_named [pa := z.packs (fun _ : I => ⟨a,h⟩)]
  rcases pa with ⟨_,rfl⟩
  ext; simp

theorem block_comp (f g : z.knobs.Arr A A) :
    Knobs.block (fun _ : I => f.comp g) =
      (Knobs.block (fun _ : I => f)).comp (Knobs.block (fun _ : I => g)) := by
  obtain ⟨a,h⟩ := A
  std_named [pa := z.packs (fun _ : I => ⟨a,h⟩)]
  rcases pa with ⟨_,rfl⟩
  ext; simp

end Block

inductive Rack where
  | solo
  | big

abbrev Chorus := HFin (EjN 12)

instance (v : View) : v.level.Small Chorus :=
  Scale.small_hFin (by trop [v.range])
instance : View.high.level.Small Chorus :=
  Scale.small_hFin (by trop)
instance : View.mid.level.Small Chorus :=
  Scale.small_hFin (by trop)

namespace Playhouse
variable (z : Playhouse) (v : View)

abbrev rawWire := (z.showing v).rawWire

@[internal] def beam (M : (z.raw v).intGrid) : (z.showing v).Beam := ★(M)

theorem beam_onto : Function.Surjective (z.beam v) := by
  intro M
  pstd; exact ⟨_,rfl⟩

abbrev strut (M : (z.raw v).intGrid) :
    (z.input v).knobs.Arr (z.rawWire v) (z.rawWire v) :=
  (z.showing v).strut (z.beam v M)

theorem strut_one :
    z.strut v 1 = Knobs.id _ := by
  pstd
  exact @Scenery.strut_one _ _ (_)

theorem strut_add (M N) :
    z.strut v (M+N) = z.strut v M + z.strut v N := by
  pstd; exact P.strut_add ..

theorem strut_mul (M N) :
    z.strut v (M*N) = (z.strut v M).comp (z.strut v N) := by
  pstd; exact @Scenery.strut_mul _ _ (_) _ _

@[legal] theorem legal_strut : Legal (z.strut v) := by
  unfold strut
  legal

variable (r : Rack)

abbrev wire : (z.input v).knobs.Wire :=
  match r with
  | .solo => z.rawWire v
  | .big => Knobs.pi (fun _ : Chorus => z.rawWire v)

abbrev bank (M : (z.raw v).intGrid) :
    (z.input v).knobs.Arr (z.wire v r) (z.wire v r) :=
  match r with
  | .solo => z.strut v M
  | .big => Knobs.block fun _ => z.strut v M

theorem bank_one :
    z.bank v r 1 = Knobs.id _ := by
  cases r
  · exact z.strut_one _
  · show Knobs.block (fun _ : Chorus => z.strut v 1) = _
    rw [strut_one]
    exact block_id ..

theorem bank_add (M N) :
    z.bank v r (M+N) = z.bank v r M + z.bank v r N := by
  cases r
  · exact z.strut_add ..
  · show Knobs.block (fun _ : Chorus => z.strut v (M+N)) = _
    rw [strut_add]
    exact block_add ..

theorem bank_mul (M N) :
    z.bank v r (M*N) = (z.bank v r M).comp (z.bank v r N) := by
  cases r
  · exact z.strut_mul ..
  · show Knobs.block (fun _ : Chorus => z.strut v (M*N)) = _
    rw [strut_mul]
    exact block_comp ..

@[legal] theorem legal_bank : Legal (z.bank v r) := by
  cases r
  · exact z.legal_strut _
  · show Legal (fun M => Knobs.block (fun _ : Chorus => z.strut v M))
    legal

abbrev chassis : Chassis where
  toParams := z.raw v
  motor := {
    sigX := (z.input v).sig
    Q := z.gauge v
    w := z.wire v r
    track := fun A => z.bank v r ((z.raw v).table A)
    legal_track := by legal
    track_one := by rw [Params.table_one,bank_one]
    track_add ha hb := by rw [Params.table_add _ ha hb,bank_add]
    track_mul ha hb := by rw [Params.table_mul _ ha hb,bank_mul]
    unit := match r with
      | .solo => 1
      | .big => v.level.res (Ej 12) }

abbrev gridMotor : GridMotor (z.chassis v r) where
  strut := z.bank v r
  legal_strut := z.legal_bank v r
  strut_one := z.bank_one ..
  strut_add := z.bank_add v r
  strut_mul := z.bank_mul v r
  strut_track h := by
    obtain ⟨-,rfl⟩ := Params.represents_iff _ |>.mp h
    rfl

example : Legal (z.chassis v r).track := by legal
example : Legal (z.gridMotor v r).strut := by legal
example : Legal (z.gridMotor .mid .solo).strut := by legal
example : Legal (z.gridMotor .high .big).strut := by legal

end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
