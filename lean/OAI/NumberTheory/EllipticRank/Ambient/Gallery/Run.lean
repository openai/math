module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Panel
public import OAI.NumberTheory.EllipticRank.Ambient.Rack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi Input.pair Input.pairShape Input.reg Input.many Performance.rawWire snapshot sceneOf frameOf

/-- One Playhouse, with view (precision) and rack (solo/chorus) selected. -/
structure Run extends Playhouse where
  v : View
  r : Rack

namespace Run
variable (z : Run)

abbrev view := z.showing z.v
abbrev G := z.v.level
abbrev cfg := z.raw z.v
abbrev feed := z.input z.v
abbrev press := z.fuel z.v
abbrev base := z.chassis z.v z.r
abbrev motor := z.gridMotor z.v z.r
abbrev C := z.base.C
abbrev H := z.base.H

/-- Full tape wire. -/
abbrev String := z.wire z.v z.r

abbrev Pool := z.feed.Ore
abbrev Reg := z.feed.Reg
abbrev Via := z.feed.sig.Arr

theorem piPresent (z : Playhouse) (v : View) :
    ★[P := z.p,W := (z.wire v .big).val,T := Chorus](
      ∃ _ : Finite T, W = Shape.pi (fun _ : T => P.Rim)) := by
  std_named [pu := (z.input v).packs (fun _ : Chorus => z.rawWire v)]
  exact pu

abbrev thePanel (z : Playhouse) (v : View) : (r : Rack) →
    ★[P := z.p,W := (z.wire v r).val](P.Panel W)
  | .solo => ℙᵖ(P.soloPanel)
  | .big => ★[P := z.p,T := Chorus,h := piPresent z v](
    letI := h.choose; h.choose_spec.symm ▸ P.piPanel T)

abbrev panel : ★[P := z.p,W := z.String.val](P.Panel W) :=
  thePanel z.toPlayhouse z.v z.r

open Lean in
/-- Like `ℙᵖ(...)`, also naming S (String) and F (panel). -/
scoped macro:max "ℙᶠ(" t:term ")" : term => do
  let z := mkIdent `z
  `(★[$(mkIdent `P) := ($z).p, $(mkIdent `S) := ($z).String.val, $(mkIdent `F) := ($z).panel]($t))

/-- Like pstd, also naming S and F. -/
scoped syntax &"gstd" (" with" (ppSpace colGt ident)+)? : tactic
open Lean in
macro_rules
| `(tactic| gstd $[with $hs:ident*]?) => do
  let z := Lean.mkIdent `z
  `(tactic| std_named [$(mkIdent `P) := ($z).p, $(mkIdent `S) := ($z).String.val,
      $(mkIdent `F) := ($z).panel] $[with $hs*]?)

@[internal] def Voices : NSA.Obj.{0} := ℙᶠ(F.T)

instance : HFinite z.Voices := by gstd; infer_instance

@[internal] def strings : ℝˢ := hcard z.Voices

lemma strings_solo (x : Playhouse) (v) :
    (Run.mk x v .solo).strings = 1 := by
  standardize; change (Nat.card Unit : ℝ) = _; simp

lemma strings_big (x : Playhouse) (v) :
    (Run.mk x v .big).strings = Ej 12 := by
  rw [←EjN_cast]
  std_named [pu := piPresent x v]
  rcases pu with ⟨_,rfl⟩
  simp

lemma strings_spec :
    1 ≤ z.strings ∧ z.strings ≤ Ej 12 ∧ z.G.Mod z.strings := by
  obtain ⟨x,v,_|_⟩ := z
  · rw [strings_solo]; trop
  · rw [strings_big]; change _ ∧ _ ∧ v.level.Mod _; trop [v.range]

instance : z.G.Small z.Voices := ⟨inferInstance,z.strings_spec.2.2⟩

lemma unit : z.base.unit = z.G.res z.strings := by
  obtain ⟨x,v,_|_⟩ := z
  · rw [strings_solo,Scale.res_one]
  · rw [strings_big]

lemma unit_pos : 0 < z.base.unit := by
  rw [z.unit]
  rtrop [z.strings_spec]

lemma gaugeVol : z.feed.sz z.String = z.strings * z.view.width := by
  gstd
  have h : S.vol = (Shape.pi fun _ : F.T => P.Rim).vol :=
    Shape.vol_eq_of_iso F.read
  rw [h, Shape.vol_pi,P.raw_vol,Gate.FSum.const]

lemma panel_strut (M : z.cfg.intGrid) :
    z.motor.strut M = (ℙᶠ(F.strut M) : z.Via z.String z.String) := by
  obtain ⟨x,v,_|_⟩ := z
  · standardize; apply LinearMap.ext; intro; rfl
  · std_named [pu := piPresent x v]
    rcases pu with ⟨_,rfl⟩
    apply LinearMap.ext; intro; simp; rfl

end Run

end OAI.NumberTheory.EllipticRank.Casting
