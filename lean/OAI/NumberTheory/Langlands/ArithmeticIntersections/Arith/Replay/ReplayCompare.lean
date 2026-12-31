module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay.ReplayFilter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening.Flatten
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlattenAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay.ReplaySquare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-!
# Echo compares via diagonal and flattening
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay

open CategoryTheory.Langlands

open scoped Ac Topology Swing
open Filter Stalks

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {R : I → Arith}
  {T L W D : Arith} {s : Map T L} {s' : Map W D}


variable {u : ALim U R s} {v : ALim (pool U V) (raws R J) s'}
  {S : Arith} {d : Map T S} {f : Map S W}
  {q : Passage V (fun _ => T) S}

abbrev readout (u : ALim U R s) := u.b ⋙ₜ T.objT

abbrev canon (u : ALim U R s) (X : UISeq u.closed) :
    Bridge u.pass X.1 (u.b X) := u.bridge (UISeq.ui X)

private theorem cmul (X Y : UISeq u.closed) :
    canon u (X ⊗ₒ Y) =
      ((canon u X).tensor (canon u Y)).via ((readout u).mul X Y) := by
  apply Bridge.ext
  let i := (readout u).mul X Y
  change aid _ = (i.inv ≫ₐ aid _ ⊗ₐ aid _) ≫ₐ i.hom
  simp

private theorem cunit :
    canon u (tUnit _) = u.pass.unit.via (readout u).unit := by
  apply Bridge.ext
  exact (readout u).unit.inv_hom.symm

variable (e : Diagonal q d) (F : Flattening (fun _ => u.pass) q v.pass f)

private theorem via_step
    {A : ∀ i, (R i).Bundle} {B B' : T.Bundle} {C : S.Bundle}
    (b : Bridge u.pass A B) (c : Bridge q (fun _ => B) C)
    (g : IsoA C.obj (d.bundle B).obj) (t : IsoA B.obj B'.obj)
    (hg : e.bridge B = c.via g) :
    F.bridge (fun _ => b.via t) (e.bridge B') =
      (F.bridge (fun _ => b) c).via (f.c.iso (g.trans (d.c.iso t))) := by

  have h : (F.bridge (fun _ => b) c).comp (F.bridge (fun _ => b.via t) (e.bridge B')) =
      f.c.iso (g.trans (d.c.iso t)) := by
    apply IsoA.ext
    rw [Bridge.comp_hom,
      F.mor (fun _ => b) c (fun _ => b.via t) (e.bridge B') (fun _ _ => aid _)]
    simp only [← Bridge.comp_hom, Bridge.comp_via]
    apply congrArg f.c.map
    change _ = g.hom ≫ₐ d.c.map t.hom
    have k := c.via_mor (e.bridge B') g (.refl _) (fun _ => t.hom)
    rw [Bridge.via_refl, ← hg, e.mor] at k
    rw [k]
    simp
  rw [← h, Bridge.via_comp]

local notation "Out" => (readout u ⋙ₜ d.cT) ⋙ₜ f.cT

def pin (X : UISeq u.closed) :
    Bridge v.pass (echo u.closed v.closed X).val (f.bundle (d.bundle (u.b X))) :=
  F.bridge (fun _ => canon u X) (e.bridge (u.b X))

private theorem pin_tensor (X Y : UISeq u.closed) :
    pin e F (X ⊗ₒ Y) = ((pin e F X).tensor (pin e F Y)).via ((Out).mul X Y) := by
  unfold pin
  erw [cmul, via_step e F _ _ _ _ (e.tensor _ _), F.tensor, Bridge.via_via]
  rfl

private theorem pin_unit :
    pin e F (tUnit _) = v.pass.unit.via (Out).unit := by
  unfold pin
  erw [cunit, via_step e F _ _ _ _ e.unit, F.unit, Bridge.via_via]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem pin_mor {X Y : UISeq u.closed} (a : Mor X Y) :
    (pin e F X).mor (pin e F Y)
      (fun x => (u.closed.sub.incl.map a).coord x.2) = (Out).map a := by
  have k : (canon u X).mor (canon u Y) (fun i => (u.closed.sub.incl.map a).coord i)
      = (readout u).map a := by
    change aid _ ≫ₐ (readout u).map a ≫ₐ aid _ = _
    simp
  unfold pin
  erw [F.mor (fun _ => canon u X) _ (fun _ => canon u Y) _
    (fun _ i => (u.closed.sub.incl.map a).coord i)]
  simp only [k, e.mor]
  rfl

private theorem iso_eq {A : ∀ x, (raws R J x).Bundle} {B : W.Bundle}
    {b c : Bridge v.pass A B} (h : b = c) : b.iso.hom = c.iso.hom := by subst c; rfl

include e F in
theorem compare :
    echo u.closed v.closed ⋙ₜ v.b ⋙ₜ W.objT ≋ₜ u.b ⋙ₜ T.objT ⋙ₜ d.cT ⋙ₜ f.cT := by
  suffices echo u.closed v.closed ⋙ₜ readout v ≋ₜ Out by
    simpa only [readout, TFun.seq_assoc] using this
  let z := echo u.closed v.closed
  refine ⟨{ app := fun X => (pin e F X).iso, natural := ?_, mul := ?_, unit := ?_ }⟩
  · intro X Y a
    have h := pin_mor e F a
    change (pin e F X).iso.inv ≫ₐ (readout v).map (z.map a) ≫ₐ (pin e F Y).iso.hom =
      (Out).map a at h
    erw [← h, IsoA.hom_inv_seq]
    rfl
  · intro X Y
    let i := (readout v).mul (z X) (z Y)
    have h := iso_eq (pin_tensor e F X Y)
    change (pin e F (X ⊗ₒ Y)).iso.hom =
      (i.inv ≫ₐ (pin e F X).iso.hom ⊗ₐ (pin e F Y).iso.hom) ≫ₐ ((Out).mul X Y).hom at h
    change (i.hom ≫ₐ (readout v).map (aid _)) ≫ₐ _ = _
    erw [(readout v).map_aid, Mor.seq_aid, h, Mor.seq_assoc i.inv, IsoA.hom_inv_seq]
  · let i := (readout v).unit
    have h := iso_eq (pin_unit e F)
    change (pin e F (tUnit _)).iso.hom = i.inv ≫ₐ (Out).unit.hom at h
    change (i.hom ≫ₐ (readout v).map (aid _)) ≫ₐ _ = _
    erw [(readout v).map_aid, Mor.seq_aid, h, IsoA.hom_inv_seq]

/-- Diagonal return criterion for trimmed limits. -/
theorem limitRetAPI [Serre.Available.{0}] [TensorFactorAPI.{0}] [TensorResolveAPI]
    [FlattenAPI] [LimitsAPI] : LimitRetAPI := by
  constructor
  intro I U _ R _ T L _ _ s u
  have := u.coherent
  constructor
  intro J V _ S Sw _ _ t k d e
  have : ∀ x, Compatible (raws R J x) := fun _ => inferInstanceAs (Compatible (R _))
  obtain ⟨W,D,s',v,_,_,_⟩ := LimitsAPI.trim (pool U V) (raws R J)
  obtain ⟨f,_,⟨F⟩⟩ := FlattenAPI.trim (fun _ => u) k v
  exact diagonal_return u v F.strong (compare e F)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay
