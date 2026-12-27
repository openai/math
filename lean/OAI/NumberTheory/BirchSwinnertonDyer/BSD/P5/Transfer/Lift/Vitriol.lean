module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Liftable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelPush

/-!
# Literal lift of supported data through a subring

For passage from a ribbon to supported cost data.

* Frame: as in Liftable, but with support on *all* section objects.
* Laurent coordinates and model: all arrows supported entrywise.
  Lift to a literal model, not just an isomorphic one.
* Test lemmas: can check tameness after forgetting support.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P5.Transfer.Lift

open P4 Wide Log Laurent Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

section
variable {R : Type*} [Ring R] {S : Subring R} {V : Type}

/-- Frame supported; even low sections supported (unused but facilitates
literal lifting, cf. `Wide.Liftable`, with no need for a stub). -/
structure All (S : Subring R) {X : Wide V (Raw R)} (A : X.Frame) : Prop where
  good : A.Over S
  full (a) : (X.E a).over S

variable {X : Wide V (Raw R)} {A : X.Frame} (p : All S A)

include p in
theorem All.band (v) : (X.band v).Liftable S := ⟨⟨_, p.good.band v⟩⟩


namespace All

@[reducible] def data : Wide.Data V (RawOver S) where
  ceil := X.ceil
  floor := X.floor
  localData v := (p.band v).data
  E a := RawOver.lift _ (p.full a)
  inc ha e := RawOver.liftHom _ (p.good.obj.inc ha e)
  read v _ l _ ha hk := RawOver.liftHom _ (p.good.obj.read v l ha hk)
  inc_refl _ := Proj.Hom.raw_ext (X.inc_refl _)
  inc_inc _ _ _ := Proj.Hom.raw_ext (X.inc_inc ..)
  inc_read _ _ _ _ _ _ := Proj.Hom.raw_ext (X.inc_read ..)
  read_tr _ _ _ _ _ _ _ _ _ _ := Proj.Hom.raw_ext (X.read_tr ..)

@[reducible] def basis : p.data.Basis where
  localBasis v := (p.band v).basis (p.good.band v)
  bump ha e := (p.good.bump ha e).lift
  detect ha hb e := ⟨RawOver.liftHom _ (p.good.detect ha hb e), Proj.Hom.raw_ext (A.detect ha hb e).id⟩

@[reducible] def wide : Wide V (RawOver S) := p.basis.toWide

@[reducible] def frame : p.wide.Frame := p.basis

end All

/-- Support of depth-sequence map. -/
def Entrywise (S : Subring R) {X Y : DSeq (Raw R)} (f : X ⟶ Y) : Prop :=
  ∀ i j, (f i j).over S

/-- Lift a literal matrix. -/
@[reducible] def raise {X Y : DSeq (RawOver S)}
    {f : X.map (RawOver.forget S).obj ⟶ Y.map (RawOver.forget S).obj}
    (h : Entrywise S f) : X ⟶ Y where
  mat := ⟨fun i j => RawOver.liftHom _ (h i j)⟩
  literal :=
    let liftAllow {k l} (g : f.Allows k l) :
        Mat.Allows (⟨fun i j => RawOver.liftHom _ (h i j)⟩ : Mat X Y) k l :=
      fun i j n => g (y := i) (x := j) (fun e => n (Proj.Hom.raw_ext e))
    ⟨fun k => (f.literal.fwd k).imp fun _ => liftAllow,
     fun l => (f.literal.bwd l).imp fun _ => liftAllow⟩

lemma obj_ext {X Y : RawOver S} (h : X.raw = Y.raw) : X = Y := by
  cases X; cases Y; cases h; rfl


end

section
variable {R : Type*} [Ring R] {S : Subring R} {V : Type}
  [∀ a b : Raw R, TopologicalSpace (a ⟶ b)] [IsTopCat (Raw R)]
  [∀ a b : RawOver S, TopologicalSpace (a ⟶ b)] [IsTopCat (RawOver S)]

structure OnBand (S : Subring R) {X : Band (Raw R)} (c : X.Coords) : Prop where
  incl (k l) : Entrywise S (c.incl k l)
  proj (k l) : Entrywise S (c.proj k l)

open DSeq

@[reducible] def onBand {X : Band (RawOver S)} (hx : X.CanPush (RawOver.forget S))
    {c : (X.push _ hx).Coords} (h : OnBand S c) : X.Coords where
  incl k l := raise (h.incl k l)
  proj k l := raise (h.proj k l)
  proj_incl k l := DSeq.Hom.map_injective (RawOver.forget S) <| by
    rw [Hom.map_comp, Hom.map_mask]
    exact c.proj_incl k l
  incl_proj_tr a b := DSeq.Hom.map_injective (RawOver.forget S) <| by
    rw [Hom.map_comp]
    exact c.incl_proj_tr a b
  incl_unit i := DSeq.Hom.map_injective (RawOver.forget S) <| by
    rw [Hom.map_ιCore]
    exact c.incl_unit i


variable {X : Wide V (RawOver S)} (hx : X.CanPush (RawOver.forget S))
variable {s : Finset V} {a : Pole V}

@[reducible] def coords {c : (X.push _ hx).Coords}
    (h : ∀ v, OnBand S (c.band v)) : X.Coords :=
  ⟨fun v => onBand (hx.band v) (h v)⟩

structure OnModel (S : Subring R) {X : Wide V (Raw R)} {c : X.Coords} (M : Model c s a) :
    Prop where
  Γ (i) : (M.Γobj i).over S
  Y (i) : (M.Yobj i).over S
  incl : Entrywise S M.incl
  proj : Entrywise S M.proj
  ret : Entrywise S M.ret
  sec : Entrywise S M.sec
  gen (i) : (M.gen i).over S

@[reducible] def model {c : X.Coords}
    {M : Model (c.push _ hx) s a} (h : OnModel S M) : Model c s a where
  nonempty := M.nonempty
  H := M.H
  pos := M.pos
  high := M.high
  low := M.low
  Γobj i := RawOver.lift _ (h.Γ i)
  Yobj i := RawOver.lift _ (h.Y i)
  Γ_some x := obj_ext (M.Γ_some x)
  Y_some x := obj_ext (M.Y_some x)
  incl := raise h.incl
  proj := raise h.proj
  ret := raise h.ret
  sec := raise h.sec
  gen i := RawOver.liftHom _ (h.gen i)
  incl_proj := DSeq.Hom.map_injective (RawOver.forget S) <| by
    rw [Hom.map_comp, Hom.map_zero]; exact M.incl_proj
  incl_ret := DSeq.Hom.map_injective (RawOver.forget S) <| by
    rw [Hom.map_comp, Hom.map_id]; exact M.incl_ret
  sec_proj := DSeq.Hom.map_injective (RawOver.forget S) <| by
    rw [Hom.map_comp, Hom.map_id]; exact M.sec_proj
  total := DSeq.Hom.map_injective (RawOver.forget S) <| by
    rw [Hom.map_add, Hom.map_comp, Hom.map_comp, Hom.map_id]
    exact M.total
  ret_row x := DSeq.Hom.map_injective (RawOver.forget S) <| by
    rw [Hom.map_comp, Hom.map_comp, Hom.map_πCore, Hom.map_πCore,
      Hom.map_coreMap, eqToHom_map]
    exact M.ret_row x
  sec_col x := DSeq.Hom.map_injective (RawOver.forget S) <| by
    rw [Hom.map_comp, Hom.map_comp, Hom.map_ιCore, Hom.map_ιCore,
      Hom.map_coreMap, eqToHom_map]
    exact M.sec_col x
  expand_proj hb hc := DSeq.Hom.map_injective (RawOver.forget S) <| by
    rw [Hom.map_comp, Hom.map_zero, ← c.push_expandAll _ hx]
    exact M.expand_proj hb hc
  gen_expand i := DSeq.Hom.map_injective (RawOver.forget S) <| by
    rw [Hom.map_comp, Hom.map_comp, Hom.map_ιCore, ← c.push_expandAll _ hx, Hom.map_coreMap]
    exact M.gen_expand i

end

/-! ### Reflection of tameness -/

namespace Reflect

variable {V I : Type} {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {T : TameSys D} {h : V → ℝ} {u : I → ℝ} (F : C ⥤ D) [F.Additive]

lemma band {X : I → Band C} (xf : ∀ i, (X i).CanPush F)
    (p : Band.Test T u (fun i => (X i).push F (xf i))) : Band.Test (T.pull F) u X :=
  ⟨p.B, p.tr⟩

variable {X : I → Wide V C} (xf : ∀ i, (X i).CanPush F)

lemma wide (p : Test T h u (fun i => (X i).push F (xf i))) :
    Test (T.pull F) h u X where
  ceil := p.ceil
  floor := p.floor
  E := p.E
  band mv := band F _ (p.band mv)
  inc := p.inc
  read := p.read

lemma basis {A : ∀ i, (X i).Frame} (p : Frame.Test T h u (fun i => (A i).push F)) :
    Frame.Test (T.pull F) h u A where
  obj := wide F _ p.obj
  band mv :=
    let b := p.band mv
    ⟨band F _ b.obj, fun mk ml mm a c => ⟨(b.split mk ml mm a c).r, (b.split mk ml mm a c).s⟩⟩
  bump mv ma mb ha ab :=
    ⟨(p.bump mv ma mb ha ab).r, (p.bump mv ma mb ha ab).s⟩
  detect := p.detect

lemma frame {A : ∀ i, (X i).Frame} (p : Frame.Tame T h u (fun i => (A i).push F)) :
    Frame.Tame (T.pull F) h u A :=
  fun _ _ r e => basis F (p r e)

variable [F.Faithful]

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
  [∀ a b : D, TopologicalSpace (a ⟶ b)] [IsTopCat D]

lemma literal {A B : I → DSeq C} {f : ∀ i, A i ⟶ B i}
    (p : DSeq.Tame T u (fun i => (f i).map F)) : DSeq.Tame (T.pull F) u f where
  source := ⟨p.source.format, p.source.obj⟩
  target := ⟨p.target.format, p.target.obj⟩
  entries := p.entries
  proper := p.proper.of_allows fun _ _ _ a y x n =>
    a (y := y) (x := x) (fun e => n (F.map_injective (e.trans (F.map_zero ..).symm)))

lemma model {c : ∀ i, (X i).Coords} {s : I → Finset V} {a : I → Pole V}
    {M : ∀ i, Model (c i) (s i) (a i)}
    (p : Model.Tame T h u (fun i => (M i).push F (xf i))) :
    Model.Tame (T.pull F) h u M where
  coords := {
    obj := fun _ _ r e => wide F _ (p.coords.obj r e)
    bands := fun _ _ r e _ mv _ _ r' e' =>
      let q := p.coords.bands r e mv r' e'
      ⟨band F _ q.obj, fun mk ml => literal F (q.incl mk ml),
        fun mk ml => literal F (q.proj mk ml)⟩
  }
  ms := p.ms
  ma := p.ma
  mH := p.mH
  incl := literal F p.incl
  ret := literal F p.ret
  proj := literal F p.proj
  sec := literal F p.sec
  generators := p.generators

end Reflect
end BSD.P5.Transfer.Lift

end OAI.NumberTheory.BirchSwinnertonDyer
