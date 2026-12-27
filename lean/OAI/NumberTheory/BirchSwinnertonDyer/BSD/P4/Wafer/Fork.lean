module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fork
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted
public import Mathlib.CategoryTheory.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Segment

/-!
The fenced band square and its retention map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

open WX

variable {C : Context} {W : WX C}

/-- Jointly posed layout of a fenced square. -/
structure Fork (W : WX C) where
  X : W.α → Ribbon
  L : W.α → Ribbon
  R : W.α → Ribbon
  M : W.α → Ribbon
  p : W.Pose
  q : W.Pose
  r : W.Pose
  s : W.Pose
  x : p.Lays X
  l : q.Lays L
  t : r.Lays R
  m : s.Lays M
  a : W.I
  g : W.Cap
  fence : ∀ i, (X i).Fenced (L i) (R i) (M i) (W.k i a) (g i)

namespace Fork

section
variable {x y z w : W.WireBox} {X Y Z U : W.α → TreeWire C}
    (a : x.Records X) (b : y.Records Y) (c : z.Records Z) (d : w.Records U)
    (xy : x.Refines y) (yw : y.Refines w) (xz : x.Refines z) (zw : z.Refines w)
    (v : W.Plc) (k l : W.Depth)

lemma diamond :
    a.resB b xy v k l ≫ b.resB d yw v k l = a.resB c xz v k l ≫ c.resB d zw v k l := by
  have i := (a.lifts_app b xy v k l).rel.comp (b.lifts_app d yw v k l).rel
  have j := (a.lifts_app c xz v k l).rel.comp (c.lifts_app d zw v k l).rel
  rw [Box.Refines.hom_comp] at i j
  exact i.unique j

lemma net {k l k' l' : W.Depth} (hk : k' ≤ k) (hl : l' ≤ l) :
    a.resB b xy v k l ≫ b.tr v hk hl = a.tr v hk hl ≫ a.resB b xy v k' l' := by
  have i := (a.lifts_app b xy v k l).rel.comp (b.lifts_tr v hk hl).rel
  have j := (a.lifts_tr v hk hl).rel.comp (a.lifts_app b xy v k' l').rel
  rw [Box.Refines.hom_comp] at i j
  exact i.unique j

end

variable [Nonempty W.α] (F : Fork W)

private lemma edge {X Y : W.α → Ribbon} {p q : W.Pose}
    (x : p.Lays X) (y : q.Lays Y)
    (h : ∀ i, (X i).Trim (Y i) {W.k i F.a}) :
    x.wireBox.Refines y.wireBox := by
  rw [← Darts.wireBox_one x, ← Darts.wireBox_one y]
  exact (Darts.one x).refines (Darts.one y) fun i => (Dart.line_one _ _ (h i)).rel₂

lemma xl : F.x.wireBox.Refines F.l.wireBox :=
  F.edge _ _ fun i => (F.fence i).xl

lemma xr : F.x.wireBox.Refines F.t.wireBox :=
  F.edge _ _ fun i => (F.fence i).xr

lemma rm : F.t.wireBox.Refines F.m.wireBox :=
  F.edge _ _ fun i => (F.fence i).rm

lemma lm : F.l.wireBox.Refines F.m.wireBox :=
  F.edge _ _ fun i => (F.fence i).lm

variable (v : W.Plc)

/-- X → R over L → M. -/
abbrev square (k l : W.Depth) : Square W.vp where
  f₁₂ := F.x.records.resB F.t.records F.xr v k l
  f₁₃ := F.x.records.resB F.l.records F.xl v k l
  f₂₄ := F.t.records.resB F.m.records F.rm v k l
  f₃₄ := F.l.records.resB F.m.records F.lm v k l
  fac := diamond ..

abbrev retain {k l k' l' : W.Depth} (hk : k' ≤ k) (hl : l' ≤ l) :
    F.square v k l ⟶ F.square v k' l' where
  τ₁ := F.x.records.tr v hk hl
  τ₂ := F.t.records.tr v hk hl
  τ₃ := F.l.records.tr v hk hl
  τ₄ := F.m.records.tr v hk hl
  comm₁₂ := net _ _ F.xr v hk hl
  comm₁₃ := net _ _ F.xl v hk hl
  comm₂₄ := net _ _ F.rm v hk hl
  comm₃₄ := net _ _ F.lm v hk hl

end Fork

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
