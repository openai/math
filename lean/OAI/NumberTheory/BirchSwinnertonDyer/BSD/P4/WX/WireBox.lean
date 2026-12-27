module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Caps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireCore

/-!
# Wire geometry in windows

This file fixes our conventions for section/band cells. Also use the
marked section (`boxR`) with a full cap (including poles away),
particularly for representing Wide maps at fee-paying cap pairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open Log BSD.Bound

namespace WX

variable {C : Context} (W : WX C)

abbrev Depth := Ctrl W.b.u ℝ
abbrev Cap := Caps W.b.u
abbrev Plc := Places W.b.u

/-- A pole twist at an axis. -/
def pole (j : W.I) : W.Cap →+o W.T :=
  (LegTwist.unary j).comp {
    toFun := Ctrl.uniform
    map_add' := Ctrl.uniform_add
    map_zero' := Ctrl.uniform_zero
    monotone' := fun _ _ h => (Ctrl.uniform_le_uniform ..).mpr h }

theorem pole_apply (j : W.I) (a : W.Cap) :
    W.pole j a = LegTwist.unary j a.uniform := rfl

@[simp] theorem pole_le (j : W.I) (a b : W.Cap) :
    W.pole j a ≤ W.pole j b ↔ a ≤ b := by simp [pole_apply]

@[simp] theorem stamp_pole (i : W.α) (j : W.I) (a : W.Cap) :
    (W.stamp i).lin (W.pole j a) = LegTwist.unary (W.k i j) (Pole.uniform (a i)) := by
  simp [pole_apply]


/-- Root pin cut at a specified place and duration (clamped to ≥0). -/
def pin (j : W.I) (v : W.Plc) (t : W.Depth) : Cut W.T :=
  ⟨W.pole j (v.single (max t 0)),map_nonneg _ (by simp)⟩

@[simp] theorem coe_pin (j v t) :
    (W.pin j v t).val = W.pole j (v.single (max t 0)) := rfl


@[simp] theorem pin_le (j v t u) :
    W.pin j v t ≤ W.pin j v u ↔ max t 0 ≤ max u 0 :=
  (pole_le ..).trans (Places.single_le_single ..)

theorem pin_mono (j v) : Monotone (W.pin j v) :=
  fun _ _ h => (W.pin_le ..).mpr (sup_le_sup_right h _)

@[simp] theorem pin_max_zero (j v t) :
    W.pin j v (max t 0) = W.pin j v t :=
  Subtype.ext (by simp)

@[simp] theorem pin_zero (j v) : W.pin j v 0 = 0 :=
  Subtype.ext (by simp)

theorem pin_add (j v) {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    W.pin j v (t+u) = W.pin j v t + W.pin j v u :=
  Subtype.ext (by simp [ht,hu,add_nonneg ht hu])


/-- Wire layout (no validity condition). -/
@[ext] structure WireBox where
  base : W.Box
  root : W.I
  ceil : W.Depth
  floor : W.Depth


variable {W} {V U : WX C}

namespace WireBox

variable (x : W.WireBox)

abbrev High (a : W.Cap) : Prop := x.ceil ≤ a.deg
abbrev Low (a : W.Cap) : Prop := a.deg ≤ x.floor

abbrev pole : W.Cap →+o W.T := W.pole x.root

abbrev mark : W.Plc → W.Depth → Cut W.T := W.pin x.root

@[instance_reducible] def boxE (a : W.Cap) : W.Box :=
  x.base.shift (x.pole a)

@[instance_reducible] def boxR (v : W.Plc) (a : W.Cap) (t : W.Depth) : W.Box :=
  (x.boxE a).cut (x.mark v t)


abbrev boxB (v : W.Plc) (k l : W.Depth) : W.Box :=
  x.boxR v (v.single (-k)) (l-k)


@[simp] theorem boxE_tray (a) : (x.boxE a).toTray = x.base.toTray := rfl

@[simp] theorem boxE_d (a) : (x.boxE a).d = x.base.d + x.pole a := rfl

@[simp] theorem boxR_tray (v a t) :
    (x.boxR v a t).toTray = x.base.toTray.cut (x.mark v t) := rfl

@[simp] theorem boxR_d (v a t) : (x.boxR v a t).d = x.base.d + x.pole a := rfl

@[simp] theorem boxB_tray (v k l) :
    (x.boxB v k l).toTray = x.base.toTray.cut (x.mark v (l-k)) := rfl

@[simp] theorem boxB_d (v k l) :
    (x.boxB v k l).d = x.base.d + x.pole (v.single (-k)) := rfl

theorem boxE_le (a b) : (x.boxE a).d ≤ (x.boxE b).d ↔ a ≤ b := by simp [pole]


/-- The layout records this family, with adequate support coverage. -/
structure Shows (X : W.α → TreeWireData) : Prop where
  addr : ∀ i, x.base.addr i = (X i).cell
  root : ∀ i, W.k i x.root = (X i).root
  ceil : ∀ i, x.ceil i = (X i).ceil
  floor : ∀ i, x.floor i = (X i).floor
  support : ∀ i, (X i).support ⊆ W.range i


namespace Shows
variable {x} {X : W.α → TreeWireData} (h : x.Shows X)
include h

theorem high (a) : x.High a ↔ ∀ i, (X i).High (a i) := by
  simp [High,Ctrl.le_def,TreeWireData.High,h.ceil]

theorem low (a) : x.Low a ↔ ∀ i, (X i).Low (a i) := by
  simp [Low,Ctrl.le_def,TreeWireData.Low,h.floor]

variable (i : W.α)

theorem pole (a) :
    (W.stamp i).lin (x.pole a) = (X i).pole (a i) := by
  rw [WireBox.pole,stamp_pole,h.root]
  rfl

theorem depth (v : W.Plc) (k : W.Depth) :
    (W.stamp i).lin (x.pole (v.single (-k))) = (X i).depth (v i) (k i) := by
  simp [h.pole,TreeWireData.depth,TreeWireData.pole]

theorem mark (v : W.Plc) (k l : W.Depth) :
    (W.stamp i).cut (x.mark v (l-k)) = (X i).mark (v i) (k i) (l i) :=
  Subtype.ext (by simp [WireBox.mark,h.root,TreeWireData.coe_mark])

theorem addrE (a) : (x.boxE a).addr i = (X i).cellE (a i) := by
  rw [boxE,Box.shift_addr,h.addr,h.pole]
  rfl

theorem addrB (v k l) : (x.boxB v k l).addr i = (X i).cellB (v i) (k i) (l i) := by
  rw [boxB,boxR,boxE,Box.cut_addr,Box.shift_addr,h.addr,h.depth,h.mark]
  rfl

end Shows
end WireBox


namespace Step

variable (s : W.Step V) (t : V.Step U)

def plc (v : W.Plc) : V.Plc := v.reindex s.r s.linLe.lin

@[simp] theorem plc_apply (v j) : s.plc v j = v (s.r j) := rfl

@[simp] theorem refl_plc (v : W.Plc) : (refl W).plc v = v := rfl

theorem trans_plc (v) : (s.trans t).plc v = t.plc (s.plc v) := rfl


@[simp] theorem ctrl_deg (a : W.Cap) : s.ctrl a.deg = (s.ctrl a).deg := rfl

@[simp] theorem ctrl_uniform (a : W.Cap) : s.ctrl a.uniform = (s.ctrl a).uniform := rfl

@[simp] theorem ctrl_single (v : W.Plc) (x) :
    s.ctrl (v.single x) = (s.plc v).single (s.ctrl x) := rfl

@[simp] theorem ctrl_get (v : W.Plc) (a) :
    s.ctrl (v.get a) = (s.plc v).get (s.ctrl a) := rfl

@[simp] theorem ctrl_set (v : W.Plc) (a x) :
    s.ctrl (v.set a x) = (s.plc v).set (s.ctrl a) (s.ctrl x) := rfl


@[simp] theorem tm_pole (j a) :
    s.tm.lin (W.pole j a) = V.pole (s.e j) (s.ctrl a) := by simp [pole_apply]

@[simp] theorem tm_pin (j v x) :
    s.tm.cut (W.pin j v x) = V.pin (s.e j) (s.plc v) (s.ctrl x) :=
  Subtype.ext (by simp)


structure MatchWire (x : W.WireBox) (y : V.WireBox) : Prop where
  base : s.MatchBox x.base y.base
  root : s.e x.root = y.root
  ceil : s.ctrl x.ceil = y.ceil
  floor : s.ctrl x.floor = y.floor


@[instance_reducible] def wireBox (x : W.WireBox) : V.WireBox where
  base := s.box x.base
  root := s.e x.root
  ceil := s.ctrl x.ceil
  floor := s.ctrl x.floor

theorem match_wireBox (x : W.WireBox) : s.MatchWire x (s.wireBox x) :=
  ⟨s.match_box _,rfl,rfl,rfl⟩

@[simp] theorem refl_wireBox (x : W.WireBox) : (refl W).wireBox x = x :=
  WireBox.ext (refl_box _) rfl rfl rfl

theorem trans_wireBox (x) : (s.trans t).wireBox x = t.wireBox (s.wireBox x) :=
  WireBox.ext (s.trans_box ..) rfl rfl rfl


namespace MatchWire
variable {s t} {x : W.WireBox} {y : V.WireBox} {z : U.WireBox}

theorem refl (x : W.WireBox) : (refl W).MatchWire x x :=
  ⟨.refl _,rfl,rfl,rfl⟩

theorem trans (h : s.MatchWire x y) (g : t.MatchWire y z) :
    (s.trans t).MatchWire x z :=
  ⟨h.base.trans g.base,
   (congrArg t.e h.root).trans g.root,
   (congrArg t.ctrl h.ceil).trans g.ceil,
   (congrArg t.ctrl h.floor).trans g.floor⟩


variable (h : s.MatchWire x y)
include h

theorem pole (a) :
    s.tm.lin (x.pole a) = y.pole (s.ctrl a) := by simp [WireBox.pole,h.root]

theorem mark (v k) :
    s.tm.cut (x.mark v k) = y.mark (s.plc v) (s.ctrl k) := by simp [WireBox.mark,h.root]

theorem high {a} (ha : x.High a) : y.High (s.ctrl a) := by
  rw [WireBox.High,← h.ceil,← ctrl_deg]; exact s.ctrl_mono ha

theorem low {a} (ha : x.Low a) : y.Low (s.ctrl a) := by
  rw [WireBox.Low,← h.floor,← ctrl_deg]; exact s.ctrl_mono ha


theorem boxE (a) : s.MatchBox (x.boxE a) (y.boxE (s.ctrl a)) :=
  h.base.shift (h.pole a)

theorem boxR (v a k) :
    s.MatchBox (x.boxR v a k) (y.boxR (s.plc v) (s.ctrl a) (s.ctrl k)) :=
  (h.boxE a).cut (h.mark ..)

theorem boxB (v k l) :
    s.MatchBox (x.boxB v k l) (y.boxB (s.plc v) (s.ctrl k) (s.ctrl l)) :=
  h.boxR v _ _


theorem shows {X} (g : x.Shows X) : y.Shows (fun j => X (s.r j)) where
  addr j := (h.base.addr j).symm.trans (g.addr _)
  root _ := by rw [← h.root,Step.eq,g.root]
  ceil _ := by rw [← h.ceil,ctrl_apply,g.ceil]
  floor _ := by rw [← h.floor,ctrl_apply,g.floor]
  support _ := (g.support _).trans (s.subset _)

end MatchWire


/-- For singleton target, a show uniquely pins down the comparable layout,
up to reordering cuts. -/
theorem matchWire_of_shows {x : W.WireBox} {y : V.WireBox} {X Y}
    (j : V.α) (h : Subsingleton V.α)
    (hx : x.Shows X) (hy : y.Shows Y)
    (e : X (s.r j) = Y j) : s.MatchWire x y where
  base := s.matchBox_of_addr j h (by rw [hx.addr,hy.addr,e])
  root := (V.k j).injective (by rw [s.eq,hx.root,hy.root,e])
  ceil := Ctrl.ext (funext fun k => by rw [h.elim k j,ctrl_apply,hx.ceil,hy.ceil,e])
  floor := Ctrl.ext (funext fun k => by rw [h.elim k j,ctrl_apply,hx.floor,hy.floor,e])

end Step


theorem WireBox.Shows.step {x : W.WireBox} {X} (h : x.Shows X) (s : W.Step V) :
    (s.wireBox x).Shows (fun j => X (s.r j)) :=
  (s.match_wireBox _).shows h

theorem Covers.wireBox {X : TreeWireData} {i}
    (h : W.Covers X.support i) (hf : X.cell.Fits C.R.ref X.support)
    (hr : X.root ∈ X.support) :
    ∃ x : W.WireBox, x.Shows (fun _ => X) := by
  obtain ⟨j,hj⟩ := h.subset hr
  refine ⟨⟨W.pack i h.one X.cell,j,Ctrl.const _ X.ceil,Ctrl.const _ X.floor⟩,
    fun k => h.one.elim i k ▸ ?_,fun k => h.one.elim i k ▸ hj,
    fun _ => rfl,fun _ => rfl,fun k => h.one.elim i k ▸ h.subset⟩
  exact W.addr_pack _ _ _ (hf.mono h.subset)

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
