module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.CocycleBasic
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb

/-!
# Looking at neutral wires in an extension
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
open scoped Ac

variable {R S T : Arith} [R.NeutralTensor] (m : Map R S) (n : Map S T) {X Y : R.N}

/-- Neutral wire system as seen in the extension, which itself need
not have a tensor category of neutrals. -/
abbrev away : WireSys R.N :=
  (R.nGenT.seq m.gT).wireSys

@[expose] def awayDeg (p : m.away.pred X) : EReal := (m.bundle (R.ofN X)).d p

private theorem mul (X Y : R.N) :
    ((R.nGenT.seq m.gT).mul X Y).hom = (m.gT.mul (R.nGen X) (R.nGen Y)).hom := by
  change _ ≫ₐ m.g.map (aid (R.nGen (X ⊗ₒ Y))) = _
  rw [AF.map_aid, Mor.seq_aid]
  rfl

theorem away_cyl (Y : R.N) (p : m.away.pred X) :
    m.away.ten.cyl Y p = (m.gT.mul (R.nGen X) (R.nGen Y)).hom.push
      ((tRight (m.g (R.nGen Y))).sub p) :=
  (TFun.wireSys_cyl _ _ _).trans (by rw [mul]; rfl)

theorem away_lcyl (X : R.N) (p : m.away.pred Y) :
    m.away.ten.lcyl X p = (m.gT.mul (R.nGen X) (R.nGen Y)).hom.push
      ((tLeft (m.g (R.nGen X))).sub p) :=
  (TFun.wireSys_lcyl _ _ _).trans (by rw [mul]; rfl)

omit [R.NeutralTensor] in
private theorem cyl (Y : R.G) {X : R.G} (p : Sb X) :
    m.g.sub ((tRight Y).sub p) =
     (m.gT.mul X Y).hom.push ((tRight (m.g Y)).sub (m.g.sub p)) := by
  have h := m.gT.sub_tensor m.exactG.rightExact p (⊤ : Sb Y)
  rw [AF.sub_top, Sb.tensor_top, Sb.tensor_top] at h
  exact h

def leave : R.wires.Emb m.away where
  app := m.g.sub
  app_top := m.g.sub_top
  app_bot := m.g.sub_bot
  app_sup := m.exactG.sub_sup
  app_inf := m.exactG.sub_inf
  app_map f := m.exactG.sub_push (R.nGen.map f)
  app_pre f := m.exactG.sub_pull (R.nGen.map f)
  app_cyl Y {X} p := by
    rw [away_cyl, R.wires_cyl]
    exact m.cyl (R.nGen Y) p
  rk_app := m.rk_g_sub

def farther : m.away.Emb (m.seq n).away where
  app := n.g.sub
  app_top := n.g.sub_top
  app_bot := n.g.sub_bot
  app_sup := n.exactG.sub_sup
  app_inf := n.exactG.sub_inf
  app_map f := n.exactG.sub_push (m.g.map (R.nGen.map f))
  app_pre f := n.exactG.sub_pull (m.g.map (R.nGen.map f))
  app_cyl Y {X} p := by
    rw [away_cyl, away_cyl, n.exactG.sub_push, n.cyl, ← Mor.seq_push]
    rfl
  rk_app := n.rk_g_sub

theorem leave_app (p : R.wires.pred X) : m.leave p = m.g.sub p := by exact Eq.refl _

theorem farther_app (p : m.away.pred X) : m.farther n p = n.g.sub p := by exact Eq.refl _

theorem farther_leave (p : R.wires.pred X) :
    m.farther n (m.leave p) = (m.seq n).leave p :=
  (m.exactG.seq_sub n.g p).symm

theorem awayDeg_leave [Coherent R] [Coherent S] (h : m.Strong) (p : R.wires.pred X) :
    m.awayDeg (m.leave p) = R.wireDeg p :=
  h.d _ _

private theorem d_mk {Z : T.C} {W : T.G} {i j : IsoA (T.η Z) W} (h : i = j)
    (b : IsBundle Z) (p : Sb W) :
    (Bundle.mk Z W i b).d p = (Bundle.mk Z W j b).d p := by rw [h]

theorem awayDeg_seq (p : (m.seq n).away.pred X) :
    (m.seq n).awayDeg p = (n.bundle (m.bundle (R.ofN X))).d p :=
  d_mk (m.seq_bundle_iso n.toAddMap (R.ofN X)) (n.bundle (m.bundle (R.ofN X))).isBundle p

theorem awayDeg_farther [Coherent S] [Coherent T] (h : n.Strong) (p : m.away.pred X) :
    (m.seq n).awayDeg (m.farther n p) = m.awayDeg p :=
  (m.awayDeg_seq n _).trans (h.d _ _)

variable {G : Type} [MeasurableSpace G]

theorem farther_label (p : R.wires.Label X G) :
    (m.farther n).label (m.leave.label p) = (m.seq n).leave.label p :=
  Meter.ext fun D _ => m.farther_leave n (p.cell D)

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G]

/-- A clear splitting in the extension. -/
@[expose] def SplitAway (p : R.wires.Label (X ⊗ₒ X) G) : Prop :=
  ∃ u, m.away.Splits X (m.leave.label p) u ∧ ∀ D, m.awayDeg (u.cell D) = 0

variable [Coherent S] [Coherent T] [StandardBorelSpace G] {p : R.wires.Label (X ⊗ₒ X) G}

theorem splitAway_seq (h : n.Strong) (hp : m.SplitAway p) :
    (m.seq n).SplitAway p := by
  obtain ⟨u, h1, h2⟩ := hp
  refine ⟨(m.farther n).label u, ?_, fun D => (m.awayDeg_farther n h _).trans (h2 D)⟩
  rw [← farther_label]
  exact h1.emb _

theorem splitAway_of_range (h : n.Strong) {u : (m.seq n).away.Label X G}
    (hu : (m.seq n).away.Splits X ((m.seq n).leave.label p) u)
    (hd : ∀ D, (m.seq n).awayDeg (u.cell D) = 0)
    (hD : ∀ D, MeasurableSet D → u.cell D ∈ Set.range n.g.sub) :
    m.SplitAway p := by
  obtain ⟨v, rfl⟩ : ∃ v, (m.farther n).label v = u := by
    rw [← WireSys.Emb.hasLabel_range]
    apply WireSys.Sub.hasLabel_of_measurable
    intro D hD'
    obtain ⟨x, hx⟩ := hD D hD'
    exact ⟨x, (m.farther_app n x).trans hx⟩
  rw [← farther_label, WireSys.Emb.label_splits] at hu
  exact ⟨v, hu, fun D => (m.awayDeg_farther n h _).symm.trans (hd D)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
