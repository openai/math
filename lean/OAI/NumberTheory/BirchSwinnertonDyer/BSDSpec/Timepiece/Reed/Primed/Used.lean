module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Primed.Cell.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Vocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Recovery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.JumpOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.TowerRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

/-! The scalar action read from the tests is the one used on the p-window towers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Primed
open _root_.CategoryTheory CategoryTheory Limits BSD Common.Hodge SharedCat P2 P3 Marker
open scoped RankMetric

variable {p : Nat.Primes} {R : Realization} [R.World]

namespace Cell

variable (B : Cell R p)

def plays (i : Idx) : WindowActions p (End (B.V i)) :=
  (R.servesHub p (B.view i)).choose

lemma served (i) : (B.view i).Served (R.hub p) (B.plays i) :=
  (R.servesHub p (B.view i)).choose_spec

/-- Exact identification with the scalar action recovered from intersection data. -/
lemma plays_solution (s : Solution (timbre p) B.stack.keys) (i) :
    ⇑(B.plays i).time = (s.a i).time ∧ (B.plays i).t = (s.a i).scalar := by
  obtain ⟨a, ht, hs, ha⟩ := (B.served i).actor
  have h : Vocal B.stack.keys i a := by
    intro μ b
    exact ⟨_, _, ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, ha.sharp ⟨μ, b⟩⟩
  rw [← s.unique i _ (h.reads ha.vanishes), ← ht, ← hs]
  exact ⟨rfl,rfl⟩

private lemma send {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    [TopologicalSpace (End X)] [TopologicalSpace (End Y)]
    {A : WindowActions p (End X)} {A' : WindowActions p (End Y)}
    {H : WindowHub p} (h : H.Rep A) (h' : H.Rep A') (f : X ⟶ Y)
    (hc : IsClosed {e : End X × End Y | e.1.coeHom ≫ f = f ≫ e.2.coeHom})
    (hm : ∀ u a I, A.marker.repl u a I ≫ f = f ≫ A'.marker.repl u a I) :
    A.Rel A' (fun e d => e ≫ f = f ≫ d) := by
  let P : Subring (End X × End Y) := {
    carrier := {e | e.1.coeHom ≫ f = f ≫ e.2.coeHom}
    zero_mem' := by simp
    one_mem' := by change 𝟙 _ ≫ f = f ≫ 𝟙 _; simp
    add_mem' := by simp; intros; simp_all
    neg_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      change (b.1.coeHom ≫ a.1.coeHom) ≫ f = f ≫ b.2.coeHom ≫ a.2.coeHom
      rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc]
  }
  exact h.rel h' P hc hm

private lemma rel {B' : Cell R p} {i i'} (f : B.V i ⟶ B'.V i')
    (hm : ∀ u a J, (B.marker i).repl u a J ≫ f = f ≫ (B'.marker i').repl u a J) :
    (B.plays i).Rel (B'.plays i') (wire f) := by
  refine send (B.served i).rep (B'.served i').rep f ?_ ?_
  · exact isClosed_eq
      (RankMetric.continuous_comp.comp (continuous_fst.prodMk continuous_const))
      (RankMetric.continuous_comp.comp (continuous_const.prodMk continuous_snd))
  · rw [(B.served i).marker, (B'.served i').marker]
    exact hm

lemma plays_change (m n D) (f : CoeffMod.cyc (p.val ^ m) ⟶ CoeffMod.cyc (p.val ^ n)) :
    (B.plays ⟨m,trivial,D⟩).Rel (B.plays ⟨n,trivial,D⟩) (wire (B.changeCoeff f D)) :=
  B.rel _ (fun u a J => (R.bitChange _ f).naturality
    (R.smallPane B.x _ ((R.pMarker p B.x).repl u a J)).coeHom.raw)

abbrev shifted (h : ℝ) (U : TopologicalSpace.Clopens (PhasePlace p)) (e : U ≠ ⊥) : Cell R p :=
  ⟨B.x,h,U,e⟩

lemma plays_move (h U e m D D') :
    let B' := B.shifted h U e
    let i : Idx := ⟨m,trivial,D⟩
    let i' : Idx := ⟨m,trivial,D'⟩
    let S := B.screenPane i
    let S' := B'.screenPane i'
    S.CanMove 0 S' →
      (B.plays i).Rel (B'.plays i') (wire ((B.screen m).test.map (S.move S' (R.sWire B.x)))) := by
  intro B' i i' S S' g
  have b := R.binary_sWire B.x
  have hm (x : R.pSmall p B.x) :
      (R.smallPane B.x S x).coeHom ≫ S.move S' _ =
        S.move S' _ ≫ (R.smallPane B.x S' x).coeHom := by
    obtain ⟨d,hd,f,rfl⟩ := Realization.exists_ofSat x
    rw [R.smallPane_ofSat, R.smallPane_ofSat,
      f.onPane_move b (hd.canMove S) g, f.move_onPane b b g (hd.canMove S')]
  refine B.rel _ fun u a J => ?_
  simpa only [Functor.map_comp] using! congrArg (B.screen m).test.map
    (hm ((R.pMarker p B.x).repl u a J))

end Cell

variable {I : Type} [Finite I] [LinearOrder I]

/-- Inspecting a spot twist at a cell position. In particular includes
whole uniform windows, taking B.U = ⊤; t can always be taken to be the
pane's critical pole. -/
structure Position (B : Cell R p) (I : Type) where
  n : ℕ
  d : NNReal
  A : AxBlock ℝ I
  j : I
  axis : A.k j = B.x
  t : Pole
  top (w : PhasePlace p) (hw : w ∈ B.U) : t (.inl w.val) = B.h

namespace Position

open QSlot Realization TowerEnd
variable {B : Cell R p} (P : Position B I)

abbrev m := p.val ^ P.n
abbrev mat := (R.framem P.m).mat P.A
abbrev spot : TMap Pole (Twist I Pole Seam) := Twist.spotMap R.ref P.j

abbrev cut : Cut (Twist I Pole Seam) := wsector B.U P.j P.d
abbrev index : Idx := ⟨P.n,trivial,P.d⟩

omit [R.World] [Finite I] [LinearOrder I] in
lemma filed : (B.screenPane P.index).Filed P.spot P.t P.cut where
  aligned w hw := by
    rw [Cell.screenPane, Jets.Screen.sheet, Jets.Sector.pane, Pane.sector_region] at hw
    rw [show P.t w.lab = B.h from P.top w hw]
    change B.h = ((date p (-B.h) P.d).trim B.U).hi w.lab
    simp [date]
  eq := by
    apply Subtype.ext
    rw [spot, TMap.coe_cut, Twist.spotMap_lin, Pane.coe_cut]
    rw [show (B.screenPane P.index).depth = Pole.wsector B.U P.d from trim_date ..]
    rfl

omit [LinearOrder I] in
lemma live : Live P.mat [window p P.j 1] [P.cut] :=
  window_live_iff.mpr ⟨P.d,(killed P.mat List.mem_cons_self).mono (wsector_le_window ..)⟩

lemma reg : Regular P.mat [P.cut] :=
  ((R.framem P.m).frame P.A).regular_single ((R.framem P.m).isSheaf P.A) _

abbrev eval := R.apply P.m (R.paletteMod P.m P.A.s)

-- Same η as used by OrdinaryImpl.seed.
abbrev alignment :
    R.paneProbe B.x P.m ≅ Obj.toReps (R.wireOver P.m P.A P.j P.axis) ⋙ P.eval :=
  Functor.isoWhiskerLeft (R.wireOver P.m P.A P.j P.axis) (R.applyReps _ _).symm

/-- Probe of the window slot, identified with pane bits via the canonical flash. -/
abbrev chart :
    (R.testIn 2).obj (B.V P.index) ≅
      P.eval.obj ((BSD.P2.Γ (QSlot P.mat [P.cut])).obj (P.spot P.t)) :=
  P.alignment.app ((B.screenPane P.index).obj (R.sWire B.x)) ≪≫
    P.eval.mapIso ((R.wireTxn P.m P.A P.j P.axis).flashIso P.filed)

abbrev broadcast :=
  (R.windowActs p P.n P.A P.j).map (probe P.eval _ P.live (P.spot P.t))

abbrev localPlays :=
  (B.plays P.index).map ((R.testIn 2).mapEndRingHom _)

open scoped ERankMetric

/-- Every action (in particular every measurable time and every Witt scalar)
of the broadcast, probed here, is exactly the action played on this cell. -/
theorem played :
    P.broadcast.Rel P.localPlays (fun e f => e ≫ P.chart.inv = P.chart.inv ≫ f) := by
  have h := R.broadcast p P.n P.A P.j P.axis
  have k := B.served P.index
  let := TowerEnd.rank P.eval P.mat [window p P.j 1]
  refine Cell.send (h.rep.map _ (h.setting.continuous_probe P.reg P.live _))
    (k.rep.map _ (R.continuous_testIn ..)) _ ?_ ?_
  · exact isClosed_eq
      (ERankMetric.continuous_comp.comp (continuous_fst.prodMk continuous_const))
      (ERankMetric.continuous_comp.comp (continuous_const.prodMk continuous_snd))
  · intro u a I
    rw [WindowActions.map_repl, WindowActions.map_repl, h.marker, k.marker]
    refine WindowPort.pass P.alignment _ _ _ _ ?_
    exact (R.windowPort p P.m P.A P.j P.axis).flash_small _
      (fun _ _ => R.fan_wire _ _ P.axis) P.live P.filed _

end Position
end Primed
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
