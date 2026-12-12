module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.PuncturedFamilies
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Lifting vertical motions to marked points
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems

namespace SquareLift

variable {T H : Hall} {A : Type} {f : Pass T H}
  (D : SquareLift f.toHom.pt A) (b : H.Mark)

private lemma seat_mark : ∃ v, f.lift v = b ∧ T.loc v = D.sit (H.loc b) := by
  obtain ⟨w,e⟩ := T.surjective (D.sit (H.loc b))
  have eq : H.loc (f.lift w) = H.loc b := by rw [f.loc_lift,e,psit]
  obtain ⟨g,gw,l⟩ := (T.covering.existsUnique_continuousMap_lifts
    (D.sit.comp H.loc) (f.lift w) w (e.trans (congrArg D.sit eq.symm))).exists
  have lift (x) : T.loc (g x) = D.sit (H.loc x) := congrFun l x
  refine ⟨g b, congrFun (H.covering.eq_of_comp_eq (f.lift.continuous.comp g.continuous)
    continuous_id ?_ (f.lift w) (congrArg f.lift gw)) b, lift b⟩
  funext x
  change H.loc (f.lift (g x)) = H.loc x
  rw [f.loc_lift,lift,psit]

variable [Finite A]

include D
private lemma connected : IsPathConnected {x | f.lift x = b} := by
  obtain ⟨v,hv,_⟩ := D.seat_mark b
  refine ⟨v,hv,?_⟩
  intro w hw
  change f.lift w = b at hw
  let q := PathConnectedSpace.somePath v w
  let p := q.map T.loc.continuous
  let s := (Path.refl b).cast hv hw
  have h := (SimplyConnectedSpace.paths_homotopic (q.map f.lift.continuous) s).map H.loc
  let r := (s.map H.loc.continuous).cast (f.loc_lift v).symm (f.loc_lift w).symm
  have hh : (p.map f.toHom.pt.continuous).Homotopic r := by
    have eq : p.map f.toHom.pt.continuous =
        ((q.map f.lift.continuous).map H.loc.continuous).cast
          (f.loc_lift v).symm (f.loc_lift w).symm := by
      ext1; funext t
      exact (f.loc_lift _).symm
    rw [eq]
    exact h
  obtain ⟨u,l,m⟩ := D.correct p r hh
  let g := T.covering.liftPath u v u.source
  have gz : g 0 = v := T.covering.liftPath_zero ..
  have gt (t) : T.loc (g t) = u t := congrFun (T.covering.liftPath_lifts ..) t
  have hom : q.toContinuousMap.HomotopicRel g {0,1} := by
    rw [T.covering.homotopicRel_iff_comp ⟨0, .inl rfl, q.source.trans gz.symm⟩]
    change p.toContinuousMap.HomotopicRel (T.loc.comp g) _
    rw [show T.loc.comp g = u.toContinuousMap from ContinuousMap.ext gt]
    exact l
  obtain ⟨F⟩ := hom
  have go : g 1 = w :=
    (F.map_one_left 1).symm.trans ((F.prop 1 1 (.inr rfl)).trans q.target)
  refine ⟨⟨g,gz,go⟩, fun t => ?_⟩
  change f.lift (g t) = b
  exact congrFun (H.covering.eq_of_comp_eq (f.lift.continuous.comp g.continuous) continuous_const
    (funext fun a => (f.loc_lift _).trans ((congrArg _ (gt a)).trans (m a))) 0
    ((congrArg f.lift gz).trans hv)) t

private lemma kill {v} (hv : f.lift v = b) (ev : T.loc v = D.sit (H.loc b))
    (q : Path v v) (fixed : ∀ t, f.lift (q t) = b) :
    ∃ F : q.Homotopy (.refl _), ∀ u, f.lift (F u) = b := by
  obtain ⟨G,k⟩ := D.confine ev (q.map T.loc.continuous)
    (fun t => (f.loc_lift _).symm.trans (congrArg H.loc (fixed t)))
    ((SimplyConnectedSpace.paths_homotopic q (.refl _)).map T.loc)
  let F : q.Homotopy (.refl _) :=
    T.covering.liftHomotopyRel G ⟨0,.inl rfl,q.source⟩ rfl rfl
  have eq : T.loc ∘ F = ⇑G :=
    T.covering.liftHomotopy_lifts G.toContinuousMap q.toContinuousMap G.map_zero_left
  refine ⟨F, fun u => congrFun (H.covering.eq_of_comp_eq
    (f.lift.continuous.comp F.toContinuousMap.continuous)
    continuous_const ?_ (0,0) ((congrArg f.lift (F.source 0)).trans hv)) u⟩
  funext a
  exact (f.loc_lift _).trans ((congrArg _ (congrFun eq a)).trans (k a))
theorem galleries : SimplyConnectedFibers f := by
  intro b
  let S := {x | f.lift x = b}
  let : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp (D.connected b)
  obtain ⟨v,hv,ev⟩ := D.seat_mark b
  let w : S := ⟨v,hv⟩
  have null (g : FundamentalGroup S w) : g = 1 := by
    change Path.Homotopic.Quotient w w at g
    induction g using Path.Homotopic.Quotient.ind with
    | _ p =>
      obtain ⟨F,k⟩ := D.kill b hv ev (p.map continuous_subtype_val) (fun t => (p t).property)
      exact (Path.Homotopic.Quotient.eq ..).mpr ⟨{
        toFun := fun u => ⟨F u,k u⟩
        continuous_toFun := F.toContinuousMap.continuous.subtype_mk _
        map_zero_left := fun t => Subtype.ext (F.map_zero_left t)
        map_one_left := fun t => Subtype.ext (F.map_one_left t)
        prop' := fun s t ht => Subtype.ext (F.prop s t ht)
      }⟩
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstanceAs (PathConnectedSpace S),
    fun x p => (Path.Homotopic.Quotient.eq ..).mp ?_⟩
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (X := S) x w)).injective ((null _).trans (null _).symm)
