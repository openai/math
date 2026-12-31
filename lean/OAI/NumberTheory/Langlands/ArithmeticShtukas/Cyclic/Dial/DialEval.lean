module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial.DialStrike
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedStandard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CreateAction
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.RetraceProof

/-!
# Evaluating the Hecke loop by hit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
open _root_.CategoryTheory AG Space

open LatticeModifications Diag

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {θ : Equiv.Perm E} (d : Dial p k n E θ)

open MarkCH

def launch : d.W ⟶ marked p k θ (d.U ++ d.A) :=
  (markedSub ..).lift (d.path ≫ d.opener.loop) (fun {C} x => by
    let z := d.opener.loop.app (d.path.app x)
    have s : z.src = latSpace.std p n E C :=
      (congrArg (·.app (d.path.app x)) d.opener.lobe.path_src).trans (d.src_app x)
    have t : z.tgt = latSpace.std p n E C :=
      (congrArg (·.app (d.path.app x)) d.opener.lobe.path_tgt).trans (d.src_app x)
    change IsMarked θ z
    exact ⟨by rw [s,t,latSpace.F_std], by rw [t]⟩)

def arrive : d.axle ⟶ marked p k θ ([] : List (Step n E)) :=
  (markedSub ..).lift (incl d.spin ≫ d.endpt ≫ chain.nil ..) (fun y => by
    let x := (incl d.spin).app y
    constructor
    · exact congrArg d.endpt.app (congrArg (·.app y) (stable d.spin)).symm
    · have h := (chain.near (d.path.app x)).commens.symm
      rw [d.src_app] at h; exact h)

def pass : d.W ⟶ marked p k θ (d.B ++ d.U) :=
  d.launch ≫ marked.rotate ..

lemma pass_eq :
    d.pass ≫ marked.forget .. = graph d.spin ≫ d.sectors := by
  refine chain.append_ext ?_ ?_
  · rw [Category.assoc (graph _), d.sectors_left]
    suffices (d.pass ≫ marked.forget ..) ≫ chain.left p k d.B d.U = d.spin ≫ d.lead from this
    rw [d.lead_spin, ← d.opener.loop_right]
    exact Space.hom_ext (fun _ x => marked.rotate_left (d.launch.app x))
  · rw [Category.assoc (graph _), d.sectors_right]
    exact (show _ = d.path ≫ d.opener.loop ≫ chain.left .. from
        Space.hom_ext (fun _ x => marked.rotate_right (d.launch.app x))).trans
      (by rw [d.opener.loop_left, Category.comp_id]; rfl)

lemma returnPB :
    IsPullback (incl d.spin ≫ d.lead) (incl d.spin)
      d.closer.loop (d.pass ≫ marked.forget ..) := by
  rw [pass_eq]
  exact (fixedPB d.spin).paste_horiz d.diagPB

variable [Finite E] [ChowBM k] [Biv (Space k)] [Good (pt k)]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E] [PairProper p k n E]
  [ProperCancel (Space k)] [MarkActionLaws p k n E]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : J p k n θ →* Module.End ℂ V) (m : V)

omit [Finite E] [Good (pt k)] [MarkActionLaws p k n E] in
lemma incl_proper : BProper (incl d.spin) :=
  (retrace_proper p k d.closer).path.base d.returnPB

omit [Finite E] [Good (pt k)] [MarkActionLaws p k n E] in
lemma axle_proper : BProper (toPt d.axle) :=
  d.incl_proper.comp d.properW

lemma launch_act :
    act ρ d.opener.make (std ρ m) =
      MarkCH.of ρ d.properW d.launch (d.omegaDial.eval (ptClass k)) m := by
  rw [omegaDial, Op.base_eval]
  exact act_create_of ρ d.opener.lobe (retrace_proper p k _) _
    (.id _) (marked.std ..) d.pathPB d.launch rfl _ _

theorem loop_eval :
    act ρ d.closer.take (MarkCH.rotate ρ d.U d.A (act ρ d.opener.make (std ρ m))) =
      MarkCH.of ρ d.axle_proper d.arrive (d.hit.eval (ptClass k)) m := by
  have := good_pt d.properW
  have hp := retrace_proper p k d.closer
  have ev : d.hit.eval (ptClass k) =
      d.closer.cut.act d.returnPB (d.omegaDial.eval (ptClass k)) := by
    have h : d.hit = d.omegaDial.thenAs (d.closer.cut.base d.returnPB) rfl := by
      rw [hit_eq, Op.base_congr _ (t := d.returnPB) rfl d.pass_eq.symm]
    rw [h, ← Op.base_eval]
    exact Op.thenAs_eval d.omegaDial _ _ d.incl_proper.rep _
  rw [launch_act, MarkCH.rotate_of, d.closer.take_eq hp, ev]
  exact act_post ρ hp.path d.closer.cut d.closer.lobe.pairOut rfl
    d.properW d.pass d.returnPB rfl _ _

omit [Good (pt k)] [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [PairProper p k n E] [ProperCancel (Space k)] [MarkActionLaws p k n E] in
lemma point_arrive (y : pt k ⟶ d.axle) (j : J p k n θ)
    (h : y ≫ incl d.spin ≫ d.endpt ≫ latSpace.translate j = latSpace.stdHom ..) :
    MarkCH.point ρ (y ≫ d.arrive) m = std ρ (ρ j m) := by
  have w : (y ≫ d.arrive) ≫ marked.translate j [] = marked.std .. := by
    rw [← cancel_mono (marked.forget ..), ← cancel_mono (chain.src ..)]
    exact h
  unfold std MarkCH.point
  rw [← w]
  exact (MarkCH.translate ρ _ _ j _ m).symm

theorem hit_loop [BMLaws (Space k)] {ι : Type} [Fintype ι]
    (y : ι → (pt k ⟶ d.axle)) (j : ι → J p k n θ)
    (hy : d.hit = ∑ i, (Op.unit _).post (y i) rfl)
    (hj : ∀ i, y i ≫ incl d.spin ≫ d.endpt ≫ latSpace.translate (j i) = latSpace.stdHom ..) :
    act ρ d.closer.take (MarkCH.rotate ρ d.U d.A (act ρ d.opener.make (std ρ m))) =
      std ρ (∑ i, ρ (j i) m) := by
  have ev : d.hit.eval (ptClass k) = ∑ i, BM.push (y i) (ptClass k) := by
    change (Op.actₗ (.id_horiz _)).flip (ptClass k) d.hit = _
    rw [hy, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (Op.post_eval _ (d.axle_point_proper _) d.axle_proper.rep _).trans
      (congrArg _ (Op.unit_eval ..))
  rw [loop_eval, ev, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [MarkCH.push _ (d.axle_point_proper _) _ (.id _)]
  exact d.point_arrive _ _ _ _ (hj i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
