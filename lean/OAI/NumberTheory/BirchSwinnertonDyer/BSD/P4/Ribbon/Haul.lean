module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Control
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Fade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Carve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.SpectatorRemoval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BranchPose.Formula

/-!
# Sharp branch removal
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Ribbon
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P5 Wide

private lemma promo_remove_pose {C : Context} {W : WX C} [Nonempty W.α]
    {X Y : W.α → Ribbon} {z : W.α → Zone} {b : W.α → Branch} {s : W.α → Set ℝ}
    {p q : W.Pose} {hx : p.Lays X} {hy : q.Lays Y} (h : W.BranchPose hx hy b)
    (e : ∀ i, W.support i = C.model.spread (s i))
    (hz : Zone.Small W.b.u z)
    (r : ∀ i, (b i).Run C (X i) (Y i))
    (away : ∀ i, (z i).v ≠ (b i).place) :
    Promo C W.b s (fun i => (Clear.remove (r i) (away i)).run (z i)) := by
  let v : W.Plc := ⟨_,hz.size⟩
  have pay (k : W.Depth) : k ≤ k - v.get h.cost := by
    refine (h.depthPay ..).mpr fun i => ?_
    rw [(b i).fee_of_ne _ _ (show v i ≠ _ from away i)]
    simp
  obtain ⟨_,a⟩ := h.exists_onB v (pay ⟨_,hz.k⟩) (pay ⟨_,hz.l⟩)
  exact Promo.vp e (hx.strictB ..) (hy.strictB ..) a.lifts.hom

variable {I : Type} {C : Context} {u : I → ℝ}
variable {X Y : I → Ribbon} {z : I → Zone} {b : I → Branch} {s : I → Set ℝ}

private lemma Pocket.promo_remove {m : Budget I}
    (hx : Pocket C m s X) (hy : Pocket C m s Y)
    (hz : Zone.Small m.u z)
    (hb : Branch.Ctrl m.u b X)
    (r : ∀ i, (b i).Run C (X i) (Y i))
    (away : ∀ i, (z i).v ≠ (b i).place) :
    Promo C m s (fun i => (Clear.remove (r i) (away i)).run (z i)) := by
  refine Promo.locally (hx.locally₂ hy ?_)
  intro V u W _ _ e p q xr yt
  obtain ⟨f,h⟩ := xr.position yt (fun j => (r (u j)).toFits) (hb.comp u)
  refine Promo.locally ⟨_, inferInstance, f, ?_⟩
  intro J _ t d ht
  obtain ⟨a⟩ := h (W.pullStep t _ .rfl) d ht
  exact promo_remove_pose a (fun j => e (t j)) (hz.comp (u ∘ t))
    (fun j => r (u (t j))) (fun j => away (u (t j)))

private lemma Skinny.cheap_remove_aux
    (hx : Skinny C u X) (sx : Sparse X) (hy : Skinny C u Y) (sy : Sparse Y)
    (hz : Zone.Small u z)
    (hb : Branch.Ctrl u b X)
    (r : ∀ i, (b i).Run C (X i) (Y i))
    (away : ∀ i, (z i).v ≠ (b i).place) :
    Cheap u (fun i => (Clear.remove (r i) (away i)).run (z i)) := by
  obtain ⟨s,D,x,y⟩ := hx.carve_pair sx hy sy
    ((BoundedCard.ofSingle (fun i => (b i).leaf)).mono fun i j h => not_ne_iff.mp fun n =>
      h ((r i).base_away j n))
  have leaf i := x.face i (r i).toCover.leaf_X.1
  have t i : (b i).Run C (trunk C X s i) (trunk C Y s i) :=
    ⟨(r i).toFits.crop C (leaf i), x.trunk_skinny.valid i, y.trunk_skinny.valid i⟩
  have c : Branch.Ctrl u b (trunk C X s) := hb.of_width fun i =>
    congrArg _ (base_crop_mem _ _ (leaf i)).symm
  have promo := x.pocket.promo_remove y.pocket
    (hz.mono (Budget.quick_speed _)) (c.mono (Budget.quick_speed _)) t away
  refine (x.promo y hz.size hz.k hz.l promo).affordable.congr fun i => ?_
  exact (((t i).toFits.moves (x.more i) (y.more i)).band _).app _ _

lemma Skinny.cheap_remove (hx : Skinny C u X) (hy : Skinny C u Y)
    (hz : Zone.Small u z) (hb : Branch.Ctrl u b X)
    (r : ∀ i, (b i).Run C (X i) (Y i))
    (away : ∀ i, (z i).v ≠ (b i).place) :
    Cheap u (fun i => (Clear.remove (r i) (away i)).run (z i)) := by
  let v i := (z i).v
  let s i : Set ℝ := {(b i).leaf} ∪ {(b i).hook}
  have hl i : (b i).leaf ∈ s i := .inl rfl
  have hk i : (b i).hook ∈ s i := .inr rfl
  have bs : BoundedCard s := (BoundedCard.ofSingle _).union (BoundedCard.ofSingle _)
  have sp (Y : I → Ribbon) : Sparse (fun i => (Y i).ghost (v i) (s i)) :=
    bs.mono fun _ _ e => ((leaf_keep _ _).mp (mem_leaves _ |>.mp e)).2
  have c : Branch.Ctrl u b (fun i => (X i).ghost (v i) (s i)) :=
    hb.of_width fun i => congrArg _ (ghost_base_in _ _ (hl i)).symm
  have t i := (r i).ghost (v i) (hl i) (fun _ => hk i)
  have same i := (r i).ghost_same (v i) (hl i) (fun _ => hk i)
  exact ((hx.ghost v s).cheap_remove_aux (sp X) (hy.ghost v s) (sp Y) hz c t away).shift_band
    (fun i => (hx.valid i).ghost_coincide _ _) (fun i => (hy.valid i).ghost_coincide _ _)
    (fun i => by
      rw [((hx.valid i).ghost_coincide _ _).eq, ((hy.valid i).ghost_coincide _ _).eq]
      exact (same i).app_comm ..)

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
