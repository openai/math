module

public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.Acyclic
import OAI.NumberTheory.Langlands.SpacePullback

/-! # Moving a pullback square by a groupoid action -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD.Action
open Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {f : Y ⟶ X}
  (P : G.Action f)

lemma targetSquare : IsPullback P.action (pb.fst ..) f G.tgt := by
  refine isPullback_of_app (by ext; exact P.app_act ..) ?_ ?_
  · rintro A ⟨⟨a,x⟩,hx⟩ ⟨⟨b,y⟩,hy⟩ eq (rfl : a = b)
    change P.act a x hx = P.act a y hy at eq
    refine Subtype.ext (Prod.ext rfl ?_)
    refine' P.inv_act.symm.trans ((P.act_congr rfl eq).trans P.inv_act) <;> simp
  · intro A y a eq
    exact ⟨⟨(a,P.act (G.inv.app a) y (by simp [eq])),by simp⟩, by
      change P.act .. = y
      rw [← P.act_comp _ _ _ (by simp) (by simp [eq])]
      simp, rfl⟩

variable {S T : Space k} {x : T ⟶ Y} {g : T ⟶ S} {t : S ⟶ X}
  (s : IsPullback x g f t) (a : S ⟶ G.arr) (ha : a ≫ G.src = t)

include s ha in
def swingLift : T ⟶ pb G.src f :=
  pb.lift (g ≫ a) x (by rw [Category.assoc, ha, s.w])

lemma pullSquare : IsPullback (swingLift s a ha) g (pb.fst ..) a := by
  refine .of_right ?_ rfl (pb.isPullback ..).flip
  rwa [ha]

def swing : T ⟶ Y := swingLift s a ha ≫ P.action

lemma swingSquare : IsPullback (P.swing s a ha) g f (a ≫ G.tgt) :=
  (pullSquare s a ha).paste_horiz P.targetSquare

variable [BM (Space k)] [Biv (Space k)]

lemma baseTarget (hf : BRep f) (hg : BAcyclic G.src) (α : Op f) :
    α.base P.targetSquare = α.base (pb.isPullback G.src f).flip := by
  obtain ⟨β,hβ⟩ := (hg.bijective hf (pb.isPullback ..).flip).2 (α.base P.targetSquare)
  rw [Op.baseₗ_apply] at hβ
  rw [← hβ]; congr 1
  let h : G.id ≫ G.src = 𝟙 _ := by ext; simp
  let e : G.id ≫ G.tgt = 𝟙 _ := by ext; simp
  let p := swingLift (.id_horiz f) G.id h
  have eq : p ≫ P.action = 𝟙 _ := by ext; exact P.act_id ..
  have eq' : p ≫ pb.snd .. = 𝟙 _ := rfl
  have z := congrArg (fun b => Op.base b (pullSquare (.id_horiz f) G.id h)) hβ
  rw [Op.base_base,Op.base_base] at z
  dsimp only [p] at eq eq'
  simp only [h,e,eq,eq',Op.base_id] at z
  exact z

lemma base_swing (hf : BRep f) (hg : BAcyclic G.src) (α : Op f) :
    α.base (P.swingSquare s a ha) = α.base s := by
  have z := congrArg (fun b => Op.base b (pullSquare s a ha)) (P.baseTarget hf hg α)
  rw [Op.base_base,Op.base_base] at z
  subst t
  exact z

end OAI.NumberTheory.Langlands.AG.GD.Action

