module

public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.Acyclic
public import OAI.NumberTheory.Langlands.AG.Cohomology
public import OAI.NumberTheory.Langlands.AG.Op.Bind

/-! # Shunting along acyclic arrows -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD.Action
open Space

variable {k : Type} [CommRing k] {T X Y : Space k}
  {G : GD X} {f : Y ⟶ X} (P : G.Action f)
  (y : T ⟶ Y) (a : T ⟶ G.arr) (e : a ≫ G.src = y ≫ f)

def shunt : T ⟶ Y :=
  pb.lift a y e ≫ P.action

lemma shunt_over : P.shunt y a e ≫ f = a ≫ G.tgt :=
  Space.hom_ext fun _ _ => P.app_act ..

lemma shunt_app {R} (t : T R) :
    (P.shunt y a e).app t =
      P.act (a.app t) (y.app t) (congrArg (·.app t) e) := rfl

variable [BM (Space k)] [Biv (Space k)]

lemma pull_action (h : BAcyclic G.src) (α : A Y) :
    A.pull P.action α = A.pull (pb.snd ..) α := by
  let g := pb.snd G.src f
  have bg : BAcyclic g := h.base (pb.isPullback ..)
  obtain ⟨β,(b : A.pull g β = _)⟩ :=
    (bg.bijective (.id _) (.id_vert g)).surjective (A.pull P.action α)
  rw [← b]
  let s : Y ⟶ pb G.src f := pb.lift (f ≫ G.id) (𝟙 _) (Space.hom_ext fun _ _ => G.src_id _)
  have es : s ≫ P.action = 𝟙 _ := Space.hom_ext fun _ _ => P.act_id ..
  apply_fun (A.pull s) at b
  rw [← A.pull_comp, ← A.pull_comp, es, show s ≫ g = 𝟙 _ from rfl,
    A.pull_id,A.pull_id] at b
  rw [b]

lemma pull_shunt (h : BAcyclic G.src) (α : A Y) :
    A.pull (P.shunt y a e) α = A.pull y α := by
  rw [shunt,A.pull_comp,P.pull_action h, ← A.pull_comp, pb.lift_snd]

end OAI.NumberTheory.Langlands.AG.GD.Action
