module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Image
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafStep

/-!
Stalk transport along steps between probes, also for adic sheaves.
Compatibility of transport with the image fiber map.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG.Space

variable {S : Site} {X Y U V W : Spc}

namespace Psh

lemma probe_step (A : Psh X) {p q : S.Pt X} (a : p.Step q) (x) :
    A.probe q ((A.sh S).step a x) = A.res a.σ a.w (A.probe p x) := by
  induction a using Site.Pt.Step.induction with
  | _ m =>
    induction p, x using A.eval_induction with
    | _ v hv p y =>
      refine (congrArg (A.probe ((m.map p.x).map v))
        ((A.sh S).step_section (Site.Pt.Step.into p m) (A.eval_mem hv y))).trans ?_
      erw [A.probe_eval hv (m.map p.x) y, A.probe_eval]
      exact (A.r_r _ _ _ _).symm

end Psh

namespace Sh

variable (A : Sh S X) (f : X ⟶ Y)

lemma fiber_step {p q : S.Pt Y} (a : p.Step q) (i x) :
    A.fiber f q i ((A.image f i).step a x) =
      (A.preImage f i).res a.σ a.w (A.fiber f p i x) :=
  (A.preImage f i).probe_step ..

lemma preRes_res {u : U ⟶ Y} {v : V ⟶ Y} (a : V ⟶ U) (s : a ≫ u = v)
    (p : W ⟶ X) (q : W ⟶ V) (e : p ≫ f = q ≫ v) (i x) :
    A.preRes f v p q e i ((A.preImage f i).res a s x) =
      A.preRes f u p (q ≫ a) (by rw [Category.assoc, s, e]) i x := by
  subst v
  exact (A.pull (pb.fst f u)).pullH_pullH (Coeff.pushMap f u a) (pb.lift p q e) i x


lemma fiberTo_step {q q' : S.Pt Y} (a : q.Step q')
    (p : U ⟶ X) (g : U ⟶ S.space q.probe) (e : p ≫ f = g ≫ q.x)
    (p' : V ⟶ X) (g' : V ⟶ S.space q'.probe) (e' : p' ≫ f = g' ≫ q'.x)
    (t : V ⟶ U) (hp : t ≫ p = p') (hg : t ≫ g = g' ≫ a.σ) (i x) :
    A.fiberTo f q' p' g' e' i ((A.image f i).step a x) =
      (A.move hp).H i ((A.pull p).pullH t i (A.fiberTo f q p g e i x)) := by
  subst p'
  simp only [fiberTo, AddMonoidHom.coe_comp, Function.comp_apply]
  erw [fiber_step, preRes_res]
  have ec : (t ≫ p) ≫ f = (t ≫ g) ≫ q.x := by rw [Category.assoc, e, Category.assoc]
  refine Eq.trans (b := A.preRes f _ _ _ ec i (A.fiber f q i x)) ?_ ?_
  · congr 2
    exact hg.symm
  · rw [show A.move rfl = (A.pull (t ≫ p)).id from rfl, id_H]
    exact ((A.pull (pb.fst f q.x)).pullH_pullH (pb.lift p g e) t i _).symm

end Sh

namespace Adic

variable {ℓ : ℕ} (A : Adic ℓ S X) {B C : Adic ℓ S X}

def move {u v : Y ⟶ X} (e : u = v) : (A.pull u).Hom (A.pull v) where
  app n := (A.obj n).move e
  comm _ := by cases e; rfl

lemma move_const (T : Tower ℓ) {u v : Y ⟶ X} (e : u = v) :
    (const S X T).move e = (const S Y T).id := by
  cases e
  rfl

variable {p q r : S.Pt X}

/-- Stalk transport along a step. -/
def pass (a : p.Step q) : (A.pt p).Hom (A.pt q) where
  app n := (A.obj n).step a
  comm n x := ((A.step n).step a x).symm

lemma pass_refl (p : S.Pt X) : A.pass (.refl p) = (A.pt p).id :=
  Tower.Hom.ext (funext fun _ => Sh.step_refl ..)

lemma pass_trans (a : p.Step q) (b : q.Step r) :
    A.pass (a.trans b) = (A.pass b).comp (A.pass a) :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext ((A.obj n).step_trans a b))

lemma pass_map (u : Y ⟶ X) {p q : S.Pt Y} (a : p.Step q) :
    A.pass (a.map u) = (A.pull u).pass a :=
  Tower.Hom.ext (funext fun _ => Sh.step_map ..)

lemma pass_move {u v : Y ⟶ X} (e : u = v) (p : S.Pt Y) :
    A.pass (.eq (congrArg p.map e)) = (A.move e).pt p := by
  cases e
  exact A.pass_refl _

lemma Hom.pass {A : Adic ℓ S X} (h : A.Hom B) (a : p.Step q) :
    (B.pass a).comp (h.pt p) = (h.pt q).comp (A.pass a) :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext ((h.app n).step a))

lemma Pair.pass {A : Adic ℓ S X} (h : A.Pair B C) (a : p.Step q) :
    (h.pt p).Comm (h.pt q) (A.pass a) (B.pass a) (C.pass a) :=
  fun n => (h.app n).step a

lemma fiberTo_pass (f : X ⟶ Y) {q q' : S.Pt Y} (a : q.Step q')
    (p : U ⟶ X) (g : U ⟶ S.space q.probe) (e : p ≫ f = g ≫ q.x)
    (p' : V ⟶ X) (g' : V ⟶ S.space q'.probe) (e' : p' ≫ f = g' ≫ q'.x)
    (t : V ⟶ U) (hp : t ≫ p = p') (hg : t ≫ g = g' ≫ a.σ) (i) :
    (A.fiberTo f q' p' g' e' i).comp ((A.image f i).pass a) =
      ((A.move hp).H i).comp (((A.pull p).pullH t i).comp (A.fiberTo f q p g e i)) :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext
    ((A.obj n).fiberTo_step f a p g e p' g' e' t hp hg i))
lemma pass_gamma (a : p.Step q) : (A.pass a).comp (A.gammaPt p) = A.gammaPt q :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext fun x => (A.obj n).step_global a x.property)

lemma pass_const (T : Tower ℓ) (a : p.Step q) : (const S X T).pass a = T.id :=
  congrArg (fun h => Tower.Hom.comp h (gammaConst S X T)) ((const S X T).pass_gamma a)

lemma fiberTo_fst (f : X ⟶ Y) (q : S.Pt Y) (i : ℕ) :
    A.fiberTo f q _ _ (pb.condition f q.x) i = A.fiber f q i :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext fun x =>
    (A.obj n).preRes_fst f q.x i ((A.obj n).fiber f q i x))

end Adic
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
