module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Axes
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.PicBridge

/-!
# Cube lemma

Given Q on A × B trivial on axes, show it is additive in A.
The parameter B need only be geometrically connected.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

lemma Bi.realize {S : Scheme.{0}} {A B : AGp S}
    (F : ∀ {X : Scheme} {s : X ⟶ S}, Sec A s → Sec B s → X.Pic)
    (h : ∀ {X Y : Scheme} {s : X ⟶ S} (x : Sec A s) (y : Sec B s) (g : Y ⟶ X)
      {t : Y ⟶ S} (w : g ≫ s = t),
      g.picMap (F x y) = F (Sec.pull g w x) (Sec.pull g w y)) :
    ∃ Q : Bi A B, ∀ {X : Scheme} {s : X ⟶ S} (x : Sec A s) (y : Sec B s),
      Q.eval x y = F x y := by
  refine ⟨F (Sec.map (fst A B) (Sec.identity _)) (Sec.map (snd A B) (Sec.identity _)), ?_⟩
  intro X s x y
  rw [eval, h _ _ _ (x.tup y).over, Sec.pull_map, Sec.pull_map,
    Sec.pull_identity, Sec.map_fst_tup, Sec.map_snd_tup]

namespace Bi.Rep

variable {k : Type} [Field k] {A B D : AGp (Sp k)} {P : Bi A D} (r : P.Rep)
variable [GeometricallyConnected B.alg.π]

include r

open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore CategoryTheory.Limits

private lemma classify (Q : Bi A B)
    (l : ∀ {X : Scheme} {s : X ⟶ Sp k} (y : Sec B s), Q.eval 0 y = 0)
    (z : Q.eval (Sec.identity A) 0 = 0) :
    ∃ f : Sec D B.alg.π, ∀ {X : Scheme} {s : X ⟶ Sp k} (x : Sec A s) (y : Sec B s),
      Q.eval x y = P.eval x (f.plug y) := by
  obtain ⟨f,h⟩ := (r.mem_range_evaluate (T := OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore.over B.alg) Q).mpr ⟨Q.neutral z,Q.based_iff.mpr l⟩
  refine ⟨f,?_⟩
  intro X s x y
  rw [eval, Sec.hom_tup]
  exact Eq.trans (congrArg (pullback.lift x.hom y.hom (x.over.trans y.over.symm)).picMap h.symm)
    (P.picMap_ev f x y.hom y.over)

omit r [GeometricallyConnected B.alg.π] in
private lemma pull_plug {X Y : Scheme} {s : X ⟶ Sp k} {t : Y ⟶ Sp k}
    (f : Sec D B.alg.π) (y : Sec B s) (g : Y ⟶ X) (w : g ≫ s = t) :
    Sec.pull g w (f.plug y) = f.plug (Sec.pull g w y) :=
  Sec.ext (Category.assoc ..).symm

variable [RigidTheory]

private lemma cube (hA : A.AbVar) (Q : Bi A (A.prod B))
    (l : ∀ {X : Scheme} {s : X ⟶ Sp k} (y : Sec (A.prod B) s), Q.eval 0 y = 0)
    (m : ∀ {X : Scheme} {s : X ⟶ Sp k} (x : Sec A s) (z : Sec B s),
      Q.eval x (Sec.tup 0 z) = 0)
    (n : ∀ {X : Scheme} {s : X ⟶ Sp k} (x y : Sec A s),
      Q.eval x (y.tup 0) = 0) :
    Q = 0 := by
  have := hA.geo
  have := GeometricallyConnected.connectedSpace B.alg.π B.alg.π.isOpenMap
  have : GeometricallyConnected (A.prod B).alg.π := by
    rw [← (snd A B).alg.over,snd_alg]
    exact GeometricallyConnected.comp (pullback.snd A.alg.π B.alg.π) _
  obtain ⟨f,hf⟩ := r.classify Q l (by simpa [Sec.tup] using n (Sec.identity A) 0)
  have hz : f = 0 := by
    refine Axes.rigidity f (fun z => r.faithful _ _ ?_) (fun y => r.faithful _ _ ?_) hA
    · intro X s t w x
      rw [pull_plug, ← hf, Sec.pull_tup,map_zero,map_zero,m,r.zero_right]
    · intro X s t w x
      rw [pull_plug, ← hf, Sec.pull_tup,map_zero,map_zero,n,r.zero_right]
  exact ext fun x y => by rw [hf,hz,Sec.plug,map_zero,r.zero_right,eval_zero]

lemma linear_left (hA : A.AbVar) (Q : Bi A B)
    (l : ∀ {X : Scheme} {s : X ⟶ Sp k} (y : Sec B s), Q.eval 0 y = 0)
    (m : ∀ {X : Scheme} {s : X ⟶ Sp k} (x : Sec A s), Q.eval x 0 = 0)
    {X : Scheme} {s : X ⟶ Sp k} (x y : Sec A s) (z : Sec B s) :
    Q.eval (x+y) z = Q.eval x z + Q.eval y z := by
  obtain ⟨R,hR⟩ := realize (fun x t =>
    Q.eval (x + Sec.map (fst A B) t) (Sec.map (snd A B) t) -
      (Q.eval x (Sec.map (snd A B) t) + Q.eval (Sec.map (fst A B) t) (Sec.map (snd A B) t)))
    (by intro _ _ _ _ _ _ _ w; simp [picMap_eval _ _ _ _ w, Sec.pull_map])
  have e : R = 0 := r.cube hA R (by intros; simp [hR,l]) (by intros; simp [hR,l])
    (by intros; simp [hR,m])
  exact sub_eq_zero.mp (by simpa [e] using (hR x (y.tup z)).symm)

lemma bi (hA : A.AbVar) (hD : GeometricallyConnected D.alg.π) : IsBi A D P where
  add_left := r.linear_left hA P r.zero_left r.zero_right
  add_right := r.add_right

end Bi.Rep

end OAI.NumberTheory.Transcendence.AGp
