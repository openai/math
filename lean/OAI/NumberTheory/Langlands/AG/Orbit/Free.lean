module

public import OAI.NumberTheory.Langlands.AG.Orbit.Frame
public import OAI.NumberTheory.Langlands.AG.Orbit.Perfection
public import OAI.NumberTheory.Langlands.AG.API

import OAI.NumberTheory.Langlands.AG.PerfectionLocal

/-!
# Transport freeness
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Langlands

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}


variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]


section

variable {p} {U V W S T : Space k}

lemma display [PerfectLocal p U] [Zariski U] [IsScheme V]
    {f : U ⟶ V} (e : PerfectEquiv p f) : Displays p f :=
  letI : IsPerfect p U := by apply PerfectLocal.isPerfect
  Displays.of_iso (PerfectEquiv.isIso
    (PerfectEquiv.of_comp_right (by rw [perfection.homLift_proj]; exact e) (.proj p V)))

lemma Displays.over {f : U ⟶ W} {g : V ⟶ W} (df : Displays p f) (dg : Displays p g)
    {a : U ⟶ V} (e : a ≫ g = f) : IsIso a := by
  have := df.src; have := dg.src
  obtain ⟨b,h⟩ := (df.hom _).2 g
  change b ≫ f = g at h
  exact ⟨b,(df.hom _).1 (by simp [h,e]), (dg.hom _).1 (by simp [e,h])⟩

lemma Displays.square [IsPerfect p S] [IsPerfect p T] [IsScheme W]
    {z : U ⟶ V} (d : Displays p z) [IsPerfect p U]
    {q : S ⟶ T} {f : W ⟶ T} {a : V ⟶ W} {b : V ⟶ S}
    (s : IsPullback a b f q) :
    IsPullback (perfection.homLift p (z ≫ a)) (z ≫ b) (perfection.proj p W ≫ f) q := by
  let π := perfection.proj p W
  let r := perfection.homLift p (z ≫ a)
  have e : r ≫ π = z ≫ a := perfection.homLift_proj ..
  have t := pb.isPullback (π ≫ f) q
  obtain ⟨m,i,j⟩ := s.exists_lift (pb.fst _ _ ≫ π) _ (by rw [Category.assoc]; exact t.w)
  have g : Displays p m :=
    (display (.proj p W)).pb (.refl p S) t s rfl (Category.id_comp _) i (by simpa using j)
  obtain ⟨u,l,h⟩ := t.exists_lift r (z ≫ b) (by
    rw [←Category.assoc,e,Category.assoc,s.w,Category.assoc])
  have : IsIso u := d.over g (s.hom_ext (by rw [Category.assoc,i,←Category.assoc,l,e])
    (by rw [Category.assoc,j,h]))
  have sq : IsPullback u (z ≫ b) (pb.snd _ _) (𝟙 _) :=
    .of_horiz_isIso ⟨by simpa using h⟩
  simpa [l] using sq.paste_horiz t

lemma pqp {n} [PerfectLocal p T] (h : SmoothModel p T n) : PerfectQP T := by
  obtain ⟨_,Y,y,-,-,m,e⟩ := h
  let := ZeroCast.charP k p
  have := e.isIso
  exact PerfectQP.of_iso (asIso m).symm (QP.perfection p y)

end

variable [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
variable [SmoothModelAPI k] [QPFlatAPI k] [ChartedAPI k]

lemma free_on [IsPerfect p B] {P Q : Probe G} {b : P.self ⟶ Q.self}
    (d : Displays p b.obj) (r : Refracts Q)
    {X : Nest G} (x : Clear p X) (h : X.gd.Free p) :
    (P.on X).gd.Free p := by
  obtain ⟨T,_,_,q,m,c,r₀⟩ := h
  have a : Atlas X q := ⟨c,r₀⟩
  obtain ⟨W,_,f,u,s,au,t⟩ := r a
  have := m.1
  have : IsPerfect p T := by apply PerfectLocal.isPerfect
  have tm := pqp m
  have := tm.qcSepScheme
  have := (sleek s tm).smooth.1.scheme
  have := x.space
  let z := zip b (𝟙 X)
  have dz : Displays p z.obj := zip_display b d (.refl p _)
  have := dz.src
  have := (x.on P d.src).arr
  let v := perfection.homLift p (z.obj ≫ u)
  have av : Atlas (P.on X) v := by
    refine a.source (P.cart X) (dz.square t) (perfection.hom_ext p ?_)
    ext A y
    exact (congrArg u.app (z.map.src y).symm).trans
      ((au.pair.w_app _).trans (congrArg u.app (z.map.tgt y)))
  exact ⟨_,inferInstance,_,v,(s.smoothModel m).perfection,av.cover,av.pair⟩

end Orbit
end OAI.NumberTheory.Langlands.AG
