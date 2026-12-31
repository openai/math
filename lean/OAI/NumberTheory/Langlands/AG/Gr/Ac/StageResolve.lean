module

public import OAI.NumberTheory.Langlands.AG.Gr.StageLight
public import OAI.NumberTheory.Langlands.AG.Gr.Ac.GD
public import OAI.NumberTheory.Langlands.AG.GD.Approximate
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.AG.SheafBasic
import OAI.NumberTheory.Langlands.PerfectionPullback

/-! # Criterion for FreeSmooth via a larger-group torsor presentation -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr.Ac

open Langlands
open Space

variable {k : Type} [Field k] {X Y U W J G : Space k} [Gr J] [Gr G]
  {A : CommAlgCat.{0} k}
  {a : Ac G X} {b : Ac G Y}

section
variable {f : Y ⟶ X} (P : a.gd.Action f)

@[expose] public def realize : Ac G Y where
  act g y := P.act (g,_) y rfl
  one_act y := P.act_id _ _ rfl
  mul_act g h y :=
    (P.act_comp (h,_) (g,f.app (P.act (h,_) y rfl)) _ (P.app_act ..).symm rfl)
  natural φ g y := by
    erw [← P.act_map]
    exact P.act_congr (Prod.ext rfl (f.naturality φ y).symm) rfl

private lemma realizes : (realize P).Equivariant a f :=
  fun _ _ _ => P.app_act ..

end

public abbrev carry (M : EQC a.gd) (n : ℕ) : Ac G (M.val.frames n) :=
  realize (M.framesAction n)

private def unroll {f : Y ⟶ X} (h : b.Equivariant a f) : a.gd.Action f where
  act u y _ := b.act u.1 y
  app_act u y e := (h u.1 y).trans (congrArg _ e.symm)
  act_map _ _ _ _ := (b.natural ..).symm
  act_id _ _ _ := b.one_act _
  act_comp _ _ _ _ _ := b.mul_act ..

private lemma roll_pb {f : Y ⟶ X} (h : b.Equivariant a f) {q : Y ⟶ W} (t : b.IsTorsor q) :
    IsPullback (unroll h).gd.src (unroll h).gd.tgt q q := by
  apply isPullback_of_app
  · ext _ u; exact (t.inv _ _).symm
  · rintro _ ⟨⟨⟨g,x⟩,y⟩,e⟩ ⟨⟨⟨i,z⟩,w⟩,k⟩ (rfl : y = w) d
    exact Subtype.ext (Prod.ext (Prod.ext (t.free d) (e.trans k.symm)) rfl)
  · intro _ x y e
    obtain ⟨g,rfl⟩ := (t.unique _ _ e).exists
    exact ⟨⟨((g,f.app x),x),rfl⟩,rfl,rfl⟩

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

private lemma freeSmooth (M : EQC a.gd) (n : ℕ)
    [Zariski Y] [PerfectLocal p Y] {f : Y ⟶ M.val.frames n}
    (hf : b.Equivariant (carry M n) f) (eqv : PerfectEquiv p f)
    {q : Y ⟶ W} (t : b.IsTorsor q) [PerfectLocal p W]
    {d} (m : SmoothModel p W d) :
    GD.FreeSmooth p M n := by
  have e : b.Equivariant a (f ≫ M.val.framesProj n) := fun _ g y => by
    rw [Space.comp_app,hf g y]; exact realizes _ g _

  refine ⟨Y,inferInstance,inferInstance,_,unroll e,eqv,⟨fun _ => rfl,?_⟩,
    W,inferInstance,d,q,m,t.surj,roll_pb e t⟩
  rintro _ ⟨g,x⟩ y (rfl : x = _)
  exact hf g y

section
variable {π : J ⟶ G} (hπ : IsHom π)
  {c : Ac J U} {w : U ⟶ W} {v : U ⟶ X} {r : U ⟶ Y} {q : Y ⟶ W}

variable (p) in
public structure Covers (v : U ⟶ X) (c : Ac J U) (a : Ac G X) : Prop where
  equiv : c.Equivariant (a.along hπ) v
  lift (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) :
    PLocal p A (fun φ => ∃ u, v.app u = X.map φ x)
  fiber (A : CommAlgCat.{0} k) [PerfectRing A p] (u z : U A) :
    v.app u = v.app z → ∃ j, π.app j = 1 ∧ c.act j u = z


private lemma shrink [Zariski X] [Zariski Y]
    (hs : ∀ A, Function.Surjective (π.app (A := A)))
    (t : c.IsTorsor w) (s : b.IsTorsor q)
    (cover : Covers p hπ v c a)
    (eq : r ≫ q = w) (er : c.Equivariant (b.along hπ) r) :
    ∃ f : Y ⟶ X, b.Equivariant a f ∧ PerfectEquiv p f := by
  subst w
  have hr {A} (j : J A) (u : U A) : r.app (c.act j u) = b.act (π.app j) (r.app u) := er j u
  have hv {A} (j : J A) (u : U A) : v.app (c.act j u) = a.act (π.app j) (v.app u) :=
    cover.equiv j u
  have surj : ZarSurj r := by
    intro A y
    apply (t.surj (q.app y)).mono
    rintro B φ ⟨u,e⟩
    obtain ⟨i,h⟩ := (s.unique _ _ (e.trans (q.naturality φ y).symm)).exists
    obtain ⟨j,rfl⟩ := hs _ i
    exact ⟨_,(hr j u).trans h⟩
  obtain ⟨f,h⟩ := surj.exists_desc v (by
    intro A u z e
    obtain ⟨j,rfl⟩ := (t.unique u z (congrArg q.app e)).exists
    rw [hr] at e
    rw [hv,s.free (e.symm.trans (b.one_act _).symm),a.one_act])
  have d {A} (u : U A) : f.app (r.app u) = v.app u := congrArg (·.app u) h
  refine ⟨f,?_,perfect_equiv_local p f ?_ ?_⟩
  · intro A g y
    apply LocEq.eq
    apply (surj y).mono
    rintro B φ ⟨u,e⟩
    obtain ⟨j,hj⟩ := hs _ (G.map φ g)
    rw [← f.naturality,b.natural,a.natural,← f.naturality,← hj,← e,←hr,d,d,hv]
  · intro A _ y z e
    have l (w : Y A) : PLocal p A (fun φ => ∃ u, r.app u = Y.map φ w) :=
      (surj w).mono fun _ h _ => h
    apply ((l y).and (l z)).eq
    rintro B _ φ ⟨⟨u,hu⟩,w,hw⟩
    obtain ⟨j,hj,rfl⟩ := cover.fiber B u w (by rw [←d,←d,hu,hw,f.naturality,f.naturality,e])
    rw [← hu,← hw,hr,hj,b.one_act]
  · exact fun _ _ x => (cover.lift _ x).mono fun _ ⟨u,e⟩ => ⟨_,(d u).trans e⟩
end


variable {P B : Space k} [Zariski P] [Zariski B] [PerfectLocal p P] [PerfectLocal p B]
    {g : Ac G P} {q : P ⟶ B}

omit [Zariski P] [Zariski B] [PerfectLocal p P] [PerfectLocal p B] in
private lemma change_base (s : g.IsTorsor q) (j : W ⟶ B) :
    (g.pb s.inv j).IsTorsor (Space.pb.snd _ _) :=
  s.of_isPullback (Space.pb.isPullback ..) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

public theorem resolve (M : EQC a.gd) (n : ℕ) [Zariski (M.val.frames n)]
    {π : J ⟶ G} (hπ : IsHom π) (hs : ∀ A, Function.Surjective (π.app (A := A)))
    {c : Ac J U} {w : U ⟶ W} {v : U ⟶ M.val.frames n}
    (t : c.IsTorsor w) (h : Covers p hπ v c (carry M n))
    {d} (m : SmoothModel p W d)
    (s : g.IsTorsor q) (r : U ⟶ P) (j : W ⟶ B)
    (eq : r ≫ q = w ≫ j) (er : c.Equivariant (g.along hπ) r) :
    GD.FreeSmooth p M n := by
  have := m.1
  let u := Space.pb.lift r w eq
  obtain ⟨f,e,i⟩ := shrink hπ hs t (change_base s j) h (r := u) rfl
    (fun _ x y => Subtype.ext (Prod.ext (er x y) (t.inv x y)))
  obtain ⟨_,W',_,sm,b,k',hk⟩ := m
  have t₁ := change_base (change_base s j) k'

  have sq := Space.pb.isPullback (Space.pb.snd q j) k'
  have := (sq.paste_horiz (Space.pb.isPullback q j)).perfectLocal p
  refine freeSmooth M n ?_ ((hk.base sq.flip).comp i)
    t₁ ((sm.smoothModel p b).perfection)
  exact fun _ x y => e x y.val.1

end OAI.NumberTheory.Langlands.AG.Gr.Ac
