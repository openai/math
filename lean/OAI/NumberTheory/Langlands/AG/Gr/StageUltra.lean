module

public import OAI.NumberTheory.Langlands.AG.Gr.Approximate
public import OAI.NumberTheory.Langlands.AG.StageTower
public import OAI.NumberTheory.Langlands.AG.PerfectAmpleAPI.PerfectDescent
import OAI.NumberTheory.Langlands.AG.Gr.StagePrint
import OAI.NumberTheory.Langlands.AG.Gr.Ac.Bill
import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-! # Proof of StageAPI -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr

open Langlands
open Space Ac

variable {k : Type} [Field k] {X G P B P' : Space k} [Gr G]

section
variable {J R : Space k} [Gr J] {π : J ⟶ G} (hπ : IsHom π)
  {a : Ac G X} {c : Ac J P} {c' : Ac G P'}
  {r : R ⟶ B} {v : P' ×ₛ X ⟶ R} {q : P' ⟶ B}

private lemma pre {u : P ⟶ P'}
    (tw : c'.IsTwist a q r v) (t : c.IsTorsor (u ≫ q))
    (e : c.Equivariant (c'.along hπ) u) :
    c.IsTwist (a.along hπ) (u ≫ q) r (Space.prod.map u (𝟙 X) ≫ v) where
  torsor := t
  inv := by
    rintro _ g ⟨p,x⟩
    change v.app (u.app (c.act g p),_) = _
    rw [e g p]
    exact tw.inv (π.app g) (u.app p,x)
  pb := by
    apply isPullback_of_app
    · ext _ x; exact tw.pb.w_app (u.app x.1,x.2)
    · rintro _ ⟨p,x⟩ ⟨_,y⟩ (rfl : p = _) e
      exact Prod.ext rfl (tw.inj (u.app p) e)

    · intro _ p y h
      obtain ⟨x,e⟩ := tw.exists_coord (u.app p) y h
      exact ⟨(p,x),rfl,e⟩

private lemma star {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [AmpleAPI] [PerfectAmpleAPI] [Zariski P'] [Zariski B]
    [PerfectLocal p P'] [PerfectLocal p B]
    (hs : ∀ A, Function.Surjective (π.app (A := A)))
    {ι : Type} [Finite ι] {n} {rep : Rep G ι}
    (D : Press p rep n hπ c) (L : ELine a.gd)
    [Zariski ((Press.reels rep L).val.frames n)]
    {u : P ⟶ P'} (tw : c'.IsTwist a q r v)
    (t : c.IsTorsor (u ≫ q)) (e : c.Equivariant (c'.along hπ) u)
    (sm : ∃ d, SmoothModel p R d) :
    GD.FreeSmooth p ((rep.pc a).tensor L.sheaf) n := by
  have one := pre hπ tw t e
  obtain ⟨H⟩ := one.proj.lobby (D.wrap L)
  obtain ⟨_,hv⟩ := D.prints L H one.proj
  obtain ⟨_,sm⟩ := sm
  obtain ⟨_,m⟩ := lamp.model p H.L sm
  apply resolve (Press.reels rep L) n hπ hs (flame_torsor H one.proj) hv m tw.torsor
    (lamp.base _ ≫ Space.prod.fst ≫ u) (lamp.base _ ≫ r)
  · rw [← Category.assoc (hall H),← (square H).w]
    simp only [Category.assoc,← one.pb.w]
  · intro A g x
    rw [Space.comp_app,flame_base H one.proj g x]
    exact e g x.1.1

end

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {ι : Type} [Finite ι]

variable (G) in
private abbrev fst : (G ×ₛ knob k).perfection p ⟶ G.perfection p :=
  Space.prod.fst.perfection p

variable (G) in
private lemma fstHom : IsHom (fst G p) :=
  IsHom.perfection p ⟨fun _ _ => rfl⟩

private def press (rep : Rep G ι) (n : ℕ) :
    Press p (rep.restrict (perfection_projHom p)) n (fstHom G p)
      ((rep.withScalar.deckAc n).perfection p) where
  color := perfection.proj p _ ≫ Space.prod.snd
  hom := ⟨fun _ _ => rfl⟩
  scalar A _ u := by
    obtain ⟨j,e⟩ := (PerfectEquiv.proj p (G ×ₛ knob k) A).2 (1,u)
    exact ⟨j,(PerfectEquiv.proj p G A).1 (congrArg Prod.fst e),congrArg Prod.snd e⟩
  spool := perfection.proj p _ ≫ (deck _ _ _).ι
  span v := (deck_mem _).mp ((perfection.proj p _).app v).2
  exact A _ v h := by
    have bij := PerfectEquiv.proj p (deck k ι n).space A
    obtain ⟨x,e⟩ := bij.2 ⟨_,(deck_mem _).mpr h⟩
    exact ⟨x,congrArg Subtype.val e,fun y hy => bij.1 ((Subtype.ext hy).trans e.symm)⟩
  steer _ _ _ := rfl


private lemma through {J : Space k} [Gr J] {π : J ⟶ G} (hπ : IsHom π)
    {c : Ac J P} {c' : Ac G P'} {f : P ⟶ P'}
    (e : c.Equivariant (c'.along hπ) f) :
    (c.perfection p).Equivariant ((c'.perfection p).along (hπ.perfection p))
      (f.perfection p) := by
  have s (n : ℕ) :
      (c.rootStage p n).Equivariant ((c'.rootStage p n).along (hπ.rootStage p n))
        (f.rootStage p n) := by
    induction n with
    | zero => exact e
    | succ _ ih => exact fun _ g x => ih g x
  exact fun _ g x => RootSeq.ext (funext fun n => s n _ _)

variable [AmpleAPI] [PerfectAmpleAPI]

private lemma exhibit {a : Ac (G.perfection p) X} (ha : a.Rug p) (g : Actor G)
    (rep : Rep G ι) (n : ℕ) {q : (deck k ι n).space ⟶ B}
    (t : (rep.withScalar.deckAc n).IsTorsor q) (sb : Stadium B)
    (L : ELine a.gd)
    [Zariski ((Press.reels (rep.restrict (perfection_projHom p)) L).val.frames n)] :
    GD.FreeSmooth p (Press.reels (rep.restrict (perfection_projHom p)) L) n := by
  have := g.qp
  have := ha.zariski
  have := sb.qp
  have := (cards_court k ι n).smooth.representable.scheme
  have := (deck_open k ι n).scheme
  obtain ⟨U,_,r,u,c,_,rfl,e,tc⟩ := t.factor
  have := tc.scheme g.smooth
  have tw := (c.perfection p).isTwist a (tc.after_perfection p)

  have sm := ha.smooth sb.smooth sb.pure tc tw.proj
  refine star (fstHom G p) ?_ (press p rep n) L (u := r.perfection p) tw ?_ ?_ sm
  · intro A x
    obtain ⟨z,h⟩ := ((isIso_iff_bijective (bisect p G (knob k))).mp inferInstance A).2 (x,1)
    exact ⟨_,congrArg Prod.fst h⟩
  · rw [← Space.Hom.perfection_comp]
    exact t.after_perfection p
  · exact through p (π := Space.prod.fst) ⟨fun _ _ => rfl⟩ e



variable (k) [Grass.API]

public theorem stage_proof
    (z : ∀ {X : Space k} [Zariski X] (M : QC X) (n : ℕ), M.IsBundle → Zariski (M.frames n)) :
    StageAPI k where
  stage_of_affine := Stage.of_affine
  rug p _ _ _ _ _ _ _ g h := h.rug p g
  approx := by
    intro _ p _ _ _ G X _ a g h
    obtain ⟨D,r,e⟩ := g.linear.scalar
    let R := r.restrict (perfection_projHom p)
    have rank : (R.pc a).val.HasRank (Nat.card D.ι) := table_rank ..
    refine ⟨R.pc a,⟨_,rank⟩,?_⟩
    intro L n
    have := g.qp
    have := h.zariski
    have := stadiumAPI k
    have d := D.deck_quot n
    rw [e] at d
    have := z (Press.reels R L).val n (rank.isBundle.tensor L.isLine.isBundle)
    exact exhibit p h g r n d.left d.right L

end OAI.NumberTheory.Langlands.AG.Gr
