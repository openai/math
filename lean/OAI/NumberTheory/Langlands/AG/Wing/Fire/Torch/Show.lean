module

public import OAI.NumberTheory.Langlands.AG.Torch

/-! # Compatible actions on perfected wings -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing
open GD

variable {k : Type} [Field k] {X T : Space k} {ι : Type}
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {u : Stem X ι} {F : Fire p u T} {G : GD T} {H : GD (X.perfection p)}

structure Fire.Torch.Show (L : F.Torch G) (m : Map H G F.sp) where
  C : H.Action (u.c.perfection p)
  S : H.Action (u.s.perfection p)
  Q : H.Action (u.q.perfection p ≫ u.c.perfection p)
  D : H.Action (u.d.perfection p ≫ u.c.perfection p)
  rs : S.Equivariant L.act m F.rs
  rq : Q.Equivariant L.act m F.rq
  ds : D.Equivariant S (GD.refl H) (u.ds.perfection p)
  dq : D.Equivariant Q (GD.refl H) (u.dq.perfection p)
  d : D.Equivariant C (GD.refl H) (u.d.perfection p)
  q : Q.Equivariant C (GD.refl H) (u.q.perfection p)

lemma Fire.Torch.exists_show
    (L : F.Torch G) (m : Map H G F.sp)
    (hf : F.Foot) (hg : H.Airy)
    (bl : IsBlowup (u.ideal.pull (Space.perfection.proj p X)) (u.s.perfection p))
    (C : H.Action (u.c.perfection p))
    (S : H.Action (u.s.perfection p))
    (D : H.Action (u.d.perfection p ≫ u.c.perfection p))
    (ds : D.Equivariant S (GD.refl H) (u.ds.perfection p))
    (d : D.Equivariant C (GD.refl H) (u.d.perfection p)) :
    ∃ Z : L.Show m, Z.C = C ∧ Z.S = S ∧ Z.D = D := by
  obtain ⟨Q,q,rq⟩ := L.liftQ m C hf
  have rs := L.strict m S hg bl
  refine ⟨⟨C,S,Q,D,rs,rq,ds,?_,d,q⟩,rfl,rfl,rfl⟩
  refine ⟨?_,?_⟩
  · intro _ x
    change ((u.dq.perfection p ≫ u.q.perfection p) ≫ u.c.perfection p).app x = _
    rw [← Space.Hom.perfection_comp, u.dq_q]
    rfl
  · intro A a x h
    apply (Space.mono_iff_injective F.rq).mp hf.mono_rq A
    rw [rq.act]
    have e (y) : F.rq.app ((u.dq.perfection p).app (y : u.D.perfection p A)) =
        F.rs.app ((u.ds.perfection p).app y) :=
      congrArg (·.app y) F.diamond.symm
    rw [e,ds.act,rs.act]
    exact L.act.act_congr rfl (e x).symm

end OAI.NumberTheory.Langlands.AG.Wing
