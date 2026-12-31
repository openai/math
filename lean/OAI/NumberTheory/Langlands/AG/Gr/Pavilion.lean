module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Gr.Stage
public import OAI.NumberTheory.Langlands.AG.Twist

public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Gr.Ac.StageRug

/-!
# Perfect-QP geometry along a torsor
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr

open Langlands
open Space

variable {k : Type} [Field k]
  {B P T X : Space k} {q : T ⟶ B}
  {f : P ⟶ B} {t : P ×ₛ X ⟶ T}

public structure Pavilion (q : T ⟶ B) (f : P ⟶ B) (t : P ×ₛ X ⟶ T) : Prop where
  surj : ZarSurj f
  pb : IsPullback t Space.prod.fst q f

namespace Pavilion

variable (h : Pavilion q f t)

include h

private lemma shrink {U Y : Space k} {i : Y ⟶ T} {v : Y ⟶ U} (j : U ⟶ P)
    (l : IsPullback i v q (j ≫ f)) :
    ∃ a, IsPullback a v Space.prod.fst j ∧ a ≫ t = i := by
  let a := h.pb.lift i (v ≫ j) (by rw [Category.assoc,l.w])
  have e : a ≫ t = i := h.pb.lift_fst ..
  exact ⟨_, .of_right (by rw [e]; exact l) (h.pb.lift_snd ..) h.pb,e⟩

private lemma descend [Zariski T] [Zariski B]
    (R : MorProp k) [TargetLocal R] [BaseStable R] (r : R (toPt X)) : R q :=
  TargetLocal.of_surj R (relZariski _) h.surj (BaseStable.factor R h.pb
    (BaseStable.base (P := R) r (Space.prod.isPullback P X).flip)
    (pb.isPullback ..) (𝟙 P) (Category.id_comp _))

public lemma affine [Zariski T] [Zariski B] (a : IsAffine X) : Affine q :=
  h.descend _ (a.affine ⟨_,⟨(ptIso k).symm⟩⟩ _)

private lemma ample [AmpleAPI] [Zariski T] {L : QC.Line T} {M : QC.Line B}
    (r : RelAmple Space.prod.fst (L.pull t)) (b : Ample M) :
    ∃ N : QC.Line T, Ample N := by
  have := b.qcSepScheme
  have a : RelAmple q L := by
    apply RelAmple.of_local (relZariski _)
    intro x
    obtain ⟨_,j,o,m⟩ := h.surj.open_section x
    obtain ⟨_,s,e⟩ := h.shrink j (pb.isPullback ..)
    exact ⟨_,_,o,m,by rw [←e]; exact r.base s⟩
  obtain ⟨_,g⟩ := (a.eventually_ample b).exists
  exact ⟨_,g⟩

end Pavilion

/-- Local criterion (positive characteristic). -/
public class PavilionLocal (k : Type) [Field k] : Prop where
  rule (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {S : Space k} {L : QC.Line S} : Ample L →
    (∀ x : S.Pt, ∃ (U : Space k) (j : U ⟶ S),
      PerfectQP U ∧ OpenImm j ∧ x ∈ Set.range (ptMap j)) → PerfectQP S

public lemma Pavilion.perfectQP [PavilionLocal k] [ChartedAPI k]
    (h : Pavilion q f t) (b : PerfectQP B) (x : PerfectQP X)
    {L : QC.Line T} (a : Ample L) : PerfectQP T := by
  have := b.qcSepScheme
  obtain ⟨p,_,_,_,_⟩ := id x
  apply PavilionLocal.rule p a
  intro y
  obtain ⟨U,j,o,m⟩ := h.surj.open_section (ptMap q y)
  let s := pb.isPullback q (j ≫ f)
  refine ⟨_,_,?_,o.base s.flip,by rwa [s.range_ptMap]⟩
  obtain ⟨_,u,_⟩ := h.shrink j s
  have w := u.paste_horiz (Space.prod.isPullback P X).flip
  exact x.pullback (b.openImm o) (PerfectQP.pt p).charted w

namespace Ac.IsTwist

variable {G : Space k} [Gr G] {c : Ac G P} {a : Ac G X}
    (h : c.IsTwist a f q t)

include h

public lemma pavilion : Pavilion q f t := ⟨h.torsor.surj,h.pb.flip⟩

variable [AmpleAPI] [Zariski T]

private lemma ample (b : ∃ N : QC.Line B, Ample N)
    (aX : ∃ L : ELine a.gd, Ample L.val) :
    ∃ N : QC.Line T, Ample N := by
  obtain ⟨L,amp⟩ := aX
  obtain ⟨_,b⟩ := b
  have eqv : (c.prod a).Equivariant a Space.prod.snd := fun _ _ _ => rfl
  obtain ⟨d⟩ := h.proj.lobby (L.pull eqv.gdMap)
  exact h.pavilion.ample (((amp.relAmple (CompStable.id _)).base
    (Space.prod.isPullback P X).flip).of_iso d.iso) b

public lemma perfectQP [PavilionLocal k] [ChartedAPI k]
    (b : PerfectQP B) (x : PerfectQP X)
    (aX : ∃ L : ELine a.gd, Ample L.val) : PerfectQP T := by
  obtain ⟨_,g⟩ := h.ample b.exists_ample aX
  exact h.pavilion.perfectQP b x g

public lemma qp (b : QP B) (x : FiniteType (toPt X))
    (aX : ∃ L : ELine a.gd, Ample L.val) : QP T := by
  obtain ⟨_,g⟩ := h.ample (QP.exists_ample B) aX
  exact QuasiProjMap.qp ⟨(h.pavilion.descend _ x).comp QP.quasiProjMap.finiteType,
    _, g.relAmple (CompStable.id _)⟩

public lemma qp_affine (b : QP B) (x : FiniteType (toPt X))
    (aX : IsAffine X) : QP T :=
  h.qp b x ⟨.one _,aX.ample _⟩

end Ac.IsTwist
end OAI.NumberTheory.Langlands.AG.Gr
