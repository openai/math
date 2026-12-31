module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Step.Cartesian
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Spreading
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Stage
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.AffineCompare
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Basis
import OAI.NumberTheory.Langlands.AG.InvSystem.MorePB
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Continuity assuming pushforwards

A key ingredient: on an affine system, neighborhoods can be lifted to stages.
Thus, for cartesian arrows ending at a coefficient on the limit, the colimit
of stalks injects into the final stalk.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {S : Site}

section

variable [S.Spatial] {X : Spc} [IsScheme X] {r : S.Probe}

lemma affine_nhd (x : S.space r ⟶ X) :
    ∃ N : S.Nhd x, IsAffine N.U := by
  let p : S.Pt X := ⟨r,x⟩
  obtain ⟨U,u,hc,⟨ha,-⟩,⟨s,y⟩,e⟩ :=
    Site.near_affine (p := p) (P := fun _ => True)
      (fun _ _ => trivial) ⟨_,_,S.id X,trivial,p,rfl⟩
  change Site.Pt.mk s (y ≫ u) = Site.Pt.mk r x at e
  cases e
  exact ⟨⟨_,_,hc,y,rfl⟩,ha⟩

variable {x : S.space r ⟶ X}

lemma affine_refine (M : S.Nhd x) :
    ∃ N : S.Nhd x, Nonempty (M ⟶ N) ∧ QcqsScheme N.U := by
  have := Site.chart_scheme M.chart
  obtain ⟨N,h⟩ := affine_nhd M.t
  exact ⟨_,⟨M.refineHom N⟩, h.qcqs⟩

lemma Psh.exists_germ_qcqs (A : Psh X) (a : A.stalk S x) :
    ∃ M y, QcqsScheme M.U ∧ A.germ M y = a := by
  obtain ⟨M, y, rfl⟩ := A.exists_germ a
  obtain ⟨N, ⟨f⟩, h⟩ := affine_refine M
  exact ⟨_, _, h, A.germ_res f y⟩

lemma Psh.germ_qcqs_zero (A : Psh X) (M : S.Nhd x) (y) (h : A.germ M y = 0) :
    ∃ N, ∃ f : M ⟶ N, QcqsScheme N.U ∧ A.res f.map f.over y = 0 := by
  obtain ⟨N, f, e⟩ := (A.germ_eq_zero M y).mp h
  obtain ⟨O, ⟨g⟩, h⟩ := affine_refine N
  exact ⟨_, f ≫ g, h, (A.res_res _ _ f.over g.over y).symm.trans (by rw [e,map_zero])⟩

end

variable {ι : Type} [Preorder ι] {s : InvSystem ℤ ι} {L : Spc}
  {π : ∀ i, L ⟶ s.obj i}

section

variable [AffineSpreadLaw] [S.Spreading] [IsDirectedOrder ι]
  (h : s.IsAffineLimit π) (p : S.Pt L) {i : ι} (M : S.Nhd (p.x ≫ π i))

open InvSystem in
include h in
lemma descend_refine (N : S.Nhd p.x) (f : M.pull (π i) p.x rfl ⟶ N)
    [QcqsScheme M.U] [QcqsScheme N.U] :
    ∃ (j : ι) (a : i ≤ j) (O : S.Nhd (p.x ≫ π j))
      (g : O.U ⟶ M.U) (k : N.U ⟶ O.U),
      g ≫ M.u = O.u ≫ s.map a ∧ O.t ≫ g = M.t ∧
      IsPullback k N.u O.u (π j) ∧
      k ≫ g = f.map ≫ pb.snd _ _ := by
  have : Nonempty ι := ⟨i⟩
  have h' := h.law.baseChange M.u inferInstance
  have : QcqsScheme (M.pull (π i) p.x rfl).U := h'.law.qcqs
  have hm := Site.Nhd.Hom.chart f
  have fp : FinitePresentation f.map :=
    ⟨(Site.Spatial.et hm).smooth.locallyFinitePresentation, (qcqsMap _).qc, (qcqsMap _).qs⟩
  obtain ⟨j,X,k,u,sq,-,hc⟩ := AffineSpreadLaw.descend h' fp Site.Spreading.spreads hm
  have sq' := sq.paste_vert (h.baseChangeProj_pb M.u j).flip
  have e : f.map ≫ pb.fst _ _ = N.u := f.over
  erw [e] at sq'
  have eq : k ≫ u ≫ pb.snd _ _ = f.map ≫ pb.snd _ _ :=
    congrArg (· ≫ pb.snd _ _) sq.w
  let O : S.Nhd (p.x ≫ π j.val) :=
    ⟨_,_,S.comp hc (S.fst _ M.chart), N.t ≫ k,
      (congrArg (N.t ≫ ·) sq'.w).trans (congrArg (· ≫ _) N.w)⟩
  exact ⟨j.val,j.prop,O,_,k,
    congrArg (u ≫ ·) (pb.condition ..).symm,
    (congrArg (N.t ≫ ·) eq).trans (congrArg (· ≫ pb.snd _ _) f.under),
    sq',eq⟩

namespace Coeff.Stage.CoCone

lemma detects_cartesian {d : Stage s} {D} (c : d.CoCone π D)
    (hc : ∀ i, (c.endStep i).Cartesian) (n : ℕ) :
    c.detects h.toIsLimit p n := by
  intro i x hx
  have : Nonempty ι := ⟨i⟩
  have := h.stage i
  have := h.law.qcqs
  obtain ⟨M, x, hM, rfl⟩ := ((d.A i).H n).exists_germ_qcqs x
  let N := M.pull (π i) p.x rfl
  let b : N.U ⟶ M.U := pb.snd ..
  have e : b ≫ M.u = N.u ≫ (c.endStep i).f := (pb.condition ..).symm
  rw [endJump, Step.germMap_germ _ _ _ M N b e rfl] at hx
  obtain ⟨W, f, hW, hz⟩ := (D.H n).germ_qcqs_zero _ _ hx
  obtain ⟨j, a, O, g, k, hg, ht, sq, eq⟩ := descend_refine h p M W f
  refine ⟨j, a, ?_⟩
  rw [jump, Step.germMap_germ _ _ _ M O g hg ht]
  have ac : ((c.endStep j).cross k sq.w).comp ((d.step a).cross g hg) =
      (D.res _ f.over).comp ((c.endStep i).cross b e) := by
    rw [Step.cross_cross, Step.res_cross, Step.cross_change _ (c.comm a)]
    exact Step.cross_congr _ eq _
  have he : ((d.step a).cross g hg).H n x = 0 := by
    apply ((hc j).qi sq n).1
    rw [map_zero, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ac, Cx.Hom.comp_H]
    rw [H_res] at hz
    exact hz
  rw [he, map_zero]

end Coeff.Stage.CoCone
end

namespace Coeff

private lemma assoc {X Y Z T : Spc} {A : Coeff X} {B : Coeff Y} {C : Coeff Z}
    {E : Coeff T} (r : A.Step B) (s : B.Step C) (t : C.Step E) :
    (r.next s).next t = r.next (s.next t) := rfl

namespace Stage.CoCone

variable {D : Coeff L}

lemma cartesian_exists (h : s.IsLimit π)
    (input : ∀ i, ∃ B : Coeff (s.obj i), B.Descent S ∧
      ∃ f : (B.pull (π i)).Hom D, (Step.mk (A := B) _ f).Cartesian) :
    ∃ (d : Stage s) (c : d.CoCone π D),
      (∀ i, (d.A i).Descent S) ∧ ∀ i, (c.endStep i).Cartesian := by
  choose A hd leg hl using input
  choose τ hτ using fun {i j} (a : i ≤ j) =>
    (hl j).lift (Step.mk (A := A i) _ (leg i)) _ (h.comm a)
  let d : Stage s := {
    A := A
    τ := τ
    refl := fun i => (hl i).cancel (s.map_refl i) (hτ _)
    comp := fun {_ _ k} a b => (hl k).cancel (s.map_trans a b)
      (by rw [assoc, hτ, hτ, hτ])
  }
  exact ⟨d,⟨leg,hτ⟩,hd,hl⟩

variable {d : Stage s}

lemma map_exists {d' : Stage s} (c : d.CoCone π D) (c' : d'.CoCone π D)
    (hc : ∀ i, (c'.endStep i).Cartesian) :
    ∃ t : d.Hom d', ∀ i, (Step.ofHom (t.f i)).next (c'.endStep i) = c.endStep i := by
  choose f w using fun i => (hc i).lift (c.endStep i) (𝟙 _) rfl
  refine ⟨⟨f,?_⟩, w⟩
  intro i j a
  have h : (d.step a).next ⟨𝟙 _, f j⟩ =
      (Step.mk (A := d.A i) (𝟙 _) (f i)).next (d'.step a) := by
    refine (hc j).cancel rfl ?_
    rw [assoc, assoc, w, c.comm, c'.comm, w]
  exact Step.inj h

public theorem affine_compare [AffineSpreadLaw] [S.Spreading]
    [IsDirectedOrder ι] [Nonempty ι]
    (h : s.IsAffineLimit π) (c : d.CoCone π D)
    (input : ∀ i, ∃ B : Coeff (s.obj i), B.Descent S ∧
      ∃ f : (B.pull (π i)).Hom D, (Step.mk (A := B) _ f).Cartesian)
    (desc : ∀ i, (d.A i).Descent S)
    (hd : ∀ (p : S.Pt L) n, c.detects h.toIsLimit p n)
    (hr : ∀ (p : S.Pt L) n, c.reaches p n) (n : ℕ) :
    c.global n := by
  obtain ⟨d', c', desc', hc⟩ := cartesian_exists h.toIsLimit input
  obtain ⟨t, w⟩ := map_exists c c' hc
  exact t.compare w h desc desc' hd hr (fun p => c'.detects_cartesian h p hc)
    (fun i => (hc i).run) n

end Stage.CoCone
end Coeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
