module

public import OAI.NumberTheory.Langlands.AG.EQC.Budget
public import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.BudgetDet
import OAI.NumberTheory.Langlands.AG.BudgetDesc
import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# A slope bound for maps between budgeted bundles

Proof via proper graph. On the graph, buy the determinant lines
of the image quotient and the cokernel quotient using budget. Use
the section given by the determinant in between to complete to a
line class from downstairs. This section vanishes off the locus
where our graph lift is unique; thus the composite section descends.

Here we factor out the graph construction; see `BudgetGraphAPI`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EQC

open _root_.CategoryTheory Function Space EPicR

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

@[expose] public section

/-- Diagram over a proper graph, equipped with an upstairs
principal point where the image map is invertible. -/
structure BudgetDiagram (M N : EQC G) (x : X.Pt) where
  base : Space k
  groupoid : GD base
  f : base ⟶ X
  F : GD.Map groupoid G f
  perfect : PerfectLocal p base
  perfect_arr : PerfectLocal p groupoid.arr
  closed : UniversallyClosed f
  onto : Surjective (ptMap f)
  onto_arr : Surjective (ptMap F.arr)
  r : ℕ
  pos : 0 < r
  s : ℕ
  Q : EQC groupoid
  I : EQC groupoid
  C : EQC groupoid

  q : (pull F).obj M ⟶ Q
  t : Q ⟶ I
  i : I ⟶ (pull F).obj N
  c : (pull F).obj N ⟶ C
  rank : Q.val.HasRank r
  surj : QC.Surjective q.hom
  ses : QC.RankedSES r s i.hom c.hom
  unique : ∀ (K : Type) [Field K] [Algebra k K] [PerfectRing K p]
    (y y' : base (CommAlgCat.of k K)), f.app y = f.app y' →
      Bijective (t.hom.app y) → y = y'
  good : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (y : base (CommAlgCat.of k K)),
    ptMap f (point y ⊥) = x ∧ groupoid.PrincipalPoint (point y ⊥) ∧ Bijective (t.hom.app y)

/-- Graph input. -/
class BudgetGraphAPI (k : Type) [CommRing k]
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] : Prop where
  diagram_at {X : Space k} {G : GD X} {M N : EQC G} (m : M ⟶ N)
    {a b : ℕ} (ha : M.val.HasRank a) (hb : N.val.HasRank b)
    {K : Type} [Field K] [Algebra k K] [PerfectRing K p] (x : X (CommAlgCat.of k K))
    (hx : G.PrincipalPoint (point x ⊥)) (hm : m.hom.appL x ≠ 0) :
    ∃ (D : BudgetDiagram p M N (point x ⊥)) (y : D.base (CommAlgCat.of k K)),
      D.q ≫ D.t ≫ D.i = (pull D.F).map m ∧ D.f.app y = x ∧
      D.groupoid.PrincipalPoint (point y ⊥) ∧ Function.Bijective (D.t.hom.app y)

variable {p} in
lemma BudgetGraphAPI.diagram [BudgetGraphAPI k p]
    {M N : EQC G} (m : M ⟶ N)
    {a b : ℕ} (ha : M.val.HasRank a) (hb : N.val.HasRank b)
    {K : Type} [Field K] [Algebra k K] [PerfectRing K p] (x : X (CommAlgCat.of k K))
    (hx : G.PrincipalPoint (point x ⊥)) (hm : m.hom.appL x ≠ 0) :
    Nonempty (BudgetDiagram p M N (point x ⊥)) := by
  obtain ⟨D,_⟩ := diagram_at (p := p) m ha hb x hx hm
  exact ⟨D⟩

end


variable {p} {M N : EQC G} {L : ELine G} {a b : EPicR G}

public lemma rank_twist {m : ℕ} (h : M.val.HasRank m) (L : ELine G) :
    (M.tensor L.sheaf).val.HasRank m :=
  Nat.mul_one m ▸ h.tensor L.isLine

def untwist (N : EQC G) (L : ELine G) :
    (N.tensor L.sheaf).tensor L.dual.sheaf ≅ N :=
  tensorAssoc .. ≪≫ tensorIso (Iso.refl _) (tensorComm .. ≪≫ L.evalIso) ≪≫ tensorRid _

lemma Budget.detTwisted {n : ℕ} (h : N.Budget p b)
    (hn : (N.tensor L.sheaf).val.HasRank n) :
    cls ((N.tensor L.sheaf).det hn) = n • cls L := by
  have q : N.val.HasRank n := fun _ x =>
    (rank_twist hn L.dual x).equiv (QC.appEquiv ((forget _).mapIso (untwist N L)) x)
  rw [cls, det_twist q L hn, map_add, map_nsmul, show RealCoeff.of _ = 0 from h.det q, zero_add]
  rfl

public lemma Budget.quotSelf [PerfectLocal p X] [PerfectLocal p G.arr]
    {x} (h : M.Budget p a) (hx : G.PrincipalPoint x) {n : ℕ}
    {Q : EQC G} (hr : Q.val.HasRank n) (q : M ⟶ Q) (hq : QC.Surjective q.hom) :
    ∃ U, x ∈ U ∧ Shade (a + cls (Q.det hr)) U := by
  rw [← EPicR.pull_id a]
  exact h.quot hx _ hr q hq


public lemma Budget.subTwisted [PerfectLocal p X] [PerfectLocal p G.arr]
    (h : N.Budget p b) {x} (hx : G.PrincipalPoint x) {r s : ℕ} {I C : EQC G}
    (i : I ⟶ N.tensor L.sheaf) (c : N.tensor L.sheaf ⟶ C)
    (hs : QC.RankedSES r s i.hom c.hom) :
    ∃ U, x ∈ U ∧ Shade (b + (r • cls L - cls (I.det hs.left))) U := by
  have d : r • cls L + s • cls L = cls (I.det hs.left) + cls (C.det hs.right) := by
    rw [← add_smul, ← h.detTwisted hs.middle]
    unfold cls
    rw [det_exact i c hs, map_add]
  have e := rank_twist hs.right L.dual
  have v : cls ((C.tensor L.dual.sheaf).det e) = r • cls L - cls (I.det hs.left) := by
    rw [cls, det_twist hs.right, map_add, map_nsmul, ELine.cls_dual, map_neg, smul_neg]
    change cls (C.det hs.right) - s • cls L = _
    rw [sub_eq_sub_iff_add_eq_add, d, add_comm]
  rw [← v]
  refine h.quotSelf hx e ((untwist N L).inv ≫ tensorHom c (𝟙 _)) ?_
  refine (QC.Surjective.of_isIso ((forget G).map (untwist N L).inv)).comp ?_
  intro A x
  exact TensorProduct.map_surjective (g := c.hom.appL x) (g' := LinearMap.id)
    (hs.surjective x) surjective_id


variable [ProperDescent k]

public lemma Budget.diagram_shadePresent
    (h : M.Budget p a) (h' : N.Budget p b)
    (hy : PerfectPresentation X) (ha : Reduced G.arr)
    {x} (D : BudgetDiagram p M (N.tensor L.sheaf) x) :
    ∃ U, x ∈ U ∧ Shade (a + b + D.r • cls L) U := by
  obtain ⟨K,_,_,z,e,hz,g⟩ := D.good
  have := D.perfect
  have := D.perfect_arr
  obtain ⟨U,u,hu⟩ := h.quot hz D.F D.rank D.q D.surj
  obtain ⟨V,v,hv⟩ := (h'.pull D.F).subTwisted (L := L.pull D.F) hz D.i D.c D.ses
  obtain ⟨W,hw,w⟩ := shade_det D.rank D.ses.left D.t
  refine ⟨ptMap D.f '' ((U ∩ V) ∩ W), ⟨_, ⟨⟨u,v⟩, (w K z).mpr g⟩, e⟩, ?_⟩
  apply Shade.descPresent p hy D.F ha
    (PerfectLocal.perfectPresentation p D.base).reduced
    D.closed D.onto D.onto_arr
  · apply (h.rational.add h'.rational).add
    rw [cls, ← map_nsmul]
    exact RealCoeff.rational_of _
  · rw [map_add, map_add, map_nsmul, pull_cls]
    convert (hu.add hv).add hw using 1
    abel
  · exact fun K _ _ _ y y' e hy => D.unique K y y' e ((w K y).mp hy.2)

section
variable [PerfectLocal p X] [PerfectLocal p G.arr]

public lemma Budget.diagram_shade
    (h : M.Budget p a) (h' : N.Budget p b)
    {x} (D : BudgetDiagram p M (N.tensor L.sheaf) x) :
    ∃ U, x ∈ U ∧ Shade (a + b + D.r • cls L) U := by
  exact Budget.diagram_shadePresent h h' (PerfectLocal.perfectPresentation p X)
    (PerfectLocal.perfectPresentation p G.arr).reduced D

end



variable [BudgetGraphAPI k p]
variable {K : Type} [Field K] [Algebra k K] [PerfectRing K p] {x : X (CommAlgCat.of k K)}

public lemma Budget.slopePresent
    (h : M.Budget p a) (h' : N.Budget p b)
    (hy : PerfectPresentation X) (ha : Reduced G.arr)
    (m : M ⟶ N.tensor L.sheaf) (hx : G.PrincipalPoint (point x ⊥))
    (hm : m.hom.appL x ≠ 0) :
    a + b + cls L ∈ G.weakAt (point x ⊥) := by
  obtain ⟨_,hr⟩ := h.rank
  obtain ⟨_,hr'⟩ := h'.rank
  obtain ⟨D⟩ := BudgetGraphAPI.diagram (p:=p) m hr (rank_twist hr' L) x hx hm
  obtain ⟨_,z,s⟩ := h.diagram_shadePresent h' hy ha D
  intro u hu
  have e := s.weakAt z u hu
  rw [map_add, map_add, map_nsmul, nsmul_eq_mul] at e
  rw [map_add, map_add]
  have hr : (1 : ℝ) ≤ D.r := by exact_mod_cast D.pos
  rcases le_total (u.eval (cls L)) 0 with l | l
  · linarith [mul_le_mul_of_nonpos_right hr l]
  · exact add_nonneg (add_nonneg (h.weak u) (h'.weak u)) l

section
variable [PerfectLocal p X] [PerfectLocal p G.arr]

public lemma Budget.slope
    (h : M.Budget p a) (h' : N.Budget p b)
    (m : M ⟶ N.tensor L.sheaf) (hx : G.PrincipalPoint (point x ⊥))
    (hm : m.hom.appL x ≠ 0) :
    a + b + cls L ∈ G.weakAt (point x ⊥) := by
  exact Budget.slopePresent h h' (PerfectLocal.perfectPresentation p X)
    (PerfectLocal.perfectPresentation p G.arr).reduced m hx hm

end


public lemma Funds.slopePresent
    {δ : ℝ} (h : M.Funds p a δ) (h' : N.Funds p b δ)
    (hy : PerfectPresentation X) (ha : Reduced G.arr) (hδ : 0 ≤ δ)
    (m : M ⟶ N.tensor L.sheaf) (hx : G.PrincipalPoint (point x ⊥))
    (hm : m.hom.appL x ≠ 0) :
    a + b + δ • cls L ∈ G.weakAt (point x ⊥) := by

  obtain ⟨s,hs,ws⟩ := h
  obtain ⟨t,ht,wt⟩ := h'
  rw [show a + b + δ • cls L =
      (a - δ • s) + (b - δ • t) + δ • (s + t + cls L) by
    rw [smul_add, smul_add]; abel]
  apply (G.weakAt _).add_mem
    ((G.weakAt _).add_mem (fun u _ => ws u) (fun u _ => wt u))
  exact (G.weakAt _).smul_mem hδ (hs.slopePresent ht hy ha m hx hm)


section
variable [PerfectLocal p X] [PerfectLocal p G.arr]

public lemma Funds.slope
    {δ : ℝ} (h : M.Funds p a δ) (h' : N.Funds p b δ) (hδ : 0 ≤ δ)
    (m : M ⟶ N.tensor L.sheaf) (hx : G.PrincipalPoint (point x ⊥))
    (hm : m.hom.appL x ≠ 0) :
    a + b + δ • cls L ∈ G.weakAt (point x ⊥) := by
  exact Funds.slopePresent h h' (PerfectLocal.perfectPresentation p X)
    (PerfectLocal.perfectPresentation p G.arr).reduced hδ m hx hm

end

end OAI.NumberTheory.Langlands.AG.EQC
