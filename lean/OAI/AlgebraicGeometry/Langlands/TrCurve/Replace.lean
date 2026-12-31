module
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Immersion
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBeam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Border
import OAI.NumberTheory.Langlands.AG.Finite
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Extension
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inflate
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GoodSupport
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicProper

/-!
Lattice replacement for open equations.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {ℓ : ℕ} [Fact ℓ.Prime] {S : Site} {X Y U : Spc}

lemma pt_multiple {A : Adic ℓ S X} (p : S.Pt X) (b : A.Hom A) (n : ℕ) :
    ((n • b).pt p).Q = n • (b.pt p).Q :=
  let f : A.Hom A →+ Module.End ℚ_[ℓ] (A.pt p).Q :=
    .mk' (fun g => (g.pt p).Q) fun g f => Tower.Hom.add_Q (g.pt p) (f.pt p)
  map_nsmul f _ _

lemma replace_multiple {p : S.Pt X} (path : S.PathBase X)
    {B : Adic ℓ S X} (l : B.Lisse) (t : (B.pt p).FG) (b : B.Hom B) :
    ∃ (A : Adic ℓ S X), A.Lisse ∧ A.Sound ∧ ∃ (a : A.Hom A) (f : A.Hom B) (k : ℕ),
      f.QIso ∧ f.comp a = ((ℓ^k : ℕ) • b).comp f := by
  have := t.Q
  obtain ⟨A,L,s,e,w⟩ := Adic.realize path (l.rep p) (l.continuous_rep t)
  let r := e.symm.toLinearMap.comp ((b.pt p).Q.comp e.toLinearMap)
  have er (x) : e (r x) = (b.pt p).Q (e x) := e.apply_symm_apply _
  have rw' (g) (x) : L.rep p g (r x) = r (L.rep p g x) := by
    apply e.injective
    rw [w,er,er,w]
    exact l.natural_Q l g b _
  obtain ⟨k,a,ha⟩ := L.full_Q L path (s p) (s p).fg r rw'
  obtain ⟨m,F,hF,hm⟩ := (s p).lift_Q t e.toLinearMap
  obtain ⟨f,hf⟩ := L.full l path F (fun g => hm _ _ fun x => (w g x).symm)
  refine ⟨A,L,s,a,f,k,fun q => L.bijective_Q l (path.route p q) f ?_,?_⟩
  · rw [hf,hF]
    exact (Tower.pow_smul_bijective ℓ _ m).comp e.bijective
  · apply L.faithful l path p
    change (f.pt p).comp (a.pt p) = (((ℓ^k : ℕ) • b).pt p).comp (f.pt p)
    rw [hf]
    symm
    refine hm _ _ fun x => ?_
    rw [pt_multiple,ha, LinearMap.smul_apply, LinearMap.smul_apply,map_nsmul]
    exact congrArg ((ℓ^k : ℕ) • ·) (er x).symm

namespace Clock

section
variable (c : Clock S Y) (g : X ⟶ Y)

lemma trace_add (B : Adic ℓ S Y) (a b : B.Hom B) :
    c.trace B (a+b) = c.trace B a + c.trace B b :=
  by
    rw [trace, show c.action B (a+b) = c.action B a + c.action B b from rfl,
      Tower.Hom.add_Q, map_add]; rfl

lemma globalTrace_add (A : Adic ℓ S X) (a b : A.Hom A) :
    c.globalTrace g A (a+b) = c.globalTrace g A a + c.globalTrace g A b := by
  simp only [globalTrace, Adic.Hom.add_image, trace_add]
  abel

variable [Finite (c.Fixed g)]

lemma localTrace_add (A : Adic ℓ S X) (a b : A.Hom A) :
    c.localTrace g A (a+b) = c.localTrace g A a + c.localTrace g A b := by
  let := Fintype.ofFinite (c.Fixed g)
  simp only [localTrace,finsum_eq_sum_of_fintype, trace_add, Finset.sum_add_distrib]

lemma open_of_multiple {j : U ⟶ X} (h : S.Embedded j)
    (A : Adic ℓ S U) (a : A.Hom A) {n : ℕ} (hn : n ≠ 0) :
    c.OpenEquation g h A (n • a) ↔ c.OpenEquation g h A a := by
  let ext : A.Hom A →+ (A.extend h).Hom (A.extend h) :=
    .mk' _ (Adic.Hom.add_extend h)
  let L := AddMonoidHom.mk' _ (c.globalTrace_add g (A.extend h))
  let R := AddMonoidHom.mk' _ (c.localTrace_add g (A.extend h))
  change L (ext _) = R (ext _) ↔ L (ext a) = R (ext a)
  rw [map_nsmul,map_nsmul,map_nsmul,nsmul_right_inj hn]

end

variable (c : Clock etale Y) (g : X ⟶ Y) [IsScheme Y] [ProperAdic]
  (proper : Proper g) (inv : InvertibleOn Y ℓ)
include proper inv

lemma equation_qiso {A B : Adic ℓ etale X} {a : A.Hom A} {b : B.Hom B}
    (ga : A.Good) (gb : B.Good)
    {f : A.Hom B} (e : f.QIso) (w : f.comp a = b.comp f) :
    c.Equation g A a ↔ c.Equation g B b :=
  c.equation_eq g w e (fun i => e.image proper inv ga gb i _)

lemma open_of_lattice [Finite (c.Fixed g)] {j : U ⟶ X} (h : etale.Embedded j)
    (imm : Immersion j) (path : etale.PathBase U) (p : etale.Pt U)
    (ok : ∀ (A : Adic ℓ etale U), A.Lisse → A.Sound →
      ∀ a, c.OpenEquation g h A a)
    {B : Adic ℓ etale U} (l : B.Lisse) (gb : B.Good) (b : B.Hom B) :
    c.OpenEquation g h B b := by
  obtain ⟨A,la,sa,a,f,k,q,w⟩ := replace_multiple path l (gb.fg p) b
  rw [← c.open_of_multiple g h B b (pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero)]
  apply (c.equation_qiso g proper inv ((la.good sa).extend imm h)
    (gb.extend imm h) (q.extend h) _).mp (ok A la sa a)
  rw [← Adic.Hom.comp_extend,w,Adic.Hom.comp_extend]

lemma bounds_of_good {A : Adic ℓ etale X} (ga : A.Good) : c.Bounds g A where
  pt := ga.finite
  fg := ga.fg
  image i := (ga.image proper inv i).finite c.p
  limit i := (ga.image proper inv i).fg c.p

def Low (ℓ : ℕ) [Fact ℓ.Prime] (c : Clock etale Y) (g : X ⟶ Y) : Prop :=
  ∀ (A : Adic ℓ etale X), A.Good →
    ∀ i > 2, Subsingleton ((A.image g i).pt c.p).Q

lemma localize [Finite (c.Fixed g)] [IsIso c.turn.σ] [IntegralBC]
    {j : U ⟶ X} (hj : OpenImm j) {Z : Spc} {i : Z ⟶ X} (hi : ClosedImm i)
    (complement : (Set.range (ptMap j))ᶜ = Set.range (ptMap i))
    (finite : FiniteMap (i ≫ g)) (low : Low ℓ c g)
    {B : Adic ℓ etale X} (gb : B.Good) (b : B.Hom B) :
    c.Equation g B b ↔
      c.OpenEquation g (open_border hj) (B.pull j) (b.pull j) := by
  have := proper.finiteType.representable.scheme
  have gi := gb.pull i
  have gc := gi.image hi.finiteMap.proper (inv.pull g) 0
  have closed : c.Equation g _ ((b.pull i).image i 0) :=
    (c.equation_finite_push g hi.finiteMap _ _ gc.fg).mpr
      (c.equation_finite finite _ _ ((gi.image finite.proper inv 0).fg c.p))
  have ch : etale.Chart j := etChart hj.etale
  have cover (p : etale.Pt X) : p.Hit j ↔ ¬ p.Hit i := by
    rw [hit_immersion hj.immersion, hit_immersion hi.immersion, ← complement]
    simp
  have ga := gb.cut hj.immersion ch
  rw [← c.cut_equation g _ ch B b]
  exact equation_of_ses ((closed_border hi).localization_adic B ch cover)
    (b.uncut ch) (b.sendTo i).symm
    (c.bounds_of_good _ proper inv ga)
    (c.bounds_of_good _ proper inv gb)
    (c.bounds_of_good _ proper inv gc)
    (low _ ga _ (by decide)) closed

lemma low_finite [IntegralBC] (low : Low ℓ c g) {f : U ⟶ X} (hf : FiniteMap f) :
    Low ℓ c (f ≫ g) := by
  intro A ga i hi
  have := proper.finiteType.representable.scheme
  have := low _ (ga.image hf.proper (inv.pull g) 0) i hi
  exact (((IntegralBC.acyclic_adic hf.integralMap A).composeImage g i).pt c.p).Q.2.subsingleton

omit proper [ProperAdic] in
lemma low_lyn [LynBeam] : Low ℓ c (Lyn.π Y) :=
  fun A ga i hi => Tower.subsingleton_Q fun n =>
    (LynBeam.line inv (A.killed n) (ga.constructible n) i).vanish hi _

end Clock
end OAI.AlgebraicGeometry.Langlands.TrCurve
