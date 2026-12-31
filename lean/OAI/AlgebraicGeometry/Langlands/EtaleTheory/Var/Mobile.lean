module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Motion
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pass
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicProper
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GoodSupport

/-!
# Motion via proper push
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open CategoryTheory NumberTheory.Langlands.AG Space Filter

set_option autoImplicit false

attribute [local instance] etaleCohomology

open Cohomology

variable {R : Type} [CommRing R] (X : Var R) (l : ℕ) [Fact l.Prime] (i : ℕ)

abbrev system := (Adic.unit l etale X.obj.left).image X.obj.hom i

omit [Fact l.Prime] in
def wand (g : End X.obj) : (X.system l i).Hom (X.system l i) :=
  (Adic.unit l etale X.obj.left).base X.obj.hom (𝟙 _) g.left X.obj.hom (Over.w g) i

section

variable (p : etale.Pt (spec R))

private abbrev canonMap :
    ((X.system l i).pt p).Q →ₗ[ℚ_[l]] space l i (pb X.obj.hom p.x) :=
  ((Adic.unit l etale X.obj.left).fiber X.obj.hom p i).Q

variable {X p}

private abbrev outMap (v : X.Vertex p) :
    ((X.system l i).pt p).Q →ₗ[ℚ_[l]] space l i v.U :=
  ((Adic.unit l etale X.obj.left).fiberTo X.obj.hom p v.top v.base v.sq.w i).Q

private lemma outMap_apply (v : X.Vertex p) (x) :
    outMap l i v x = act l i (pb.lift v.top v.base v.sq.w) (X.canonMap l i p x) := by
  unfold outMap Adic.fiberTo
  erw [Tower.Hom.comp_Q]
  rfl

variable {l} in
private lemma sqQ {A B C D : Tower l} {f : A.Hom B} {g : B.Hom D}
    {a : A.Hom C} {b : C.Hom D} (e : g.comp f = b.comp a) (x) : g.Q (f.Q x) = b.Q (a.Q x) := by
  have t := congrArg Tower.Hom.Q e
  rw [Tower.Hom.comp_Q,Tower.Hom.comp_Q] at t
  exact DFunLike.congr_fun t x

private lemma out_wand (v : X.Vertex p) (g : End X.obj)
    (h : v.U ⟶ v.U) (ht : h ≫ v.top = v.top ≫ g.left) (hb : h ≫ v.base = v.base) (x) :
    outMap l i v (((X.wand l i g).pt p).Q x) = act l i h (outMap l i v x) := by
  let r : pb X.obj.hom p.x ⟶ pb X.obj.hom p.x :=
    pb.lift (pb.fst .. ≫ g.left) (pb.snd ..)
      (by rw [Category.assoc,Over.w]; exact pb.condition ..)
  have e : X.canonMap l i p (((X.wand l i g).pt p).Q x) =
      act l i r (X.canonMap l i p x) := by
    have t := ((Adic.unit l etale X.obj.left).fiber_base
      X.obj.hom (𝟙 _) g.left X.obj.hom (Over.w g) p i)
    erw [Adic.fiberTo] at t
    have j := sqQ t x
    exact j
  let b := pb.lift _ _ v.sq.w
  have he : b ≫ r = h ≫ b := (pb.isPullback ..).hom_ext ht.symm hb.symm
  rw [outMap_apply,outMap_apply,e,← LinearMap.comp_apply,← act_comp,he,act_comp]
  rfl

variable [ProperBC] (inv : InvertibleOn (spec R) l)

def Vertex.identification (v : X.Vertex p) (inv : InvertibleOn (spec R) l) :
    ((X.system l i).pt p).Q ≃ₗ[ℚ_[l]] space l i v.U :=
  LinearEquiv.ofBijective (outMap l i v)
    (((ProperBC.adic X.proper inv _).to p _ _ v.sq i).Q)

lemma Vertex.identification_pass {q} (v : X.Vertex p) (u : X.Vertex q)
    (a : p.Step q) (h : u.U ⟶ v.U)
    (ht : h ≫ v.top = u.top) (hb : h ≫ v.base = u.base ≫ a.σ) (x) :
    u.identification l i inv (((X.system l i).pass a).Q x) =
      act l i h (v.identification l i inv x) := by
  have t := ((Adic.unit l etale X.obj.left).fiberTo_pass
    X.obj.hom a _ _ v.sq.w _ _ u.sq.w h ht hb i)
  erw [Adic.move_const,Adic.id_H] at t
  exact sqQ (a := (Adic.unit l etale _).fiberTo _ p _ _ v.sq.w i)
    (b := (Adic.unit l etale _).pullH h i) t x

end

section

variable [ProperAdic]

lemma system_good (inv : InvertibleOn (spec R) l) : (X.system l i).Good :=
  (Adic.good_unit ..).image X.proper inv _

variable [ProperBC]

def motion (inv : InvertibleOn (spec R) l) (h : (X.system l i).Lisse) :
    X.Motion l i where
  V p := ModuleCat.of _ ((X.system l i).pt p).Q
  tr a := LinearEquiv.ofBijective _ (h.via_bijective a).Q
  trans a b x := DFunLike.congr_fun (Tower.Hom.comp_Q (h.via b) (h.via a)) x
  continuous p x f := h.continuous ((X.system_good l i inv).fg p) x f
  endo g p := ((X.wand l i g).pt p).Q
  nat g _ _ a x := h.natural_Q h a (X.wand l i g) x
  fibre v := v.identification l i inv
  endo_fibre g _ v r ht hb x := out_wand l i v g r ht hb x
  hop_fibre v u w e r ht hb x := v.identification_pass l i inv u ⟨w,e⟩ r ht hb x

end

private lemma dense_shrink {A : CommAlgCat.{0} ℤ} [IsDomain A] [IsNoetherianRing A]
    {P : PullPredicate (Spec A)} (h : Stratified P) :
    ∃ d : A, d ≠ 0 ∧ ∀ (B : CommAlgCat.{0} ℤ) (f : A ⟶ B),
      IsUnit (f d) → P (Spec.map f) := by
  obtain ⟨C,_,_,v,hv,good⟩ := h (𝟙 (Spec A))
  let t : (Spec C).Pt := (ptSpec C).symm (⟨⊥,inferInstance⟩)
  let p := ptSpec A (ptMap v t)
  let y : (Spec A) A := 𝟙 A
  have eq : point y p = ptMap v t := (ptSpec A).left_inv _
  obtain ⟨d,hd,s⟩ := hv.near (y:=y) (p:=p) ⟨t,eq.symm⟩
  refine ⟨d, fun e => hd (e ▸ p.asIdeal.zero_mem), ?_⟩
  intro B f u
  obtain ⟨x,hx⟩ := s f u
  have w : ofPoint x ≫ v = Spec.map f := by
    rw [ofPoint_comp,hx]
    rfl
  rw [← w]
  exact good _

theorem mobile [ProperAdic] [ProperBC] : Mobile where
  shrink {R} _ _ _ X l _ i hl := by
    have inv : InvertibleOn (spec R) l := .onSpec hl
    obtain ⟨d,ne,h⟩ := dense_shrink (X.system_good l i inv).stratified
    refine ⟨d,ne,?_⟩
    intro S _ _ _ f hs Y b
    have inv' := inv.pull (sp f)
    refine ⟨Y.motion l i inv' ?_⟩
    have hz : ((X.system l i).pull (sp f)).Lisse :=
      h _ (CommAlgCat.ofHom f.toIntAlgHom) hs
    have bc := ProperBC.base_adic X.proper inv' (Adic.unit l etale _) b.sq i
    exact fun n => (hz n).of_bijective _ (bc.bijective_symm n)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
