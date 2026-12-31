module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Motion
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.BC
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Residue
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.AIC
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Strict
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Galois

/-!
# Specialization

Equivariant journeys through the spectrum of the integers in the
algebraic closure of the completion.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open NumberTheory.Langlands

open CategoryTheory Site IsLocalRing

set_option autoImplicit false

section

variable {A B : Spc} (p q : etale.Pt A)
  (a : Journey p q) (g : A ⟶ A)
  (w : etale.space p.probe ⟶ etale.space p.probe)
  (z : etale.space q.probe ⟶ etale.space q.probe)

private lemma unique_path [Subsingleton (Journey p (q.map g))]
    (ep : w ≫ p.x = p.x ≫ g) (eq : z ≫ q.x = q.x ≫ g)
    (f h : A ⟶ B) (e : g ≫ f = h) d k :
    (hop (p.map f) (p.map h) w d).trans (a.push h) =
      (a.push f).trans (hop (q.map f) (q.map h) z k) := by
  subst h
  have u : (hop p (p.map g) w ep).trans (a.push g) = a.trans (hop q (q.map g) z eq) :=
    Subsingleton.elim ..
  have v : ((hop p (p.map g) w ep).push f).trans ((a.push g).push f) =
      (a.push f).trans ((hop q (q.map g) z eq).push f) :=
    congrArg (fun j => Journey.push j f) u
  erw [hop_push,hop_push] at v
  exact v

private lemma unique_carries [Subsingleton (Journey p (q.map g))]
    (ep : w ≫ p.x = p.x ≫ g) (eq : z ≫ q.x = q.x ≫ g)
    (f : A ⟶ B) (e : g ≫ f = f) :
    ∃ d k, Carries (a.push f) (hop _ _ w d) (hop _ _ z k) :=
  ⟨(by change w ≫ p.x ≫ f = p.x ≫ f; rw [← Category.assoc,ep,Category.assoc,e]),
    (by change z ≫ q.x ≫ f = q.x ≫ f; rw [← Category.assoc,eq,Category.assoc,e]),
    unique_path p q a g w z ep eq f f e _ _⟩

end

variable {F : Type} [Field F] [NumberField F] {R : Stage F} {v : FinPlace F}

namespace Landing

variable (d : Landing R v)

private lemma via_mid (paths : ∀ p q : etale.Pt (spec (integers (L v))),
      Nonempty (Journey p q) ∧ Subsingleton (Journey p q)) :
    ∃ a : Journey (visit R.inc (AlgClosure F)) (visit d.red (resField (L v))),
    ∀ σ : AbsGal v.Comp, Carries a (turn _ (v.loc.galMap σ)) (turn _ (residueGal _ _ σ)) := by
  let p := node (algebraMap (integers (L v)) (L v))
  let q := node (residue (integers (L v)))
  let f := sp d.mid
  obtain ⟨a⟩ := (paths p q).1
  let a₀ := hop (visit R.inc (AlgClosure F)) (p.map f)
    (sp v.loc.bar) (congrArg sp d.inc_bar)
  let a₁ := hop (q.map f) (visit d.red (resField (L v)))
    (𝟙 _) (congrArg sp d.red_bar.symm)
  refine ⟨(a₀.trans (a.push f)).trans a₁, fun σ => ?_⟩
  let g : integers (L v) →+* integers (L v) := integers.gal _ _ σ
  let w : L v →+* L v := σ
  let z : resField (L v) →+* resField (L v) := residueGal _ _ σ
  have hp : w.comp (algebraMap _ _) = (algebraMap _ _).comp g :=
    RingHom.ext (fun x => (integers.coe_gal ..).symm)
  have hq : z.comp (residue _) = (residue _).comp g :=
    RingHom.ext (fun x => residueGal_residue ..)
  have := (paths p (q.map (sp g))).2
  obtain ⟨d₁,d₂,u⟩ := unique_carries p q a (sp g) (sp w) (sp z)
    (congrArg sp hp) (congrArg sp hq) f (congrArg sp (d.gal_mid σ))
  refine Carries.trans (Carries.trans ?_ u) ?_
  · unfold a₀ turn
    have e : v.loc.bar.comp (v.loc.galMap σ) = w.comp v.loc.bar :=
      RingHom.ext (v.loc.bar_galMap σ)
    exact carries_hop _ _ _ _ _ _ _ _ (congrArg sp e)
  · unfold a₁ turn
    exact carries_hop _ _ _ _ _ _ _ _ rfl

end Landing

open Landing

variable [Concrete]

private lemma path (v : FinPlace F) (p q : etale.Pt (spec (integers (L v)))) :
    Nonempty (Journey p q) ∧ Subsingleton (Journey p q) := by
  have : StrictLocal (integers (L v)) :=
    StrictLocal.of_aic (L v) Subtype.val_injective (fun z h =>
      ⟨⟨z,(integers.isIntegral_iff z).mp h⟩,rfl⟩)
  exact StrictLocal.journeys p q

variable [Cohomology] [FiniteDimensionality]

private lemma Model.specialize {X : Var F} {g : End X.obj} (m : Model X g R)
    {l : ℕ} [Fact l.Prime] {i : ℕ} (u : m.var.Motion l i)
    (d : Landing R v) [NeZero (l : resField (L v))]
    {Y : Var (resField v.Comp)} (b : m.var.BaseOver d.red Y) :
    X.Specializes g l i v Y (b.lift m.endo) (resField (L v)) := by
  obtain ⟨a,c⟩ := via_mid d (path v)
  refine specializes
    ((u.identify m.over _).symm.trans ((u.tr a).trans (u.identify b _))) ?_ ?_
  · intro σ
    exact (u.identify_gal m.over _).symm.trans
      ((u.conjugate a _ _ (c σ)).trans (u.identify_gal b _))
  · exact (u.identify_endo m.over _ _ _ m.commute).symm.trans
      ((u.nat _ a).trans (u.identify_endo b _ _ _ (b.lift_top _)))

public theorem hasSpecializations [Spread] [Mobile] : HasSpecializations where
  almost X i g l _ l' _ := by
    obtain ⟨R,m,hl,hl',⟨u⟩,⟨u'⟩⟩ := moving_model X g i l l'
    refine (eventually_landing R).mono ?_
    rintro v ⟨d⟩
    have := d.neZero hl
    have := d.neZero hl'
    let b := m.var.changeOver d.red
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,v.resCard_comp,m.specialize u d b,m.specialize u' d b⟩

omit [Cohomology] [FiniteDimensionality] in
private lemma continuous_turn (K : Type) [Field K] :
    Continuous (fun σ : AbsGal K => turn (RingHom.id K) σ) := by
  exact continuous_galJourney K (AlgClosure K)

public theorem geometricBC [Mobile] : GeometricBC where
  continuous {K} _ _ X l _ i x f := by
    obtain ⟨m⟩ := field_motion X l i
    let b := BaseOver.same X
    let e := m.identify b (AlgClosure K)
    obtain ⟨y,rfl⟩ := e.surjective x
    refine ((m.continuous _ y (f.comp e.toLinearMap)).comp (continuous_turn K)).congr ?_
    exact fun σ => congrArg f (m.identify_gal b σ y)
  bijective {K} _ _ _ _ _ _ {X Y f} b l _ i := by
    obtain ⟨m⟩ := field_motion X l i
    let v := (BaseOver.same X).vertex X
    let v' := b.vertex X
    let a := hop (node (RingHom.id K)) (node f) (sp f) rfl
    have h : ⇑(Cohomology.act l i b.top) =
        (m.fibre v') ∘ (m.tr a) ∘ (m.fibre v).symm := by
      funext x
      obtain ⟨y,rfl⟩ := (m.fibre v).surjective x
      simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
      exact (m.hop_fibre v v' (sp f) rfl b.top rfl b.sq.w y).symm
    rw [h]
    exact (m.fibre v').bijective.comp ((m.tr a).bijective.comp (m.fibre v).symm.bijective)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
