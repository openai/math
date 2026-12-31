module

import OAI.NumberTheory.Langlands.FRep.ScalarBasic

public import OAI.NumberTheory.Langlands.BlochKato.GCC.RenderPlay
public import OAI.NumberTheory.Langlands.BlochKato.GCC.PALift
import OAI.NumberTheory.Langlands.BlochKato.GCC.Playbook

/-!
# Projective lifting across the factory

A weighted geometric Wall has TabProjective if the arithmetic-side
property ArithProjective holds. First rewrite that property over ℂ
via semilinear equivalences. To transfer it, work with algebraic
representations of the level groups (over all finite extensions).
Given an action on End on the west side, extend it to an algebraic
representation of the level group. The EndFixed tests are equivalent
on restriction along either dense map (east or west), and this is
still true on field extension by compatibility of level groups.
Thus solve on the east side, and repeat to transfer the lift back
(including the linHom identity).
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


open FRep LAG

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section Scalar
omit [PeriodRings]

variable {k l : Type} [Field k] [Field l] {σ : k ≃+* l}
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module l W]
variable {S : Type*} [Group S]

variable (e : V ≃ₛₗ[(σ : k →+* l)] W)

def reline (α : Representation k S V) : Representation l S W :=
  e.conjRingEquiv.toRingHom.toMonoidHom.comp α

lemma reline_apply (α : Representation k S V) (s) :
    reline e α s = e.conj (α s) := rfl

lemma reline_iso [FiniteDimensional k V] [FiniteDimensional l W]
    (α : Representation k S V) :
    ((FRep.of α).map (σ : k →+* l)).Iso (.of (reline e α)) := by
  apply iso_map_of_isBC e.toLinearMap
  · intro s x
    show e _ = e.conj (α s) (e x)
    simp
  · intro _ _ _ g
    refine ⟨g.comp e.symm.toLinearMap, by simp, fun h hh => ?_⟩
    ext x
    simpa using hh (e.symm x)

lemma reline_back (α : Representation k S V) :
    reline e.symm (reline e α) = α :=
  MonoidHom.ext fun _ => e.conj_symm_conj _


lemma reline_hom (ρ : Representation k S V) :
    reline e.conj (ρ.linHom ρ) = (reline e ρ).linHom (reline e ρ) := by
  ext g f x
  show e (ρ g ((e.conj.symm f) (ρ g⁻¹ (e.symm x)))) =
    e.conj (ρ g) (f (e.conj (ρ g⁻¹) x))
  rfl

lemma EndFixed.relined {G : Type} [Group G]
    {α : Representation k G (Module.End k V)}
    (h : EndFixed α) : EndFixed (reline e.conj α) := by
  have a g f : reline e.conj α g (e.conj f) = e.conj (α g f) := by simp [reline_apply]
  have m (f f' : Module.End k V) :
      e.conj (f * f') = e.conj f * e.conj f' :=
    map_mul e.conjRingEquiv _ _
  constructor
  · intro g f f'
    obtain ⟨f,rfl⟩ := e.conj.surjective f
    obtain ⟨f',rfl⟩ := e.conj.surjective f'
    rw [← m, a, a, a, h.1, m]
  · intro f hf
    obtain ⟨f,rfl⟩ := e.conj.surjective f
    obtain ⟨c,rfl⟩ := h.2 f fun g => e.conj.injective ((a g f).symm.trans (hf g))
    exact ⟨σ c, by rw [e.conj.map_smulₛₗ, show e.conj 1 = 1 from e.conj_id]; rfl⟩

variable (σ V)

lemma exists_space [FiniteDimensional k V] :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module l W) (_ : FiniteDimensional l W),
      Nonempty (V ≃ₛₗ[(σ : k →+* l)] W) := by
  let I := Fin (Module.finrank k V)
  let f : (I → k) ≃ₛₗ[(σ : k →+* l)] (I → l) := {
    toFun x i := σ (x i)
    invFun x i := σ.symm (x i)
    map_add' _ _ := funext fun i => map_add σ _ _
    map_smul' _ _ := funext fun i => map_mul σ _ _
    left_inv _ := funext fun i => σ.symm_apply_apply _
    right_inv _ := funext fun i => σ.apply_symm_apply _ }
  exact ⟨_,inferInstance,inferInstance,inferInstance,
    ⟨(Module.finBasis k V).equivFun.trans f⟩⟩

end Scalar

variable {F : Type} [Field F] [NumberField F]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [GeoAPI]

lemma original_projective (ha : ArithProjective p)
    (α : Representation ℂ (AbsGal F) (Module.End ℂ V))
    (h : Original ι (.of α)) (one : EndFixed α)
    (allE : ∀ {E : Type} [Field E] [NumberField E] (f : ClosureHom F E),
      EndFixed (α.comp f.galMap.toMonoidHom)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (f : ClosureHom F E) (ρ : Representation ℂ (AbsGal E) V),
      Original ι (.of ρ) ∧ ρ.linHom ρ = α.comp f.galMap.toMonoidHom := by
  obtain ⟨W,_,_,_,⟨e⟩⟩ := exists_space ι.symm V
  obtain ⟨E,_,_,f,ρ,r,a⟩ := ha (reline e.conj α)
    (Eligible.iso h (reline_iso e.conj α))
    (one.relined e)
    (fun f => (allE f).relined e)
  refine ⟨_,_,_,f,reline e.symm ρ,
    ((original_map (ι := ι)).mpr r).iso (reline_iso e.symm ρ),?_⟩
  erw [← reline_hom,a]
  exact reline_back e.conj (α.comp f.galMap.toMonoidHom)

omit [PeriodRings] [GeoAPI] in
lemma EndFixed.transport {U : Type*} [Group U] [Coord ℂ U]
    {G H : Type} [Group G] [Group H] {f : G →* U} {g : H →* U}
    (df : ZDense ℂ (Set.range f)) (dg : ZDense ℂ (Set.range g))
    {α : Representation ℂ U (Module.End ℂ V)}
    (a : (FRep.of α).Algebraic) (h : EndFixed (α.comp f)) :
    EndFixed (α.comp g) := by
  have r (x) : Regular ℂ (fun u => α u x) :=
    regular_linear_iff.mpr fun p => a x p
  constructor
  · intro t x y
    exact congrFun (df.ext (r (x*y)) ((r x).mul_end (r y))
      (by rintro _ ⟨s,rfl⟩; exact h.1 s x y)) (g t)
  · intro x hx
    apply h.2
    intro s
    exact congrFun (dg.ext (r x) (regular_const (y := x))
      (by rintro _ ⟨t,rfl⟩; exact hx t)) (f s)

namespace Factory.Tour

variable [IndGeomAPI]
variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
    {u : Tour ι G} (e : ClosureHom ℚ F)
    {D : Wall ι G} (h : u.Exhibits D.toDisplay)

include h

lemma extend_algebraic (Y : FRep ℂ (KF G e)) (c : Y.IsContinuous) :
    ∃ α : Representation ℂ (level ι e) Y,
      (FRep.of α).Algebraic ∧ α.comp (u.west e) = Y.ρ ∧
      Original ι ((FRep.of α).comp (east ι e)) := by
  have p : Play ι D.label := ⟨Wall.accurate h,D.separates_label⟩
  obtain ⟨X,x,i⟩ := p.onto e Y c
  rw [Wall.label_comp e h x] at i
  let s := slot ι X x
  obtain ⟨α,r,a⟩ := dense_extend (u.west_dense e) (render_algebraic e s) i.symm.embeds
  have b : (FRep.of α).comp (u.west e) = Y := congrArg FRep.of (MonoidHom.ext a)
  have j : (render e s).Iso (FRep.of α) :=
    (dense_iso (u.west_dense e) (render_algebraic e s) r).mp (by rw [b]; exact i)
  refine ⟨α,r,MonoidHom.ext a,?_⟩
  apply Original.iso _ (j.comp _)
  rw [render_comp]
  exact s.property

omit h [PeriodRings] [GeoAPI] [IndGeomAPI] [FiniteDimensional ℂ V] in
lemma lin_restrict {X Y : Type*} [Group X] [Group Y] (f : X →* Y)
    (ρ : Representation ℂ Y V) :
    (ρ.linHom ρ).comp f = Representation.linHom (ρ.comp f) (ρ.comp f) := by
  ext g l v
  show ρ (f g) (l (ρ (f g)⁻¹ v)) = ρ (f g) (l (ρ (f g⁻¹) v))
  rw [map_inv f]

variable {E : Type} [Field E] [NumberField E]

omit h [IndGeomAPI] in
lemma west_square (u : Tour ι G) (f : ClosureHom F E) :
    (u.move (MotionArc.incl (ι := e) G f rfl)).comp (u.west _) =
      (u.west _).comp (MotionArc.incl G f rfl).mapK.toMonoidHom :=
  MonoidHom.ext fun _ => u.move_west _ _

omit h [IndGeomAPI] [NumberField F] [NumberField E] in
lemma east_square (u : Tour ι G) (f : ClosureHom F E) :
    (u.move (MotionArc.incl (ι := e) G f rfl)).comp (east ι _) =
      (east ι _).comp f.galMap.toMonoidHom :=
  MonoidHom.ext fun _ => u.move_incl _ _ _

theorem projective (ha : ArithProjective p) : TabProjective G := by
  intro F _ _ e V _ _ _ α c o g
  obtain ⟨β,b,k,x⟩ : ∃ β : Representation ℂ (level ι e) (Module.End ℂ V),
      (FRep.of β).Algebraic ∧ β.comp (u.west _) = α ∧
      Original ι ((FRep.of β).comp (east ι _)) :=
    extend_algebraic e h (FRep.of α) c
  subst α
  have one := o.transport (u.west_dense e) (east_dense ι e) b
  have allE {E : Type} [Field E] [NumberField E] (f : ClosureHom F E) :
      EndFixed ((β.comp (east ι e)).comp f.galMap.toMonoidHom) := by
    rw [MonoidHom.comp_assoc,← east_square e u f, ← MonoidHom.comp_assoc]
    apply EndFixed.transport (u.west_dense _) (east_dense ι _)
      (b.comp _ (u.regular_move _))
    rw [MonoidHom.comp_assoc,west_square e u f]
    exact g f
  obtain ⟨E,_,_,f,ρ,r,j⟩ := original_projective ha _ x one allE
  let a := MotionArc.incl (ι := e) G f rfl
  let t : Slot ι E := ⟨.of ρ,r⟩
  obtain ⟨Y,y,n⟩ : ∃ Y : Representation ℂ (level ι (f.comp e)) V,
      (FRep.of Y).Algebraic ∧ ∀ σ, Y (east ι _ σ) = ρ σ :=
    exists_render (f.comp e) t
  have m : Y.comp (east ι _) = ρ := MonoidHom.ext n
  have east_eq : (Y.linHom Y).comp (east ι _) =
      (β.comp (u.move a)).comp (east ι _) := by
    rw [lin_restrict,m,j, MonoidHom.comp_assoc,← east_square e u f]; rfl
  have eq : Y.linHom Y = β.comp (u.move a) :=
    DFunLike.coe_injective ((east_dense ι _).ext (y.linHom y).regular
      (b.comp _ (u.regular_move _)).regular
      (by rintro _ ⟨σ,rfl⟩; exact DFunLike.congr_fun east_eq σ))
  refine ⟨_,_,_,f,Y.comp (u.west _),fun v l =>
    (y v l).continuous.comp (u.continuous_west _),?_⟩
  rw [← lin_restrict,eq,MonoidHom.comp_assoc,west_square e u f]; rfl

end Factory.Tour

open Factory
variable [IndGeomAPI] [CompactAPI]
variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]

public theorem Wall.tabProjective (D : Wall ι G) (m : D.toDisplay.Framed .weighted)
    (ha : ArithProjective p) : TabProjective G := by
  obtain ⟨_,h⟩ := exists_tour m
  exact Tour.projective h ha

end OAI.NumberTheory.Langlands.BlochKato.GCC
