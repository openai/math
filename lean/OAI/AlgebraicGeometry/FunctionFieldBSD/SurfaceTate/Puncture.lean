module
import OAI.NumberTheory.Transcendence.Deep.Lisse.Near
import OAI.NumberTheory.Transcendence.Deep.Et.Detect

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Family
import all OAI.NumberTheory.Transcendence.PeriodRelations.EtaleTrace

/-!
# Extension over one closed point when restriction constant
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence


open Function

namespace Puncture

variable {S : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k]
  (M : AbSh.{_,1} (EtSite S))
  (u : Sp k ⟶ S) [IsClosedImmersion u]
  (z : (Sp k).GeomPt)
  [EtIntegralBC.{1}]

lemma mark :
    ∃ (B : AbSh.{_,1} (EtSite S)) (m : M.Hom B),
      (∀ x, x.center ∉ Set.range u → Subsingleton (B.stalk x)) ∧
      Function.Injective (m.app (z.push u)) ∧
      ∀ v : B.stalk (z.push u), ∃ s : B.Sections, s (z.push u) () = v := by
  let f := EtSite.map u
  let A := f.pullCx (M.single 0)
  let a := f.adjoint (f.pullCxArrow (M.single 0)) rfl
  refine ⟨_,(a.term 0).comp (AbSh.single.mk 0 M),
    fun x h => EtIntegralBC.outside u A h 0, ?_, ?_⟩
  · have t : ((f.counitCx A).comp a.arrow).IsPull := by
      rw [Geom.counit_adjoint]
      exact fun _ _ => bijective_id
    have i : Function.Injective ((a.term 0).app (z.push u)) :=
      Injective.of_comp (f := ((f.counitCx A).app z).f 0) (t z 0).injective
    refine i.comp (f := (AbSh.single.mk 0 M).app (z.push u)) (fun _ _ h => ?_)
    exact congrArg Cx.single.val h
  · intro v
    obtain ⟨b,hb⟩ := (A.globalEval_bijective (isStrictCenter_field _).etCenter 0).surjective
      (((f.counitCx A).app z).f 0 v)
    exact ⟨(f.globalToPush A).f 0 b, (EtIntegralBC.counit u A z 0).injective
      ((Cx.Hom.congr_f (f.counit_pushToStalk A z) b).trans hb)⟩

lemma bridge {C : Type*} (a : ∀ x, M.stalk x → C)
    (ha : M.sheets.Map (Sheets.const _ _) a)
    (bij : ∀ x, x.center ∉ Set.range u → Bijective (a x)) (v : M.stalk (z.push u)) :
    ∃ s : M.Sections, s (z.push u) () = v := by
  obtain ⟨B,m,out,inj,surj⟩ := mark M u z
  obtain ⟨t,ht⟩ := surj (m.app _ v)
  have center (x : S.GeomPt) (hx : x.center ∈ Set.range u) :
      x.center = (z.push u).center := by
    rw [OverPoint.center_push]
    obtain ⟨y,e⟩ := hx
    exact e.symm.trans (congrArg u (Subsingleton.elim ..))
  refine ((m.map.pair ha).exists_map ?_
    (t.map.pair (Sheets.map_const _ fun _ => a _ v)) ?_).imp
      (fun _ hs => inj ((Prod.mk.inj (hs _ ())).1.trans ht))
  · intro x _ r w h
    by_cases hx : x.center ∈ Set.range u
    · apply ((Site.Gen.isIso_ofCenter (center x hx)).act_bijective _).injective
      apply inj
      rw [← Site.Gen.act_map _ m.map, ← Site.Gen.act_map _ m.map, (Prod.mk.inj h).1]
    exact (bij x hx).injective (Prod.mk.inj h).2
  · intro x _
    by_cases hx : x.center ∈ Set.range u
    · let g := Site.Gen.ofCenter (center x hx).symm
      exact ⟨g.act M.sheets v, Prod.ext
        ((g.act_map m.map v).symm.trans (ht ▸ g.act_global t.isGlobal))
        ((g.act_map ha v).symm.trans (g.act_const _))⟩
    obtain ⟨w,e⟩ := (bij x hx).2 (a _ v)
    exact ⟨w,Prod.ext ((out x hx).elim ..) e⟩
end Puncture

/-- Global frame indexed by an ordinary type. -/
@[expose] public def Split {S : Site} {A : S.pt → Type*} (a : Sheets A) : Prop :=
  ∃ (I : Type) (f : ∀ x, I → A x), (Sheets.const S I).Map a f ∧ ∀ x, Bijective (f x)

namespace Puncture

variable {S V : Scheme.{0}} (j : V ⟶ S) [IsOpenImmersion j]


lemma action {A : S.GeomPt → Type*} (a : Sheets (S := EtSite S) A)
    (s : Split ((EtSite.map j).pullSheets a))
    {x y : S.GeomPt} (hx : x.center ∈ Set.range j)
    (g h : (EtSite S).Gen x y) :
    Bijective (g.act a) ∧ g.act a = h.act a := by
  obtain ⟨I,f,m,b⟩ := s
  obtain ⟨t⟩ := (x.nonempty_lift_iff j).mpr hx
  let u := g.actLift t
  obtain ⟨p,hp⟩ := (g.up_exists_iff t u).mpr rfl
  obtain ⟨q,hq⟩ := (h.up_exists_iff t u).mpr (Subsingleton.elim ..)
  rw [← hp, ← hq]
  clear hp hq
  clear_value u
  clear hx g h
  induction x,t using OverPoint.Lift.induction with | taut x =>
  induction y,u using OverPoint.Lift.induction with | taut y =>
  change Bijective ((p.push (EtSite.map j)).act a) ∧
    (p.push (EtSite.map j)).act a = (q.push (EtSite.map j)).act a
  have w (g : (EtSite V).Gen x y) :
      (g.push (EtSite.map j)).act a ∘ f x = f y :=
    funext fun v => by rw [comp_apply, g.push_act, g.act_map m, g.act_const]
  exact ⟨((b x).of_comp_iff _).mp ((w p).symm ▸ b y),
    (b x).surjective.injective_comp_right ((w p).trans (w q).symm)⟩

open OAI.NumberTheory.Transcendence.PeriodRelations.EtaleTrace

/-- On a smooth integral scheme, a stalk over a closed point extends
globally if the sheaf splits off that point.

Use the generic trace lemma of the seed (accessed via `import all`):
an invariant function on the generic stalk defines a morphism to
a constant sheaf. Thus upon splitting, the sum of generic restriction
to constant and restriction to a skyscraper embeds our sheaf. Match
both components to construct a global section.
-/
public lemma extend [IrreducibleSpace S] {k : Type} [Field k] [IsAlgClosed k]
    (π : S ⟶ Sp k) [Smooth π] (u : Sp k ⟶ S) [IsClosedImmersion u]
    (z : (Sp k).GeomPt) [EtIntegralBC.{1}]
    (cov : (Set.range u)ᶜ ⊆ Set.range j) (ne : Nonempty V)
    (M : AbSh.{_,1} (EtSite S)) (s : Split ((EtSite.map j).pullSheets M.sheets))
    (v : M.stalk (z.push u)) :
    ∃ a : M.Sections, a (z.push u) () = v := by
  obtain ⟨p,e⟩ := OverPoint.center_surjective (genericPoint S)
  have hp (x) : x ≤ p.center := e.symm ▸ genericPoint_specializes x
  have cp : p.center ∈ Set.range j :=
    (show p.center ⤳ j ne.some from hp _).mem_open j.isOpenEmbedding.isOpen_range
      (Set.mem_range_self _)
  exact bridge M u z (fun x => (gen p hp x).act M.sheets)
    (OAI.NumberTheory.Transcendence.PeriodRelations.EtaleTrace.extend π p hp M.sheets id (fun g x => by
      rw [(action j _ s cp g (.id _)).2, Site.Gen.id_act]))
    (fun _ h => (action j _ s (cov h) _ (gen p hp _)).1) v

end Puncture
end OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate
