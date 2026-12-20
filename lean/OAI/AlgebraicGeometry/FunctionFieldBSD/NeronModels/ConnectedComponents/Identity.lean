module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Identity
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.ConnectedComponents.Core
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.SecEval
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Cover
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Group
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.FinitePt
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Identity components for Néron models
-/

noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {B : Base} {A : AGp (Sp B.K)}

private lemma near [Neron] (a : A.AbVar) (N : NeronModel B.η.hom A) :
    N.G.alg.NearlyConnected := by
  obtain ⟨U,hu,h⟩ := Neron.ab_var B a N
  refine ⟨(U : Set B.X)ᶜ, B.finite_closed U.isOpen.isClosed_compl (not_not.mpr hu),
    fun x hx => (B.closed_iff x).mpr (by rintro rfl; exact hx hu), ?_⟩
  intro x hx
  let y : (U : Scheme) := ⟨x,not_not.mp hx⟩
  have g := h.geo
  have pb := (N.G.cart U.ι).alg.pb
  have eq := Scheme.image_preimage_eq_of_isPullback pb.flip ({y} : Set (U : Scheme))
  rw [Set.image_singleton] at eq
  rw [show x = U.ι y from rfl, ← eq]
  exact ((Scheme.Hom.isConnected_preimage_singleton _ _).image _
    (Scheme.Hom.continuous _).continuousOn).isPreconnected

private lemma finite_factor {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Finite Z] (f : X →+ Y) (g : X →+ Z)
    (hs : Function.Surjective f) (h : ∀ x, g x = 0 → f x = 0) : Finite Y :=
  Finite.of_injective (fun y => g (hs y).choose) <| by
    intro y y' e
    have eq := h ((hs y).choose - (hs y').choose)
      (by rw [map_sub]; exact sub_eq_zero.mpr e)
    rwa [map_sub, (hs y).choose_spec, (hs y').choose_spec, sub_eq_zero] at eq

private lemma sec_finite {N : AGp B.X} (C : N.Core) (h : N.alg.NearlyConnected)
    {Y : Type*} [AddCommGroup Y] (f : Sec N (𝟙 _) →+ Y)
    (hs : Function.Surjective f) (van : ∀ s, f (Sec.map C.i s) = 0) : Finite Y := by
  obtain ⟨t,ht,hcl,hcon⟩ := h
  have : Finite t := ht
  let v (x : t) : B.V := ⟨x,hcl x x.property⟩
  have fin (x : t) := N.finite_pt (v x).pt
  apply finite_factor f (AddMonoidHom.pi fun x => Sec.atPt (v x).pt (Scheme.pt.pt_id _)) hs
  intro s h
  have ran : Set.range s.hom ⊆ Set.range C.i.alg.hom := by
    rw [C.range]
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ t
    · let w := v ⟨x,hx⟩
      have eq : s.hom.pt w.pt = N.zeroHom.hom.pt w.pt := by
        erw [AGp.zeroHom_val]
        exact congrArg AGp.pt.val (congrFun h ⟨x,hx⟩)
      have ex : w.pt.support = x := Scheme.pt.support_ptRes x
      rw [← ex, ← Scheme.pt.support_pt, eq, Scheme.pt.support_pt]
      exact SFT.section_neutral ..
    · exact SFT.neutral_all _ (hcon x hx)
        (congrArg (fun j : B.X ⟶ B.X => j x) s.over)
  let s' : SFT.base B.X ⟶ N.alg := ⟨s.hom,s.over⟩
  obtain ⟨g,hg⟩ := SFT.Hom.exists_lift_open s' ran
  have e : Sec.map C.i (s := 𝟙 _) ⟨g.hom,g.over⟩ = s := Sec.ext (congrArg SFT.Hom.hom hg)
  exact e ▸ van _

public instance [Neron] : NeronIdentity where
  nonempty B A a N := by
    have near := near a N
    have : AlgebraicGeometry.IsNoetherian B.X := {}
    obtain ⟨C⟩ := AGp.exists_core near
    obtain ⟨c,hc⟩ := C.lift_cart N.cart a.toGood
    have bij := N.mapping.bijective_secEval N.cart
    have ev s : secEval N.cart (Sec.map C.i s) = secEval c s :=
      secEval_map hc s
    refine ⟨⟨C.C, C.good, ?_, C.i, C.imm, c, hc, ?_, ?_, ?_,
      fun h x => C.lift_cart x h⟩⟩
    · have := Neron.qp B a N
      rw [← C.i.alg.over]
      exact IsQuasiProjective.comp_isImmersion ..
    · intro D H d h f
      have := h.smooth
      obtain ⟨g,hg,uniq⟩ := N.mapping.liftGp d N.cart f
      obtain ⟨k,hk⟩ := C.factor h g
      refine ⟨k,?_,?_⟩
      · apply AGp.Cart.comm_of_pt
        intro R _ s x
        apply AGp.pt_injective C.i
        rw [← hc.pt, AGp.id_pt, AddMonoidHom.id_apply, hg.pt, ← hk, AGp.comp_pt]
        rfl
      · intro y hy
        rw [← cancel_mono C.i, hk]
        apply uniq
        simpa only [Category.comp_id] using AGp.Cart.Comm.comp hy hc
    · intro x y eq
      rw [← ev, ← ev] at eq
      exact Sec.ext ((cancel_mono C.i.alg.hom).mp (congrArg Sec.hom (bij.1 eq)))
    · exact sec_finite C near ((QuotientAddGroup.mk' (secEval c).range).comp (secEval N.cart))
        ((QuotientAddGroup.mk'_surjective _).comp bij.2)
        (fun s => (QuotientAddGroup.eq_zero_iff _).mpr ⟨s,(ev s).symm⟩)

end OAI.AlgebraicGeometry.FunctionFieldBSD
