module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSurfaces.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Integrality of X and D

By smoothness it's enough to check connectedness. Each cover
has a fiber consisting of just one point.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat

open Plane BFlag

variable {k : Type} [Field k] {d : ℕ}

private lemma conn {X Y : Scheme} {f : X ⟶ Y}
    [IsLocallyNoetherian Y] [PreconnectedSpace Y] (c : IsCover d f)
    (x : X) (h : ∀ z, f z = f x → z = x) : ConnectedSpace X := by
  have := c.finite
  have := c.flat
  have aux {U} (hU : IsClopen U) (hn : U.Nonempty) : x ∈ U := by
    have g : IsClopen (f '' U) :=
      ⟨f.isClosedMap _ hU.isClosed, f.isOpenMap _ hU.isOpen⟩
    obtain ⟨z,m,e⟩ : f x ∈ f '' U := by rw [g.eq_univ (hn.image _)]; trivial
    exact h z e ▸ m
  refine connectedSpace_iff_clopen.mpr ⟨⟨x⟩, fun U hU => ?_⟩
  rcases Set.eq_empty_or_nonempty U with e|n
  · exact .inl e
  right
  by_contra ne
  exact aux hU.compl (Set.nonempty_compl.mpr ne) (aux hU n)

namespace Model

variable (M : Model k d)

private lemma eq_field (pos : 0 < d) {K : Type} [Field K]
    (a b : M.X.pt K) (e : M.p.pt a = M.p.pt b)
    (z : b.eval M.t = 0) :
    a = b := by
  have eq (v) : a.eval (M.p.rawMap v) = b.eval (M.p.rawMap v) := by
    rw [← Scheme.pt.eval_pt, e, Scheme.pt.eval_pt]
  have ex : a.eval M.Fg.x = b.eval M.Fg.x := eq _
  have ey : a.eval M.Fg.y = b.eval M.Fg.y := eq _
  have ew : a.eval M.Fg.w = b.eval M.Fg.w := eq _
  have E := (M.form_eval a).trans (M.form_eval b).symm
  rw [ex, ey, ew, form, form, add_left_inj,z,zero_pow pos.ne'] at E
  refine (M.rep_eval a).unique ?_ (by rw [s, Scheme.pt.pt_comp, Scheme.pt.pt_comp,e])
  rw [ex,ey,ew, pow_eq_zero_iff pos.ne' |>.mp E, ← z]
  exact M.rep_eval b

private lemma eq_support (pos : 0 < d) (a : Sp k ⟶ M.X) (z : a.rawMap M.t = 0)
    (x : Sp k) (y : M.X) (e : M.p y = M.p (a x)) : y = a x := by
  rw [← Scheme.Hom.comp_apply] at e
  obtain ⟨r,e1,e2⟩ := Scheme.Pullback.exists_preimage_pullback y x e
  let t := (pullback M.p (a ≫ M.p)).ptRes r
  let j := pullback.fst M.p (a ≫ M.p)
  let k' := pullback.snd M.p (a ≫ M.p)
  have E : j.pt t = a.pt (k'.pt t) := by
    apply M.eq_field pos
    · rw [← Scheme.pt.pt_comp, show j ≫ M.p = k' ≫ a ≫ M.p from pullback.condition,
        Scheme.pt.pt_comp, Scheme.pt.pt_comp]
    · rw [Scheme.pt.eval_pt,z,map_zero]
  simpa only [Scheme.pt.support_pt,t,Scheme.pt.support_ptRes,j,k',e1,e2] using
    congrArg Scheme.pt.support E

lemma integral (pos : 0 < d) (hd : (d : k) ≠ 0) :
    IsIntegral M.X ∧ IsIntegral M.D := by
  -- Split point (0,1,-1,0), with x=t=0
  obtain ⟨a,-,ha⟩ := M.lift ⟨𝟙 _⟩
    (x := 0) (y := (1 : k)) (w := -1) (t := 0)
    (by intro; simp) (by simp [form,pos.ne'])
  obtain ⟨b,hb⟩ := M.d_lift _ (ha.x_zero.mpr rfl)
  have t : a.hom.rawMap M.t = 0 := by
    obtain ⟨u,-,ut⟩ := ha
    rw [← ut, map_zero, mul_zero]
  let x := genericPoint (Sp k)
  constructor
  · have := M.smooth hd
    have := LocallyOfFiniteType.isLocallyNoetherian (π (Sp k))
    have := conn M.cover _ (M.eq_support pos a.hom t x)
    exact M.s.isIntegral_of_smooth
  · have := M.smooth_D hd
    have : ConnectedSpace M.D := by
      have := LocallyOfFiniteType.isLocallyNoetherian (prod.fst : SideLine (Sp k) ⟶ _)
      refine conn M.cover.side (b x) fun z e => M.i.injective ?_
      have g : M.i (b x) = a.hom x := by rw [← Scheme.Hom.comp_apply, hb]
      rw [g]
      apply M.eq_support pos a.hom t x
      rw [← g, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        show M.i ≫ M.p = _ from (sq_line M.p).w, Scheme.Hom.comp_apply,
        Scheme.Hom.comp_apply,e]
    exact Scheme.Hom.isIntegral_of_smooth (M.i ≫ M.s)

end Model

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat
