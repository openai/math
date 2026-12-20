module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IsoOpen
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Cut
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import Mathlib.RingTheory.RegularLocalRing.Defs
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Cycle.Family

/-!
# Intersection on birational pullback
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

open TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

public lemma finite_compl_isoOpen {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian Y]
    (g : X ⟶ Y) [IsProper g] (dy : Order.krullDim Y ≤ 2)
    (reg : ∀ y, IsRegularLocalRing (Y.Os y))
    (s : Spec Y.functionField ⟶ X) [IsDominant s]
    (hs : s ≫ g = Y.fromSpecStalk (genericPoint Y)) :
    (g.isoOpen : Set Y)ᶜ.Finite := by
  obtain ⟨S, hf, hc, hi, e⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible g.isoOpen.isOpen.isClosed_compl
  rw [e]
  refine hf.sUnion (fun Z hZ => ?_)
  let y := (hi Z hZ).genericPoint
  have η : IsGenericPoint y Z := (hi Z hZ).isGenericPoint_genericPoint (hc Z hZ)
  have notin : y ∈ (g.isoOpen : Set Y)ᶜ := by rw [e]; exact ⟨Z, hZ, η.mem⟩
  refine (Set.finite_singleton y).subset (fun z hz => ?_)
  by_contra h
  have lt : z < y := lt_of_le_not_ge (η.specializes hz)
    (fun he => h ((η.specializes hz).antisymm he).eq.symm)
  have cz : Order.coheight z ≤ 2 :=
    WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim z).trans dy)
  have cy : Order.coheight y ≤ 1 :=
    (ENat.add_le_add_iff_right (by simp)).mp
      ((Order.coheight_add_one_le lt).trans cz)
  have : IsPrincipalIdealRing (Y.presheaf.stalk y) :=
    Scheme.isPrincipalIdealRing_os_of_regular cy
  exact notin (g.mem_isoOpen_of_valuation s hs y)

end AlgebraicGeometry.Scheme.Hom

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X Y : Scheme.{0}} {k : Type} [Field k]
  (f : Y ⟶ Sp k) (g : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
  [IsProjective f] [IsProper g]
  (dx : Order.krullDim X ≤ 2) (dy : Order.krullDim Y ≤ 2)

include dx dy

/-- Surface intersection is preserved along a proper map which is
an isomorphism off finitely many target points. -/
public theorem inter_of_finite {U : Y.Opens} (iso : IsIso (g ∣_ U))
    (fin : (U : Set Y)ᶜ.Finite) (L K : Y.Line) :
    (g.lineMap L).inter (g ≫ f) (g.lineMap K) = L.inter f K := by
  have := IsProjective.isProper f
  obtain ⟨H, h⟩ := IsProjective.exists_isAmple f
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have fin' := fin.insert (g x)
  let S := fin'.toFinset
  have ev (L : Y.Line) : ∀ᶠ n : ℕ in Filter.atTop,
      (g.lineMap (H^n * L)).inter (g ≫ f) (g.lineMap K) = (H^n * L).inter f K := by
    filter_upwards [h.eventually_avoid_finset L (S := S) (U := ⊤)
      (fun _ _ => trivial)] with n hn
    obtain ⟨s, hs, -, good, -⟩ := hn
    have hx := hs.mem_unitOpen.mp (good _ (fin'.mem_toFinset.mpr (Set.mem_insert _ _)))
    have hx' : IsUnit (g.rawMap s x) := hx.map (g.mapOs x)
    obtain ⟨D, i, hi⟩ := hs.exists_isHypersurface
    obtain ⟨j, sq⟩ := g.lift_restrict_iso U iso i (fun d => by
      by_contra h
      exact hi.nonunit d (hs.mem_unitOpen.mp
        (good _ (fin'.mem_toFinset.mpr (.inr h)))))

    have r := hs.isRegular (fun e => hx.ne_zero (congrFun e _))
    have r' := (hs.pull g).isRegular (fun e => hx'.ne_zero (congrFun e _))
    rw [hi.inter_eq_degree hs r f dy,
      (hi.pull sq.flip).inter_eq_degree (hs.pull g) r' (g ≫ f) dx,
      ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, ← Category.assoc, sq.w,
      Category.id_comp]
  obtain ⟨n, h₁, h₂⟩ := ((ev 1).and (ev L)).exists
  rw [mul_one] at h₁
  rw [map_mul, mul_inter _ dx, mul_inter _ dy, h₁] at h₂
  exact add_left_cancel h₂

public theorem inter_of_birational
    (reg : ∀ y, IsRegularLocalRing (Y.Os y))
    {U : Y.Opens} (h : (U : Set Y).Nonempty) (iso : IsIso (g ∣_ U))
    (L K : Y.Line) :
    (g.lineMap L).inter (g ≫ f) (g.lineMap K) = L.inter f K := by
  have := IsProjective.isProper f
  have := f.noetherian_dom
  obtain ⟨s, _, hs⟩ := g.exists_generic_section h iso
  exact inter_of_finite f g dx dy g.isIso_restrict_isoOpen
    (g.finite_compl_isoOpen dy reg s hs) L K

end OAI.NumberTheory.Transcendence.LineBundle
