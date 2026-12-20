module

import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Surface
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Blowup
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.VeryPoint
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Projective
import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Base
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.PSpace
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Defs

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation.Surface
open Scheme IdealSheafData

variable {k : Type} [Field k] {S T : Surface k}

/-- The birational invariant: there is an isomorphism on a nonempty open
of the original surface. -/
structure IsoOpen (f : T.X ⟶ S.X) : Prop where
  over : f ≫ S.s = T.s
  iso : ∃ U : S.X.Opens, (U : Set S.X).Nonempty ∧ IsIso (f ∣_ U)

theorem IsoOpen.refl : IsoOpen (𝟙 S.X) where
  over := Category.id_comp _
  iso := ⟨⊤, Set.univ_nonempty, by
    rw [morphismRestrict_id]
    exact inferInstanceAs (IsIso (𝟙 (⊤ : S.X.Opens).toScheme))⟩

private theorem center_ne {b : Sp k ⟶ S.X} [IsClosedImmersion b] :
    (b.ker.support.compl : Set S.X).Nonempty := by
  have hs : (b.ker.support : Set S.X) = Set.range b :=
    b.support_ker.trans b.isClosedEmbedding.isClosed_range.closure_eq
  by_contra! hh
  have sub : Subsingleton S.X := by
    have : ∀ x, x ∈ Set.range b := by
      rw [← hs]
      exact fun x => not_not.mp fun h => (Set.notMem_empty x) (hh ▸ h)
    exact Function.Surjective.subsingleton this
  have : (0 : WithBot ℕ∞) = 2 := (Order.krullDim_eq_zero).symm.trans S.dim
  norm_num at this

private theorem iso_smaller {X Y : Scheme.{0}} (f : X ⟶ Y) {V U : Y.Opens}
    (h : V ≤ U) (iso : IsIso (f ∣_ U)) : IsIso (f ∣_ V) := by
  obtain ⟨i,sq⟩ := f.lift_restrict_iso U iso V.ι (fun x => h x.2)
  rw [← (isPullback_morphismRestrict f V).isoIsPullback_hom_fst _ _ sq.flip]
  infer_instance

private theorem center [IsAlgClosed k] {f : T.X ⟶ S.X} (hf : IsoOpen f)
    {H : S.X.Line} (hH : H.IsVeryAmple S.s) :
    ∃ (b : Sp k ⟶ T.X) (_ : b ≫ T.s = 𝟙 _)
      (ι : Type) (_ : Finite ι) (t : ι → T.X.Raw),
      (∀ i, (f.lineMap H).Reg (t i)) ∧
      ∀ x, b.ker.stalk x = Ideal.span (Set.range fun i => t i x) := by
  obtain ⟨U,ne,hU⟩ := hf.iso
  have := LocallyOfFiniteType.jacobsonSpace S.s
  obtain ⟨x,xU,xc⟩ := nonempty_inter_closedPoints ne U.2.isLocallyClosed
  obtain ⟨⟨a,ha⟩,ax⟩ := (pointEquivClosedPoint S.s).surjective ⟨x,xc⟩
  have aU (p) : a p ∈ U := by
    have e : a (IsLocalRing.closedPoint k) = x := congrArg Subtype.val ax
    rwa [Subsingleton.elim p (IsLocalRing.closedPoint k), e]
  obtain ⟨b,sq⟩ := f.lift_restrict_iso U hU a aU
  have := isClosedImmersion_of_comp_eq_id S.s a ha
  obtain ⟨ι,_,t,rt,ht⟩ := hH.cuts_section a ha
  rw [(a.lineMap H).eq_one_discrete, map_one, mul_one] at rt
  refine ⟨b, ?_, ι, ‹_›, _, fun i => (rt i).pull f, ?_⟩
  · rw [← hf.over, ← Category.assoc, sq.w, Category.id_comp, ha]
  · rw [ker_of_closed_pullback sq]
    exact stalk_comap_span ht f

private theorem iso_comp {R : Surface k}
    {f : T.X ⟶ S.X} (hf : IsoOpen f)
    {b : Sp k ⟶ T.X} (hb : b ≫ T.s = 𝟙 _)
    {p : R.X ⟶ T.X} (hp : p ≫ T.s = R.s)
    (bl : b.ker.IsBlowup p) : IsoOpen (p ≫ f) where
  over := by rw [Category.assoc, hf.over, hp]
  iso := by
    obtain ⟨U,ne,hU⟩ := hf.iso
    have := isClosedImmersion_of_comp_eq_id T.s b hb
    have := isClosedImmersion_of_comp_eq_id S.s (b ≫ f)
      (by rw [Category.assoc, hf.over, hb])
    let V := U ⊓ (b ≫ f).ker.support.compl
    have := iso_smaller f (V := V) inf_le_left hU
    have : IsIso (p ∣_ (f ⁻¹ᵁ V)) := by
      refine bl.isIso_restrict _ fun x hx hx' => hx.2 ?_
      obtain ⟨w,rfl⟩ := (b.support_ker.trans b.isClosedEmbedding.isClosed_range.closure_eq).le hx'
      exact (b ≫ f).support_ker.ge (subset_closure ⟨w,rfl⟩)
    refine ⟨V, nonempty_preirreducible_inter U.2 (TopologicalSpace.Opens.isOpen _) ne center_ne, ?_⟩
    rw [morphismRestrict_comp]
    exact inferInstanceAs (IsIso ((p ∣_ f ⁻¹ᵁ V) ≫ (f ∣_ V)))

private theorem blow {b : Sp k ⟶ T.X} (hb : b ≫ T.s = 𝟙 _) :
    ∃ (R : Surface k) (p : R.X ⟶ T.X),
      p ≫ T.s = R.s ∧ b.ker.IsBlowup p ∧ Surjective p := by
  have := isClosedImmersion_of_comp_eq_id T.s b hb
  have hi : T.s.SmoothIdeal b.ker :=
    Hom.smoothIdeal_ker_iff.mpr ⟨by rw [hb]; infer_instance, fun _ => T.s.smoothAt _⟩
  obtain ⟨Y,p,bl⟩ := b.ker.exists_isBlowup
  have := bl.proper hi.fg
  have := bl.isDominant (b.ker.support.compl.isOpen.dense center_ne)
  have := bl.irreducibleSpace center_ne
  have sm := bl.smooth hi
  have sm2 : SmoothOfRelativeDimension 2 (p ≫ T.s) :=
    Hom.smoothOfRelativeDimension_iff_rdim.mpr
      ⟨sm, fun y => (bl.rdim hi y (T.s.smoothAt _)).trans (T.rdim _)⟩
  exact ⟨⟨Y,p ≫ T.s, Hom.isIntegral_of_smooth (p ≫ T.s),
      bl.isProjective_comp hi.fg _, sm2⟩, p, rfl, bl, inferInstance⟩

theorem exceptional_numbers {b : Sp k ⟶ T.X} (hb : b ≫ T.s = 𝟙 _)
    {p : S.X ⟶ T.X} (hp : p ≫ T.s = S.s) [Surjective p]
    (bl : b.ker.IsBlowup p)
    {L : S.X.Line} {e : S.X.Raw} (re : L.Reg e)
    (he : ∀ y, (b.ker.comap p).stalk y = Ideal.span {e y}) :
    L.inter S.s L = -1 ∧ ∀ M, L.inter S.s (p.lineMap M) = 0 := by
  have := isClosedImmersion_of_comp_eq_id T.s b hb
  let i := pullback.fst p b
  let q := pullback.snd p b
  have sq : IsPullback i q p b := IsPullback.of_hasPullback p b
  have hi : i.IsHypersurface e :=
    ⟨inferInstance, by rw [ker_of_closed_pullback sq]; exact he⟩
  have qeq : i ≫ S.s = q := by
    rw [← hp, ← Category.assoc, sq.w, Category.assoc, hb, Category.comp_id]
  have number (K) : L.inter S.s K = (i.lineMap K).degree q := by
    rw [hi.inter_eq_degree re _ S.s S.dim.le K, qeq]
    exact fun x => isRegular_iff_mem_nonZeroDivisors.mpr
      ((bl.isCartier.principal x).of_le_span (he x).le)
  constructor
  · obtain ⟨ι,_,two,g,_,hg,lg⟩ := bl.exceptional T.s hb re he sq (IsLocalRing.closedPoint k)
    rw [T.rdim] at two
    have : Nonempty ι := (Nat.card_pos_iff.mp (by omega)).1
    have sq' : IsPullback g q prod.fst (Sp.map (RingHom.id k)) := by
      rw [Sp.map_id]
      exact .of_horiz_isIso (by simp [hg])
    have := (prod.fst : Sp k ⨯ PSpace ι ⟶ _).noetherian_dom
    rw [← neg_neg (L.inter S.s L), ← LineBundle.inter_inv _ S.dim.le, number,
      ← lg.degree_eq _, LineBundle.degree_baseChange sq', PSpace.degree_relO1 _ _ two]
  · intro M
    rw [number, ← MonoidHom.comp_apply, ← Hom.comp_lineMap, sq.w, Hom.comp_lineMap,
      MonoidHom.comp_apply, (b.lineMap M).eq_one_discrete, map_one, LineBundle.degree_one]

/-- Maintain a chosen very ample buffer by blowing up a fresh point,
charging the square of the multiplicity. -/
theorem step [IsAlgClosed k] {f : T.X ⟶ S.X} (hf : IsoOpen f)
    {H : S.X.Line} (hH : H.IsVeryAmple S.s) :
    ∃ (R : Surface k) (p : R.X ⟶ T.X) (E : R.X.Line),
      IsoOpen p ∧ IsoOpen (p ≫ f) ∧
      (p.lineMap (f.lineMap H) / E).IsVeryAmple p ∧
      E.inter R.s E = -1 ∧ ∀ M, E.inter R.s (p.lineMap M) = 0 := by
  obtain ⟨b,hb,ι,_,t,rt,ht⟩ := center hf hH
  obtain ⟨R,p,hp,bl,_⟩ := blow hb
  obtain ⟨E,e,re,he⟩ := bl.isCartier.exists_line
  have iso := iso_comp IsoOpen.refl hb hp bl
  rw [Category.comp_id] at iso
  refine ⟨R,p,E,iso,iso_comp hf hb hp bl,?_,exceptional_numbers hb hp bl re he⟩
  obtain ⟨g,_,lg⟩ := bl.graph re he rt ht
  exact ⟨ι, ‹_›, g, inferInstance, lg⟩

end Deformation.Surface
end OAI.AlgebraicGeometry.FunctionFieldBSD
