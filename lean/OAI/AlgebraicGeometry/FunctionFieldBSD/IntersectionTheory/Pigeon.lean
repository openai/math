module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Spread
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.QC.LineDuality
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.GenerateBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Duality.LineBundles
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Bounded line classes over finite fields

Two-sided global generation within a fixed twist implies finiteness,
by pigeonhole on products of sections.
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Scheme.{0}} {k : Type} [Field k]

private lemma sections_finite (f : X ⟶ Sp k) [Finite k] [IsProper f] (H : X.Line) :
    Set.Finite {s : X.Raw | H.Reg s} := by
  let := Module.compHom H.toMod.Sections f.spSections
  have := H.fp.finite_sections f
  have : Finite H.toMod.Sections := Module.finite_of_finite k
  exact (Set.finite_range (fun s : H.toMod.Sections => fun x => s x ())).subset
    (fun s hs => ⟨H.sectionOfReg s hs, rfl⟩)

private def products (M : X.Line) (s : X.Raw) : Set X.Raw :=
  {u | ∃ t : X.Raw, M.Reg t ∧ s * t = u}

private lemma products_dvd {M N : X.Line} {s t : X.Raw}
    (gen : M.GloballyGenerated) (h : products M s = products N t) (x : X) :
    t x ∣ s x := by
  obtain ⟨u, hu, ux⟩ := gen x
  obtain ⟨v, _, e⟩ : s * u ∈ products N t := by rw [← h]; exact ⟨u, hu, rfl⟩
  exact ux.dvd_mul_right.mp ⟨v x, (congrFun e x).symm⟩

/-- On a proper finite-field scheme, lines L such that both L and H/L
are generated are bounded in this sense: we
have finiteness of isomorphism classes on any integral test scheme Y. -/
public theorem finite_pull_generated {Y : Scheme.{0}} [IsIntegral Y]
    (f : X ⟶ Sp k) [IsProper f] [Finite k] (H : X.Line) (p : Y ⟶ X) :
    Set.Finite {a : Y.Pic | ∃ L : X.Line, L.GloballyGenerated ∧
      (H / L).GloballyGenerated ∧ Y.pic (p.lineMap L) = a} := by
  let S := {a : Y.Pic | ∃ L : X.Line, L.GloballyGenerated ∧
      (H / L).GloballyGenerated ∧ Y.pic (p.lineMap L) = a}
  change Finite S
  choose L gl gd hl using fun a : S => a.property
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  choose s hs hy using (fun a => gl a (p y))
  have reg (a) : p.rawMap (s a) ≠ 0 := by
    have u : IsUnit (p.rawMap (s a) y) := (hy a).map (p.mapOs y)
    exact fun h => u.ne_zero (congrFun h y)
  let P (a) := products (H / L a) (s a)
  have inj : Function.Injective P := by
    intro a b e
    apply Subtype.ext
    rw [← hl, ← hl, Y.pic_eq]
    apply OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Duality.iso_of_span ((hs a).pull p)
      (fun z => (((hs a).pull p).isRegular (reg a) z).mem_nonZeroDivisors) ((hs b).pull p)
    intro z
    exact le_antisymm
      (Ideal.span_singleton_le_span_singleton.mpr
        (_root_.map_dvd (p.mapOs z) (products_dvd (gd a) e _)))
      (Ideal.span_singleton_le_span_singleton.mpr
        (_root_.map_dvd (p.mapOs z) (products_dvd (gd b) e.symm _)))
  apply (Set.finite_range_iff inj).mp
  apply (sections_finite f H).powerset.subset
  rintro _ ⟨a, rfl⟩ _ ⟨t, ht, rfl⟩
  change H.Reg _
  simpa using (hs a).mul ht

open OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

/-- Uniform global generation of the powers of L up to one
fixed twist implies torsion over algebraic extensions of finite fields. -/
public theorem torsion_of_generated [IsIntegral X]
    (f : X ⟶ Sp k) [IsProper f] [FFAlg k]
    {L H : X.Line} (g : ∀ n : ℤ, (L ^ n * H).GloballyGenerated) :
    IsOfFinAddOrder (X.pic L) := by
  have : IsSFT f := {}
  let Z : SchFT k := ⟨X, f⟩
  obtain ⟨F, _, _, Y, u, r, P, Q, ep, eq⟩ :=
    FFAlg.model_generated Z (L := L * H) (H := H)
      (by simpa using g 1) (by simpa using g 0)
  let p : X ⟶ Y.X := r.hom
  have el : (p.lineMap (P / Q)).Isomorphic L := by
    rw [map_div, div_eq_mul_inv]
    simpa using ep.mul eq.inv
  have sq : IsPullback p f Y.π u := r.pb
  have uc : UniversallyClosed Y.π :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip
      ⟨⟨⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩, inferInstance⟩, inferInstance⟩
      inferInstance
  have : IsProper Y.π := {}
  have := Y.π.noetherian_dom
  let R (n : ℤ) := (P / Q) ^ n * Q
  have er (n) : (p.lineMap (R n)).Isomorphic (L ^ n * H) := by
    unfold R
    rw [map_mul, map_zpow]
    exact (el.zpow n).mul eq
  have gr (n) : (R n).GloballyGenerated :=
    globallyGenerated_of_baseChange sq ((er n).globallyGenerated_iff.mpr (g n))
  apply finite_zmultiples.mp
  apply ((finite_pull_generated Y.π (Q*Q) p).image (· - X.pic H)).subset
  rintro _ ⟨n, rfl⟩
  refine ⟨_, ⟨R n, gr n, ?_, rfl⟩, ?_⟩
  · rw [show Q * Q / R n = R (-n) by unfold R; rw [zpow_neg, mul_div_mul_right_eq_div, div_eq_mul_inv, mul_comm]]
    exact gr _
  · beta_reduce
    rw [X.pic_eq.mpr (er n), X.pic_mul, X.pic_zpow]
    simp

end OAI.NumberTheory.Transcendence.LineBundle
