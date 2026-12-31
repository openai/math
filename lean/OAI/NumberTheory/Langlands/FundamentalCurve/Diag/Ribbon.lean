module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diag.Gauze
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AxisRead
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcLattice
import OAI.NumberTheory.Langlands.RectangularProfile
import OAI.MeasureTheory.Langlands.BorelSections
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Spectral spectator from tape

At the unary wire, cuts on a spectator obtained from profiles of the form
“unit time band, compact-coordinate set” implement an equivariant Boolean
algebra. Thus spectral averaging applies to the compact action.
It also applies on restriction to closed subgroups by taking a Borel section.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diag

open scoped Ac
open Set WireSys

namespace Gauze

open MeasureTheory.Langlands

variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [SecondCountableTopology G] [BorelSpace G]

lemma restrict_closed {N : Ac} [Tensor N] {S : WireSys N} {V : N}
    {a : S.RightAct G} (P : Gauze a V) (H : Subgroup G) (h : IsClosed (H : Set G)) :
    Nonempty (Gauze (a.comp H.subtype) V) := by
  let : IsClosed (H : Set G) := h
  let : MeasurableSpace (G ⧸ H) := borel _
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  obtain ⟨σ, m, eq⟩ := measurable_section (QuotientGroup.continuous_mk (N := H))
  let p (x : G) : H := ⟨(σ x)⁻¹ * x, QuotientGroup.eq.mp (eq x)⟩
  have pm : Measurable p :=
    ((m.comp QuotientGroup.continuous_mk.measurable).inv.mul measurable_id).subtype_mk
  have act (x : G) (g : H) : p (x * g) = p x * g := by
    have e : (↑(x * g) : G ⧸ H) = ↑x := by
      symm
      exact QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact g.property)
    apply Subtype.ext
    simp only [p, e, Subgroup.coe_mul, mul_assoc]
  refine ⟨⟨P.positive, fun s => P.cell (p ⁻¹' s), P.empty, P.full,
    fun hs ht => P.join (pm hs) (pm ht), fun hs ht => P.meet (pm hs) (pm ht),
    ?_⟩⟩
  intro s g hs
  have pre : p ⁻¹' ((· * g) ⁻¹' s) = (· * (g : G)) ⁻¹' (p ⁻¹' s) := by ext; simp [act]
  rw [pre]
  exact P.shift _ (pm hs)

end Gauze

variable {B : Base} {T : Tower B}

open Classical in
private def shade (s : Set T.K) : Profile T.K :=
  if h : MeasurableSet s then Profile.bar 0 1 h.compl 1 else 0

open Classical in
private lemma shade_apply {s : Set T.K} (hs : MeasurableSet s) (z : T.Z) :
    shade s z = if z.1.toAdd ∈ Ioc 0 1 ∧ z.2 ∉ s then 1 else 0 := by
  simp [shade, hs, Profile.coe_bar, Set.indicator]

private lemma shade_mass :
    (shade (∅ : Set T.K)).mass = 1 := by
  simp [shade, Profile.mass_bar]

private lemma shade_univ : shade (T := T) univ = 0 := by
  ext
  simp [shade_apply MeasurableSet.univ]

private lemma shade_union {s t : Set T.K} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    shade (s ∪ t) = shade s ⊓ shade t := by
  ext z
  rw [shade_apply (hs.union ht), Profile.inf_apply, shade_apply hs, shade_apply ht]
  by_cases h : z.2 ∈ s <;> by_cases k : z.2 ∈ t <;>
    by_cases d : z.1.toAdd ∈ Ioc 0 1 <;> simp [d, h, k]

private lemma shade_inter {s t : Set T.K} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    shade (s ∩ t) = shade s ⊔ shade t := by
  ext z
  rw [shade_apply (hs.inter ht), Profile.sup_apply, shade_apply hs, shade_apply ht]
  by_cases h : z.2 ∈ s <;> by_cases k : z.2 ∈ t <;>
    by_cases d : z.1.toAdd ∈ Ioc 0 1 <;> simp [d, h, k]

private lemma shade_right (g : T.K) {s} (hs : MeasurableSet s) :
    (shade ((· * g) ⁻¹' s)).right (1, g) = shade s := by
  ext z
  rw [Profile.right_apply, shade_apply ((measurable_mul_const g) hs), shade_apply hs]
  have e : z * ((1, g) : T.Z)⁻¹ = (z.1, z.2 * g⁻¹) := Prod.ext (by simp) rfl
  rw [e]
  classical
  refine if_ctx_congr (and_congr_right' (not_congr ?_)) (fun _ => rfl) (fun _ => rfl)
  change z.2 * g⁻¹ * g ∈ s ↔ _
  rw [inv_mul_cancel_right]

variable [B.R.NeutralTensor] [HaveDiagLength] [B.Valid] [T.Valid]
  [SecondCountableTopology T.K] [T.ProductLaws]
  (A : T.Atlas) [A.Valid]

include A

theorem ribbon : ∃ V, Nonempty (Gauze (T.D.action.comp (MonoidHom.inr _ _)) V) := by
  have ne : false ≠ true := by decide
  have l := A.diagArcLaws ne
  have mass : (shade (∅ : Set T.K)).mass = ((1 : NNReal) : ℝ) := shade_mass
  have L := l.shows mass.le
  have early {s : Set T.K} (hs : MeasurableSet s) :
      Arc.Earlier (shade s) (shade ∅) := by
    refine ⟨(shade s).nonneg, (shade s).measurable, ?_⟩
    have e := shade_union hs MeasurableSet.empty
    rw [union_empty] at e
    exact (inf_eq_left.mp e.symm : shade s ≤ shade ∅)
  have fit {s : Set T.K} (hs : MeasurableSet s) :
      (shade s).mass ≤ ((1 : NNReal) : ℝ) := (L.packet (early hs)).fits
  let j := A.arc true false
  let x : (T.prod Bool).pred (tUnit B.R.N) := ⊥
  let c (s : Set T.K) := T.fromAxis false (j.wCut 1 (shade s) x)
  have axis {s} (hs : MeasurableSet s) :
      T.axis false (c s) = j.wCut 1 (shade s) x :=
    T.axis_fromAxis_bool ne (l.const (fit hs) x)
  refine ⟨_, ⟨⟨?_, c, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [(T.axis false).mass_eq, mass_tensor, mass_unit, L.mass]
    simpa using L.mult_pos
  · apply (T.axis false).injective
    rw [axis MeasurableSet.empty, RawPP.Hom.app_bot]
    exact L.wCut_bot.trans (L.den_bot mass _)
  · apply (T.axis false).injective
    rw [axis MeasurableSet.univ, RawPP.Hom.app_top, shade_univ]
    exact (L.packet L.zero).wCut_bot.trans (L.den_zero _)
  · intro s t hs ht
    apply (T.axis false).injective
    rw [RawPP.Hom.app_sup, axis (hs.union ht), axis hs, axis ht, shade_union hs ht]
    exact L.wCut_inf (early hs) (early ht) x
  · intro s t hs ht
    apply (T.axis false).injective
    rw [RawPP.Hom.app_inf, axis (hs.inter ht), axis hs, axis ht, shade_inter hs ht]
    exact L.wCut_sup (early hs) (early ht) x
  · intro s g hs
    change T.D.action.act (1, g) _ = _
    apply (T.axis false).injective
    have m := (measurable_mul_const g) hs
    rw [← T.actAt_axis, axis hs, axis m, T.actAt_eq]
    dsimp only [j, x]
    rw [l.act (T.here_ne ne.symm _) (fit m), T.here_self,
        shade_right g hs, RawPP.Hom.app_bot]

end OAI.NumberTheory.Langlands.FundamentalCurve.Diag
