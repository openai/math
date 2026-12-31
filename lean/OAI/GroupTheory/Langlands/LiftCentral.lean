module

public import OAI.NumberTheory.Langlands.CompactBasic
public import Mathlib.Topology.Maps.Proper.Basic
import OAI.GroupTheory.Langlands.LiftLine
import OAI.NumberTheory.Langlands.IsCompactLie.NearHom
import OAI.NumberTheory.Langlands.IsLie.NSSExtension
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import Mathlib.Topology.Algebra.OpenSubgroup

/-! A proper compact Lie extension of the line splits as a direct product. -/

namespace OAI.GroupTheory.Langlands

open NumberTheory.Langlands

open Set Filter Topology Function

universe u
variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
local notation "R" => Multiplicative ℝ


/-- The centralizer surjects onto a connected quotient. -/
private theorem centralizer_surjective
    {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [PreconnectedSpace B]
    (p : E →ₜ* B) (hp : IsQuotientMap p) [IsCompactLie p.ker] (b : B) :
    ∃ x ∈ Subgroup.centralizer (p.ker : Set E), p x = b := by
  let K := (Subgroup.centralizer (p.ker : Set E)).map p.toMonoidHom
  suffices hm : p ⁻¹' (K : Set B) ∈ 𝓝 (1 : E) by
    have ho : IsOpen (K : Set B) :=
      hp.isOpen_preimage.mp ((K.comap p.toMonoidHom).isOpen_of_mem_nhds hm)
    exact show b ∈ (K : Set B) from
      Set.ext_iff.mp (IsClopen.eq_univ ⟨K.isClosed_of_isOpen ho, ho⟩ ⟨1, K.one_mem⟩) b |>.mpr trivial
  let f (x : E) : p.ker →* p.ker := (MulAut.conjNormal x).toMonoidHom
  let D (y : E × p.ker) := f y.1 y.2 * y.2⁻¹
  have hd : Continuous D := by
    refine Continuous.mul ?_ (continuous_snd.inv)
    exact Continuous.subtype_mk
      ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv) _
  obtain ⟨U, hU, hu⟩ := IsCompactLie.nearby_conjugate.{u} (G := p.ker) univ_mem
  obtain ⟨V, W, hV, _, h1, hW, h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1:E))) isCompact_univ (isOpen_interior.preimage hd)

    (show _ ⊆ D ⁻¹' interior U by
      rintro ⟨x,y⟩ ⟨hx,_⟩
      change x = 1 at hx; subst x
      change D (1, y) ∈ interior U
      rw [show D (1, y) = 1 by
        apply Subtype.ext
        change 1 * (y:E) * (1:E)⁻¹ * (y:E)⁻¹ = 1
        simp]
      exact mem_interior_iff_mem_nhds.mpr hU)
  filter_upwards [hV.mem_nhds (h1 rfl)] with x hx
  obtain ⟨c, _, hc⟩ := hu (f x) (.id _) fun y ↦ interior_subset
    (show D (x,y) ∈ interior U from h ⟨hx, hW trivial⟩)
  refine ⟨(c:E)⁻¹ * x, ?_, ?_⟩
  · intro y hy
    have he : x * y * x⁻¹ = (c:E) * y * (c:E)⁻¹ :=
      congrArg Subtype.val (hc ⟨y, hy⟩)
    apply mul_right_cancel (b := x⁻¹)
    rw [mul_assoc y, mul_inv_cancel_right, mul_assoc (c:E)⁻¹, mul_assoc (c:E)⁻¹, he,
      ← mul_assoc, inv_mul_cancel_left]
  · change p _ = p x
    rw [map_mul, map_inv, show p c = 1 from c.2, inv_one, one_mul]

public theorem liftCentral (p : E →ₜ* R) (hp : IsProperMap p) (hs : Surjective p)
    [IsLie p.ker] :
    ∃ s : R →ₜ* E, RightInverse s p ∧ ∀ x t, x * s t = s t * x := by
  have : CompactSpace p.ker :=
    isCompact_iff_compactSpace.mp (hp.isCompact_preimage isCompact_singleton)
  have : IsCompactLie p.ker := IsLie.isCompactLie _
  have : PreconnectedSpace R := inferInstanceAs (PreconnectedSpace ℝ)
  have : IsLie E := IsLie.extension p.toMonoidHom p.continuous
  have := IsLie.t2Space E
  let H := Subgroup.centralizer (p.ker : Set E)
  have hH : IsClosed (H : Set E) := isClosed_centralizer _
  let i : H →ₜ* E := ⟨H.subtype, continuous_subtype_val⟩
  obtain ⟨s, hz⟩ := liftLine (p.comp i) (hp.comp hH.isProperMap_subtypeVal) (fun b ↦ by
    obtain ⟨x,hx,he⟩ := centralizer_surjective p
      (hp.isClosedMap.isQuotientMap p.continuous hs) b
    exact ⟨⟨x,hx⟩, he⟩)
  refine ⟨i.comp s, hz, fun x t ↦ ?_⟩
  have ha : x * (i.comp s) ((p x)⁻¹) ∈ p.ker := by
    change p _ = 1
    rw [map_mul, show p ((i.comp s) ((p x)⁻¹)) = (p x)⁻¹ from hz _, mul_inv_cancel]


  have hc : Commute (x * (i.comp s) ((p x)⁻¹)) ((i.comp s) t) := (s t).2 _ ha
  rw [map_inv] at hc
  have hc' := hc.mul_left ((Commute.all (p x) t).map (i.comp s))
  rw [inv_mul_cancel_right] at hc'
  exact hc'.eq

end OAI.GroupTheory.Langlands
