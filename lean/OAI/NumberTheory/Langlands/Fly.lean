module

public import OAI.NumberTheory.Langlands.CellInterp
public import OAI.NumberTheory.Langlands.Jensen.MarkMotion
import OAI.NumberTheory.Langlands.TitsMap

/-!
CellMark thermal rays: slot embeds into a Row by similarity.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands

open _root_.Filter
open scoped Ac

/- Lift a ray direction through a similarity.
Cf. CAT0.titsMap_spec (isometric case). -/
private lemma lift_ray {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CAT0 X] [CAT0 Y] [CompleteSpace Y]
    (ξ : Tits X) (o : X) {f : X → Y} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, dist (f x) (f y) = c * dist x y) :
    ∃ η : Tits Y, (∀ x t, f (ξ.ray x t) = η.ray (f x) t) ∧
      ∀ x, η.busemann (f o) (f x) = c ^ 2 * ξ.busemann o x := by
  have ray x : IsGeoRay (f ∘ ξ.ray x) := by
    intro s t hs ht
    simp only [Function.comp_apply, h]
    rw [ξ.isGeoRay x hs ht]
    ring
  let η := titsEnd (f ∘ ξ.ray o)
  have ho {t} (ht : 0 ≤ t) : η.ray (f o) t = f (ξ.ray o t) := by
    simpa only [Function.comp_apply, Tits.ray_zero] using (ray o).titsEnd_ray ht
  refine ⟨η, fun x t => ?_, fun x => ?_⟩
  · rcases le_total t 0 with ht | ht
    · rw [Tits.ray_nonpos _ _ ht, Tits.ray_nonpos _ _ ht]
    have hb : ∀ᶠ t in atTop, dist ((f ∘ ξ.ray x) t) (η.ray (f o) t) ≤ c * dist x o := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Function.comp_apply, ho ht, h]
      exact mul_le_mul_of_nonneg_left (ξ.ray_dist_le ..) hc
    simpa only [Function.comp_apply, Tits.ray_zero] using
      (ray x).asymptotic_bounded η (f o) _ hb ht
  · have speed : dist η 0 = c * dist ξ 0 := by
      simpa only [Function.comp_apply, Tits.ray_zero, h, Tits.dist_ray_base _ _ zero_le_one,
        one_mul] using (ray o).speed
    refine tendsto_nhds_unique (η.tendsto_Q _ _) (((ξ.tendsto_Q o x).const_mul _).congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Tits.Q, ho ht, speed, h]
    ring

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LengthComplete C]
    [GenericKit.{0}] [FBComplement C] [LMS.CompletionTheory.{0}]
    {P : FG C} {L : LForm P}

open Rack LForm

section
variable {Ω : Type} {J : JensenTest Ω} {g : Gens (FB.system C) Ω} {x : Ω → Cell L}

lemma _root_.OAI.NumberTheory.Langlands.Rack.CellMark.ray_const [NatTransferWorks.{0,0}] [MarkGeoAPI.{0,0}]
    (hx : CellMark J g x) (ξ : Tits (Cell L)) (o : Cell L)
    (h : J.source (fun z => ξ.busemann o (x z)) = ξ.busemann o (x J.center))
    (t : ℝ) : CellMark J g (fun z => ξ.ray (x z) t) := by
  obtain ⟨_, M, A, ⟨a⟩⟩ := L.slot
  let s := Cell.sum (M := L) (0 : Cell M)
  let f := a.place.symm ∘ s
  have scale u v : dist (f u) (f v) = (√A.dim)⁻¹ * dist u v := by
    rw [← inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr A.dim_pos) (dist (f u) (f v)),
      ← a.dist_place]
    simp only [f, Function.comp_apply, OrderIso.apply_symm_apply, s, Cell.iso_slot _ |>.dist_eq]
  have := slotCAT (L := L)
  obtain ⟨η, hr, hb⟩ := lift_ray ξ o (by positivity) scale
  suffices k : CellMark J g (fun z => s (ξ.ray (x z) t)) from fun i => (k i).snd
  apply (cellMark_coord a).mpr
  change Mark J _ g (fun z => f _)
  simp only [hr]
  apply MarkGeoAPI.result.ray (fun _ => η) (o := fun _ => f o) (fun _ => rfl)
  · exact fun _ _ => .const _
  · exact (cellMark_coord a).mp (fun i => (hx i).slot M)
  · simp only [hb, Mean.const_mul, h]

end

open Jensen BLine

variable [NatTransferWorks.{0,0}] [MarkGeoAPI.{0,0}]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {U : Set (BLine K)} {g : Gens (FB.system C) K} {x : K → Cell L}

lemma _root_.OAI.NumberTheory.Langlands.Jensen.CellMarkOn.ray_const
    (hx : CellMarkOn U g x) (ξ : Tits (Cell L)) (o : Cell L)
    (h : HarmOn U (fun z => ξ.busemann o (x z))) (t : ℝ) :
    CellMarkOn U g (fun z => ξ.ray (x z) t) := by
  have := slotCAT (L := L)
  exact ⟨hx.reg.ray (fun _ => ξ) (o := fun _ => o) (fun _ _ => .const _) t, fun hb T =>
    (hx.mark hb T).ray_const ξ o (T.harmonic (T.mem_of_harm h hb)) t⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
