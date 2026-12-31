module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.OK.Fade
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Lifting sections
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

open DC Scale

variable {R : Type} [Ring R]

lemma cycles_surj {X Y Z : DC R} {f : X ⟶d Y} {g : Y ⟶d Z}
    (h : SES f.f g.f) (van : X.Van 1) : Function.Surjective (g.cycles 0) := by
  intro z
  have s := Short.ofSES h
  obtain ⟨p, cl⟩ := mem_cycles.mp z.property
  obtain ⟨y, hy, eq⟩ := s.surj p
  have dp : Y.p 1 (Y.d y) = Y.d y := by rw [pd, sub_self, hy]
  obtain ⟨x, hx, fx⟩ := s.lift dp (by rw [← Hom.d_f, eq, cl])
  obtain ⟨w, rfl⟩ := (X.cls_eq_zero hx (s.cycle hx (by rw [fx, dd]))).mp (van.allEq _ _)
  let u := y - f.f w
  have uc : Y.d u = 0 := by unfold u; rw [map_sub, Hom.d_f, fx, sub_self]
  refine ⟨⟨_, mem_cycles.mpr ⟨Y.pp_self 0 u, Y.p_cycle 0 uc⟩⟩, Subtype.ext ?_⟩
  change g.f (Y.p 0 (y - f.f w)) = _
  rw [← Hom.p_f, map_sub, h.zero, sub_zero, eq, p]

variable {D : Type} [PartialOrder D] {F : Fabric R D} {L : Dust F}

lemma castZ_surj [AddCommGroup D] [IsOrderedAddMonoid D] {e d} (he : 0 ≤ e)
    (van : (F.w (d - e)).cx.Van 1) : Function.Surjective (F.castZ {e} d) := by
  rw [← F.den_singleton he d] at van
  intro y
  obtain ⟨x, hx⟩ := cycles_surj
    (g := F.rf {e} d)
    (Sub.cut_ses (F.den_le_w {e} d)) van y
  obtain ⟨z, rfl⟩ := (F.Wcycles d).surjective x
  exact ⟨z, hx⟩

variable (h : L.OK) (r : HR)

def dim (d) : F.W d →ₗ[R] (L.fog r).W d :=
  ((L.fog r).Wcycles d).symm.toLinearMap.comp
    (((h.wFade r d).cycles 0).comp (F.Wcycles d).toLinearMap)

lemma dim_val (d) (z : F.W d) :
    (dim h r d z).val =
      ((L.b r).cut L.parent).f ⟨z.val, h.cover d z.property.1⟩ := rfl

lemma dim_zero (d) (z : F.W d) :
    dim h r d z = 0 ↔ z.val ∈ (L.b r).space := by
  rw [Subtype.ext_iff]
  change ((h.wFade r d).f ⟨z.val, z.property.1⟩).val = (0 : ((L.fog r).w d).cx).val ↔ _
  rw [← Subtype.ext_iff, h.wFade_zero, h.mem_weft]

lemma dim_up {d d'} (le : d ≤ d') (x : F.W d) :
    dim h r d' (F.Wup le x) = (L.fog r).Wup le (dim h r d x) := rfl

lemma dim_surj {d} (van : ((F.piece (L.b r)).w d).cx.Van 1) :
    Function.Surjective (dim h r d) := by
  have ses : SES ((F.pieceIncl (L.b r)).atW d).f (h.wFade r d).f := by
    refine ⟨?_, fun x => ?_, h.wFade_surj r d⟩
    · intro x y eq
      have hv := congrArg Subtype.val eq
      exact Subtype.ext (Subtype.ext hv)
    rw [h.wFade_zero, h.mem_weft]
    exact ⟨fun hx => ⟨⟨⟨x, hx⟩, x.property⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.val.property⟩
  intro y
  obtain ⟨x, hx⟩ := cycles_surj ses van ((L.fog r).Wcycles d y)
  obtain ⟨z, rfl⟩ := (F.Wcycles d).surjective x
  exact ⟨z, Subtype.ext (congrArg (fun v => v.val.val) hx)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
