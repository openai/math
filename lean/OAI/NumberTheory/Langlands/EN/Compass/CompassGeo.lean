module

public import OAI.NumberTheory.Langlands.EN.Compass
public import OAI.NumberTheory.Langlands.EN.Geo.Embed
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.SlideLimit
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.RadialEnd

/-! # The entropy geometry determined by a compass -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.EN.Compass

open Langlands

open Langlands.Lab

variable {K : LabelKit} {G : Geo K} (C : Compass G) {A B : Lab K}

theorem push_slide (e : Gate A B) (x : State G A) (t) :
    push e (slide (C.line A) x t) = slide (C.line B) (push e x) t :=
  tendsto_nhds_unique (((C.isLine A).tendsto_interp_slide x t).pushState e)
    (((C.isLine B).tendsto_interp_slide _ _).congr fun _ => by
      rw [push_interp, C.push_line])

theorem slide_tens (x : State G A) (y : State G B) (t) :
    slide (C.line _) (x ⊗ₑ y) t = slide (C.line A) x t ⊗ₑ slide (C.line B) y t :=
  tendsto_nhds_unique ((C.isLine _).tendsto_interp_slide _ _)
    ((((C.isLine A).tendsto_interp_slide x t).tens
      ((C.isLine B).tendsto_interp_slide y t)).congr fun _ => by
        rw [← C.tens_line, interp_tens])

theorem slide_zero_line (A) (t) : slide (C.line A) 0 t = C.line A t := by
  simpa [C.zero] using (C.isLine A).slide_line 0 t

theorem parallel_zero (A) : C.Parallel (0 : State G A) :=
  C.zero A ▸ (C.isLine A).parallel 0

theorem parallel_push (e : Gate A B) (x) : C.Parallel (push e x) ↔ C.Parallel x := by
  unfold Parallel
  rw [(C.isLine B).parallel_iff zero_lt_one, ← C.push_slide, ← C.push_slide, push_inj,
    ← (C.isLine A).parallel_iff zero_lt_one]

theorem parallel_tens (x : State G A) (y : State G B) :
    C.Parallel (x ⊗ₑ y) ↔ C.Parallel x ∧ C.Parallel y := by
  unfold Parallel
  rw [(C.isLine _).parallel_iff zero_lt_one, C.slide_tens, C.slide_tens, tens_inj,
    ← (C.isLine A).parallel_iff zero_lt_one, ← (C.isLine B).parallel_iff zero_lt_one]

theorem parallel_slide {x : State G A} (h : C.Parallel x) (t) :
    C.Parallel (slide (C.line A) x t) :=
  (C.isLine A).parallel_slide h t

/-- Restrict to parallel states and recalibrate temperature. -/
def geo : Geo K where
  carrier A := {x : State G A // C.Parallel x}
  zero A := ⟨⟨0,C.parallel_zero A⟩⟩
  complete A := by exact (isClosed_geoParallel (C.line A)).completeSpace_coe
  cat A := by exact (C.isLine A).convex_parallel.cat
  unit := inferInstance
  act e x := ⟨push e x.val, (C.parallel_push ..).mpr x.property⟩
  prod x y := ⟨x.val ⊗ₑ y.val, (C.parallel_tens ..).mpr ⟨x.property,y.property⟩⟩
  rate A := dist (C.line A 1) (C.line A 0) ^ 2
  translate x t := ⟨slide (C.line _) x.val t, C.parallel_slide x.property t⟩
  longitude x := (titsEnd (C.line _)).busemann x.val 0
  act_refl x := Subtype.ext (G.act_refl x.val)
  act_trans e f x := Subtype.ext (G.act_trans e f x.val)
  act_zero e := Subtype.ext (G.act_zero e)
  dist_act e x y := G.dist_act e x.val y.val
  act_prod e f x y := Subtype.ext (G.act_prod e f x.val y.val)
  act_assoc x y z := Subtype.ext (G.act_assoc x.val y.val z.val)
  act_swap x y := Subtype.ext (G.act_swap x.val y.val)
  act_unit x := Subtype.ext (G.act_unit x.val)
  prod_zero A B := Subtype.ext (G.prod_zero A B)
  dist_prod x x' y y' := G.dist_prod x.val x'.val y.val y'.val
  longitude_zero A := by exact Tits.busemann_self _ 0
  translate_add x s t := by exact Subtype.ext ((C.isLine _).slide_slide x.property s t)
  dist_translate {A} x y t := by
    have h := (C.isLine A).dist_slide_sq x.property y.property t
    rw [← (titsEnd (C.line A)).busemann_add x.val y.val 0, add_sub_cancel_right]
    exact h
  act_translate e x t := Subtype.ext (C.push_slide e x.val t)
  translate_prod x y t := Subtype.ext (C.slide_tens x.val y.val t)
  anchor_control {A B} e he s t h := by
    apply Subtype.ext
    change push e (slide (C.line A) 0 s ⊗ₑ slide (C.line B) 0 t) =
      slide (C.line A) 0 s ⊗ₑ slide (C.line B) 0 t
    rw [C.slide_zero_line, C.slide_zero_line, C.control e he s t h]

theorem rate_geo (A) : rate C.geo A = dist (C.line A 1) 0 ^ 2 := by
  rw [← C.zero A]; rfl

def embed : C.geo.Embed G where
  app x := x.1
  map_zero _ := rfl
  map_push _ _ := rfl
  map_tens _ _ := rfl
  isometry _ := isometry_subtype_coe

theorem range_embed (A) :
    Set.range (fun x : State C.geo A => C.embed x) = {x | C.Parallel x} :=
  Subtype.range_val

theorem parallel_embed (x : State C.geo A) : C.Parallel (C.embed x) := x.2

theorem embed_warm (x : State C.geo A) (t) :
    C.embed (warm x t) = slide (C.line A) (C.embed x) t := rfl

@[simp] theorem embed_anchor (A t) :
    C.embed (anchor C.geo A t) = C.line A t :=
  C.slide_zero_line A t

theorem embed_warm_cone [IsCone G] (x : State C.geo A) (t) :
    C.embed (warm x t) = coneAdd (C.embed x) (C.line A t) :=
  (C.isLine A).slide_coneAdd (C.zero A) _ _

instance [IsCone G] : IsCone C.geo where
  cone A := by
    refine (C.embed.isometry A).catCone_of_dilate (C.embed.map_zero A) (fun x r _ => ?_)
    rw [C.range_embed]
    exact (C.isLine A).isGeoCone.dilate_mem r x.2

end OAI.NumberTheory.Langlands.EN.Compass
