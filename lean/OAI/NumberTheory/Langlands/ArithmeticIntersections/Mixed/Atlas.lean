module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousZoom
public import OAI.NumberTheory.Langlands.Ribbon.Arith
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Atlas of widths based on a single hub and a coherent ribbon
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
open scoped Ac

theorem Glass.zoom_add_read (a b : ℝ) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (f : Profile G) :
    (zoom (a+b)).read f = (zoom b).read ((zoom a).read f) := by
  ext ⟨x,k⟩
  obtain ⟨x,rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [read_apply, read_apply, read_apply, shift_zoom, shift_zoom, shift_zoom,
    add_comm a b, sub_add_eq_sub_sub]
  simp only [zoom, neg_add, Real.exp_add, mul_assoc]

variable {R : Arith}

def openCoverIso (A B C X : R.Bundle) (e : IsoA C.obj (A.tensor B).obj) :
    IsoA (C.tensor X).obj (A.tensor (B.tensor X)).obj :=
  ((tRight X.obj).iso e).trans (tAssoc _ _ _)

theorem openCoverIso_push (A B C X : R.Bundle) (e : IsoA C.obj (A.tensor B).obj)
    (U : Sb X.gen) :
    ((C.tensor X).map (A.tensor (B.tensor X)) (openCoverIso A B C X e).hom).push
      ((tLeft C.gen).sub U) = (tLeft A.gen).sub ((tLeft B.gen).sub U) := by
  change ((C.tensor X).map (A.tensor (B.tensor X))
    ((e.hom ⊗ₐ aid _) ≫ₐ (tAssoc A.obj B.obj X.obj).hom)).push _ = _
  rw [Bundle.map_seq _ ((A.tensor B).tensor X), Bundle.map_tensor,
    Bundle.map_tAssoc_hom, Bundle.map_aid, Mor.seq_push, ← Sb.top_tensor,
    Sb.push_tensor, Mor.aid_push, Mor.push_top, (C.map_isIso _ e.hom_isIso).epic.range]
  simpa [Sb.top_tensor] using! Sb.assoc_push_tensor (⊤ : Sb A.gen) (⊤ : Sb B.gen) U

namespace Hub

variable (x : Hub R) (I : Ribbon R.B)

/-- If x is the chart center at width w, chart c is the zoom to width exp(c) * w. -/
abbrev atlas (c : ℝ) : Hub R := x.zoom c (I.bun (-c))

theorem atlas_eq (s : Spindle R) (w c : ℝ) :
    (s.zoom c (I.bun (-c))).hub (Real.exp c * w) = (s.hub w).atlas I c := by
  change (s.hub _).atlas I c = _
  rw [show zoomFactor c * (Real.exp c * w) = w by
    rw [← mul_assoc, ← Real.exp_add]; simp]

def atlasIso (a b : ℝ) :
    IsoA (x.atlas I (a+b)).X.obj ((I.bun (-a)).tensor (x.atlas I b).X).obj :=
  openCoverIso _ (I.bun (-b)) (I.bun (-(a+b))) x.X
    (R.obj.iso ((I.changeIso (neg_add a b)).trans (I.mul _ _).symm))

theorem atlasIso_slot (a b : ℝ) (F f) :
    ((x.atlas I (a+b)).X.map ((I.bun (-a)).tensor (x.atlas I b).X)
      (x.atlasIso I a b).hom).push ((x.atlas I (a+b)).slot F f) =
        (tLeft (I.bun (-a)).gen).sub ((x.atlas I b).slot F ((Glass.zoom a).read f)) := by
  change Mor.push _ ((tLeft _).sub (x.slot F ((Glass.zoom (a+b)).read f))) = _
  rw [Glass.zoom_add_read]
  exact openCoverIso_push (I.bun (-a)) (I.bun (-b)) _ x.X _ _

theorem atlasIso_index (a b : ℝ) (i : Ix) :
    ((x.atlas I (a+b)).X.map ((I.bun (-a)).tensor (x.atlas I b).X)
      (x.atlasIso I a b).hom).push ((x.atlas I (a+b)).L i) =
        (tLeft (I.bun (-a)).gen).sub ((x.atlas I b).L (zoomFactor a • i)) := by
  change Mor.push _ ((tLeft _).sub (x.L (zoomFactor (a+b) • i))) = _
  rw [show zoomFactor (a+b) = zoomFactor b * zoomFactor a by
    simp only [zoomFactor, neg_add, Real.exp_add]; ring, mul_smul]
  exact openCoverIso_push (I.bun (-a)) (I.bun (-b)) _ x.X _ _

theorem works_atlas [Avg.HubAPI] [NeutralTensor R]
    {x : Hub R} {I : Ribbon R.B} {A K r w} (h : x.Works A K r w)
    (ha : A.Ready K) (hi : I.Valid) (c : ℝ) :
    (x.atlas I c).Works A K r (Real.exp c * w) :=
  works_zoom (by
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
    ha (hi.neutral _) (by simp [hi.rank])

end Hub

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
