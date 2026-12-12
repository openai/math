import OAI.Geometry.ExoticSphere.Annulus.MixedEvaluation
import OAI.Geometry.ExoticSphere.VertexCharge.ProductFraming
import OAI.Geometry.ExoticSphere.VertexCharge.SlotBasis

/-!
The rank of a regular vertical diagram counts its fibers and adds under disjoint union.
-/

/-!
## Regular pictures

A regular picture of rank n consists of n distinct regular fibers with fibration framing.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.VerticalFiber
open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open Collar SlotActions
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

open Skein.TorusSlopes Manifold.Gluing

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam} {n : ℕ}

def HasRank (T : VertexCharge.SeamModel P i) (n : ℕ)
    (a : Ribbon (Inner (VertexCharge.piece P i))) :=
  ∃ R : VertexCharge.VertexModel.PointConfiguration, R.card = n ∧ R.ribbon.place T.base = a

def verticalFiber (h : Band) : FramedSlope :=
  ⟨firstSlope, (1, 1), h, 1, primitive_firstSlope, one_ne_zero⟩

def fiberStack {w : Fin n → Band} (hw : StrictMono w) : OrderedSlopes where
  framedSlopes := List.ofFn (verticalFiber ∘ w)
  heights_increasing := List.pairwise_ofFn.mpr fun _ _ h => hw h

lemma fiberStack_len {w : Fin n → Band} (hw : StrictMono w) :
    (fiberStack hw).framedSlopes.length = n := List.length_ofFn

lemma fiberStack_vert {w : Fin n → Band} (hw : StrictMono w) :
    VertexCharge.vertical (fiberStack hw) := by
  intro a ha
  obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ha
  exact .inl rfl

lemma fiberStack_sum {w : Fin n → Band} (hw : StrictMono w) :
    (fiberStack hw).slopes.sum = n • firstSlope := by
  have e : (fiberStack hw).slopes = List.replicate n firstSlope := by
    simp [OrderedSlopes.slopes, fiberStack, verticalFiber, Function.comp_def]
  simp [e]

lemma heights (n : ℕ) : ∃ w : Fin n → Band, StrictMono w :=
  ⟨fun i => VertexCharge.bandHomeomorph i.val, fun _ _ h =>
    VertexCharge.bandOrderIso.strictMono (by exact_mod_cast Fin.mk_lt_mk.mp h)⟩

namespace HasRank
variable {T : VertexCharge.SeamModel P i}
variable {a b : Ribbon (Inner (VertexCharge.piece P i))}

lemma move (ha : HasRank T n a) (hb : HasRank T n b) :
    Ribbon.Isotopic a b := by
  obtain ⟨r, rfl, rfl⟩ := ha
  obtain ⟨s, e, rfl⟩ := hb
  have := VertexCharge.pageConnected 2
  exact (VertexCharge.DirectedPoints.move isPreconnected_univ e.symm).place _

lemma empty : HasRank T 0 (Ribbon.empty _) :=
  ⟨.empty, rfl, by rw [VertexCharge.DirectedPoints.ribbon_empty, Ribbon.place_empty]⟩

lemma union {m : ℕ} (ha : HasRank T n a) (hb : HasRank T m b) (d) :
    HasRank T (n+m) (a.union b d) := by
  obtain ⟨r, rfl, rfl⟩ := ha
  obtain ⟨s, rfl, rfl⟩ := hb
  have sep : Disjoint r.ribbon.s s.ribbon.s := by
    rw [Ribbon.place_s, Ribbon.place_s] at d
    exact Set.disjoint_left.mpr fun _ hr hs =>
      Set.disjoint_left.mp d ⟨_, hr, rfl⟩ ⟨_, hs, rfl⟩
  exact ⟨r.join s (VertexCharge.DirectedPoints.disjoint.mp sep),
      VertexCharge.DirectedPoints.card_join ..,
    by rw [VertexCharge.DirectedPoints.ribbon_join,Ribbon.place_union]⟩

variable (T)

lemma free_collar_rank (j : VertexCharge.Free (VertexCharge.cable i)) {s : OrderedSlopes}
    (v : VertexCharge.vertical s) :
    HasRank T s.framedSlopes.length (s.link.place (T.toVertexModel.collarPlacement j)) := by
  obtain ⟨r, e, n⟩ := T.toVertexModel.collarPlacement_directedPoints j v
  exact ⟨_, n, e.symm⟩

lemma pipe {d : IncidentSlots i} {f k} (p : VertexCharge.SeamModel.CollarFactorization d f k)
    {s : OrderedSlopes} (v : VertexCharge.vertical s) :
    HasRank T s.framedSlopes.length (s.link.place f) := by
  obtain ⟨s', e, q⟩ := T.collarFactorization_reparametrize d p s
  have u : (T.reparametrize d s').slopes = s.slopes.map (transform (T.transition d)) := by
    rw [T.reparametrize_slopes, e]
  have n := congrArg List.length u
  simp only [OrderedSlopes.slopes, List.length_map] at n
  rw [q, ← n]
  apply free_collar_rank
  intro a ha
  have h : a.slope ∈ (T.reparametrize d s').slopes := List.mem_map.mpr ⟨_, ha, rfl⟩
  rw [u, OrderedSlopes.slopes, List.map_map] at h
  obtain ⟨b, hb, g⟩ := List.mem_map.mp h
  rw [← g, Function.comp_apply]
  rcases v b hb with h|h
  · exact .inl (by rw [h, VertexCharge.SeamModel.transition_ex])
  · exact .inr (by rw [h, move_neg, VertexCharge.SeamModel.transition_ex])

lemma exists_disjoint (n : ℕ) :
    ∃ a, HasRank T n a ∧ T.AvoidsCollar (T.freeBoundaries T.distinguishedBoundary) a := by
  obtain ⟨w, hw⟩ := heights n
  let j : VertexCharge.Free (VertexCharge.cable i) := ⟨some 1, by simp⟩
  have ne : j ≠ T.freeBoundaries T.distinguishedBoundary := by
    simp [j, VertexCharge.SeamModel.distinguishedBoundary]
  refine ⟨_, (fiberStack_len hw) ▸ (free_collar_rank T j (fiberStack_vert hw)), ?_⟩
  unfold VertexCharge.VertexModel.AvoidsCollar
  rw [Ribbon.place_s]
  exact (T.toVertexModel.collarPlacement_disjoint ne).mono_left (Set.image_subset_range ..)

variable (m : PlacementData AnnularWords.models P)

lemma pipe_leg (d : IncidentSlots i) :
    VertexCharge.SeamModel.CollarFactorization d (m.split d).r VertexCharge.SeamModel.shallow :=
  ⟨VertexCharge.SeamModel.shallow_anti, fun z w => congrFun (VertexCharge.SeamModel.weft_edge m d)
      (z, w)⟩

open scoped VertexCharge.CohomologyCharts

lemma push_fiber_class (d : IncidentSlots i) (n : ℕ) :
    pushCharge (m.split d).r (VertexCharge.torusBandChargeClass.symm (n • firstSlope)) =
      n • T.fiber := by
  unfold pushCharge
  rw [Topology.HermitianLine.Hc.push_congr (hf' := T.leg_open d VertexCharge.SeamModel.shallow_cts
        VertexCharge.SeamModel.shallow_anti)
    (VertexCharge.SeamModel.weft_edge m d)]
  exact (T.leg_chargeClass d VertexCharge.SeamModel.shallow_cts VertexCharge.SeamModel.shallow_anti
      _).trans (by
    rw [VertexCharge.torusBandChargeClass.apply_symm_apply]
    simp [firstSlope])

variable {T} {F : Skein.TangleOperad} (g : MixedEvaluation F)

include g m in
lemma charge (ha : HasRank T n a) : a.AdmitsFraming (n • T.fiber) := by
  obtain ⟨w, hw⟩ := heights n
  have v := (fiberStack hw).accept.place (m.split T.distinguishedBoundary).r
  rw [fiberStack_sum, push_fiber_class T] at v
  have h := pipe T (pipe_leg m T.distinguishedBoundary) (fiberStack_vert hw)
  rw [fiberStack_len] at h
  exact (g.accept_move (move ha h)).mpr v

include g m in
lemma parity (ha : HasRank T n a) (v : a.AdmitsFraming 0) :
    Even n ∨ VertexCharge.cable i = true := by
  cases h : VertexCharge.cable i
  · left
    obtain ⟨w, t, f⟩ := g.orient _ a
    obtain ⟨r, q⟩ := g.parity _ v t f.1
    obtain ⟨s, u⟩ := g.parity _ (charge m g ha) t f.1
    have e : n • T.fiber = (s-r)+(s-r) := by
      rw [u, ← zero_add ((s-r)+(s-r)), q]
      abel
    have p := congrArg Prod.fst (congrArg (T.toVertexModel.prodChargeClass h) e)
    rw [map_nsmul, T.toVertexModel.prodChargeClass_fiber, map_add] at p
    rw [Prod.smul_fst] at p
    simp only [Prod.fst_add, nsmul_eq_mul, mul_one] at p
    rw [Nat.even_iff]
    omega
  · right; rfl

end HasRank

end Charge.VerticalFiber

end

end OAI.Geometry.ExoticSphere
