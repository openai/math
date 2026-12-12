module

import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionSlitCommutation
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Opposite slits and the diagonal
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Path.Homotopic.Quotient
open Set Filter _root_.Topology
open scoped unitInterval

variable {s : Set ℂ} (w : TwoPointConfig s)

variable (h : s.Finite)
include h

lemma pair {c : ℂ} (hc : c ∈ s) : ∃ w : TwoPointConfig s,
    Fork (hBase w) c (time w) ∧ Fork (tBase w) c (height w) := by
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp
    (h.sdiff.isClosed.isOpen_compl.mem_nhds
      (show c ∈ (s \ {c})ᶜ from fun hs => hs.2 rfl))
  have clear (x) (hx : x ≠ c) (l : ‖x-c‖ < r) : x ∉ s :=
    fun k => sub (by rwa [Metric.mem_ball,dist_eq_norm]) ⟨k,hx⟩
  obtain ⟨x,k,ne⟩ := (eventually_mem_nhdsWithin.and
    (show ∀ᶠ x in 𝓝[≠] c, dist x c < r from
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c pos))).exists
  change x ≠ c at k
  rw [dist_eq_norm] at ne
  let y := c-(x-c)
  have e : y-c = -(x-c) := by dsimp [y]; ring
  have len : ‖y-c‖ = ‖x-c‖ := by rw [e,norm_neg]
  have yn : y ≠ c := sub_ne_zero.mp (by rw [e,neg_ne_zero]; exact sub_ne_zero.mpr k)
  have d : x ≠ y := by
    intro a
    rw [← a] at e
    apply k
    linear_combination e / 2
  have yn' := len.trans_lt ne
  exact ⟨⟨(x,y),clear _ k ne,clear _ yn yn',d⟩,
    ⟨fun h => h.1 hc,fun h => h.2 rfl,e, fun z a b =>
      ⟨clear _ a (b.trans ne), by rintro rfl; exact (ne_of_lt b) len⟩⟩,
    ⟨fun h => h.1 hc,fun h => h.2 rfl,(show x-c = -(y-c) by rw [e,neg_neg]), fun z a b =>
      ⟨clear _ a (b.trans yn'), by rintro rfl; exact (ne_of_lt b) len.symm⟩⟩⟩

lemma openSea_pc : PathConnectedSpace (PuncturedPlane s) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (h.countable.isPathConnected_compl_of_one_lt_rank (by simp))

lemma shorter_pc (z : PuncturedPlane s) : PathConnectedSpace (shorter z) := by
  rw [show shorter z = PuncturedPlane (s ∪ {z.val}) by ext; simp [shorter,PuncturedPlane,and_comm]]
  exact openSea_pc (h.union (finite_singleton _))

lemma diagonal (P : ℂ → Prop) (hp : ∀ᶠ z in 𝓝[≠] (height w : ℂ), P z) :
    ∃ (y : shorter (height w)) (p : Path (tBase w) y) (q : Path y y),
      P y ∧ (∀ i, (q i : ℂ) = tateExpression (height w) y i) ∧
      tProj w (tMap w (loop ((p.trans q).trans p.symm))) = 1 := by
  let z := height w
  have o : IsOpen (PuncturedPlane s) := h.isClosed.isOpen_compl

  have := (Betti.BettiRegular.normed.isOpen o).slc
  obtain ⟨u,⟨hu,cu⟩,_⟩ := (StronglyLocallyContractibleSpace.contractible_basis z).mem_iff.mp univ_mem
  have m : Subtype.val '' u ∈ 𝓝 z.val := o.isOpenMap_subtype_val.image_mem_nhds hu
  obtain ⟨d,ne,hP,a⟩ := (eventually_mem_nhdsWithin.and
    (hp.and ((coil_near (c := z.val) (P := (· ∈ Subtype.val '' u)) m).filter_mono
      nhdsWithin_le_nhds))).exists
  change d ≠ (z:ℂ) at ne
  have ok (i) : tateExpression z d i ∈ shorter z :=
    ⟨by obtain ⟨v,_,e⟩ := a i; rw [← e]; exact v.property,
     dist_pos.mp (by rw [coil_dist]; exact dist_pos.mpr ne)⟩
  let y : shorter z := ⟨d, by simpa [coil_zero] using ok 0⟩
  obtain ⟨q,hq⟩ := exists_coil z y ok
  have := shorter_pc h z
  let p := PathConnectedSpace.somePath (tBase w) y
  refine ⟨y,p,q,hP,hq,?_⟩
  let f := (horizontal _).comp (tLine z)
  have small : range (q.map f.continuous) ⊆ u := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨v,hv,e⟩ := a i
    have eq : (q.map f.continuous) i = v := Subtype.ext ((hq i).trans e.symm)
    rwa [eq]
  have null : mk (q.map f.continuous) = .refl _ :=
    Curves.path_class_eq (show IsSimplyConnected u from inferInstanceAs (SimplyConnectedSpace u)) small
      (by rw [Path.refl_range,singleton_subset_iff]; exact small ⟨_, (q.map _).source⟩)
  change mk (((p.trans q).trans p.symm).map f.continuous) = .refl _
  rw [Path.map_trans,Path.map_trans, ← Path.map_symm,mk_trans,mk_trans,null,mk_symm,trans_refl,trans_symm]
