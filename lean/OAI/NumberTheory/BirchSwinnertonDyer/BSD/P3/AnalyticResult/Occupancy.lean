module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Occupancy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Evaluates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult.Coat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Local.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Substitution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Substitution.PullRiesz

/-!
# Analytic result: occupancy
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult
open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec BSDSpec.Ports
open Appendix TopologicalSpace
open scoped ENNReal Topology
open Ports.Disk Exact
open Vol ArcCat P4.Spec

variable {S : Probe.{0}} [S.Saturated] {B : S.Stone} {q : B.Privacy}

open WaterProof MeasureTheory
variable {X Y : Ban ℂ S} {U V : Opens ℂ} {g : ℂ → ℂ}

lemma reExpand {a : Script q X Y} (ha : Expanded a U)
    (hg : AnalyticOnNhd ℂ g V) (hm : Set.MapsTo g V U) :
    ∃ b, ReExpansion a U g b V ∧ b.val = a.val ∘ g := by
  obtain ⟨f,hf,h⟩ := recover ha
  let f' : of (U := V) X ⟶ of Y := (pull' hg hm).map f
  obtain ⟨b',hb'⟩ := describe q f'
  let b : Script q X Y := {b' with val := a.val ∘ g}
  have hb : Wears f' b := ⟨hb'.coeff,fun z hz => (eval_pull hg hm f z hz).trans (h.eval ..)⟩
  refine ⟨b,⟨hb.expanded (hf.pull hg hm), fun _ _ => rfl, ?_⟩,rfl⟩
  intro d e hd pd he pe eq n
  rw [← hb.coeff d hd pd, ← h.coeff e he pe]
  rcases e with ⟨_,_,_⟩; cases eq
  rw [expands_apply]
  erw [pull_coeff hg hm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [expands_apply, inv_smul_smul₀ (pow_ne_zero _ (by exact_mod_cast pe.ne'))]
  rfl

open Potential.Local (SH Proper sh_spec riesz_spec)

variable {a : Script q X X}

lemma realize (ha : Expanded a U) :
    ∃ f : of (U := U) X ⟶ of X, Wears f a.plusId ∧ NColumn (f - 𝟙 _) ∧
      ∀ z (hz : z ∈ U), Det.D ((ArcCat.eval z hz).map f) = determinant a z := by
  obtain ⟨f,hf,h⟩ := recover ha
  refine ⟨_,h.plus,by simpa,fun z hz => ?_⟩
  rw [h.plus.eval]; rfl

lemma price (ha : Expanded a U) :
    (∀ z ∈ U, (gBoard q ℂ).Priceable (a.plusId.val z)) ∧
      SH (determinant a) U := by
  obtain ⟨f,h,hf,hd⟩ := realize ha
  refine ⟨fun z hz => (priceable_iff q).mpr ?_, Germ.Impl.nuclear_sh hf hd⟩
  have := hf.nuclear_eval z hz
  rw [Functor.map_sub,CategoryTheory.Functor.map_id,h.eval] at this
  exact this

lemma proper (ha : Expanded a U) (hl : Live (determinant a) U) :
    Proper (determinant a) U :=
  ⟨(price ha).2, fun hz =>
    (price ha).2.on_connected isPreconnected_connectedComponentIn
      (connectedComponentIn_subset ..) (hl _ hz) (mem_connectedComponentIn hz)⟩

variable {f : ℂ → EReal} {μ ν : Measure ℂ}

lemma slopes (hf : Potential.Local.Riesz f U μ) : Slopes f U μ := by
  intro z x hs
  have h := hf.circle (Real.exp_pos _) hs
  exact ⟨h.1.mono (fun _ hw => hw.2),h.2,hf.deriv_left hs,hf.deriv_right hs⟩

lemma occupied {A : (canvas q).C} {b : Script q ((canvas q).base A) ((canvas q).base A)}
    (hb : Expanded b U) (hr : Potential.Local.Riesz (determinant b) U μ) :
    Occupied (spray q) b U μ := by
  obtain ⟨g,h,hg,hd⟩ := realize hb
  have sq : Germ.Impl.Square g (determinant b) μ := ⟨hg, hr,hd⟩
  refine ⟨(riesz_spec U.isOpen).mpr hr, slopes hr, fun i d hD => ?_⟩
  obtain ⟨m,e⟩ := sq.pivot (prec i) (D := disc d) hD
  refine ⟨_,m,(len_eq q i _).trans e, fun p hp => ?_⟩
  unfold here
  rw [← h.coeff _ hp p.pos]
  exact acts_arc q i hD p hp g

lemma counts (hg : Potential.Substitution V g) (hm : Set.MapsTo g V U)
    (hf : Potential.Local.Riesz f U μ) (hv : Potential.Local.Riesz (f ∘ g) V ν) :
    CountsMass μ V g ν := by
  intro d hd
  change (disc d).set ⊆ V at hd
  obtain ⟨C,hC⟩ := hg.bounded hd
  refine ⟨hg.finite_fiber hd, fun w _ hz => hg.order_ne_top w (hd hz),
    hg.countZeros_measurable hd, ⟨C, fun w => ?_⟩, hg.integrable_count hd ?_,
    (congrArg ENNReal.toReal (hg.pull_riesz hf hm hv hd)).trans (hg.integral_count hd μ).symm,
    fun hi => hg.pull_inj_compact hf hm hv hi (isCompact_closedBall ..) hd⟩
  · exact (abs_of_nonneg (Potential.countZeros_nonneg _ _ _)).trans_le (hC w)
  · exact hf.curv.finite.pos (hg.image_compact hd) (Set.image_subset_iff.mpr (fun _ hx => hm (hd hx)))

lemma const_iso {A A' : (canvas q).C} (e : (canvas q).base A ≅ (canvas q).base A')
    (i : Index) (d : Closed) :
    ∃ f : ((water q i).O d).obj A ⟶ ((water q i).O d).obj A',
      IsIso f ∧ ∀ p : Chart d, (water q i).ActsAt p (fun k => if k = 0 then e.hom else 0) f := by
  have hd : d.set ⊆ (⊤ : Opens ℂ) := Set.subset_univ _
  have hi : IsIso ((PV.sheaf (prec i) (disc d) hd).map ((ArcCat.const _).map e.hom)) := by
    infer_instance
  refine ⟨_,hi,fun p => ?_⟩
  have := acts_arc q i hd p (Set.subset_univ _) ((ArcCat.const _).map e.hom)
  rw [expands_const] at this
  exact this

theorem occupancy (q : B.Privacy) : Occupancy (spray q) where
  singly h := by
    obtain ⟨_,hf,h⟩ := recover h
    exact h.singly hf
  sums h d hd pd z hz := by
    obtain ⟨f,hf,h⟩ := recover h
    have := hf.column.hasSum_value (unpack d) hd hz
    rw [value_mem _ (hd (mem_disk _ hz)),h.eval, h.coeff d hd pd] at this
    exact this
  reExpand h hg hm := (reExpand h hg hm).imp fun _ => And.left
  price {_ _ U} h := ⟨(price h).1,(sh_spec U.isOpen).mpr (price h).2⟩
  constIso := const_iso
  kernel {_ a U} h hl := by
    obtain ⟨μ,hμ⟩ := (proper h hl).exists_riesz
    refine ⟨μ,occupied h hμ, fun V g hc hg hm hv => ?_⟩
    have hs := Potential.Substitution.of_preconnected hg hc.isPreconnected hv
    obtain ⟨b,hb,e⟩ := reExpand h hg hm
    obtain ⟨ν,hν⟩ := (hs.proper_comp hμ.toProper hm).exists_riesz
    refine ⟨b,ν,hb,occupied hb.expanded ?_,counts hs hm hμ hν⟩
    have he : determinant b = determinant a ∘ g := by
      funext z
      simp [determinant,Entry.plusId,e]
    rwa [he]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult
