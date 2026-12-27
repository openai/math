module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Expansions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.GenericBoard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.SmallBound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Rate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Charts

/-!
# Arc realization for disk-expansion hypotheses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec BSDSpec.Ports
open Appendix TopologicalSpace
open scoped ENNReal Topology
open Ports.Disk Exact
open Vol ArcCat P4.Spec

variable {S : Probe.{0}} [S.Saturated] {B : S.Stone} {q : B.Privacy}

open Jensen.JImpl

variable {X Y W : Ban ℂ S} {U : Opens ℂ} (q)

lemma e9_iff (a : Series X Y) (e : W ≅ X) (r : ℕ) :
    (∃ C, E9 (B := gBoard q ℂ) a e C r) ↔
      ocost e.hom 0 = 0 ∧ Mark r (fun k => e.hom ≫ a k) :=
  ⟨fun ⟨C,h⟩ => ⟨h.cost,C,h.nonneg,h.bound⟩,fun ⟨h,C,b,v⟩ => ⟨C,h,b,v⟩⟩

variable {q}

abbrev pack (D : Germ.Disk) : Closed := ⟨D.c,D.r,D.nonneg⟩
abbrev unpack (d : Closed) : Germ.Disk := ⟨d.c,d.r,d.nn⟩

abbrev Script (q : B.Privacy) (X Y : Ban ℂ S) :=
  Entry (B := gBoard q ℂ) X Y

structure Wears (f : of (U := U) X ⟶ of Y) (a : Script q X Y) : Prop where
  coeff (d : Closed) (h : d.set ⊆ U) (hp : 0 < d.r) :
    (expands (unpack d) h).map f = a.coeff d
  eval (z : ℂ) (hz : z ∈ U) : (ArcCat.eval z hz).map f = a.val z

variable {a : Script q X Y}

lemma develop (ha : Expanded a U) (D : Germ.Disk) (h : D.set ⊆ U) (hp : 0 < D.r) :
    Thin (a.coeff (pack D)) ∧
      ∀ z : ℂ, ‖z‖ < 1 →
        HasSum (fun k => z^k • a.coeff (pack D) k) (a.val (D.c + D.r*z)) := by
  obtain ⟨W,e,⟨C,r,hb⟩,ht⟩ := ha (pack D) h hp
  have hm := ((e9_iff q _ _ _).mp ⟨_,hb⟩).2.marked.recurs
  refine ⟨⟨W,e,hm⟩,fun z hz => ?_⟩
  have hs := (hm.scale hz.le).summable.hasSum
  have he := tendsto_nhds_unique hs.tendsto_sum_nat (ht z hz)
  rw [he] at hs
  simpa using hs.pre e.inv

lemma recover (ha : Expanded a U) :
    ∃ f : of (U := U) X ⟶ of Y, NColumn f ∧ Wears f a := by
  obtain ⟨_,hc,hc',hv⟩ := exists_compatible_thin a.val _
    (fun D h hp => (develop ha D h hp).1)
    (fun D h hp z hz => ((develop ha D h hp).2 z hz).tendsto_sum_nat)
  exact ⟨_, hc.nColumn,fun d => hc' (unpack d),fun z hz => hv ⟨z,hz⟩⟩

lemma describe (q : B.Privacy) (f : of (U := U) X ⟶ of Y) :
    ∃ a : Script q X Y, Wears f a := by
  classical
  exact ⟨⟨value f, fun d => if h : d.set ⊆ U then (expands (unpack d) h).map f else 0⟩,
    fun d h _ => by simp [h], fun z hz => (value_mem _ hz).symm⟩

lemma Wears.plus {f : of (U := U) X ⟶ of X} {a : Script q X X} (h : Wears f a) :
    Wears (f + 𝟙 _) a.plusId where
  coeff d hd hp := by
    funext k
    rw [Functor.map_add, CategoryTheory.Functor.map_id, h.coeff d hd hp]; rfl
  eval z hz := by
    rw [Functor.map_add, CategoryTheory.Functor.map_id, h.eval z hz]; rfl

variable {f : of (U := U) X ⟶ of Y}

lemma Wears.singly (h : Wears f a) (hf : NColumn f) :
    ∃ W, ∃ e : W ≅ X, ocost e.hom 0 = 0 ∧
      ∀ d : Closed, d.set ⊆ U → 0 < d.r → Develops a d e ∧
        ∃ t, ∀ k, ocost (e.hom ≫ a.coeff d k) t = 0 := by
  obtain ⟨W,e,he,hg⟩ := hf.column.exists_fitted
  refine ⟨_,e,he,fun d hd hp => ⟨⟨?_,?_⟩,?_⟩⟩
  · obtain ⟨r,hr⟩ := exists_mark (hg.recurrence hf (unpack d) hd)
    rw [h.coeff d hd hp] at hr
    obtain ⟨C,hC⟩ := (e9_iff q ..).mpr ⟨he,hr⟩
    exact ⟨C,r,hC⟩
  · intro z hz
    have := hf.column.hasSum_value (unpack d) hd hz.le
    rw [value_mem _ (hd (mem_disk _ hz.le)), h.eval,h.coeff d hd hp] at this
    simpa using (this.pre e.hom).tendsto_sum_nat
  · rw [← h.coeff d hd hp]
    exact hg _ _

lemma Wears.expanded (h : Wears f a) (hf : NColumn f) : Expanded a U := by
  obtain ⟨_,e,-,he⟩ := h.singly hf
  exact fun d hd hp => ⟨_,e,(he d hd hp).1⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.AnalyticResult
