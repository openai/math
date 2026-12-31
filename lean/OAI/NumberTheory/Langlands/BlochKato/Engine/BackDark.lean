module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.BackTrace
import OAI.NumberTheory.Langlands.BlochKato.BackWorks

/-! # Free dark field through iteration -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open EN Lab Filter _root_.MeasureTheory TimeGroup Topology

variable {A : Lab finiteKit}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {p : Nat.Primes} {M : Mesh}
  {s : Script B.D A}

variable {d : PosReal} {x : State (replica d E.X) A} {y : RepSeq E.X A}

open HS _root_.MeasureTheory
open scoped RealInnerProductSpace


section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma inner_read {f g : Ω → ℝ} {u v : Lp ℝ 2 μ} (hf : f =ᵐ[μ] u) (hg : g =ᵐ[μ] v) :
    ⟪u,v⟫ = ∫ z, f z * g z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with z hz hz'
  simp [hz,hz',mul_comm]

end

lemma Shades.unique {r} {f g : PhasePair G p → ℝ} (hf : E.Shades p r x f)
    (hg : E.Shades p r x g) (hy : E.Covers x y) :
    f =ᵐ[legMeasure G p] g := by
  have af := hf.mem.coeFn_toLp.symm
  have ag := hg.mem.coeFn_toLp.symm
  have e : hf.mem.toLp f = hg.mem.toLp g := by
    refine ext_inner_right ℝ fun u => ?_
    rw [inner_read af (.refl ..), inner_read ag (.refl ..)]
    exact tendsto_nhds_unique (hf.weak y hy (Lp.memLp u)) (hg.weak y hy (Lp.memLp u))
  rw [e] at af
  exact af.trans ag.symm


namespace Backed

variable [ReplicaAPI] [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI] [TraceAPI]
  (h : E.Backed d) (g : E.Source)
include h g


variable (hp : p ∈ B.good) {r : ℝ} (hr : 0 < r)
include hp hr

private lemma spec (A) : (E.repl d).Solo A p r ∧
    ∀ x ∈ ((E.repl d).free A).dom, E.Shades p r x ((E.repl d).dark p r x) := by
  have := h.cone
  choose W tr z eq using fun n => g.solo hp hr (rep n A)
  have L := (h.covers_zero A d).lifts (h.works.free_zero A)
  obtain ⟨w,zw,tw,hw⟩ := (h.recovers_free A d).trace_zero
    (.of_forall tr) (c := 0) (by simp) L (.of_forall z)
  have a x (hx : x ∈ ((E.repl d).free A).dom) :
      E.Shades p r x (Real.sqrt r • w x : Lp ℝ 2 _) := by
    refine ⟨Lp.memLp _, ?_⟩
    intro y hy f hf
    have af := hf.coeFn_toLp.symm
    rw [← inner_read (.refl ..) af, real_inner_smul_left]
    refine ((hw (hy.lifts hx) _).const_mul _).congr' ?_
    filter_upwards [hy.mem] with n hn
    rw [← inner_read (eq n _ hn) af, real_inner_smul_left, real_inner_smul_left, mul_left_comm]
    rfl
  have b x (hx : x ∈ ((E.repl d).free A).dom) :
      E.Shades p r x ((E.repl d).dark p r x) :=
    Classical.epsilon_spec ⟨_,a x hx⟩
  refine ⟨⟨w,tw,zw, fun x hx => ?_⟩, b⟩
  obtain ⟨y,hy⟩ := h.exists_cover hx
  exact (b x hx).unique (a x hx) hy


lemma solo (A) : (E.repl d).Solo A p r := (spec h g hp hr A).1

lemma shades (hx : x ∈ ((E.repl d).free A).dom) :
    E.Shades p r x ((E.repl d).dark p r x) :=
  (spec h g hp hr A).2 _ hx

end Backed
end OAI.NumberTheory.Langlands.BlochKato.Engine
