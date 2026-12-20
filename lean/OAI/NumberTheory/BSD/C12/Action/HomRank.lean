module

public import OAI.NumberTheory.BSD.C06.Lex.Defs
public import OAI.NumberTheory.BSD.Cat.Arrow.Metric

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.HeckeWeil.AR
open Set Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.LexMod

variable {S : LexChart} {C : Stage}

def HomRank (F : LexMod S C) : Prop :=
  ∀ {G : LexMod S C} (t : F.Hom G) (U : S.Obj),
    (t.app U).rk = U.vb.rank * t.base.rk

variable {F G : LexMod S C}

namespace HomRank

variable (hr : F.HomRank)
include hr

lemma vol (U : S.Obj) :
    (F.obj U).vol = U.vb.rank * F.base.vol := by
  simpa [Hom.base] using hr F.id U

section strict
variable [C.Strict]

lemma dist_app (t u : F.Hom G) (U : S.Obj) :
    dist (t.app U) (u.app U) = U.vb.rank * dist t.base u.base := by
  let v : F.Hom G := {
    app := fun V => t.app V - u.app V
    naturality := by
      intros
      ext
      simp [Hom.naturality_apply]
  }
  exact hr v U

lemma base_injective : Function.Injective (Hom.base : F.Hom G → _) := by
  intro t u h
  apply Hom.ext
  intro U
  rw [← dist_eq_zero, hr.dist_app, h, dist_self, mul_zero]

end strict

variable [C.Full]

lemma isClosed_range_base : IsClosed (range (Hom.base : F.Hom G → _)) := by
  apply IsSeqClosed.isClosed
  intro x y hx ht
  choose t heq using hx
  have ht₀ : Tendsto (fun n => (t n).base) atTop (𝓝 y) := by simpa only [heq] using ht
  have hc (U) : CauchySeq (fun n => (t n).app U) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp only [hr.dist_app _ _ U]
    have hc₀ := cauchySeq_iff_tendsto_dist_atTop_0.mp ht₀.cauchySeq
    simpa using hc₀.const_mul (U.vb.rank : ℝ)
  choose app ha using fun U => cauchySeq_tendsto_of_complete (hc U)
  refine ⟨⟨app, ?_⟩, tendsto_nhds_unique (ha _) ht₀⟩
  intro U V f
  have h₁ : Tendsto (fun n => ((t n).app V).comp (F.map U V f)) atTop
      (𝓝 ((app V).comp (F.map U V f))) :=
    (Obj.Hom.continuous_comp.tendsto (_, _)).comp ((ha V).prodMk_nhds tendsto_const_nhds)
  simp only [Hom.naturality] at h₁
  exact tendsto_nhds_unique h₁
    ((Obj.Hom.continuous_comp.tendsto (_, _)).comp (tendsto_const_nhds.prodMk_nhds (ha U)))

end HomRank

end OAI.NumberTheory.BSD.LexMod
