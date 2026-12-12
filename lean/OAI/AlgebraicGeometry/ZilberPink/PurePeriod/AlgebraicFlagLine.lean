module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.AlgebraicEmbedding
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineAlg
import OAI.AlgebraicGeometry.ZilberPink.AG.CPRep

/-!
# FlagLine line over Qbar
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}
namespace SNCModel
variable {C : SNCModel V} {N : ℕ} {x : C.T} {d : s.D} {i : C.ι}
variable {I : Type} [Fintype I] {z : C.T → I → ℂ} {b : Finset I} {δ : CDer}
variable [QForm V.X] [QForm C.T] {e : C.T → Mat s.n}

namespace QF

/-- In a rational frame one can choose local rational coordinates
of a generator of the FormEmbedding line. -/
lemma light (h : C.QF e x) (P : FormEmbedding V) :
    ∃ v : C.T → ℂ, v x ≠ 0 ∧ QMorphAt (fun y => v y • P.L.ray (e y)) x := by
  obtain ⟨c,n,r⟩ := h.gold.sing P
  obtain ⟨j,-⟩ := Function.ne_iff.mp (P.L.ray_ne h.unit)
  let : Nonempty P.L.m := ⟨j⟩
  let f y := CP.proj (P.L.ray (e y))
  have q : QMorphAt f x := by
    apply h.gold.descend h.eventually
    · intro y k
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (P.L.ray_ne k.unit)
      apply MorphAt.of_rep (k.af.flash hi)
      filter_upwards [k.af.eventually,k.af.ray_open hi] with a ka n
      exact CP.rep_smul (CP.rep_proj (P.L.ray_ne ka.unit)) (inv_ne_zero n)
    · intro d hd k
      obtain ⟨i,hi⟩ := P.nonvanishing d
      have ne : C.extendSection P.L (P.f i) (C.p d) ≠ 0 := by
        rwa [Ne,← C.beam_zero_iff P.L,C.beam_extendSection (P.form i)]
      exact qpt_cp.mpr ⟨_,CP.rep_smul (CP.rep_proj (P.L.ray_ne k.unit)) (mul_ne_zero n ne),
        (r i _ _ k).map_qpt (k.gold.pt hd)⟩
  obtain ⟨w,qw,rw'⟩ := q.exists_rep
  have p : ∀ᶠ y in qnhds x, ∃ u : ℂˣ, u • (P.L.ray (e y)) = w y := by
    filter_upwards [rw',h.eventually] with y ry hy
    exact (CP.rep_proj (P.L.ray_ne hy.unit)).exists_unit_smul ry
  let u y := Classical.epsilon (fun u : ℂˣ => u • P.L.ray (e y) = w y)
  exact ⟨fun y => (u y).val,(u x).ne_zero,qw.congr (p.mono fun _ hy =>
    (Classical.epsilon_spec hy).symm)⟩

end QF
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
