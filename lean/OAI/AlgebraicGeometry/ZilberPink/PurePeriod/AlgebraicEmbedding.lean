module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.AlgebraicDeRhamFrame
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineAlg

/-!
# Normalizing the FormEmbedding over Qbar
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

lemma QF.act_ray (L : FlagLine s) (W : C.EquivariantDerivation δ) (h : C.QF e (C.p d)) (hd : d ∈ s.cm) (v) :
    (W.rays L d).act (L.R (C.mark e d) *ᵥ v) =
      L.R (C.mark e d) *ᵥ (δ ∘ v) := by
  rw [EquivariantDerivation.rays,act_mulVec δ _ (L.lie 0),L.act_matrix,h.cm hd W,map_zero,zero_mulVec,
    zero_add,map_zero,vs_act,zero_mulVec,add_zero]

variable (P : FormEmbedding V)

/-- A rational scale for the FormEmbedding. -/
def PeriodScaling (C : SNCModel V) [QForm C.T] (P : FormEmbedding V) (c : ℂ) : Prop :=
  c ≠ 0 ∧ ∀ i x f, C.QF f x →
    QMorphAt (fun y => (c * C.extendSection P.L (P.f i) y) • P.L.ray (f y)) x

private def note (C : SNCModel V) (P : FormEmbedding V) (e : C.T → Mat s.n) (i) (x) :=
  C.extendSection P.L (P.f i) x • P.L.ray (e x)

private lemma played (h : C.QF e (C.p d)) (j) :
    P.f j d = P.L.R (C.mark e d) *ᵥ note C P e j (C.p d) :=
  (congrFun (C.beam_extendSection (P.form j)) d).symm.trans
    (C.self_above (h.af.frame.beam P.L _))

lemma AlgebraicSNCModel.sing (G : C.AlgebraicSNCModel) : ∃ c, C.PeriodScaling P c := by
  obtain ⟨d,hd⟩ := s.cm_ne
  obtain ⟨e,h⟩ := G.qf (C.p d)
  obtain ⟨j,n⟩ := P.nonvanishing d
  obtain ⟨l,n⟩ := Function.ne_iff.mp (show note C P e j (C.p d) ≠ 0 from
    fun t => n (by rw [played P h,t,mulVec_zero]))
  change note C P e j (C.p d) l ≠ 0 at n
  refine ⟨_,inv_ne_zero n,fun i x f k => ?_⟩
  simp_rw [mul_smul]
  apply G.descend k.eventually
  · exact fun _ hy => MorphAt.pi fun l =>
      (MorphAt.const _).mul ((hy.af.lamp (C.hl_extendSection (P.form i))).apply l)
  · intro t ht ht'
    refine G.lightV (fun δ W => funext fun k => ?_)
    obtain ⟨a,r⟩ := P.sync _ _ W
    have b i u (hu : u ∈ s.cm) g (hg : C.QF g (C.p u)) v :
        δ (note C P g i (C.p u) v) = a * note C P g i (C.p u) v := by
      have p := r i u (W.cm_steady P.L hu)
      rw [played P hg,hg.act_ray P.L W hu,← mulVec_smul] at p
      exact congrFun (mulVec_injective_of_isUnit (P.L.unit hg.af.frame.mark_unit) p) v
    change δ ((note C P e j (C.p d) l)⁻¹ * note C P f i (C.p t) k) = 0
    rw [← div_eq_inv_mul,δ.leibniz_div,b i t ht f ht',b j d hd e h]
    ring

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
