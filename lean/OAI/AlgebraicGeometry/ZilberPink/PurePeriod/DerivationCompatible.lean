module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.CoefficientDerivation

/-!
# Vanishing of the commutator
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open AG
variable {X I : Type} [TopologicalSpace X] [Fintype I] {x : X} {z : X → I → ℂ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [DecidableEq I] {δ : CDer} {s : X → Slot δ E} {f g : X → E}

/-- Defect: commutator of an axis derivative with coefficientDeriv. -/
def clash (z : X → I → ℂ) (s : X → Slot δ E) (i : I) (f : X → E) (x : X) :=
  ax z i (coefficientDeriv z s f) x - coefficientDeriv z s (ax z i f) x

variable [Plots X]

lemma clash_congr (hz : HolIsoAt z x) (h : f =ᶠ[𝓝 x] g) (s : X → Slot δ E) (i) :
    clash z s i f x = clash z s i g x := by
  have e : ax z i f =ᶠ[𝓝 x] ax z i g := by
    filter_upwards [hz.eventually,h.eventuallyEq_nhds] with y hy t using ax_congr hy t i
  rw [clash,clash,ax_congr hz (coefficientDeriv_eventuallyEq hz h s),coefficientDeriv_congr hz e]

variable [Plots E]

/-- Good action: coefficientDeriv holomorphic, and commutator vanishing here. -/
structure DerivationCompatible (z : X → I → ℂ) (s : X → Slot δ E) (f : X → E) (x : X) : Prop where
  hol : HolAt f x
  good : HolAt (coefficientDeriv z s f) x
  comm (i) : ax z i (coefficientDeriv z s f) x = coefficientDeriv z s (ax z i f) x

abbrev ScalarCompatible (z : X → I → ℂ) (δ : CDer) := DerivationCompatible z (fun _ => sc δ)

lemma DerivationCompatible.no_clash (h : DerivationCompatible z s f x) (i) : clash z s i f x = 0 :=
  sub_eq_zero.mpr (h.comm i)

lemma DerivationCompatible.mk' (hf : HolAt f x) (h : HolAt (coefficientDeriv z s f) x) (c : ∀ i, clash z s i f x = 0) :
    DerivationCompatible z s f x := ⟨hf,h,fun i => sub_eq_zero.mp (c i)⟩

lemma DerivationCompatible.congr (hf : DerivationCompatible z s f x) (hz : HolIsoAt z x) (e : f =ᶠ[𝓝 x] g) :
    DerivationCompatible z s g x :=
  .mk' (hf.hol.congr e) (hf.good.congr (coefficientDeriv_eventuallyEq hz e s))
    (fun i => (clash_congr hz e.symm s i).trans (hf.no_clash i))

lemma calm_const (z : X → I → ℂ) (s : Slot δ E) (c : E) (x) :
    DerivationCompatible z (fun _ => s) (fun _ => c) x := by
  refine ⟨regAt_const,?_,fun i => ?_⟩
  · simp only [funext (coefficientDeriv_const z (fun _ => s) c)]
    exact regAt_const
  · rw [funext (coefficientDeriv_const z (fun _ => s) c),ax_const,funext (ax_const z i c),coefficientDeriv_zero]

lemma calm_zero (z : X → I → ℂ) (s : X → Slot δ E) (x) :
    DerivationCompatible z s (fun _ => 0) x := by
  refine ⟨regAt_const,?_,fun i => ?_⟩
  · rw [funext (coefficientDeriv_zero z s)]; exact regAt_const
  · rw [funext (coefficientDeriv_zero z s),ax_const,funext (ax_const z i (0 : E)),coefficientDeriv_zero]

variable [NormedSpace ℝ E] [IsHolModel E] [CompleteSpace E]

lemma clash_add (hz : HolIsoAt z x) (hf : HolAt f x) (hg : HolAt g x)
    (h : HolAt (coefficientDeriv z s f) x) (k : HolAt (coefficientDeriv z s g) x) (i) :
    clash z s i (fun y => f y + g y) x = clash z s i f x + clash z s i g x := by
  have p := hz.eventually.and (hf.eventually.and hg.eventually)
  rw [clash,clash,clash,ax_congr hz (p.mono fun y t => coefficientDeriv_add t.1 t.2.1 t.2.2 s),
    ax_add hz h k,coefficientDeriv_congr hz (p.mono fun y t => ax_add t.1 t.2.1 t.2.2 i),
    coefficientDeriv_add hz (ax_hol hz hf i) (ax_hol hz hg i)]
  abel

lemma DerivationCompatible.add (h : DerivationCompatible z s f x) (k : DerivationCompatible z s g x) (hz : HolIsoAt z x) :
    DerivationCompatible z s (fun y => f y + g y) x := by
  refine .mk' (h.hol.add k.hol) ((h.good.add k.good).congr ?_) (fun i => ?_)
  · filter_upwards [hz.eventually,h.hol.eventually,k.hol.eventually]
      with y hy a b using (coefficientDeriv_add hy a b s).symm
  · rw [clash_add hz h.hol k.hol h.good k.good,h.no_clash,k.no_clash,zero_add]

lemma DerivationCompatible.sum {J : Type} (hz : HolIsoAt z x) {f : J → X → E} (h : ∀ j, DerivationCompatible z s (f j) x)
    (t : Finset J) : DerivationCompatible z s (fun y => ∑ j ∈ t, f j y) x := by
  classical
  induction t using Finset.induction with
  | empty => simpa using calm_zero z s x
  | insert j t hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih hz

lemma clash_smul {a : X → ℂ} (hz : HolIsoAt z x) (ha : HolAt a x) (hf : HolAt f x)
    (h : HolAt (scalarDeriv z δ a) x) (k : HolAt (coefficientDeriv z s f) x) (i) :
    clash z s i (fun y => a y • f y) x =
      a x • clash z s i f x + clash z (fun _ => sc δ) i a x • f x := by
  have p := hz.eventually.and (ha.eventually.and hf.eventually)
  have u := ax_hol hz hf i
  have v := ax_hol hz ha i
  rw [clash,clash,clash,ax_congr hz (p.mono fun y t => coefficientDeriv_smul t.1 t.2.1 t.2.2 s),
    ax_add hz (ha.smul k) (h.smul hf),ax_smul hz ha k,ax_smul hz h hf,
    coefficientDeriv_congr hz (p.mono fun y t => ax_smul t.1 t.2.1 t.2.2 i),
    coefficientDeriv_add hz (ha.smul u) (v.smul hf),coefficientDeriv_smul hz ha u,coefficientDeriv_smul hz v hf,
    sub_smul,smul_sub]
  unfold scalarDeriv
  abel

lemma DerivationCompatible.smul {a : X → ℂ} (h : ScalarCompatible z δ a x) (k : DerivationCompatible z s f x)
    (hz : HolIsoAt z x) :
    DerivationCompatible z s (fun y => a y • f y) x := by
  refine .mk' (h.hol.smul k.hol) (((h.hol.smul k.good).add (h.good.smul k.hol)).congr ?_)
    (fun i => ?_)
  · filter_upwards [hz.eventually,h.hol.eventually,k.hol.eventually]
      with y hy u v using (coefficientDeriv_smul hy u v s).symm
  · rw [clash_smul hz h.hol k.hol h.good k.good,h.no_clash,k.no_clash]; simp

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
