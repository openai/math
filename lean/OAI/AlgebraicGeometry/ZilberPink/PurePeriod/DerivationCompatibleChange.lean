module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivationCompatible
import OAI.AlgebraicGeometry.ZilberPink.AG.ChartTangent

/-!
# Coordinates for coefficientDeriv

Pullback, and independence of chart under calm changes.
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

variable [Plots X]

section Pull
variable {Y : Type} [TopologicalSpace Y] [Plots Y] {y : Y} {p : Y → X}

lemma ax_pull (hp : HolIsoAt p y) (hz : HolIsoAt z (p y)) (f : X → E) (i) :
    ax (z ∘ p) i (f ∘ p) y = ax z i f (p y) := by rw [ax,chart_pull hp hz]; rfl

omit [DecidableEq I] in
lemma coefficientDeriv_pull_ev (hp : HolIsoAt p y) (hz : HolIsoAt z (p y))
    (s : X → Slot δ E) (f : X → E) :
    coefficientDeriv (z ∘ p) (s ∘ p) (f ∘ p) =ᶠ[𝓝 y] coefficientDeriv z s f ∘ p := by
  filter_upwards [hp.eventually,hp.holAt.continuousAt.eventually hz.eventually] with _ a b
  exact coefficientDeriv_pull a b _ _

lemma clash_pull (hp : HolIsoAt p y) (hz : HolIsoAt z (p y)) (s : X → Slot δ E) (i) (f : X → E) :
    clash (z ∘ p) (s ∘ p) i (f ∘ p) y = clash z s i f (p y) := by
  have h : ax (z ∘ p) i (f ∘ p) =ᶠ[𝓝 y] ax z i f ∘ p := by
    filter_upwards [hp.eventually,hp.holAt.continuousAt.eventually hz.eventually] with _ a b
    exact ax_pull a b _ _
  rw [clash,ax_congr (hz.comp hp) (coefficientDeriv_pull_ev hp hz s f),ax_pull hp hz,
      coefficientDeriv_congr (hz.comp hp) h,coefficientDeriv_pull hp hz]
  rfl

lemma DerivationCompatible.pull [Plots E] (h : DerivationCompatible z s f (p y)) (hp : HolIsoAt p y) (hz : HolIsoAt z (p y)) :
    DerivationCompatible (z ∘ p) (s ∘ p) (f ∘ p) y :=
  .mk' (h.hol.comp hp.holAt) ((h.good.comp hp.holAt).congr (coefficientDeriv_pull_ev hp hz s f).symm)
    (fun i => (clash_pull hp hz s i f).trans (h.no_clash i))

end Pull

lemma calm_coord (hz : HolIsoAt z x) (δ : CDer) (i) :
    ScalarCompatible z δ (fun y => z y i) x := by
  have h := hz.eventually.mono fun _ hy => coefficientDeriv_coord hy δ i
  refine ⟨hz.holAt.apply i,regAt_const.congr (EventuallyEq.symm h),fun j => ?_⟩
  rw [ax_congr hz h,ax_const,
      coefficientDeriv_congr hz (show ax z j (fun y => z y i) =ᶠ[𝓝 x] fun _ => (Pi.single j 1 : I → ℂ) i
        from hz.eventually.mono fun _ hy => chartDeriv_coord hy i _), coefficientDeriv_const]
  change 0 = δ ((Pi.single j 1 : I → ℂ) i)
  by_cases e : i = j <;> simp [e]

lemma DerivationCompatible.slot [Plots E] (h : DerivationCompatible z s f x) (hz : HolIsoAt z x)
    {t : X → Slot δ E} (e : s =ᶠ[𝓝 x] t) : DerivationCompatible z t f x := by
  have p (g : X → E) : coefficientDeriv z s g =ᶠ[𝓝 x] coefficientDeriv z t g :=
    e.mono fun _ v => by rw [coefficientDeriv,coefficientDeriv,v]
  exact ⟨h.hol,h.good.congr (p f),
    fun i => by rw [ax_congr hz (p f).symm,h.comm,(p _).self_of_nhds]⟩

variable [NormedSpace ℝ E] [Plots E] [IsHolModel E] [CompleteSpace E] {J : Type} [Fintype J] [DecidableEq J]
    {w : X → J → ℂ}

lemma ax_change (hz : HolIsoAt z x) (hw : HolIsoAt w x) (hf : HolAt f x) (j) :
    ax w j f x = ∑ i, ax w j (fun y => z y i) x • ax z i f x := by
  rw [ax,chart_change hw hz hf,chart_sum]
  simp only [ax,chart_apply hw hz.holAt]

/-- Coordinate independence provided coordinate functions themselves are calm. -/
lemma DerivationCompatible.change (h : DerivationCompatible z s f x) (hz : HolIsoAt z x) (hw : HolIsoAt w x)
    (k : ∀ i, ScalarCompatible w δ (fun y => z y i) x) :
    DerivationCompatible w s f x := by
  let D (i : I) := scalarDeriv w δ (fun y => z y i)
  let v (i : I) (y) := D i y • ax z i f y
  have ai i := ax_hol hz h.hol i
  have hv (i) : HolAt (v i) x := (k i).good.smul (ai i)
  have H := RegAt.sum (s := Finset.univ) (fun i _ => hv i)
  have ev := hz.eventually.and (hw.eventually.and h.hol.eventually)
  have e : coefficientDeriv w s f =ᶠ[𝓝 x] fun y => coefficientDeriv z s f y + ∑ i, v i y :=
    ev.mono fun _ t => coefficientDeriv_change t.1 t.2.1 t.2.2 _
  refine ⟨h.hol,(h.good.add H).congr e.symm,fun j => ?_⟩
  let K (i : I) := ax w j (fun y => z y i)
  have hk (i) : HolAt (K i) x := ax_hol hw (k i).hol j
  have a : ax w j f =ᶠ[𝓝 x] fun y => ∑ i, K i y • ax z i f y :=
    ev.mono fun _ t => ax_change t.1 t.2.1 t.2.2 j
  rw [ax_congr hw e,ax_add hw h.good H,ax_change hz hw h.good,ax_sum hw hv,
    coefficientDeriv_congr hw a,coefficientDeriv_sum hw (fun i => (hk i).smul (ai i))]
  have vv i : ax w j (v i) x =
      (∑ r, D i x • K r x • ax z r (ax z i f) x) + scalarDeriv w δ (K i) x • ax z i f x := by
    unfold v D
    rw [ax_smul hw (k i).good (ai i),(k i).comm,ax_change hz hw (ai i),Finset.smul_sum]
  simp only [vv,h.comm,coefficientDeriv_smul hw (hk _) (ai _)]
  conv => rhs; arg 2; ext i; rw [coefficientDeriv_change hz hw (ai i),smul_add,Finset.smul_sum]
  simp only [Finset.sum_add_distrib,add_assoc]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by
    rw [smul_comm,ax_symm hz h.hol]

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
