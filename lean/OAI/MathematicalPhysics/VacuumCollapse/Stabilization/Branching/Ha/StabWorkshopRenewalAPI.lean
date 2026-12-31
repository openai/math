module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopPlans
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroLinearUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Transfer torus estimates to machine estimates

* Wellposedness budget (without delay).
* Transfer masked high-passed monodromy chain estimates (He) from
  Fourier arrays to chamber estimates.
* If the mask is 1 on the **active** part, it has no effect; thus
  growth bound ⇒ Decay.

On the torus there are no chamber cuts on the RHS at seams. In the
chamber one can insert a chamber cut anywhere in this product in
effect (equality on outer chamber phase is preserved), thanks to
the choice of stencil for high pass and to no-delay propagation.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

def Machine.onTorus (l : Machine I) :=
  He.wave l.choice l.damp l.k l.w

def Shop.mask (c : Shop) (χ : V 3 → ℝ) : Module.End ℝ (Phase (I → ℝ)) :=
  let m : Module.End ℝ (V 3 → I → ℝ) :=
    LinearMap.pi fun x => χ x • LinearMap.proj x
  c.cutPair ∘ₗ m.prodMap m

def Drum.masked (D : Drum) (l : Machine I) (c : Shop) (χ : V 3 → ℝ) :
    Module.End ℝ (Phase (I → ℝ)) :=
  c.mask χ ∘ₗ D.step l c

def Drum.torStep (D : Drum) (l : Machine I) (s : ℝ) (χ : V 3 → ℝ) :=
  He.wall χ ∘ₗ He.period D.period s l.onTorus ∘ₗ He.HP D.stencil D.n D.len

/-- A constant working for transfer of all masked-chain estimates.
The transfer constant need not depend on the mask. -/
def Drum.TransferCost (I : Type) [Fintype I] (st : Stencil 3) (s t K : ℝ) : Prop :=
  ∀ {c : Shop} {D : Drum} {l : ℕ → Machine I} {n : ℕ} {χ : V 3 → ℝ}
    {C A : ℝ} {x : ℕ → Phase (I → ℝ)},
    c.erase.Good → c.st = st →
    D.Good c.erase →
    (∀ i < n, (l i).NoDelay ∧ (l i).Can c.erase s D.slab) →
    ContDiff ℝ ∞ χ → TPer χ →
    Bd (waveWt s) (waveWt t) (He.chain (fun i => D.torStep (l i) s χ) 0 n) C →
    (c.erase.state 20 0).mem (x 0) → Phase.gauge s (x 0) A →
    (∀ i < n, x (i+1) = D.masked (l i) c χ (x i)) →
    Phase.gauge t (x n) ((K * C) * A)

class TransferAPI : Prop where
  estimate (I : Type) [Fintype I] (st : Stencil 3) {s : ℝ} (hs : 1 ≤ s) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {l : Machine I} {c : Shop} {a z C : ℝ}, c.st = st → a < z →
        l.NoDelay → l.Can c s (Icc a z) →
        WP (fixedQ (waveWt s)) a z l.onTorus C →
        l.Estimate c s a z (K * C)
  mask (I : Type) [Fintype I] (st : Stencil 3) {s : ℝ} (hs : 1 ≤ s) {χ : V 3 → ℝ}
      (hc : ContDiff ℝ ∞ χ) (hp : TPer χ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {c : Shop} {x : Phase (I → ℝ)} {t A : ℝ},
        c.Good → c.st = st → (c.state 20 t).mem x → Phase.gauge s x A →
        c.state s t (c.mask χ x) (K * A)
  mask_fixed {I : Type} [Fintype I] {c : Shop} {χ : V 3 → ℝ}
      {x : Phase (I → ℝ)} {t : ℝ}
      (hc : ContDiff ℝ ∞ χ) (hp : TPer χ) (hg : c.Good) (hx : (c.state 20 t).mem x)
      (he : ∀ y ∈ c.out, χ y ≠ 1 → x.1 y = 0 ∧ x.2 y = 0) :
    c.mask χ x = x
  chain (I : Type) [Fintype I] (st : Stencil 3) {s t : ℝ} (ht : 1 ≤ t) (hs : t ≤ s) :
    ∃ K, 0 < K ∧ Drum.TransferCost I st s t K

  decay (I : Type) [Fintype I] (st : Stencil 3) {s t : ℝ} (ht : 1 ≤ t) (hs : t ≤ s) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {D : Drum} {l : Machine I} {c : Shop} {χ : V 3 → ℝ} {α C : ℝ},
        D.Good c → c.st = st → c.inner D.period = c.inner 0 →
        l.NoDelay → l.Can c s D.slab →
        ContDiff ℝ ∞ χ → TPer χ → EqOn χ 1 (c.out \ c.inner 0) →
        He.Grows D.period α (waveWt s) (waveWt t) (D.torStep l s χ) C →
        D.Decay l c s t α (K * C)

variable [TransferAPI]
  {b : Budget} {l : Hy (Machine I)} {c : Hy Shop} {s t α : ℝ}

theorem Machine.bid_of_uwp {a z : Hy ℝ} (hs : 1 ≤ s)
    (hst : ∃ st : Stencil 3, Ev (c.st = st))
    (haz : Ev (a < z)) (hn : Ev l.NoDelay)
    (hr : Ev (l.Can c s (Icc a z)))
    (hw : UWP b (fixedQ (waveWt s)) a z l.onTorus) :
    Bid b l c s a z := by
  obtain ⟨st, he⟩ := hst
  obtain ⟨K, -, hk⟩ := TransferAPI.estimate I st hs
  obtain ⟨C, hc, hw⟩ := hw
  refine ⟨K * C, .mul_left (.const K) hc, ?_⟩
  filter_upwards [he, haz, hn, hr, hw] with _ he haz hn hr hw
  exact hk he haz hn hr.erase hw

theorem Drum.chill_of_growth {P : ℝ} {D : Hy Drum} {χ : Hy (V 3 → ℝ)}
    (ht : 1 ≤ t) (hs : t ≤ s) (ha : α < 0)
    (hst : ∃ st : Stencil 3, Ev (c.st = st))
    (hp : Ev (D.period = P))
    (hd : Ev (D.Good c)) (hi : Ev (c.inner D.period = c.inner 0))
    (hn : Ev l.NoDelay) (hr : Ev (l.Can c s D.slab))
    (hm : Ev (ContDiff ℝ ∞ χ ∧ TPer χ ∧ EqOn χ 1 (c.out \ c.inner 0)))
    (hg : He.Growth b P α (waveWt s) (waveWt t) (D.torStep l s χ)) :
    Chill b D l c s t := by
  obtain ⟨st, he⟩ := hst
  obtain ⟨K, -, hk⟩ := TransferAPI.decay I st ht hs
  obtain ⟨C, hc, hg⟩ := hg
  refine ⟨α, ha, K * C, .mul_left (.const K) hc, ?_⟩
  filter_upwards [he, hp, hd, hi, hn, hr, hm, hg] with _ he hp hd hi hn hr hm hg
  exact hk hd he hi hn hr hm.1 hm.2.1 hm.2.2 (by rw [hp]; exact hg)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
