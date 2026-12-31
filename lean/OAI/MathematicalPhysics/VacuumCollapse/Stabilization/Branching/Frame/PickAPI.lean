module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame

open scoped Names

open_stabilization_methods

/-!
# Picking a frame with estimates

For solution tuning and rendering (cf. Hc4, Hf4), using continuation
by the Frame Lemma mechanism (V.F1).

* At an ordinary alignment we may pick the nearby red alignment for
  perturbed fields.
* In laser arguments we are at an intermediate center which needn't
  even converge smoothly to the ordinary reference. Instead we have an
  auxiliary field that does (and agrees with the center on a possibly
  narrow tube around its red ray). We pick on the halo of the center
  with the appropriate polynomial loss budget. Picks are still by a
  deterministic seed rule, not requiring e.g. feeding in tube data.
* `Aim` captures the configuration of reference and center. See
  `Aim.self` for ordinary centers.
* `Admissible` describes the picks we control.
* `Aim.strike`, `Aim.cube` with `[PickAPI]`: control at single points
  and on cubes of variations. Notably while the readings output the rates,
  we may supply the normalization data.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Frame

open _root_.Set SmoothBranching.Bichar SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped _root_.ContDiff SmoothBranching.FastInstances

variable {a : ℕ}

def pick (a : ℕ) (P : ℝ) (g : Met) (e : Phase) : Rates :=
  Frame.read a P g (locate P g e)

def pickSlots (a : ℕ) (P : ℝ) (g : Met) (e : Phase) (c : Rates) : ℝ → Slot a :=
  readSlots a P g (locate P g e) c

section

variable [ReadingAPI] {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}

theorem Aligned.locate_eq (h : Aligned P g r s) :
    locate P g (seam s) = seam s :=
  h.facts.red.toFixed.locate_self

theorem Aligned.pick_eq (h : Aligned P g r s) :
    pick a P g (seam s) = r := by
  rw [pick, h.locate_eq]
  exact h.facts.red.facts.read_eq

theorem Aligned.pickSlots_eq (h : Aligned P g r s) :
    pickSlots a P g (seam s) (s 0).norms = s := by
  rw [pickSlots, h.locate_eq]
  exact h.facts.readSlots_eq

end

local notation "Field" => Ground (Ten ℝ)

/-- Auxiliary "clean air" for following rays. -/
structure CleanAir (b : Budget) (P : ℝ) (m : ℕ) (u : Field) (s : ℝ → Slot a)
    (uc : Hy Field) (sc : Hy (ℝ → Slot a)) (air : Hy Field) : Prop where
  period : Ev (Function.Periodic air P)
  tends : ∀ t ∈ Icc 0 P, TendsCAt m uf (fun i => (@air i).uncurry) u.uncurry ((s t).pt t)
  tube : ∀ (t : Hy ℝ) (x : Hy (V 3)), Ev (t ∈ Icc 0 P) →
    ‖tx t x - (sc t).pt t‖ ≺₀[b] 1 → Ev (air t x = uc t x)

/-- A center alignment tracking an ordinary reference. -/
structure Aim (b : Budget) (P : ℝ) (m : ℕ)
    (u : Field) (r : Rates) (s : ℝ → Slot a)
    (uc : Hy Field) (rc : Hy Rates) (sc : Hy (ℝ → Slot a)) : Prop where
  period : Function.Periodic u P
  aligned : Aligned P (Ha.met u) r s
  period_c : Ev (Function.Periodic uc P)
  aligned_c : Ev (Aligned P (Ha.met uc) rc sc)
  seam : ‖Frame.seam sc - Frame.seam s‖ ≺₀ 1
  norms : ‖(sc 0).norms - (s 0).norms‖ ≺₀ 1
  air : ∃ air : Hy Field, CleanAir b P m u s uc sc air

/-- Variations from a center in `Aim`. -/
structure Admissible (b : Budget) (P : ℝ) (m : ℕ)
    (uc : Hy Field) (sc : Hy (ℝ → Slot a))
    (v : Hy Field) (e : Hy Phase) (c : Hy Rates) : Prop where
  period : Ev (Function.Periodic v P)
  field : v - uc ≺₀g[b, Ground.Iso m univ] 1
  seed : ‖e - seam sc‖ ≺₀[b] 1
  norms : ‖c - (sc 0).norms‖ ≺₀[b] 1

/-- Two frames nearly agree, with their field jets at the respective tips. -/
structure PickClose (b : Budget) (k : ℕ)
    (v : Hy Field) (R : Hy Rates) (S : Hy (ℝ → Slot a))
    (u : Hy Field) (r : Hy Rates) (s : Hy (ℝ → Slot a)) : Prop where
  seam : ‖Frame.seam S - Frame.seam s‖ ≺₀[b] 1
  rates : ‖R - r‖ ≺₀[b] 1
  slots : S - s ≺₀g[b, Gauge.ofNorm.cube k univ] 1
  jet : ∀ (j : ℕ), j ≤ k → ∀ t : Hy ℝ,
    ‖iteratedFDeriv ℝ j v.uncurry ((S t).pt t) -
      iteratedFDeriv ℝ j u.uncurry ((s t).pt t)‖ ≺₀[b] 1
  cd_tip : Ev (∀ t, ContDiffAt ℝ k v.uncurry ((S t).pt t))

structure Strike (b : Budget) (P : ℝ) (k : ℕ)
    (u : Field) (r : Rates) (s : ℝ → Slot a)
    (uc : Hy Field) (rc : Hy Rates) (sc : Hy (ℝ → Slot a))
    (v : Hy Field) (e : Hy Phase) (c : Hy Rates)
    (R : Hy Rates) (S : Hy (ℝ → Slot a)) : Prop where
  aligned : Ev (Aligned P (Ha.met v) R S)
  seam : Ev (Frame.seam S = locate P (Ha.met v) e)
  norms : Ev ((S 0).norms = c)
  cd : Ev (ContDiff ℝ k S)
  center : PickClose b k v R S uc rc sc
  ref : PickClose .base k v R S u r s

def Pickable (a : ℕ) (b : Budget) (P : ℝ) (m : ℕ)
    (v : Hy Field) (e : Hy Phase) (c : Hy Rates) : Prop :=
  ∃ (u : Field) (r : Rates) (s : ℝ → Slot a)
    (uc : Hy Field) (rc : Hy Rates) (sc : Hy (ℝ → Slot a)),
    Aim b P m u r s uc rc sc ∧ Admissible b P m uc sc v e c

structure PickBounds (b : Budget) (k : ℕ) (B : Hy Box)
    (R : HC Rates) (S : HC (ℝ → Slot a)) : Prop where
  seam : B.N (Frame.seam S) ≲[b] 1
  rates : B.N R ≲[b] 1
  slots : S ≲g[b, (Gauge.ofNorm.cube k univ).box B] 1

variable {b : Budget} {P : ℝ} {m d k : ℕ}
  {u : Field} {r : Rates} {s : ℝ → Slot a}
  {uc : Hy Field} {rc : Hy Rates} {sc : Hy (ℝ → Slot a)}

theorem Aim.self (hp : Function.Periodic u P) (ha : Aligned P (Ha.met u) r s)
    (hs : ∀ t ∈ Icc 0 P, ContDiffAt ℝ m u.uncurry ((s t).pt t)) :
    Aim b P m u r s u r s :=
  ⟨hp, ha, .of_forall hp, .of_forall ha, by simp; exact .zero, by simp; exact .zero,
    u, .of_forall hp, fun t h => (hs t h).tendsCAt, fun _ _ _ _ => .of_forall rfl⟩

class PickAPI : Prop where
  strike {a k m : ℕ} {b : Budget} {P : ℝ}
    {u : Field} {r : Rates} {s : ℝ → Slot a}
    {uc : Hy Field} {rc : Hy Rates} {sc : Hy (ℝ → Slot a)}
    {v : Hy Field} {e : Hy Phase} {c : Hy Rates} :
    Aim b P m u r s uc rc sc → a + k + 8 ≤ m →
    Admissible b P m uc sc v e c →
    Strike b P k u r s uc rc sc v e c
      (pick a P (Ha.met v) e) (pickSlots a P (Ha.met v) e c)
  /-- Cube bounds. Center can vary for each vertex. Seed need only be
  very close vertex-by-vertex to a controlled cube. -/
  cube {a k d m : ℕ} {b : Budget} {P : ℝ} {B : Hy Box}
    {v : HC Field} {e e₀ : HC Phase} {c : HC Rates} :
    a + k + d + 8 ≤ m → Ev (B.dim ≤ d) →
    (∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      Pickable a b P m (vertex i v) (vertex i e) (vertex i c)) →
    (v - vertex ∅ v ≲g[b, (Ground.Iso m univ).box B] 1) →
    (B.N c ≲[b] 1) →
    (B.N e₀ ≲[b] 1) →
    (∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      ‖vertex i e - vertex i e₀‖ ≺₀[b] 1) →
    PickBounds b k B (pick a P (Ha.met v) e) (pickSlots a P (Ha.met v) e c)

namespace Aim

export PickAPI (strike)

end Aim

/-- Cube bounds when center is fixed; no cube regularity asked of the seed. -/
theorem Aim.cube [PickAPI]
    {B : Hy Box} {v : HC Field} {e : HC Phase} {c : HC Rates}
    (h : Aim b P m u r s uc rc sc)
    (hm : a + k + d + 8 ≤ m) (hd : Ev (B.dim ≤ d))
    (ha : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      Admissible b P m uc sc (vertex i v) (vertex i e) (vertex i c))
    (hv : v - vertex ∅ v ≲g[b, (Ground.Iso m univ).box B] 1)
    (hc : B.N c ≲[b] 1) :
    PickBounds b k B (pick a P (Ha.met v) e) (pickSlots a P (Ha.met v) e c) := by
  refine PickAPI.cube (e₀ := Frame.seam sc) hm hd
    (fun i hi => ⟨_, _, _, _, _, _, h, ha i hi⟩) hv hc ?_
    (fun i hi => (ha i hi).seed)
  simp only [Box.N_const]
  apply b.of_bound
  refine .trans ?_ (h.seam.bound.add (.const ‖Frame.seam s‖))
  exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_norm_sub_add ..))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame
