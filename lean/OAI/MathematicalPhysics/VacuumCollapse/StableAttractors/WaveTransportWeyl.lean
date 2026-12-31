module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefect
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI

/-!
# Shortcuts for action by Weyl operators

Internal bundle. Pulls in the operator calculus, weak limit and
Sobolev path tools for the qualitative propagation proofs.

* `MatSym d ι κ`: symbols (ι × κ matrices). `Op m a`:
  estimates in order m. Using notation `a ⋆ₛ b` for Weyl product,
  `a ⋆ₒ x` for application.
* At Sobolev level s, `Has s x` is membership, `Ct I s y` a
  continuous path (through the ultrafilter).
* Helpers here make it cheap to repeatedly pass operands through
  operators (or establish identities on such operands). Some also
  discharge basic arithmetic on Sobolev levels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive Wave.FastMat Wave.WeylNotation

@[expose] public section
noncomputable section
open scoped Price

section
namespace Wave.HF.Weyl

open PDO
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev MatSym (d : ℕ) (ι κ : Type) := Symb d (Matrix ι κ ℂ)

abbrev ct (a : MatSym d ι κ) : MatSym d κ ι := fun z => (a z).conjTranspose

abbrev Op (m : ℝ) (a : ℋ (MatSym d κ ι)) : Prop := plan.S m 1 a

abbrev Has (s : ℝ) (x : ℋ (V d ι)) : Prop := Ev ((H d ι).Has s x)

abbrev Ct (I : ℋ (Set ℝ)) (s : ℝ) (x : ℋ (ℝ → V d ι)) : Prop :=
  Ev ((H d ι).ContOn s x I)

variable {s t : ℝ}

namespace Has
variable {x y : ℋ (V d ι)}

theorem lower (hx : Has s x) (h : t ≤ s := by price only) : Has t x := by
  evt [hx]; exact hx.lower h

theorem lift (hx : Has s x) (m : ℝ) (h : t+m ≤ s := by price only) :
    Has t (up m x) := by
  evt [hx]; exact has_up.mpr (hx.lower h)

theorem add (hx : Has s x) (hy : Has s y) : Has s (x+y) := by
  evt [hx, hy]; exact hx.add hy

theorem sub (hx : Has s x) (hy : Has s y) : Has s (x-y) := by
  evt [hx, hy]; exact hx.sub hy

end Has

end Wave.HF.Weyl
end

section
namespace PDO.Plan.S
open Wave Wave.HF Wave.HF.Weyl
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {a c : ℋ (MatSym d κ ι)} {b : ℋ (MatSym d ι μ)}
  {x y : ℋ (V d ι)} {z : ℋ (V d μ)}
  {s t m n : ℝ}

local notation "p" => ((1/2:ℝ))

theorem cir (ha : Op m a) (hb : Op n b) : Op (m+n) (a ⋆ₛ b) := by
  simpa only [one_mul] using! ha.compM hb p

theorem ct (ha : Op m a) : Op m (Weyl.ct a) := ha.conjTranspose

theorem act (ha : Op m a) (hx : Has s x) : Has (s-m) (a ⋆ₒ x) :=
  has_opM ha p hx

theorem actW (ha : Op m a) (hx : Weak (H d ι) s x) (h : t ≤ s-m := by price only) :
    Weak (H d κ) t (a ⋆ₒ x) := (hx.opM ha p).lower h

theorem actS (ha : Op m a) (hx : HF.Small (H d ι) s x) (h : t ≤ s-m := by price only) :
    HF.Small (H d κ) t (a ⋆ₒ x) := (hx.opM ha p).lower h

theorem gainS (ha : Op m a) (hx : Weak (H d ι) s x) (h : t < s-m := by price only) :
    HF.Small (H d κ) t (a ⋆ₒ x) := (hx.opM ha p).small h

theorem cir_act (ha : Op m a) (hb : Op n b) (hx : Has s z) :
    Ev ((a ⋆ₛ b) ⋆ₒ z = a ⋆ₒ b ⋆ₒ z) :=
  ha.opM_compM hb p (has_plan hx)

theorem add_act (ha : Op m a) (hc : Op n c) (hx : Has s x) :
    Ev ((a + c) ⋆ₒ x = a ⋆ₒ x + c ⋆ₒ x) :=
  ha.opM_add_left hc p (has_plan hx)

theorem sub_act (ha : Op m a) (hc : Op n c) (hx : Has s x) :
    Ev ((a - c) ⋆ₒ x = a ⋆ₒ x - c ⋆ₒ x) :=
  ha.opM_sub_left hc p (has_plan hx)

theorem act_add (ha : Op m a) (hx : Has s x) (hy : Has t y) :
    Ev (a ⋆ₒ (x+y) = a ⋆ₒ x + a ⋆ₒ y) :=
  ha.opM_add p (has_plan hx) (has_plan hy)

theorem act_sub (ha : Op m a) (hx : Has s x) (hy : Has t y) :
    Ev (a ⋆ₒ (x-y) = a ⋆ₒ x - a ⋆ₒ y) :=
  ha.opM_sub p (has_plan hx) (has_plan hy)

theorem rp_act (ha : Op m a) {v : ℋ (V d κ)} (hx : Has s x) (hv : Has t v)
    (h : m ≤ s+t := by price only) :
    Ev (rpair (a ⋆ₒ x) v = rpair x (Weyl.ct a ⋆ₒ v)) := by
  evt [rpair_opM ha p hx hv h] with e
  rw [rpair_comm, e, show 1-p=p by norm_num, rpair_comm]

theorem shift_act [DecidableEq ι] [DecidableEq κ] (ha : Op m a) (j : ℝ) (hx : Has s x) :
    Ev (Wave.HF.shiftM 1 j a ⋆ₒ up j x = up j (a ⋆ₒ x)) := by
  evt [ha.opM_shiftM j (hx.lift (t := s-j) j)] with he
  rwa [show (@plan d).R = 1 from rfl, ← up_eq, ← up_eq, up_up, neg_add_cancel, up_zero] at he

end PDO.Plan.S
end

namespace Wave.HF.Weyl
open PDO
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {I : ℋ (Set ℝ)}
  {s t m : ℝ} {x y : ℋ (ℝ → V d ι)}

namespace Ct

theorem has (hx : Ct I s x) {r : ℋ ℝ} (hr : Ev (r ∈ I)) : Has s (x r) := by
  evt [hx, hr]
  exact hx.has hr

theorem lower (hx : Ct I s x) (h : t ≤ s := by price only) : Ct I t x := by
  evt [hx]; exact hx.lower h

theorem add (hx : Ct I s x) (hy : Ct I s y) : Ct I s (x+y) := by
  evt [hx, hy]; exact hx.add hy

theorem sub (hx : Ct I s x) (hy : Ct I s y) : Ct I s (x-y) := by
  evt [hx, hy]; exact hx.sub hy

theorem lift (hx : Ct I s x) (m : ℝ) (h : t+m ≤ s := by price only) :
    Ct I t (fun r => up m (x r)) := by
  evt [hx]
  exact (contOn_up m).mpr (hx.lower h)

theorem rp (hx : Ct I s x) (hy : Ct I t y) (h : 0 ≤ s+t := by price only) :
    Ev (ContinuousOn (fun r => rpair (x r) (y r)) I) := by
  evt [hx, hy]; exact continuousOn_rpair hx hy h

theorem act {a : ℋ (ℝ → MatSym d κ ι)} {T : Clock} {q : ℕ∞} {D : ℋ ℝ}
    (hx : Ct I s x) (ha : plan.TS T q m D a) (hi : Ev (I ⊆ T.dom)) :
    Ct I (s-m) (fun r => a r ⋆ₒ x r) := ha.opM_contOn _ hi hx

end Ct

variable [DecidableEq ι]

abbrev wt (j : ℝ) : MatSym d ι ι := weightM ι 1 j

theorem wt_op (j : ℝ) : Op j (wt (d := d) (ι := ι) j) :=
  (plan.strong_weightM ι j).sy

theorem wt_act (j : ℝ) (x : V d ι) : wt j ⋆ₒ x = up j x := by
  rw [wt, opM_weightM _ le_rfl, up_eq]

end Wave.HF.Weyl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
