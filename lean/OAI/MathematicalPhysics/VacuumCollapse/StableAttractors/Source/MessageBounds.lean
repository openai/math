module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Signal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Symbol estimates for schedules off the focus [V] F2

Analogues of `sym_single` and `sym_single_loss`. See PulseBounds. Here use any depth `d` comparable to all audience
depths. Need only pulse/profile estimates at audience indices.

At the focus use vanishing jets from MessageReg (or vanishing germ
`message_past` for truncated schedules).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open Radio -- internal

open Set Filter Topology Cyl Wedge

variable {G : Gauge} {c : Config} {w : Word} {k : ℕ∞}
  {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Axes P ι] [Fintype ι] {cap : ℋ (ι → ℝ)} {p : ℋ P} {M : Mask ι}
  {B : ℋ (Set (X 3))}

omit [Fintype ι] in
/-- Message estimates off center from bounds on active pulses. -/
theorem sym_message_of_active
    {v : ℋ (P → Rates)} {L t : ℋ (P → ℝ)} {x : ℋ (P → X 3)}
    {φ : ℋ (P → Schedule)} {s : ℋ ℝ}
    (hg : StageLevel G c (v p) (L p) B)
    (hne : Ev (x p ≠ focus))
    (hf : Ev (∀ᶠ q in 𝓝 p, ∀ n, tsupport (φ q n) ⊆ B))
    (hv : Ev (ContinuousAt v p)) (hl : Ev (ContinuousAt L p))
    (ht : Ev (ContinuousAt t p)) (hx : Ev (ContinuousAt x p))
    (hp : ∀ n : ℋ ℤ, Ev (n ∈ audience B (v p) (L p) (t p) (x p)) →
      G.Sym k (fun q => pulse c (v q) (φ q n) w (t q - n * L q) (x q))
        p cap s M) :
    G.Sym k (fun q => message c (v q) (L q) (φ q) w (t q) (x q))
      p cap s M := /-impl-/ by
  have e : Ev (∃ S : Finset ℤ, (S : Set ℤ) = audience B (v p) (L p) (t p) (x p)) := by
    evt [hg.good, hg.pos, hg.tight] with g l b
    exact ⟨_, (b.audience_finite g l).coe_toFinset⟩
  obtain ⟨S, hS⟩ := Ev.exists_iff.mp e
  have hc := hg.card_bound (hS.mono fun e => e.subset)
  refine (Gauge.Sym.hsum_one hc
    (f := fun n q => pulse c (v q) (φ q n) w (t q - n * L q) (x q)) ?_).congr ?_
  · intro n hn
    apply hp
    evt [hS, hn] with e h; exact e.subset h
  · evt [hg.good, hg.pos, hne, hg.tight, hf, hv, hl, ht, hx, hS] with g l ne b hf hv hl ht hx e
    exact (message_germ g l ne b hf hv hl ht hx e.symm.subset).mono fun _ h => h w

variable {v : ℋ (P → Rates)} {L R s d : ℋ ℝ} {φ : ℋ (P → Schedule)} {x : ℋ (X 4)}
  (hg : StageLevel G c (v p) L B)
  (hne : Ev (X.tail x ≠ focus))
  (hd : ∀ n : ℋ ℤ, Ev (n ∈ audience B (v p) L (x 0) (X.tail x)) →
    Ev (0 < d) ∧ G.Dom d (depth (v p) (n * L) (x 0)) ∧
      G.Dom (depth (v p) (n * L) (x 0)) d)
  (hs : Ev (∀ᶠ q in 𝓝 p, ∀ n, tsupport (φ q n) ⊆ B))
  (hR : G.Dom (1 : ℋ ℝ) R)
  (hf : ∀ n : ℋ ℤ, Ev (n ∈ audience B (v p) L (x 0) (X.tail x)) →
    G.Sym (k + w.need c) (fun z : P × X 3 => φ z.1 n z.2)
      (p, locate (v p) (x 0 - n * L) (X.tail x)) (Sum.elim cap (fun _ => R)) s M.left)

include hg hne hd hs in
omit [Fintype ι] in
/-- Including aligned coordinates as variables, converting from
individual depths to depth `d` in costs and size. -/
theorem sym_total_of_active {r : ℋ ℝ} (hvc : Ev (ContinuousAt v p))
    (hr : ordinary.Dom r 1)
    (hp : ∀ n : ℋ ℤ, Ev (n ∈ audience B (v p) L (x 0) (X.tail x)) →
      let δ : ℋ ℝ := depth (v p) (n * L) (x 0)
      G.Sym k (fun z : P × X 4 => single c (v z.1) (φ z.1 n) (n * L) w z.2)
        (p, x) (Sum.elim cap (pulseCost (v p) δ R)) (s * δ ^ r) M.left) :
    G.Sym k (fun z : P × X 4 => total c (v z.1) L (φ z.1) w z.2)
      (p, x) (Sum.elim cap (pulseCost (v p) d R)) (s * d ^ r) M.left := /-impl-/ by
  refine sym_message_of_active (p := (p, x)) (w := w)
    (v := fun z => v z.1) (L := fun _ => L) (t := fun z => z.2 0)
    (x := fun z => X.tail z.2) (φ := fun z => φ z.1) hg hne
    (hs.mono fun h => (continuousAt_fst : ContinuousAt Prod.fst (p, x)).eventually h)
    (hvc.mono fun h => h.comp (f := Prod.fst) (x := (p, x)) continuousAt_fst)
    (by evt []; exact continuousAt_const)
    (by evt []; exact (continuousAt_apply ..).comp continuousAt_snd)
    (by evt []; exact (X.tailL _).continuous.continuousAt.comp continuousAt_snd) ?_
  intro n hn
  obtain ⟨dpos, h₁, h₂⟩ := hd n hn
  have ep : Ev (0 < depth (v p) (n * L) (x 0)) := Ev.all (Real.exp_pos _)
  refine ((hp n hn).mono ((power_mono ep dpos h₂ hr (.inr h₁)).mul_left s)).cost ?_
  rintro (i | i)
  · exact .refl
  · exact pulseCost_compare hg.toCalibrated dpos ep h₁ i R

include hg hne hd hs hR hf

/-- Preserve the exact weight e.g. for fixed rates. -/
theorem sym_total (hvc : Ev (ContinuousAt v p))
    (hv : ∀ n : ℋ ℤ, Ev (n ∈ audience B (v p) L (x 0) (X.tail x)) →
      G.Drift k v p cap ((R * (1 + |x 0 - n * L|))⁻¹) M) :
    G.Sym k (fun z : P × X 4 => total c (v z.1) L (φ z.1) w z.2)
      (p, x) (Sum.elim cap (pulseCost (v p) d R))
      (s * R ^ w.need c * d ^ (m (v p) + w.gain (v p))) M.left := /-impl-/ by
  refine sym_total_of_active hg hne hd hs hvc
    (hg.toCalibrated.m_limited.add (hg.toCalibrated.gain_limited w)) ?_
  intro n hn
  exact sym_single (x := x) (b := n * L) (φ := fun q => φ q n) (w := w)
    hg.toCalibrated (Ev.all rfl) (hg.limited_box _ hn) hR (hv n hn) (hf n hn)

/-- With small depth loss; milder rate hypothesis. -/
theorem sym_total_loss (hd1 : G.Dom d 1)
    (hv : G.Drift k v p cap R⁻¹ M)
    {ε : ℝ} (hε : 0 < ε) :
    G.Sym k (fun z : P × X 4 => total c (v z.1) L (φ z.1) w z.2)
      (p, x) (Sum.elim cap (pulseCost (v p) d R))
      (s * R ^ w.need c * d ^ (m (v p) + w.gain (v p) - ε)) M.left := /-impl-/ by
  refine sym_total_of_active hg hne hd hs hv.uc.continuous
    ((hg.toCalibrated.m_limited.add (hg.toCalibrated.gain_limited w)).sub (.const _)) ?_
  intro n hn
  exact sym_single_loss (x := x) (b := n * L) (φ := fun q => φ q n) (w := w)
    hg.toCalibrated (Ev.all rfl) (hg.limited_box _ hn) hR
    ((hd n hn).2.2.trans hd1) hv (hf n hn) hε

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
