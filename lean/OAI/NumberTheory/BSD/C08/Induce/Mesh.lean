module

public import OAI.NumberTheory.BSD.C08.Induce.Blend
public import OAI.NumberTheory.BSD.C08.Induce.Moment
import OAI.NumberTheory.BSD.C08.Diag.Exhaust
import OAI.NumberTheory.BSD.Prob.Label.Construct

/-!
# Thin profile steps on slots

A slot can be filtered by rational profile kernels, in steps as fine as
desired. Further, integrating a continuous "signal" on the slot cut by cut,
even clamped to a subinterval (cuts invariant by labels), gives a change
per rank that approximates signal value at the step's center.

These constructions do not yet require interpolation (i.e., the law can
be arbitrary). Existence of a cost is taken as input here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR MeasureTheory Relation

namespace OAI.NumberTheory.BSD.Masks
open Induce

variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr} {G : PhaseGroup}

def signal (M : Masks x G) (B : Box) (w : ℝ) (ψ : Z G → ℝ)
    (U : (x.slot B w).Cut) : ℝ :=
  ∫ z, ψ z ∂(M.label B w).massOn U

structure MeshStep (M : Masks x G) (B : Box) (δ : ℝ) (P Q : Profile G)
    (z : Z G) : Prop where
  zone : z ∈ closure (B.band.zone G)
  le : P ≤ Q
  hi : Q ≤ B.profile G
  goodP : M.SlotGood B P
  goodQ : M.SlotGood B Q
  thin : (Q - P).Thin z δ

def Mesh (M : Masks x G) (B : Box) : Prop :=
  ∀ {w δ : ℝ}, 0 < δ →
    ∀ {r : (x.slot B w).Cut → (x.slot B w).Cut → Prop},
      (∀ {P Q z}, M.MeshStep B δ P Q z → r (M.slotKer B w Q) (M.slotKer B w P)) →
        ReflTransGen r ⊥ ⊤

variable {M : Masks x G} {B : Box} {w : ℝ}

section
variable {δ : ℝ} {P Q : Profile G} {z : Z G} (step : M.MeshStep B δ P Q z)
include step

lemma MeshStep.low : P ≤ B.profile G := step.le.trans step.hi

lemma MeshStep.mono {δ' : ℝ} (h : δ ≤ δ') : M.MeshStep B δ' P Q z :=
  { step with thin := ⟨step.thin.height.trans h, fun hp => (step.thin.dist hp).trans h⟩ }

end

theorem signal_bot (M : Masks x G) (B : Box) (w : ℝ) (ψ : Z G → ℝ) :
    M.signal B w ψ ⊥ = 0 := by
  simp [signal]

theorem signal_freq_mul (M : Masks x G) (B : Box) (w : ℝ)
    (d : ℝ) (U : (x.slot B w).Cut) :
    M.signal B w (fun z => z.freq * d) U = d * M.moment B w U := by
  unfold signal moment
  rw [integral_mul_const, mul_comm]

variable [A.Tensor] {V : PlaceEnv A pr} (h : M.Base V)
include h

namespace Base

theorem mesh_of_zero (hz : x.rho = 0) : M.Mesh B := by
  intro w _ _ r _
  have e : len (⊤ : (x.slot B w).Cut) = 0 := by
    rw [Obj.len_top]
    change (x.slot B w).rank = 0
    rw [h.pre.slot_rank, hz, zero_mul]
  rw [len_eq_zero.mp e]

variable [GenericAPI]

theorem mesh_of_cost {c : Cost G} (hc : c.Good) (box : c.Regular (B.profile G))
    (good : ∀ P, P ≤ B.profile G → c.Regular P → M.SlotGood B P) :
    M.Mesh B := by
  intro w δ hδ r step
  rw [← h.slot.slotKer_box B w, ← h.slot.slotKer_zero B w]
  have mesh := hc.chain hc.regular_zero box (fun z => (B.profile G).nonneg z) hδ
  have aux (P : Profile G) (hP : P ≤ B.profile G)
      (hp : ReflTransGen (fun u v =>
        c.Regular u ∧ c.Regular v ∧ u ≤ v ∧ ∃ z, u z < v z ∧ (v - u).Thin z δ) 0 P) :
      ReflTransGen r (M.slotKer B w P) (M.slotKer B w 0) := by
    induction hp with
    | refl => exact .refl
    | @tail p q _ s ih =>
      obtain ⟨rp, rq, le, z, hz, thin⟩ := s
      refine .head (step (z := z)
        ⟨subset_closure ?_, le, hP, good p (le.trans hP) rp, good q hP rq, thin⟩)
        (ih (le.trans hP))
      by_contra hn
      have := ((p.nonneg z).trans_lt hz).trans_le (hP z)
      rw [B.profile_of_notMem hn] at this
      exact lt_irrefl _ this
  exact aux _ le_rfl mesh

variable {ψ : Z G → ℝ} (hc : ContinuousOn ψ (closure (B.band.zone G)))
include hc

private theorem signal_bound {U T : (x.slot B w).Cut}
    (hu : (M.label B w).Preserves U) (ht : (M.label B w).Preserves T) (le : U ≤ T)
    (s : Set (Z G)) (part : T ⊓ M.part B w s ≤ U) {d : ℝ}
    (bound : ∀ z ∈ B.band.zone G, z ∉ s → d ≤ ψ z) :
    d * (len T - len U) ≤ M.signal B w ψ T - M.signal B w ψ U := by
  let μ := (M.label B w).massBetween U T
  have add : μ + (M.label B w).massOn U = (M.label B w).massOn T := by
    have e := Label.massBetween_add hu ht
    rwa [inf_eq_right.mpr le] at e
  have lt := (M.label B w).massBetween_le U T
  have it : Integrable ψ μ := (h.integrable_massOn T hc).mono_measure lt
  have ae : ∀ᵐ z ∂μ, z ∈ B.band.zone G :=
    (h.ae_zone_massOn T).filter_mono (Measure.absolutelyContinuous_of_le lt).ae_le
  have ns : ∀ᵐ z ∂μ, z ∉ s := by
    rw [ae_iff]
    change (M.label B w).massBetween U T sᶜᶜ = 0
    rw [compl_compl, Label.massBetween_apply hu ht]
    rw [gap_of_le part, ENNReal.ofReal_zero]
  have rank : μ.real Set.univ = len T - len U := by
    unfold μ
    rw [Label.massBetween_real hu ht, Label.ev_univ, inf_top_eq,
      gap_eq, inf_eq_right.mpr le]
  have b := integral_mono_ae (integrable_const d) it
    ((ae.and ns).mono fun z hz => bound z hz.1 hz.2)
  rw [integral_const, rank, smul_eq_mul, mul_comm] at b
  unfold signal
  rwa [← add, integral_add_measure it (h.integrable_massOn U hc), add_sub_cancel_right]

/-- Signal estimate on pinched steps. -/
theorem signal_pin {ε : ℝ} (he : 0 < ε) (w : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {P Q z}, M.MeshStep B δ P Q z →
      ∀ {a b : (x.slot B w).Cut},
        (M.label B w).Preserves a → (M.label B w).Preserves b →
        let u := pin a b (M.slotKer B w Q)
        let v := pin a b (M.slotKer B w P)
        (ψ z - ε) * (len v - len u) ≤ M.signal B w ψ v - M.signal B w ψ u := by
  obtain ⟨δ, d, dψ⟩ := Metric.uniformContinuousOn_iff.mp
    ((B.band.isBounded_zone G).isCompact_closure.uniformContinuousOn_of_continuous hc) ε he
  refine ⟨δ / 2, half_pos d, ?_⟩
  intro P Q z step a b ha hb u v
  have bp := hb.inf (h.slot.preserves_slotKer B w P)
  refine h.signal_bound hc (ha.sup (hb.inf (h.slot.preserves_slotKer B w Q)))
    (ha.sup bp) (pin_mono a b (h.slot.slotKer_anti B w step.le))
    {y | Q y ≤ P y} ?_ ?_
  · refine ((ha _).sup_inf_yes (bp _)).trans_le (sup_le_sup inf_le_left ?_)
    rw [inf_assoc]
    exact inf_le_inf le_rfl (h.slot.local_slotKer B w
      (measurableSet_le Q.measurable P.measurable) fun _ => id)
  · intro y hz hy
    have pos : 0 < (Q - P) y := by
      rw [Profile.sub_apply]
      exact (sub_pos.mpr (lt_of_not_ge hy)).trans_le (le_max_left ..)
    have e := dψ y (subset_closure hz) z step.zone ((step.thin.dist pos).trans_lt (half_lt_self d))
    rw [Real.dist_eq, abs_lt] at e
    linarith only [e.left]

theorem signal_slotKer {P : Profile G} (hp : P ≤ B.profile G) (w : ℝ) :
    M.signal B w ψ ⊤ - M.signal B w ψ (M.slotKer B w P) =
      x.rho * ∫ z, ψ z ∂(M.law.project P) := by
  unfold signal
  have : IsFiniteMeasure (ENNReal.ofReal x.rho • M.law.project P) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  rw [h.integral_massOn_sub hc (h.slot.preserves_slotKer B w P)
    (M.label B w).preserves_top (ENNReal.ofReal x.rho • M.law.project P) ?_,
    integral_smul_measure, ENNReal.toReal_ofReal x.rho_nonneg, smul_eq_mul]
  intro F hF
  rw [top_inf_eq, h.slot.colen_slotKer_part w hp hF, Measure.real,
    Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal x.rho_nonneg]
  rfl

end Base

/-! ## Rank consequence on the mesh -/

variable {L N : Type*} [ValLat L] [BoundedOrder L] [ValLat N] [BoundedOrder N]

/-- Small relative leakage on thin mesh steps. -/
def MeshLeak (M : Masks x G) (B : Box) (w : ℝ)
    (R : Rect (x.slot B w).Cut L N) (model : Z G → L) (X : N) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {P Q z}, M.MeshStep B δ P Q z →
    R.leak X (M.slotKer B w Q) (M.slotKer B w P) (model z) ≤
      ε * (len (M.slotKer B w P) - len (M.slotKer B w Q))

variable [Strict N]
  {R : Rect (x.slot B w).Cut L N} {model model' : Z G → L} {X X' : N}

omit h [A.Tensor] in
theorem MeshLeak.inf (g : M.MeshLeak B w R model X) (g' : M.MeshLeak B w R model' X') :
    M.MeshLeak B w R (fun z => model z ⊓ model' z) (X ⊓ X') := by
  intro ε he
  obtain ⟨δ, hδ, H⟩ := g _ (half_pos he)
  obtain ⟨δ', hδ', H'⟩ := g' _ (half_pos he)
  refine ⟨min δ δ', lt_min hδ hδ', fun step => ?_⟩
  refine (R.leak_inf ..).trans ((add_le_add
    (H (step.mono (min_le_left ..))) (H' (step.mono (min_le_right ..)))).trans ?_)
  rw [← add_mul, add_halves]

theorem Mesh.rank_le [GenericAPI] (mesh : M.Mesh B)
    (g : M.MeshLeak B w R model X) {r : ℝ} (size : ∀ z, len (model z) = r)
    (a : (x.slot B w).Cut) :
    len (X ⊓ R.left a) ≤ len a * r := by
  refine R.rank_leak_chain X r (fun ε he => ?_) a
  obtain ⟨δ, d, H⟩ := g ε he
  refine mesh d ?_
  intro P Q z step
  exact ⟨h.slot.slotKer_anti B w step.le, model z, size z, H step⟩

end OAI.NumberTheory.BSD.Masks
