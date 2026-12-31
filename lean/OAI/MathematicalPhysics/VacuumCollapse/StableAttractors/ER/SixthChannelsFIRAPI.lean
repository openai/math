module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReader

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Using FIR

See `Sixth.Channels.Reader`. Here:
* Consequences in weighted powers (`Samples`).
* FIR construction by repeated channels: fixed derivative prices
  on actuators, integral bounds using sensor mass; hypothesis `Soft`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter Set Topology Gauge

variable {K : Scale}
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace ExactFIR

variable {P : ℝ} {W : Set (X 4)} {L : (X 4 → E) → X 4 → F} (h : ExactFIR P W L)
  {u v : X 4 → E}
include h

theorem neg (u) : L (-u) = - L u := by simpa only [neg_one_smul] using h.smul (-1) u

theorem zero : L 0 = 0 := by simpa only [zero_smul] using h.smul 0 0

theorem germ_sub {x} (hu : ContinuousOn u (stencil P W x)) (hv : ContinuousOn v (stencil P W x)) :
    L (u - v) =ᶠ[𝓝 x] L u - L v := by
  simpa only [h.neg, ← sub_eq_add_neg] using h.germ_add hu hv.neg

theorem add (hu : ContinuousOn u W) (hv : ContinuousOn v W) : L (u + v) = L u + L v :=
  funext fun _ => (h.germ_add (hu.mono fun _ a => a.1) (hv.mono fun _ a => a.1)).eq_of_nhds

theorem sub (hu : ContinuousOn u W) (hv : ContinuousOn v W) : L (u - v) = L u - L v :=
  funext fun _ => (h.germ_sub (hu.mono fun _ a => a.1) (hv.mono fun _ a => a.1)).eq_of_nhds

theorem congr (hu : EqOn u v W) : L u = L v :=
  funext fun _ => (h.germ_congr (hu.mono fun _ a => a.1)).eq_of_nhds

end ExactFIR

variable {P : ℋ ℝ} {W : ℋ (Set (X 4))} {d D : View K (X 4)}
variable {u v : ℋ (X 4 → E)}

theorem samples (d : View K (X 4)) : Samples P W d.bare (View.of K W) :=
  fun _ _ _ hy => ⟨hy.mono (fun a => a.1), .refl⟩

omit [NormedSpace ℝ E] in
theorem Samples.continuousOn (s : Samples P W d D)
    (hu : ∀ y : ℋ (X 4), D.has y → Ev (ContinuousAt u y))
    {x : ℋ (X 4)} (hx : d.has x) :
    Ev (ContinuousOn u (stencil P W x)) := by
  have : Ev (∀ y ∈ stencil P W x, ContinuousAt u y) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => hu y (s x hx y hy).1
  exact this.mono fun h _ hy => (h _ hy).continuousWithinAt

namespace FIR

variable {L : ℋ ((X 4 → E) → X 4 → F)} (h : FIR K P W L)
variable {c : ℝ}
include h

theorem low (s : Samples P W d D) (hu : D.Bd c u) (n) : d.Low n c (L u) := by
  intro x hx
  refine (h.sym (fun y hy => ?_)).lower le_top
  obtain ⟨hy, hw⟩ := s x hx y hy
  exact (hu y hy).trans (hw.mul_right (K.val ^ c))

theorem band (s : Samples P W d D) (hu : D.Bd c u) : d.Band 0 0 c (L u) := by
  intro n
  rw [max_self, mul_zero, add_zero]
  exact h.low s hu n

theorem null (s : Samples P W d D) (hu : ∀ c, D.Bd c u) : d.Null (L u) :=
  fun n c => h.low s (hu c) n

theorem sym_sub {x : ℋ (X 4)} {b : ℋ ℝ}
    (hu : Ev (ContinuousOn u (stencil P W x)))
    (hv : Ev (ContinuousOn v (stencil P W x)))
    (he : ∀ y : ℋ (X 4), Ev (y ∈ stencil P W x) → K.g.Dom (u y - v y) b) :
    K.g.Sym ⊤ (L u - L v) x 1 b := by
  refine (h.sym (u := u - v) he).congr ?_
  evt [h.exact, hu, hv] with he' hu hv
  exact (he'.germ_sub hu hv).symm

theorem low_sub (s : Samples P W d D)
    (hu : ∀ y : ℋ (X 4), D.has y → Ev (ContinuousAt u y))
    (hv : ∀ y : ℋ (X 4), D.has y → Ev (ContinuousAt v y))
    (he : D.Bd c (u - v)) (n) : d.Low n c (L u - L v) := by
  intro x hx
  refine (h.low s he n x hx).congr ?_
  evt [h.exact, s.continuousOn hu hx, s.continuousOn hv hx] with exactL hcu hcv
  exact (exactL.germ_sub hcu hcv).symm

theorem band_sub (s : Samples P W d D)
    (hu : ∀ y : ℋ (X 4), D.has y → Ev (ContinuousAt u y))
    (hv : ∀ y : ℋ (X 4), D.has y → Ev (ContinuousAt v y))
    (he : D.Bd c (u - v)) : d.Band 0 0 c (L u - L v) := by
  intro n
  rw [max_self, mul_zero, add_zero]
  exact h.low_sub s hu hv he n

theorem null_sub (s : Samples P W d D)
    (hu : ∀ y : ℋ (X 4), D.has y → Ev (ContinuousAt u y))
    (hv : ∀ y : ℋ (X 4), D.has y → Ev (ContinuousAt v y))
    (he : ∀ c, D.Bd c (u - v)) : d.Null (L u - L v) :=
  fun n c => h.low_sub s hu hv (he c) n

end FIR

/-! ## From repeated channels -/

variable {ι : Type} [Fintype ι]

theorem RepeatOn.exactFIR {t d P} {V W} {cs : List (Channel ι E)}
    (h : RepeatOn ⊤ V d t P cs) (hd : 0 ≤ d) (hV : repeatSet P V ⊆ W) :
    ExactFIR P W (responseRep t P cs) := by
  have ss (x) : repeatSample P V d x ⊆ stencil P W x :=
    fun _ hy => ⟨hV hy.1, hy.2.1, (le_add_of_nonneg_right hd).trans hy.2.2⟩
  refine ⟨h.cd, responseRep_shift cs h.pos, responseRep_smul cs t P, ?_, ?_⟩
  · exact fun {_ _ _} hu hv => h.germ_add (hu.mono (ss _)) (hv.mono (ss _))
  · exact fun {_ _ _} hu => h.germ_congr (hu.mono (ss _))

/-- Size and derivative bounds on all channels in a list. For FIR we
only use list length, sensor mass and actuator estimates; sensor estimates
are for stronger properties later. -/
structure Soft (G : Gauge) (cs : ℋ (List (Channel ι E))) : Prop where
  length : G.Dom (Nat.cast (R := ℝ) cs.length) 1
  mass {c : ℋ (Channel ι E)} : Ev (c ∈ cs) → G.Dom c.mass 1
  sensor {c : ℋ (Channel ι E)} : Ev (c ∈ cs) → ∀ x : ℋ (X 4), G.Sym ⊤ c.sensor x 1 1
  act {c : ℋ (Channel ι E)} : Ev (c ∈ cs) → ∀ x : ℋ (X 4), G.Sym ⊤ c.act x 1 1

namespace Soft
variable {G : Gauge}

variable {cs : ℋ (List (Channel ι E))} {a : ℋ ℝ} (h : Soft G cs)
include h

theorem read {c : ℋ (Channel ι E)} (hc : Ev (c ∈ cs))
    (hr : Ev (Continuous c.sensor ∧ HasCompactSupport c.sensor))
    {u : ℋ (X 4 → ι → ℝ)}
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ tsupport c.sensor) → G.Dom (u y) a) :
    G.Dom (c.read u) a := by
  obtain ⟨b, hb, hb'⟩ := Dom.uniform (x := u) (a := fun _ => a)
    (p := fun y => y ∈ tsupport c.sensor) hu
  refine Dom.apply (c := c.mass * b)
    (((h.mass hc).mul_real hb).congr_right (Ev.all (one_mul _))) ?_
  evt [hr, hb']
  rw [mul_assoc]
  exact c.norm_read_le hr.1 hr.2 hb'.2

private theorem sum (f : ℋ (Channel ι E → E))
    (hf : ∀ c : ℋ (Channel ι E), Ev (c ∈ cs) → G.Dom (f c) a) :
    G.Dom (∑ i, f (cs.get i)) a := by
  have : Nonempty (Channel ι E) := ⟨⟨0, 0⟩⟩
  obtain ⟨b, hb, hb'⟩ := Dom.uniform (x := f) (a := fun _ => a) (p := fun c => c ∈ cs) hf
  refine Dom.apply ((h.length.mul_real hb).congr_right (Ev.all (one_mul _))) ?_
  evt [hb']
  refine (norm_sum_le_of_le _ (fun i _ => hb'.2 _ (cs.get_mem i))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- If readings on the actuators active at x are controlled, then so
is the response at x to all orders. -/
theorem response {V : ℋ (Set (X 4))} {d : ℋ ℝ}
    (hr : Ev (ChannelsOn ⊤ V d cs))
    {u : ℋ (X 4 → ι → ℝ)} {x : ℋ (X 4)}
    (hu : ∀ c : ℋ (Channel ι E), Ev (c ∈ cs) → Ev (x ∈ tsupport c.act) →
      G.Dom (c.read u) a) :
    G.Sym ⊤ (response cs u) x 1 a := by
  refine ⟨.of_ev (hr.mono (fun hr => (hr.cd _).contDiffAt)), ?_⟩
  intro w hw _
  refine (h.sum (fun c => c.read u • pds w c.act x) ?_).congr ?_
  · intro c hc
    by_cases hx : Ev (x ∈ tsupport c.act)
    · refine ((hu c hc hx).smul ((h.act hc x).bound w hw)).congr_right ?_
      evt []
      rw [one_mul]
    refine Dom.zero.congr ?_
    evt [Ev.not_iff.mpr hx] with hx
    rw [pds_congr _ (notMem_tsupport_iff_eventuallyEq.mp hx)]
    rw [show pds w (0 : X 4 → E) x = 0 from pds_zero _, smul_zero]
  · evt [hr]
    rw [pds_response hr _ _ hw]

variable {V : ℋ (Set (X 4))} {d t : ℋ ℝ}

/-- If the relevant readings are controlled after period translation,
then so is the repeated response to all orders. -/
theorem responseRep (hr : Ev (RepeatOn ⊤ V d t P cs))
    {u : ℋ (X 4 → ι → ℝ)} {x : ℋ (X 4)}
    (hu : ∀ (m : ℋ ℤ) (y : ℋ (X 4)),
      Ev (y 0 ∈ Icc t (t + P) ∧ x = y + X.cons (m * P) 0) →
      ∀ c : ℋ (Channel ι E), Ev (c ∈ cs) → Ev (y ∈ tsupport c.act) →
        G.Dom (c.read (shift (m * P) u)) a) :
    G.Sym ⊤ (responseRep t P cs u) x 1 a := by
  refine ⟨.of_ev (hr.mono (fun hr => (hr.cd _).contDiffAt)), ?_⟩
  have : Ev (∃ m : ℤ, ∃ y : X 4, y 0 ∈ Icc t (t+P) ∧ x = y + X.cons (m * P) 0) := by
    evt [hr]
    obtain ⟨m, y, hy, e⟩ := exists_base t hr.pos x
    exact ⟨m, y, Ico_subset_Icc_self hy, e⟩
  obtain ⟨m, hm⟩ := Ev.exists_iff.mp this
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp hm
  have resp := h.response (hr.mono fun g => g.toChannelsOn) (hu m y hy)
  intro w hw _
  refine (resp.bound w hw).congr ?_
  evt [hr, hy]
  rw [hy.2, hr.pds_formula _ _ hw m hy.1, pds_response hr.toChannelsOn _ _ hw]

omit h in
/-- Soft repeated channels give FIR in powers. -/
theorem fir (h : Soft K.g cs) (hr : Ev (RepeatOn ⊤ V d t P cs)) (hd : Ev (0 ≤ d))
    (hV : Ev (repeatSet P V ⊆ W)) :
    FIR K P W (ER.responseRep t P cs) := by
  constructor
  · evt [hr, hd, hV]
    exact hr.exactFIR hd hV
  intro u x a hu
  refine h.responseRep hr ?_
  intro m y hy c hc ha
  refine h.read hc ?_ ?_
  · evt [hr, hc]
    exact ⟨(hr.sensorCD _ hc).continuous, hr.sensorCompact _ hc⟩
  intro z hz
  apply hu (z + X.cons (m * P) 0)
  evt [hr, hc, ha, hy, hz, hV, hd]
  have qa := hr.toChannelsOn.sample hc ha hz
  have qb := hr.maps_sample m hy.1 qa
  rw [hy.2]
  exact ⟨hV qb.1, qb.2.1, (le_add_of_nonneg_right hd).trans qb.2.2⟩

end Soft

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
