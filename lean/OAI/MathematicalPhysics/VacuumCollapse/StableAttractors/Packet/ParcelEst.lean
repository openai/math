module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBroom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

-- internal

/-!
# Common helpers for packet proofs

Reexports a selection of scale/symbol calculus tools and tactics
(e.g. `dust` from `Broom`). Also:
* Width/finite difference tools for renewing bounds.
* DFT estimates (passing pointwise bounds).
* Estimates for cutoff bells at admissible scales.
* Symbol operations: sums, phases, slicing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

open Ep (K H)

open Gauge

/-! ## Wide rectangles and finite differences -/

section

variable {I : ℋ (Set ℝ)} {c t : ℋ ℝ}

theorem Thick.ne (hi : Thick I c) : Ev (c ≠ 0) := by
  obtain ⟨_, _, _, h⟩ := hi.wide
  dust [h]

/-- A small step in an admissible direction. -/
theorem Thick.step (hi : Thick I c) (ht : Ev (t ∈ I)) {b : ℝ} (hb : 0 < b) :
    ∃ h : ℋ ℝ, K.Mag (-b) (c * h) ∧
      ∀ r : ℋ ℝ, Ev (r ∈ Icc 0 1) → Ev (t + r * h ∈ I) := by
  have ex : ∃ u : ℋ ℝ, Ev (u ∈ I) ∧ K.Lo 0 (c * (u - t)) := by
    obtain ⟨x, y, hxy, h⟩ := hi.wide
    by_cases hx : K.Lo 0 (c * (x - t))
    · exact ⟨_, (Ev.and_iff.mp hxy).1, hx⟩
    refine ⟨y, (Ev.and_iff.mp hxy).2, ?_⟩
    dust [hx, h, show Ev (y - x = (y-t) - (x-t)) by evt []; abel]
  obtain ⟨u, hu, hlu⟩ := ex
  let δ : ℋ ℝ := K.val ^ (-b) / |c * (u - t)|
  have he : Ev (δ ∈ Icc 0 1) := by
    refine Ev.and_iff.mpr ⟨?_, by dust +zeta [hlu, hb]⟩
    evt []
    exact div_nonneg (Real.rpow_nonneg K.pos.le _) (abs_nonneg _)
  refine ⟨δ * (u - t), by dust +zeta [hlu], fun r hr => ?_⟩
  evt [hu, he, hr, ht, hi.interval] with hu he hr ht hi
  rw [← mul_assoc]
  exact hi.convex.add_smul_sub_mem ht hu
    (show r * δ ∈ Icc 0 1 from ⟨mul_nonneg hr.1 he.1, (mul_le_of_le_one_left he.1 hr.2).trans he.2⟩)

end

namespace PO

section

variable {n : ℕ}

/-- Access along each coordinate. -/
def Ready (S : ℋ (Set (X n))) (c : ℋ (X n)) : Prop :=
  ∀ x : ℋ (X n), Ev (x ∈ S) → ∀ (i : Fin n) (b : ℝ), 0 < b →
    ∃ h : ℋ ℝ, K.Mag (-b) (c i * h) ∧
      ∀ r : ℋ ℝ, Ev (r ∈ Icc 0 1) → Ev (x + r • h • axis (X n) i ∈ S)

variable {S : ℋ (Set (X n))} {x c : ℋ (X n)}

/-- Max-norm cubes are ready at fitting caps. -/
theorem Ready.cube {w : ℋ ℝ} (hw : Ev (0 ≤ w))
    (h : ∀ i, K.Lo 0 (c i * w)) : Ready {x | ‖x‖ ≤ w} c := by
  intro x hx i b hb
  let I : ℋ (Set ℝ) := Icc (-w) w
  have hi : Thick I (c i) := by
    refine ⟨Ev.all ordConnected_Icc, 0, w, ?_, by simpa only [sub_zero] using h i⟩
    evt [hw]
    exact ⟨⟨neg_nonpos.mpr hw, hw⟩, neg_le_self hw, le_rfl⟩
  have hxi : Ev (x i ∈ I) := by
    evt [hx]
    exact abs_le.mp ((norm_le_pi_norm x i).trans hx)
  obtain ⟨a, ha, hh⟩ := hi.step hxi hb
  refine ⟨_, ha, fun r hr => ?_⟩
  evt [hx, hw, hh r hr] with hx hw hg
  refine (pi_norm_le_iff_of_nonneg hw).mpr fun j => ?_
  simp only [Pi.add_apply, Pi.smul_apply, axis_apply, smul_eq_mul]
  split
  · subst j; rw [mul_one]; exact abs_le.mpr hg
  · rw [mul_zero, mul_zero, add_zero]
    exact (norm_le_pi_norm x j).trans hx

theorem Ready.cons {I : ℋ (Set ℝ)} {d : ℋ ℝ} (hs : Ready S c) (hi : Thick I d) :
    Ready {x | x 0 ∈ I ∧ X.tail x ∈ S} (X.cons d c) := by
  intro y hy i b hb
  change Ev (y 0 ∈ I ∧ X.tail y ∈ S) at hy
  obtain ⟨ht, hx⟩ := Ev.and_iff.mp hy
  induction i using Fin.cases with
  | zero =>
    obtain ⟨a, ha, hh⟩ := hi.step ht hb
    refine ⟨a, ha, fun r hr => ?_⟩
    evt [hx, hh r hr] with hx h
    have he : X.tail (axis (X (n+1)) 0) = 0 := by
      ext; simp [X.tail, axis_apply]
    exact ⟨by simpa only [Pi.add_apply, Pi.smul_apply, axis_apply, ite_true, smul_eq_mul, mul_one],
      by simpa only [X.tail_add, X.tail_smul, he, smul_zero, add_zero]⟩
  | succ i =>
    obtain ⟨a, ha, hh⟩ := hs _ hx i b hb
    refine ⟨a, ha, fun r hr => ?_⟩
    evt [ht, hh r hr] with ht h
    have he : X.tail (axis (X _) i.succ) = axis (X _) i := by
      ext; simp [X.tail, axis_apply]
    exact ⟨by simpa only [Pi.add_apply, Pi.smul_apply, axis_apply, ite_eq_right i.succ_ne_zero.symm,
      smul_zero, add_zero], by simpa only [X.tail_add, X.tail_smul, he]⟩

theorem box_axis {i : Fin n} {a A : ℋ ℝ}
    (h : K.g.Dom (c i * a) A) : K.g.Box c (a • axis (X n) i) A := by
  intro j
  simp only [Axes.coord_pi, Pi.smul_apply, smul_eq_mul, axis_apply]
  split
  · subst j; simpa only [mul_one]
  · simpa only [mul_zero] using Dom.zero

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X n → E)} {A : ℋ ℝ}

/-- Renew an all-orders symbol bound by a better value bound. -/
theorem Ready.renew (hs : Ready S c)
    (h : ∃ d : ℝ, ∀ y : ℋ (X n), Ev (y ∈ S) → K.g.Sym ⊤ f y c (A * K.val ^ d))
    (hb : ∀ y : ℋ (X n), Ev (y ∈ S) → K.g.Dom (f y) A)
    (hx : Ev (x ∈ S)) :
    K.g.Sym ⊤ f x c A := by
  have hr (b : ℝ) (hpos : 0 < b) : K.g.Rich (fun i => c i * K.val ^ b)
      {y : ℋ (X n) | Ev (y ∈ S)} (fun _ => 1) := by
    intro y hy i
    obtain ⟨a, ha, hh⟩ := hs _ hy i b hpos
    refine ⟨0, a, ?_, ?_, by dust [ha]⟩
    · refine ⟨fun i => ?_, fun r _ => ⟨by simpa only [smul_zero, add_zero] using hy, Dom.refl⟩⟩
      simp only [map_zero, mul_zero]
      exact Dom.zero
    · simp only [zero_add]
      exact ⟨box_axis (by dust [ha]), fun r hr => ⟨hh r hr, Dom.refl⟩⟩
  have h' := Gauge.renew (s := A) (f := f) (x := x) hr
  simp only [one_mul, mem_ofPred_eq] at h'
  exact h' h hb hx

/-- Approximate partial by finite difference. -/
theorem quot_pd (i : Fin n) {a : ℋ ℝ} (ha : Ev (a ≠ 0))
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      K.g.Sym ⊤ f (x + t • a • axis (X n) i) c A) :
    K.g.Dom (pd i f x - a⁻¹ • (f (x + a • axis (X n) i) - f x))
      (A * c i * (c i * a)) := by
  have hr := TopBound.taylor (x := x) (n := 2) (fun t ht => ((h t ht).lower le_top).topBound)
    (box_axis Dom.refl)
  refine ((Dom.refl (a := -a⁻¹)).smul hr |>.trans (by dust [])).congr ?_
  evt [ha]
  simp only [radPoly, Finset.sum_range_succ, Finset.sum_range_zero, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, zero_add, map_smul, pd, neg_smul, smul_sub, smul_add, inv_smul_smul₀ ha]
  abel

/-- A first-order difference estimate. -/
theorem step_value {v : ℋ (X n)} {b : ℋ ℝ}
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) → K.g.Sym ⊤ f (x + t • v) c A)
    (hv : K.g.Box c v b) : K.g.Dom (f (x+v) - f x) (A * b) := by
  simpa [radPoly] using TopBound.taylor (n := 1) (x := x)
    (fun t ht => ((h t ht).lower le_top).topBound) hv

/-- Upgrade a finite difference to symbolic control at difference size. -/
theorem step_sym (i : Fin n) (a : ℋ ℝ)
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      UCAt ⊤ f (x + t • a • axis (X n) i) ∧
      K.g.Sym ⊤ (pd i f) (x + t • a • axis (X n) i) c A) :
    K.g.Sym ⊤ (fun y => f (y + a • axis (X n) i) - f y) x c (a * A) := by
  refine sym_difference (f := fun _ => f) (b := fun y => y) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [add_sub_cancel_left, top_add]
    refine UCAt.comp (f := Prod.snd) (g := f) (h t ht).1 fun n _ => ?_
    exact Ev.all contDiffAt_snd
  · exact fun n _ => Ev.all contDiffAt_id
  · simp only [add_sub_cancel_left]
    exact UCAt.const _
  · intro t ht j
    simp only [add_sub_cancel_left, Axes.coord_pi, Pi.smul_apply, axis_apply, smul_eq_mul]
    split
    · subst j
      simp only [mul_one]
      exact (Sym.const Dom.refl).smul (h t ht).2.translate
    · simp only [mul_zero, zero_smul]
      exact Sym.zero

end

/-! ## Sums, products/basic estimates -/

section

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℋ V} {I : Type} {s : ℋ (Finset I)} {f : ℋ (I → V → E)}

theorem uc_summands (h : ∀ i : ℋ I, Ev (i ∈ s) → UCAt ⊤ (f i) x) (n : ℕ) :
    Ev (∀ i ∈ s, CAt n (f i) x) :=
  Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => h i hi n le_top

theorem uc_sum (h : ∀ i : ℋ I, Ev (i ∈ s) → UCAt ⊤ (f i) x) :
    UCAt ⊤ (fun y => ∑ i ∈ s, f i y) x := by
  intro n _
  evt [uc_summands h n] with hr
  exact ContDiffAt.sum hr

variable {ι : Type} [Axes V ι]

theorem pds_sum_ev (h : ∀ i : ℋ I, Ev (i ∈ s) → UCAt ⊤ (f i) x) (w : List ι) :
    Ev (pds w (fun y => ∑ i ∈ s, f i y) =ᶠ[𝓝 x] fun y => ∑ i ∈ s, pds w (f i) y) := by
  evt [uc_summands h w.length] with hr
  have hh : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, CAt w.length (f i) y :=
    (eventually_all_finset _).mpr fun i hi => (hr i hi).ev_nat
  exact hh.mono fun y => pds_sum w

variable {w : ℋ (I → ℝ)} {c : ℋ (ι → ℝ)} {A : ℋ ℝ}

theorem weight_mul (h : K.g.Dom (∑ i ∈ s, |w i|) A) {B : ℋ ℝ} :
    K.g.Dom (∑ i ∈ s, |w i * B|) (A * B) := by
  simp only [abs_mul, ← Finset.sum_mul]
  dust +defeq [h]

theorem weight_const (hs : K.Bd 0 (s.card : ℋ ℝ)) {A : ℋ ℝ} :
    K.g.Dom (∑ _ ∈ s, |A|) A := by
  simp only [Finset.sum_const, nsmul_eq_mul]
  dust +defeq [hs]

/-- Gather weighted symbol bounds in a hyperfinite sum. -/
theorem sym_hsum (h : ∀ i : ℋ I, Ev (i ∈ s) → K.g.Sym ⊤ (f i) x c (w i))
    (hw : K.g.Dom (∑ i ∈ s, |w i|) A) :
    K.g.Sym ⊤ (fun y => ∑ i ∈ s, f i y) x c A := by
  have hu (i : ℋ I) (hi : Ev (i ∈ s)) := (h i hi).uc
  refine ⟨uc_sum hu, fun r _ _ => ?_⟩
  refine ((Dom.hsum (f := fun i => pds r (f i) x)
    (fun i hi => (h i hi).bound r le_top)).trans (weight_mul hw)).congr ?_
  evt [pds_sum_ev hu r] with he
  exact he.eq_of_nhds.symm

theorem sym_sum (h : ∀ i : ℋ I, Ev (i ∈ s) → K.g.Sym ⊤ (f i) x c A) :
    K.g.Sym ⊤ (fun y => ∑ i ∈ s, f i y) x c (s.card * A) := by
  refine sym_hsum (w := fun _ => A) h ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  dust +defeq []

/-! ### Modulation -/

theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := by simp [cis, Complex.norm_exp]

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis, cis, cis, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem cis_cancel (x : ℝ) : cis x * cis (-x) = 1 := by rw [← cis_add, add_neg_cancel, cis_zero]

theorem dom_cis (x : ℋ ℝ) : K.g.Dom (cis x) 1 :=
  Dom.of_le (Ev.all (by simp [cis_norm]))

theorem sym_cis {g : ℋ (V → ℝ)} (h : K.g.Drift ⊤ g x c 1) :
    K.g.Sym ⊤ (fun y => cis (g y)) x c 1 := by
  simp only [cis, mul_comm Complex.I]
  exact h.phase

theorem drift_grad {g : ℋ (V → E)} (hu : UCAt ⊤ g x)
    (h : ∀ i, K.g.Sym ⊤ (pd i g) x c (c i)) :
    K.g.Drift ⊤ g x c 1 := /-impl-/
  Drift.of_pd_top hu (fun i => by simpa only [one_mul] using h i)

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem dom_eval {L : ℋ (E →L[ℂ] F)} {x : ℋ E} {B A : ℋ ℝ}
    (hL : K.g.Dom L B) (hx : K.g.Dom x A) :
    K.g.Dom (L x) (B * A) := by
  dust [hL, hx, show Ev (‖L x‖ ≤ ‖L‖ * ‖x‖) from Ev.all (L.le_opNorm _)]

theorem dust_eval {L : ℋ (E →L[ℂ] F)} {x : ℋ E} {B A : ℋ ℝ}
    (hL : K.g.Dom L B) (hx : Dust x A) : Dust (L x) (B * A) :=
  fun r => (dom_eval hL (hx r)).trans (by dust [])

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} [Axes V ι]
    {x : ℋ V} {c : ℋ (ι → ℝ)} {B A : ℋ ℝ}

def appR : (E →L[ℂ] F) →L[ℝ] E →L[ℝ] F :=
  ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ

variable (E) in
def mulC : ℂ →L[ℝ] (E →L[ℂ] E) :=
  (ContinuousLinearMap.lsmul ℂ ℂ).restrictScalars ℝ

variable (E) in
def mulR : ℝ →L[ℝ] (E →L[ℂ] E) :=
  (mulC E).comp Complex.ofRealCLM

theorem mulR_apply (a : ℝ) (e : E) : mulR E a e = a • e :=
  rfl

theorem sym_eval {L : ℋ (V → E →L[ℂ] F)} {g : ℋ (V → E)}
    (hL : K.g.Sym ⊤ L x c B) (hg : K.g.Sym ⊤ g x c A) :
    K.g.Sym ⊤ (fun y => L y (g y)) x c (B * A) :=
  hL.bilinear hg appR

end

/-! ## DFT estimates passing pointwise bounds -/

section

open Net

variable [Epoch] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Discrete FT coefficient as a linear map. -/
def four [Cur] (k : Key) : (X 3 → E) →ₗ[ℂ] E where
  toFun f := ft f k
  map_add' _ _ := by simp only [ft, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [ft, Pi.smul_apply, smul_comm _ a, RingHom.id_apply, ← Finset.smul_sum]

/-- With prior cutoff. -/
def ear [Cur] (p : Parcel) (k : Key) : (X 3 → E) →ₗ[ℂ] E where
  toFun f := p.hear f k
  map_add' f g := by
    change four k _ = four k _ + four k _
    rw [← map_add]
    congr 1
    ext x
    exact smul_add _ _ _
  map_smul' a f := by
    change four k _ = a • four k _
    rw [← map_smul]
    congr 1
    ext x
    exact smul_comm _ a _

omit [Epoch] in
theorem map_rsmul (L : E →L[ℂ] F) (a : ℝ) (e : E) : L (a • e) = a • L e :=
  map_smul (L.restrictScalars ℝ) a e

theorem ft_map [Cur] (L : E →L[ℂ] F) (f : X 3 → E) (k : Key) :
    ft (fun y => L (f y)) k = L (ft f k) := by
  simp only [ft, map_rsmul, map_sum, map_smul]

theorem hear_map [Cur] (L : E →L[ℂ] F) (p : Parcel) (f : X 3 → E) (k : Key) :
    p.hear (fun y => L (f y)) k = L (p.hear f k) := by
  rw [Parcel.hear, Parcel.hear, ← ft_map]
  congr 1
  ext y
  exact (map_rsmul _ _ _).symm

variable {f g : ℋ (X 3 → E)} {A : ℋ ℝ}

theorem dom_plane (k : ℋ Key) (x : ℋ (X 3)) : K.g.Dom (plane k x) 1 :=
  dom_cis _

theorem dom_ft (h : ∀ i : ℋ Key, Ev (i ∈ keys) → K.g.Dom (f (loc i)) A)
    (k : ℋ Key) : K.g.Dom (ft f k) A := by
  have hs : K.g.Dom (∑ i ∈ keys, plane (-k) (loc i) • f (loc i)) (keys.card * A) := by
    apply Dom.hsum_card
    intro i hi
    exact ((dom_plane _ _).smul (h i hi)).trans (by dust [])
  unfold ft
  dust [hs]

theorem dust_ft (h : ∀ i : ℋ Key, Ev (i ∈ keys) → Dust (f (loc i)) A)
    (k : ℋ Key) : Dust (ft f k) A :=
  fun r => dom_ft (fun i hi => h i hi r) k

theorem dust_ft_sub (h : ∀ i : ℋ Key, Ev (i ∈ keys) → Dust (f (loc i) - g (loc i)) A)
    (k : ℋ Key) : Dust (ft f k - ft g k) A :=
  (dust_ft (f := fun y => f y - g y) h k).congr (Ev.all <| map_sub (four k) f g)

end

/-! ## Bells and affine maps -/

open Parcel

theorem bell_zero {x : ℝ} (h : 1 ≤ |x|) : bell x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x])

theorem bell_one {x : ℝ} (h : |x| ≤ 0.99) : bell x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs x, abs_nonneg x])

/-- Smooth compactly supported. -/
structure Pulse (m : ℝ → ℝ) : Prop where
  reg : ∀ x, CAt ⊤ m x
  off : ∃ R, ∀ x : ℝ, R ≤ |x| → m x = 0

theorem Pulse.bell : Pulse bell := by
  refine ⟨fun x => ?_, ⟨1, fun _ => bell_zero⟩⟩
  unfold Parcel.bell
  exact Real.smoothTransition.contDiff.contDiffAt.comp x
    (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_id.pow _)))

theorem Pulse.sym {m : ℝ → ℝ} (h : Pulse m) (x : ℋ ℝ) :
    K.g.Sym ⊤ m x (fun _ => 1) 1 := by
  obtain ⟨R, hR⟩ := h.off
  by_cases hx : Ev (R < |x|)
  · refine Sym.zero.congr ?_
    evt [hx]
    exact (continuous_abs.continuousAt.eventually (lt_mem_nhds hx)).mono
      fun y hy => hR _ hy.le
  · rw [← Ev.not_iff] at hx
    have hx' : Ev (x ∈ Icc (-R) R) := by evt [hx]; exact abs_le.mp (not_lt.mp hx)
    exact (Safe.of_compact isCompact_Icc hx').sym fun y _ => h.reg y

section

variable {n : ℕ} {w : ℝ} {z : X n}

theorem bell_small {x : ℝ} (hw : 0 < w) (hx : |x| ≤ 0.99 * w) : bell (x/w) = 1 := by
  apply bell_one
  rwa [abs_div, abs_of_pos hw, div_le_iff₀ hw]

theorem bell_large {x : ℝ} (hw : 0 < w) (hx : w ≤ |x|) : bell (x/w) = 0 := by
  apply bell_zero
  rwa [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]

theorem cube_one (hw : 0 < w) (hz : ‖z‖ ≤ 0.99 * w) : cubeBell w z = 1 :=
  Finset.prod_eq_one fun _ _ => bell_small hw ((norm_le_pi_norm _ _).trans hz)

theorem cube_zero (hw : 0 < w) (hz : w < ‖z‖) : cubeBell w z = 0 := by
  rw [← not_le, pi_norm_le_iff_of_nonneg hw.le] at hz
  obtain ⟨i, hi⟩ := not_forall.mp hz
  exact Finset.prod_eq_zero (Finset.mem_univ i) (bell_large hw (le_of_not_ge hi))

variable {c x : ℋ (X n)} {A r : ℋ ℝ}

theorem drift_coord (i : Fin n) (h : K.Lo 0 (c i * r)) :
    K.g.Drift ⊤ (fun y => y i) x c r :=
  Drift.coord_self i (by dust [h])

theorem drift_mul {f : ℋ (X n → ℝ)} (h : K.g.Drift ⊤ f x c A) (b : ℋ ℝ) :
    K.g.Drift ⊤ (fun y => b * f y) x c (b * A) :=
  h.map (Dom.refl.clm (ContinuousLinearMap.lsmul ℝ ℝ))

theorem drift_div {f : ℋ (X n → ℝ)} (h : K.g.Drift ⊤ f x c r) :
    K.g.Drift ⊤ (fun y => f y / r) x c 1 := by
  simp only [div_eq_inv_mul]
  exact (drift_mul h _).mono (by dust [])

theorem sym_bell {f : ℋ (X n → ℝ)} (h : K.g.Drift ⊤ f x c r) :
    K.g.Sym ⊤ (fun y => bell (f y / r)) x c 1 :=
  (Pulse.bell.sym _).comp (drift_div h).fits_one

theorem sym_cube {m : ℕ} {f : ℋ (X n → X m)}
    (h : ∀ i, K.g.Drift ⊤ (fun y => f y i) x c r) :
    K.g.Sym ⊤ (fun y => cubeBell r (f y)) x c 1 := by
  unfold cubeBell
  simpa only [Finset.prod_const_one] using
    Sym.prod (s := fun _ => 1) Finset.univ (fun i _ => sym_bell (h i))

theorem cube (h : ∀ i, K.Lo 0 (c i * r)) : K.g.Sym ⊤ (cubeBell r) x c 1 :=
  sym_cube (f := fun y => y) (fun i => drift_coord i (h i))

end

/-! ## Time slices -/

section
open scoped Est

variable {n : ℕ}

theorem axis_time (y : X n) :
    AxisMap (fun _ => some 0) (fun t => X.cons t y) := by
  refine ⟨fun t _ => by est, fun i t => ?_⟩
  change pd _ _ _ = axis _ _
  unfold pd
  rw [X.fderiv_cons (f := fun t => t) differentiableAt_id (differentiableAt_const y)]
  ext j
  cases j using Fin.cases <;> simp [axis_apply]

theorem axis_space (t : ℝ) :
    AxisMap (fun i => some i.succ) (X.cons t : X n → _) := by
  refine ⟨fun y _ => by est, fun i y => ?_⟩
  change pd _ _ _ = axis _ _
  unfold pd
  rw [X.fderiv_cons (g := fun y => y) (differentiableAt_const t) differentiableAt_id]
  ext j
  cases j using Fin.cases <;> simp [axis_apply, Ne.symm i.succ_ne_zero]

theorem near_space (t : ℝ) (y : X n) : Tendsto (X.cons t) (𝓝 y) (𝓝 (X.cons t y)) :=
  ((axis_space t).diff _).continuousAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : X n} {t : ℝ} {f : X (n+1) → E}

theorem pds_slice (w : List (Fin n)) (h : CAt w.length f (X.cons t y)) :
    pds w (fun y => f (X.cons t y)) y = pds (w.map Fin.succ) f (X.cons t y) :=
  pds_axes _ ((axis_space _).diff) (fun _ i => (axis_space _).axis_eq i _) _ h

theorem pd_slice (i : Fin n) (h : CAt 1 f (X.cons t y)) :
    pd i (fun y => f (X.cons t y)) y = pd i.succ f (X.cons t y) :=
  pds_slice [i] (by simpa using h)

/-- The time-tower, using only the time curves. -/
def Tjet (j : ℕ) (f : X (n+1) → E) (t : ℝ) (y : X n) : E :=
  pds (List.replicate j ()) (fun u => f (X.cons u y)) t

theorem Tjet_eq {j : ℕ} (h : CAt j f (X.cons t y)) :
    Tjet j f t y = pds (List.replicate j 0) f (X.cons t y) := by
  simpa only [Tjet, List.map_replicate] using
    pds_axes (g := f) (x := t) (fun _ => 0) (axis_time y).diff
      (fun _ i => (axis_time _).axis_eq i _) (List.replicate j ()) (by simpa using h)

end

section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y c : ℋ (X n)} {t d A : ℋ ℝ} {f : ℋ (X (n+1) → E)}

theorem sym_slice (h : K.g.Sym ⊤ f (X.cons t y) (X.cons d c) A) :
    K.g.Sym ⊤ (fun y => f (X.cons t y)) y c A :=
  h.pullAxes _ (Ev.all <| axis_space t)
    (by intro i j he; cases he; exact Dom.refl) (by intros; trivial)

theorem sym_time (h : K.g.Sym ⊤ f (X.cons t y) (X.cons d c) A) :
    K.g.Sym ⊤ (fun t => f (X.cons t y)) t (fun _ => d) A :=
  h.pullAxes (A := fun t => X.cons t y) _ (Ev.all <| axis_time y)
    (by intro i j he; cases he; exact Dom.refl) (by intros; trivial)

theorem uc_time (h : UCAt ⊤ f (X.cons t y)) : UCAt ⊤ (fun t => f (X.cons t y)) t :=
  UCAt.comp (f := fun t => X.cons t y) (g := f) h
    (fun _ _ => Ev.all <| (axis_time y).cat t)

private theorem order_axes (w : List (Fin (n+1))) :
    ∃ v : List (Fin n), ∃ j : ℕ, w.Perm (v.map Fin.succ ++ List.replicate j 0) := by
  induction w with
  | nil => exact ⟨[], 0, List.Perm.refl _⟩
  | cons i w ih =>
    obtain ⟨v, j, h⟩ := ih
    cases i using Fin.cases with
    | zero =>
      refine ⟨v, j+1, (h.cons _).trans ?_⟩
      rw [List.replicate_succ]
      exact List.perm_middle.symm
    | succ i => exact ⟨i :: v, j, h.cons _⟩

/-- Symbol estimate by spatial slice estimates of time derivatives. -/
theorem sym_of_slices (hu : UCAt ⊤ f (X.cons t y))
    (h : ∀ j : ℕ,
      K.g.Sym ⊤ (fun y => pds (List.replicate j 0) f (X.cons t y)) y c (A * d ^ j)) :
    K.g.Sym ⊤ f (X.cons t y) (X.cons d c) A := by
  refine ⟨hu, fun w _ _ => ?_⟩
  obtain ⟨v, j, hp⟩ := order_axes w
  refine (((h j).bound v le_top).congr_right ?_).congr ?_
  · evt []
    rw [(hp.map (X.cons d c)).prod_eq]
    simp only [List.map_append, List.map_map, Function.comp_def, X.cons_succ, List.prod_append,
      List.map_replicate, X.cons_zero, List.prod_replicate]
    ac_rfl
  · evt [hu w.length le_top, (hu.pds (List.replicate j 0) le_top) v.length le_top] with hf hd
    rw [pds_slice v hd, pds_perm hp hf, pds_append]

private theorem axis_tail :
    AxisMap (Fin.cons none some) (X.tail : X (n+1) → _) := by
  refine AxisMap.of_linear (X.tailL n) fun i => ?_
  cases i using Fin.cases <;> ext <;> simp [X.tail, axis_apply]

theorem sym_tail {f : ℋ (X n → E)} (h : K.g.Sym ⊤ f y c A) :
    K.g.Sym ⊤ (fun x => f (X.tail x)) (X.cons t y) (X.cons d c) A := by
  refine h.pullAxes (A := X.tail) (x := X.cons t y) _ (Ev.all axis_tail) ?_ (by intros; trivial)
  intro i j he
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] at he <;> cases he
  exact Dom.refl

private theorem axis_head :
    AxisMap (Fin.cons (some ()) (fun _ => none)) (fun x : X (n+1) => x 0) := by
  refine AxisMap.of_linear (Axes.coord 0) fun i => ?_
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [Ne.symm i.succ_ne_zero]

theorem sym_head {f : ℋ (ℝ → E)} (h : K.g.Sym ⊤ f t (fun _ => d) A) :
    K.g.Sym ⊤ (fun x => f (x 0)) (X.cons t y) (X.cons d c) A := by
  refine h.pullAxes (A := fun x : X (n+1) => x 0) (x := X.cons t y) _
    (Ev.all axis_head) ?_ (by intros; trivial)
  intro i j he
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] at he <;> cases he
  exact Dom.refl

end

end PO

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
