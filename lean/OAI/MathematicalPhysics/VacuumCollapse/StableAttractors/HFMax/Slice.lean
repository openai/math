module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Lower
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntHOnSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntApprox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TimeMask
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# State and slice norms on Lipschitz domains

Tools for the weighted maximum principle:
transfer across past sets, pointwise bounds ↔ slice bounds with the usual
two-derivative embedding loss, and extra gain on thin support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price

open Wave Set

variable {ι : Type}
local notation "Zone" => (Set (X 4))

variable {j k n : ℕ}

/-! ### Ordinary slice calculus -/

section
variable {D : Zone} {s t T : ℝ}

lemma cross_sub (hd : D ⊆ Cyl.tube 1) :
    cross D t ⊆ Metric.closedBall 0 1 :=
  fun _ hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact Aug.norm_slice hd hx)

lemma through_mem {x : X 3} (hx : x ∈ cross D t) (ht : t ≤ T) : X.cons t x ∈ past D T :=
  ⟨hx, by rwa [X.cons_zero]⟩

lemma Domain.dense (hd : Domain D) : D ⊆ closure (interior D) := by
  simpa using hd.dense_through (I := univ) isLowerSet_univ

lemma Domain.dense_past (hd : Domain D) : past D T ⊆ closure (interior (past D T)) :=
  hd.dense_through (isLowerSet_Iic T)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X 4 → E}

lemma c_past (hf : COn ⊤ f D) : COn ⊤ f (past D T) :=
  fun _ hx => hf _ hx.1

lemma c_slice (hf : COn ⊤ f (past D T)) (ht : t ≤ T) :
    COn ⊤ (slice f t) (cross D t) :=
  fun _ hx => cAt_slice (hf _ (through_mem hx ht))

lemma h_nn : 0 ≤ h D n f t :=
  hNorm_nonneg ..

lemma h_lower (hle : j ≤ k) : h D j f t ≤ h D k f t :=
  hNorm_of_le _ _ hle

variable [FiniteDimensional ℝ E]

lemma h_slice (hd : Domain D) (hf : COn ⊤ f (past D T)) (ht : t ≤ T) :
    HOn n (slice f t) (cross D t) :=
  ((c_slice hf ht).lower le_top).hOn (Aug.compact_slice hd.closed hd.sub t)

lemma norm_congr {S : Set (X 3)} {p q : X 3 → E} (hp : MemH n p S)
    (he : EqOn p q (interior S)) : hNorm n p S = hNorm n q S :=
  hp.norm_congr (MeasureTheory.ae_restrict_of_forall_mem isOpen_interior.measurableSet he)

lemma norm_vanish {S : Set (X 3)} {p : X 3 → E} (he : EqOn p 0 S) :
    hNorm n p S = 0 :=
  (norm_congr memH_zero (he.symm.mono interior_subset)).symm.trans hNorm_zero

lemma h_vanish (he : ∀ x ∈ D, x 0 = t → f x = 0) :
    h D n f t = 0 :=
  norm_vanish fun _ hx => he _ hx (X.cons_zero ..)

lemma h_congr (hd : Domain D) (hf : COn ⊤ f (past D T)) (ht : t ≤ T)
    (he : ∀ x ∈ D, x 0 = t → f x = g x) : h D n f t = h D n g t :=
  norm_congr (h_slice hd hf ht).mem fun y hx =>
    he _ (show y ∈ cross D t from interior_subset hx) (X.cons_zero ..)

lemma h_sub_le (hd : Domain D) (hf : COn ⊤ f D) (hg : COn ⊤ g D) :
    h D n (f - g) t ≤ h D n f t + h D n g t :=
  (h_slice hd (c_past hf) le_rfl).mem.norm_sub_le (h_slice hd (c_past hg) le_rfl).mem

end

variable [Fintype ι] {u v : Field ι}

lemma y_nn : 0 ≤ y D j u t := add_nonneg h_nn h_nn

lemma y_lower (hle : j ≤ k) : y D j u t ≤ y D k u t :=
  add_le_add (h_lower hle) (h_lower (Nat.sub_le_sub_right hle _))

lemma y_congr (hd : Domain D)
    (hu : COn ⊤ u (past D T)) (hv : COn ⊤ v (past D T))
    (he : EqOn u v (past D T)) (ht : t ≤ T) :
    y D j u t = y D j v t := by
  apply congrArg₂ (· + ·)
  · exact h_congr hd hu ht (fun x hx hxt => he ⟨hx, hxt ▸ ht⟩)
  refine h_congr hd (hu.pd 0 le_top) ht ?_
  intro x hx hxt
  have hp : x ∈ past D T := ⟨hx, hxt ▸ ht⟩
  exact eq_pds (hd.dense_past hp) he (hu _ hp) (hv _ hp) [0] le_top

lemma Quiet.y (hq : Quiet D u s) (hd : Domain D) (hu : COn ⊤ u (past D T))
    (ht : t ≤ T) (hs : t ≤ s) : y D j u t = 0 := by
  rw [y_congr hd (T := t) (fun x hx => hu x ⟨hx.1, hx.2.trans ht⟩)
      (v := 0) (fun _ _ => CAt.const 0)
      (fun x hx => hq x hx.1 (hx.2.trans hs)) le_rfl]
  exact (add_eq_zero_iff_of_nonneg h_nn h_nn).mpr
    ⟨h_vanish (fun _ _ _ => rfl), h_vanish (fun _ _ _ => pds_zero [0])⟩
end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {D : ℋ Zone} {f : ℋ (X 4 → E)} [Fintype ι] {u : ℋ (Field ι)}
  {G : Gauge} {t V : ℋ ℝ}

lemma h_of_le (le : Ev (h D j f t ≤ V)) : G.Dom (h D j f t) V :=
  .of_le (le.mono fun h => (Real.norm_of_nonneg h_nn).trans_le (h.trans (le_abs_self _)))

lemma y_of_le (le : Ev (y D j u t ≤ V)) : G.Dom (y D j u t) V :=
  .of_le (le.mono fun h => (Real.norm_of_nonneg y_nn).trans_le (h.trans (le_abs_self _)))

lemma h_lower_dom (le : j ≤ k) (b : G.Dom (h D k f t) V) : G.Dom (h D j f t) V :=
  (h_of_le (Ev.all (h_lower le))).trans b

lemma y_lower_dom (le : j ≤ k) (b : G.Dom (y D k u t) V) : G.Dom (y D j u t) V :=
  (y_of_le (Ev.all (y_lower le))).trans b
end

/-! ### Pointwise bounds give slice bounds -/

variable [FiniteDimensional ℝ E]

def jetCost (n : ℕ) : ℝ := √(hWords 3 n).card * √(2 ^ 3)

open MeasureTheory in
private lemma ball_bound {S : Set (X 3)} {x : X 3} {p : X 3 → E} {r R : ℝ}
    (hs : S ⊆ Metric.closedBall x r) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hp : ∀ x ∈ S, CAt n p x ∧
      ∀ w : List (Fin 3), w.length ≤ n → ‖pds w p x‖ ≤ R) :
    hNorm n p S ≤ jetCost n * (r * √r) * R := by
  refine (hOn_jet (isCompact_closedBall ..) hs hR hp).2.trans (le_of_eq ?_)
  rw [measureReal_def, Real.volume_pi_closedBall _ hr, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity), mul_pow,
    Real.sqrt_mul (by positivity), show r ^ 3 = r ^ 2 * r from pow_succ ..,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr, jetCost, ← mul_assoc _ _ (r * √r)]

lemma h_bound {D : Zone} {t R : ℝ} {f : X 4 → E}
    (hd : D ⊆ Cyl.tube 1) (hR : 0 ≤ R)
    (hf : ∀ x ∈ D, x 0 = t → CAt n f x ∧
      ∀ w : List (Fin 4), w.length ≤ n → ‖pds w f x‖ ≤ R) :
    h D n f t ≤ jetCost n * R := by
  have hb (x : X 3) (hx : x ∈ cross D t) := hf _ hx (X.cons_zero ..)
  suffices h D n f t ≤ jetCost n * (1 * √1) * R by
    simpa only [Real.sqrt_one, mul_one] using this
  refine ball_bound (cross_sub hd) zero_le_one hR
    (fun x hx => ⟨cAt_slice (hb x hx).1, fun w hw => ?_⟩)
  rw [pds_slice w ((hb x hx).1.lower (by exact_mod_cast hw))]
  exact (hb x hx).2 _ (by rwa [List.length_map])

section
variable {D : ℋ Zone} {t : ℋ ℝ} {u : ℋ (X 4 → E)}

lemma h_dom {G : Gauge} {v : ℋ ℝ}
    (hd : Ev (D ⊆ Cyl.tube 1))
    (hp : ∀ x : ℋ (X 4), Ev (x ∈ D ∧ x 0 = t) → G.Sym n u x 1 v) :
    G.Dom (h D n u t) v :=
  (hOn_sym (isCompact_closedBall ..) (hd.mono fun h => cross_sub h)
    (fun _ hx => (hp _ (hx.mono fun h => ⟨h, X.cons_zero ..⟩)).xslice)).2

lemma h_low_of {K : Scale} {b : ℝ} {d : View K (X 4)} {W : ℋ ℝ}
    (hd : Ev (D ⊆ Cyl.tube 1)) (hlo : d.Low n b u)
    (inc : ∀ x : ℋ (X 4), Ev (x ∈ D ∧ x 0 = t) →
      d.has x ∧ Ev (d.w x = W)) :
    K.g.Dom (h D n u t) (W * K.val ^ b) := by
  apply h_dom hd
  intro x hx
  obtain ⟨hx', he⟩ := inc x hx
  exact (hlo x hx').mono (.congr_right .refl (he.mono fun e => by rw [e]))

lemma h_low_through {K : Scale} {b : ℝ} {γ T : ℋ ℝ}
    (hd : Ev (D ⊆ Cyl.tube 1)) (hlo : (view K (past D T) γ).Low n b u)
    (ht : Ev (t ≤ T)) :
    K.g.Dom (h D n u t) (Real.exp (γ*t) * K.val ^ b) := by
  apply h_low_of hd hlo
  intro x hx
  constructor
  · change Ev (x ∈ past D T)
    evt [hx, ht]
    exact ⟨hx.1, hx.2 ▸ ht⟩
  · evt [hx]
    rw [← hx.2]; rfl

lemma h_unweighted {K : Scale} {b : ℝ}
    (hd : Ev (D ⊆ Cyl.tube 1)) (hlo : (View.of K D).Low n b u) :
    K.g.Dom (h D n u t) (K.val ^ b) :=
  h_dom hd fun x hx => View.low_of.mp hlo x (hx.mono fun h => h.1)
end

/-! ### Finiteness on past slabs -/

section
variable {D : Zone} {T : ℝ}

lemma h_compact {u : X 4 → E} (hd : Domain D)
    (hu : COn ⊤ u (past D T)) (s : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc s T, h D n u t ≤ C := by
  obtain ⟨M, hb⟩ := exists_jetBound_of_isCompact
    (Aug.compact_slab hd.closed hd.sub (isCompact_Icc (a := s) (b := T))) (n := n)
    (fun x hx => (hu x ⟨hx.1, hx.2.2⟩).lower le_top)
  refine ⟨jetCost n * |M|, fun t ht => h_bound hd.sub (abs_nonneg _) ?_⟩
  intro x hx he
  have hJ := hb x ⟨hx, he ▸ ht⟩
  exact ⟨(hu x ⟨hx, he ▸ ht.2⟩).lower le_top, fun w hw =>
    (hJ.pds w (m := 0) (by rwa [zero_add])).norm_le.trans (le_abs_self _)⟩

variable [Fintype ι] {u : Field ι}

lemma y_compact (hd : Domain D) (hu : COn ⊤ u (past D T)) (s : ℝ) (j : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc s T, y D j u t ≤ C := by
  obtain ⟨C, hC⟩ := h_compact hd hu s j
  obtain ⟨C', hC'⟩ := h_compact hd (hu.pd 0 le_top) s (j-1)
  exact ⟨C + C', fun t ht => add_le_add (hC t ht) (hC' t ht)⟩

/-- A retarded solution has finite weighted slice supremum up to any fixed time. -/
lemma y_through (hd : Domain D) (hu : COn ⊤ u (past D T)) (hr : Retarded D u)
    (j : ℕ) (γ : ℝ) : ∃ B : ℝ, ∀ t ≤ T, y D j u t ≤ B * Real.exp (γ*t) := by
  obtain ⟨s, hq⟩ := hr
  obtain ⟨C, hC⟩ := y_compact hd hu s j
  refine ⟨|C| * Real.exp (-min (γ*s) (γ*T)), fun t ht => ?_⟩
  rcases le_total t s with h | h
  · rw [hq.y hd hu ht h]
    positivity
  · apply (hC t ⟨h, ht⟩).trans
    price +logs only [h, ht]
end

/-! ### Slice geometry and pointwise embedding -/

/-- The slices have common geometry cost L. -/
structure Shape (D : Zone) (L : ℝ) : Prop where
  domain : Domain D
  geom (t : ℝ) : HGeom (cross D t) L

def Geometry (D : ℋ Zone) : Prop := ∃ L : ℝ, Ev (Shape D L)

section
variable [Fintype ι] [DecidableEq ι]
  {D : ℋ Zone} {A : ℋ (LinearEq ι)} {γ : ℋ ℝ}

lemma Stable.geom (hs : Stable D A j γ) : Geometry D := by
  obtain ⟨δ, hδ, hc⟩ := hs.cones
  refine ⟨max 1 δ⁻¹, ?_⟩
  evt [hc, hs.reg] with hc hr
  exact ⟨hr.domain, hc.hGeom_slice hδ hr.domain.sub⟩

lemma Stable.domain (hs : Stable D A j γ) : Ev (Domain D) :=
  hs.reg.mono fun h => h.domain

lemma Stable.sub (hs : Stable D A j γ) : Ev (D ⊆ Cyl.tube 1) :=
  hs.domain.mono fun h => h.sub
end

private lemma slice_est {D : Zone} {L t T : ℝ} (hs : Shape D L)
    {f : X 4 → E} (hf : COn ⊤ f (past D T)) (ht : t ≤ T)
    {x : X 3} (hx : x ∈ cross D t)
    {w : List (Fin 3)} (hw : w.length + 2 ≤ n) :
    ‖pds w (slice f t) x‖ ≤ hExtCost E 3 n L * h D n f t :=
  (h_slice (n := n) hs.domain hf ht).pds_le_of_cOn (hs.geom t)
    (by omega) ((c_slice hf ht).lower le_top) hx

section
variable {D : ℋ Zone} {x : ℋ (X 4)} {T : ℋ ℝ}
    {G : Gauge} {L v : ℋ ℝ} {f : ℋ (X 4 → E)}

private lemma slice_dom (hs : Geometry D)
    (hf : Ev (COn ⊤ f (past D T))) (hx : Ev (x ∈ past D T))
    {w : List (Fin 3)} (hw : w.length + 2 ≤ n) :
    G.Dom (pds w (slice f (x 0)) x.tail) (h D n f (x 0)) := by
  obtain ⟨L, hs⟩ := hs
  apply Gauge.Dom.of_const (C := hExtCost E 3 n L)
  evt [hs, hf, hx]
  rw [abs_of_nonneg h_nn]
  refine slice_est hs hf hx.2 ?_ hw
  change X.cons _ _ ∈ D
  rw [X.cons_tail]
  exact hx.1

private lemma slice_sym (hs : Geometry D)
    (hf : Ev (COn ⊤ f (past D T))) (hx : Ev (x ∈ past D T))
    (hy : ∀ i : ℕ, i ≤ n → G.Dom (h D (i+2) f (x 0)) (v * L ^ i)) :
    G.Sym n (slice f (x 0)) x.tail (fun _ => L) v := by
  refine ⟨.of_ev ?_, fun w hw _ => ?_⟩
  · evt [hf, hx]
    refine cAt_slice ?_
    rw [X.cons_tail]
    exact (hf _ hx).lower le_top
  simp only [List.map_const', List.prod_replicate]
  exact (slice_dom hs hf hx le_rfl).trans (hy _ (by exact_mod_cast hw))

variable [Fintype ι] {u : ℋ (Field ι)} {t : ℋ ℝ}

private lemma h_dom_y : G.Dom (h D j u t) (y D j u t) :=
  h_of_le (Ev.all (le_add_of_nonneg_right h_nn))

lemma value_y (hs : Geometry D)
    (hu : Ev (COn ⊤ u (past D T))) (hx : Ev (x ∈ past D T)) (hj : 2 ≤ j) :
    G.Dom (u x) (y D j u (x 0)) := by
  refine ((slice_dom hs hu hx (w := []) hj).trans h_dom_y).congr (Ev.all fun [Cur] => ?_)
  change u (X.cons _ _) = _
  rw [X.cons_tail]
end

/-! ### Thin-support gains -/

-- For hi/mid/lo slice norms: low order gains the sqrt-volume factor.
-- Thus by interpolation mid is also o(hi). Even a coefficient as large
-- as 1/r can multiply low and still give o(hi).

private lemma thin_gain {hi mid lo r a : ℋ ℝ}
    (hh : Ev (0 ≤ hi)) (hl : Ev (0 ≤ lo))
    (hr : Ev (0 < r)) (hcv : Cv r 0) (ha : ordinary.Dom (r * a) 1)
    (hs : ordinary.Dom lo (r * √r * hi))
    (hi' : ordinary.Dom mid (√lo * √hi)) {δ : ℝ} (hδ : 0 < δ) :
    Ev (mid + a * lo ≤ δ * hi) := by
  have hsmall := cv_zero_iff.mp hcv
  have hm' : Ev (mid ≤ δ / 2 * hi) := by
    dominance only [hh, hl, hr, hs, hi', hsmall, hδ]
  have hl' : Ev (a * lo ≤ δ / 2 * hi) := by
    dominance only [hh, hr, hs, ha, hsmall, hδ]
  evt [hm', hl']
  price only [hm', hl']

section
variable {D : ℋ Zone} {f : ℋ (X 4 → E)} {T t r : ℋ ℝ}

private lemma h_small (hs : Geometry D)
    (hf : Ev (COn ⊤ f (past D T))) (ht : Ev (t ≤ T))
    (hr : Ev (0 < r))
    (hsupp : Ev (∃ p : X 3, ∀ x ∈ cross D t, r < dist x p → slice f t x = 0))
    (hn : 2 ≤ n) :
    ordinary.Dom (h D (n-2) f t) (r * √r * h D n f t) := by
  obtain ⟨L, hs⟩ := hs
  apply Gauge.Dom.of_const (C := jetCost (n-2) * 2 * √2 * hExtCost E 3 n L)
  evt [hs, hf, ht, hr, hsupp]
  obtain ⟨p, hp⟩ := hsupp
  let U := Metric.ball p (2*r)
  let V := (Metric.closedBall p r)ᶜ
  have cover : interior (cross D t) ⊆
      interior (cross D t ∩ U) ∪ interior (cross D t ∩ V) := by
    rw [interior_inter, interior_inter,
      (show IsOpen U from Metric.isOpen_ball).interior_eq,
      (show IsOpen V from Metric.isClosed_closedBall.isOpen_compl).interior_eq]
    intro x hx
    by_cases hv : x ∈ Metric.closedBall p r
    · exact Or.inl ⟨hx, Metric.closedBall_subset_ball (by price only [hr]) hv⟩
    · exact Or.inr ⟨hx, hv⟩
  have hzero : hNorm (n-2) (slice f t) (cross D t ∩ V) = 0 :=
    norm_vanish fun x hx => hp x hx.1 (lt_of_not_ge hx.2)
  have hm := (h_slice (n := n-2) hs.domain hf ht).mem
  have hc := hNorm_cover₂ cover (hm.mono inter_subset_left) (hm.mono inter_subset_left)
  rw [hzero, add_zero] at hc
  rw [Real.norm_of_nonneg h_nn,
    abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ r * √r) h_nn)]
  refine hc.trans ((ball_bound
    (inter_subset_right.trans Metric.ball_subset_closedBall)
    (by positivity)
    (mul_nonneg (hExtCost_nonneg _ _ _ _) h_nn)
    (fun x hx => ⟨(c_slice hf ht x hx.1).lower le_top,
      fun w hw => slice_est (n := n) hs hf ht hx.1 (by omega)⟩)).trans ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact le_of_eq (by ring)

private lemma h_interp (hs : Geometry D)
    (hf : Ev (COn ⊤ f (past D T))) (ht : Ev (t ≤ T)) (hn : 2 ≤ n) :
    ordinary.Dom (h D (n-1) f t) (√(h D (n-2) f t) * √(h D n f t)) := by
  obtain ⟨L, hs⟩ := hs
  apply Gauge.Dom.of_const (C := hInterpCost E 3 n * L ^ (hInterpExp 3 * (n-1+1)))
  evt [hs, hf, ht]
  have hi := (h_slice (n := n) hs.domain hf ht).mem.interp (hs.geom t)
    (m := n-2) (k := n-1) (θ := 1/2)
    (Nat.sub_le _ _) (by norm_num) (by norm_num) (by price only [hn])
  rw [Real.norm_of_nonneg h_nn, abs_of_nonneg (by positivity),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rwa [show (1 : ℝ) - 1/2 = 1/2 by norm_num] at hi

private lemma h_gain (hs : Geometry D)
    (hf : Ev (COn ⊤ f (past D T))) (ht : Ev (t ≤ T))
    (hr : Ev (0 < r)) (hcv : Cv r 0)
    (hsupp : Ev (∃ p : X 3, ∀ x ∈ cross D t, r < dist x p → slice f t x = 0))
    (hn : 2 ≤ n) {a : ℋ ℝ} (ha : ordinary.Dom (r * a) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    Ev (h D (n-1) f t + a * h D (n-2) f t ≤ δ * h D n f t) :=
  thin_gain (Ev.all h_nn) (Ev.all h_nn) hr hcv ha
    (h_small hs hf ht hr hsupp hn) (h_interp hs hf ht hn) hδ

variable [Fintype ι]

/-- Lower-order cost in the slab estimate. -/
def lowerTerm (D : Zone) (A : LinearEq ι) (j : ℕ) (u : Field ι) (t : ℝ) :=
  y D (j-1) u t + h D (j-1) A t * y D 5 u t

/-- On thin support, the lower-order cost can be absorbed into the top slice norm. -/
lemma Thin.absorb {A : ℋ (LinearEq ι)} (thin : Thin D A j r)
    (hs : Geometry D) (hj : 7 ≤ j) {δ : ℝ} (hδ : 0 < δ) {u : ℋ (Field ι)}
    (hu : Ev (COn ⊤ u (past D T))) (ht : Ev (t ≤ T)) (sm : Ev (Small D u t r)) :
    Ev (lowerTerm D A j u t ≤ δ * y D j u t) := by
  have supp : Ev (∃ p : X 3, ∀ x ∈ cross D t, r < dist x p →
      slice u t x = 0 ∧ slice (pd 0 u) t x = 0) := by
    evt [sm]
    obtain ⟨p, hp⟩ := sm
    exact ⟨p, fun x hx h => hp _ hx (X.cons_zero ..) (by rwa [X.tail_cons])⟩
  have h1 := h_gain (n := j) hs hu ht thin.pos thin.cv
    (supp.mono fun ⟨p, hp⟩ => ⟨p, fun x hx h => (hp x hx h).1⟩)
    (by omega) (thin.bd t) hδ
  have h2 := h_gain (n := j-1) hs (hu.mono fun h => h.pd 0 le_top) ht thin.pos thin.cv
    (supp.mono fun ⟨p, hp⟩ => ⟨p, fun x hx h => (hp x hx h).2⟩)
    (by omega) (thin.bd t) hδ
  evt [h1, h2]
  unfold lowerTerm
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (y_lower (by omega : 5 ≤ j-2)) h_nn))
  unfold y
  rw [show j-2-1 = j-1-2 by omega]
  price! only [h1, h2]
end

/-! ### Recover mixed derivatives by the equation

Spatial derivatives with at most one time derivative come from the energy.
Recover one more time derivative at each step by substituting for two
time derivatives and commuting. Use a mask on derivative words: all words
with at most k time indices, allowing use of symbol estimates with no
extra derivative loss. -/

section
open Gauge

variable [Fintype ι]
    {D : ℋ Zone} {A : ℋ (LinearEq ι)} {x : ℋ (X 4)} {T : ℋ ℝ}
    {u f : ℋ (Field ι)}
    {G : Gauge} {L v : ℋ ℝ}

/-- Recover all jet components from energy and the equation. Through order
`m`, need energy through `m+2`, coefficients and forcing only through
`m-2`. The variant for `L>1` will give a crude high derivative cap. -/
lemma recover {m : ℕ}
    (hg : Geometry D) (hu : Ev (Solves (past D T) A u f))
    (hx : Ev (x ∈ past D T)) (hL : Ev (1 ≤ L))
    (ha : G.Sym (m-2 : ℕ) A x (fun _ => L) 1)
    (hf : G.Sym (m-2 : ℕ) f x (fun _ => L) v)
    (hy : ∀ i : ℕ, i ≤ m → G.Dom (y D (i+2) u (x 0)) (v * L ^ i)) :
    G.Sym m u x (fun _ => L) v := by
  have uc : UCAt m u x := .of_ev (by
    evt [hu, hx]
    exact (hu.smooth x hx).lower le_top)
  refine TimeMask.linear_reach (TimeMask.start uc (slice_sym hg
    (hu.mono fun h => h.smooth) hx (fun i hi => h_dom_y.trans (hy i hi))) ?_) ?_ ha hf
    (by dominance only [hL])
  · intro hn
    refine slice_sym hg (hu.mono fun h => h.smooth.pd 0 le_top) hx (fun i hi => ?_)
    simp only [mul_assoc, ← pow_succ']
    exact .trans (h_of_le (Ev.all (le_add_of_nonneg_left h_nn))) (hy (i+1) (by omega))
  obtain ⟨_, hg⟩ := hg
  evt [hu, hx, hg]
  refine closure_mono (interior_mono ?_) (hg.domain.dense_past hx)
  intro z hz
  exact (sub_eq_iff_eq_add'.mp (hu.eqn hz)).symm
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax
