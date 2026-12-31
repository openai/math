module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFldParam -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad

-- internal

/-!
# Classical smoothness and data paths

Passing from ambient classical regularity/bounds to the
slice theory; compactness criteria for the coefficient bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Set
open scoped Topology

public section
noncomputable section

open Torus

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_jetBound_of_isCompact {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hc : IsCompact K) {n : ℕ} {f : E → F} (hf : COn n f K) :
    ∃ M, ∀ x ∈ K, JetBound n f x M := /-impl-/ by
  have h : ∀ᶠ M in atTop, ∀ k ∈ Iic n, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
    rw [eventually_all_finite (finite_Iic _)]
    intro k hk
    change k ≤ n at hk
    have hkf : ContinuousOn (iteratedFDeriv ℝ k f) K :=
      fun _ hx =>
        ((hf _ hx).continuousAt_iteratedFDeriv (by exact_mod_cast hk)).continuousWithinAt
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hkf
    exact (eventually_ge_atTop C).mono fun _ hM _ hx => (hC _ hx).trans hM
  obtain ⟨M, hM⟩ := h.exists
  exact ⟨M, fun _ hx => ⟨hf _ hx, fun _ hk => hM _ hk _ hx⟩⟩

theorem bd_of_jetBound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :
    ∃ C > 0, ∀ {f : X 3 → E}, Torus.Per f → ∀ {M}, (∀ x, JetBound n f x M) →
      Torus.Bd n f (C * M) := /-impl-/ by
  obtain ⟨C, _, hC⟩ := torus_bd_contDiff E 3 n
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro f hp M hb
  have hd : ContDiff ℝ n f := contDiff_iff_contDiffAt.mpr fun x => (hb x).smooth
  refine (hC hp hd ?_).mono (mul_le_mul_of_nonneg_right (le_max_left ..) (hb 0).nonneg)
  exact fun w hw x _ => ((hb x).pds w (by simpa using hw : 0 + _ ≤ _)).norm_le

theorem yHas_of_jetBound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :
    ∃ C > 0, ∀ {y : YData E}, Torus.Per y.1 → Torus.Per y.2 →
      ∀ {M}, (∀ x, JetBound n y.1 x M) → (∀ x, JetBound (n-1) y.2 x M) →
      YHas n y ∧ ynorm n y ≤ C * M := /-impl-/ by
  obtain ⟨C, hC, hc⟩ := bd_of_jetBound E n
  obtain ⟨D, _, hd⟩ := bd_of_jetBound E (n-1)
  refine ⟨max C D, lt_max_of_lt_left hC, ?_⟩
  intro y hp hq M h₁ h₂
  refine ⟨⟨(hc hp h₁).has, (hd hq h₂).has⟩, ?_⟩
  rw [max_mul_of_nonneg _ _ (h₁ 0).nonneg]
  exact max_le_max (hc hp h₁).le (hd hq h₂).le

/-- Strong continuity of slices from joint Cⁿ regularity. -/
theorem hPath_slice [FiniteDimensional ℝ E] {n : ℕ} {I : Set ℝ} {u : X 4 → E}
    (h : COn n u (slab I)) (hp : ∀ t ∈ I, Torus.Per (slice u t)) :
    HPath n I (slice u) := /-impl-/ by
  let f (z : ℝ × X 3) := u (X.cons z.1 z.2)
  have hc (t) (ht : t ∈ I) (x) : CAt n f (t, x) :=
    (h _ ht).comp (t, x) X.contDiff_cons.contDiffAt
  exact HPath.of_eq (Fld.continuousOn_slice le_rfl hc hp) fun t ht =>
    (Fld.val_bundle (Fld.has_slice le_rfl (hc t ht) (hp t ht))).symm

theorem per_slice_pd {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {u : X 4 → E}
    (h : COn 1 u (slab I)) (hp : ∀ t ∈ I, Per (slice u t))
    (i : Fin 4) (t : ℝ) (ht : t ∈ I) :
    Per (slice (pd i u) t) := /-impl-/ by
  have hd (x) := (h (X.cons t x) ht).diff1
  refine Fin.cases ?_ (fun j => ?_) i
  · intro x k
    refine (hI t ht).eq_deriv _ (hasDerivAt_slice (hd _)).hasDerivWithinAt ?_
    exact (hasDerivAt_slice (hd x)).hasDerivWithinAt.congr
      (fun _ hs => hp _ hs x k) (hp _ ht x k)
  · have he : pd j (slice u t) = slice (pd j.succ u) t :=
      funext fun x => pd_slice _ (hd x)
    rw [← he]
    exact (hp _ ht).pd j

/-- Strong continuity of data from joint Cⁿ regularity. -/
theorem yPath_ydata [FiniteDimensional ℝ E] {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {u : X 4 → E}
    (h : COn n u (slab (Icc a b))) (hp : ∀ t ∈ Icc a b, Torus.Per (slice u t)) :
    YPath n (Icc a b) (ydata u) := /-impl-/ by
  have h' := h.pd 0 (l := ↑(n-1 : ℕ)) (by exact_mod_cast (Nat.sub_add_cancel hn).le)
  exact YPath.mk' (hPath_slice h hp) (hPath_slice h'
    (per_slice_pd (uniqueDiffOn_Icc hab) (h.lower (by exact_mod_cast hn)) hp 0))

/-! ## Coefficient bounds -/

section
variable [Fintype ι] {n : ℕ} {I : Set ℝ} {Q : QEq ι}

omit [Fintype ι] in
theorem QPer.mono (hp : QPer I Q) {J} (h : J ⊆ I) : QPer J Q :=
  ⟨fun _ ht => hp.wp _ (h ht), fun _ ht => hp.low _ (h ht)⟩

theorem QBound.mono {x z M} (h : QBound n Q x z M) {M'} (hle : M ≤ M') :
    QBound n Q x z M' := /-impl-/
  ⟨h.wp.mono hle, h.low.mono hle, h.good, fun ξ =>
    (h.elliptic ξ).trans (mul_le_mul_of_nonneg_right hle (h.good.quad_nonneg _))⟩

theorem QBound.lower {x z M} (h : QBound n Q x z M) {m} (hle : m ≤ n) :
    QBound m Q x z M := /-impl-/
  ⟨h.wp.lower hle, h.low.lower hle, h.good, h.elliptic⟩

-- begin internal

private theorem jt_step {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X 4 × E → F} (hp : ∀ t ∈ I, ∀ z, Per (fun x => f (X.cons t x, z)))
    {t} (ht : I ∈ 𝓝 t) {x k z M}
    (h : JetBound n f (X.cons t (x + step k), z) M) :
    JetBound n f (X.cons t x, z) M := by
  let d : X 4 × E := (X.cons 0 (step k), 0)
  have hd (s y w) : (X.cons s y, w) + d = (X.cons s (y + step k), w) := by
    simp only [d, Prod.mk_add_mk, ← X.cons_add, add_zero]
  rw [← hd] at h
  refine h.translate.congr ?_
  have he : Tendsto (fun a : X 4 × E => a.1 0) (𝓝 (X.cons t x, z)) (𝓝 t) :=
    ((continuous_apply 0).comp continuous_fst).tendsto _
  filter_upwards [he.eventually ht] with ⟨p, w⟩ hI
  rw [← X.cons_tail p, hd]
  exact (hp _ hI _ _ _).symm

-- end internal

theorem QBound.of_step (hp : QPer I Q) {t} (ht : I ∈ 𝓝 t) {x k z M}
    (h : QBound n Q (X.cons t (x + step k)) z M) :
    QBound n Q (X.cons t x) z M := /-impl-/ by
  have he := hp.wp _ (mem_of_mem_nhds ht) (z none) x k
  dsimp only at he
  exact ⟨jt_step hp.wp ht h.wp, jt_step hp.low ht h.low, he ▸ h.good, he ▸ h.elliptic⟩

/-- Uniform bounds given regularity and hyperbolicity on a compact family of jet inputs. -/
theorem exists_qBound_of_isCompact {A : Type} [TopologicalSpace A]
    {K : Set A} (hc : IsCompact K)
    {x : A → X 4} (hx : Continuous x)
    {z : A → Option (Fin 4) → ι → ℝ} (hz : Continuous z)
    (h : ∀ a ∈ K, CAt n Q.wp (x a, z a none) ∧ CAt n Q.low (x a, z a) ∧
      (Q.wp (x a, z a none)).Good) :
    ∃ M, ∀ a ∈ K, QBound n Q (x a) (z a) M := /-impl-/ by
  let P (a) := (x a, z a none)
  let L (a) := (x a, z a)
  have hc' : IsCompact (P '' K) := hc.image (hx.prodMk ((continuous_apply _).comp hz))
  have hwp : COn n Q.wp (P '' K) := by
    rintro _ ⟨a, ha, rfl⟩
    exact (h a ha).1
  have hl : COn n Q.low (L '' K) := by
    rintro _ ⟨a, ha, rfl⟩
    exact (h a ha).2.1
  obtain ⟨r, hr⟩ := exists_jetBound_of_isCompact hc' hwp
  obtain ⟨s, hs⟩ := exists_jetBound_of_isCompact (hc.image (hx.prodMk hz)) hl
  have hg : ∀ p ∈ Q.wp '' (P '' K), p.Good := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact (h a ha).2.2
  obtain ⟨m, _, hm⟩ := exists_quad_bound (hc'.image_of_continuousOn hwp.continuousOn) hg
  refine ⟨max (max r s) m, fun a ha => ?_⟩
  have ha' : P a ∈ P '' K := mem_image_of_mem P ha
  have hgood := (h a ha).2.2
  exact ⟨(hr _ ha').mono (le_max_of_le_left (le_max_left ..)),
    (hs _ (mem_image_of_mem L ha)).mono (le_max_of_le_left (le_max_right ..)),
    hgood,
    fun ξ => (hm _ (mem_image_of_mem Q.wp ha') ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (hgood.quad_nonneg _))⟩

end

/-- Upgrade local-in-jet assumptions to a uniform tube near a slice. -/
theorem QPer.exists_tube [Fintype ι] {t₀ : ℝ} {I : Set ℝ} (ht : I ∈ 𝓝 t₀)
    {Q : QEq ι} (hp : QPer I Q)
    {d : YData (ι → ℝ)} {n : ℕ}
    (hc : Continuous d.jet) (hp' : Torus.Per d.jet)
    (hwp : ∀ x, CAt n Q.wp (X.cons t₀ x, d.1 x))
    (hlow : ∀ x, CAt n Q.low (X.cons t₀ x, d.jet x))
    (hg : ∀ x, ∀ᶠ z in 𝓝 (X.cons t₀ x, d.1 x), (Q.wp z).Good) :
    ∃ J ∈ 𝓝 t₀, J ⊆ I ∧ QPer J Q ∧ ∃ r > 0, ∃ M, QTube n J Q (fun _ => d) r M := /-impl-/ by
  let Z := Option (Fin 4) → ι → ℝ
  let p : ℝ × Z := (t₀, 0)
  let A := (ℝ × Z) × X 3
  let y (a : A) := X.cons a.1.1 a.2
  let z (a : A) : Z := a.1.2 + d.jet a.2
  have cy : Continuous y := X.continuous_cons.comp (continuous_fst.fst.prodMk continuous_snd)
  have cz : Continuous z := continuous_fst.snd.add (hc.comp continuous_snd)
  have hc' := (isBounded_cube 3).isCompact_closure
  -- Uniform neighborhood in time and the additive jet shift.
  have ev : ∀ᶠ b in 𝓝 p, ∀ x ∈ closure (cube 3),
      CAt n Q.wp (y (b, x), z (b, x) none) ∧ CAt n Q.low (y (b, x), z (b, x)) ∧
      (Q.wp (y (b, x), z (b, x) none)).Good := by
    refine hc'.eventually_forall_of_forall_eventually fun x _ => ?_
    have ty := cy.tendsto (p, x)
    have tz := cz.tendsto' (p, x) (d.jet x) (zero_add _)
    have tP := ty.prodMk_nhds (tendsto_pi_nhds.mp tz none)
    exact (tP.eventually (hwp x).ev_nat).and
      (((ty.prodMk_nhds tz).eventually (hlow x).ev_nat).and (tP.eventually (hg x)))
  obtain ⟨r, hr, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ev
  obtain ⟨M, hM⟩ := exists_qBound_of_isCompact (n := n) (Q := Q)
    ((isCompact_closedBall p r).prod hc') cy cz (fun a ha => he ha.1 _ ha.2)
  let J := Metric.closedBall t₀ r ∩ interior I
  have hJ : J ⊆ I := fun _ h => interior_subset h.2
  refine ⟨J, inter_mem (Metric.closedBall_mem_nhds _ hr) (interior_mem_nhds.mpr ht),
    hJ, hp.mono hJ, r, hr, M, ?_⟩
  -- Translate into this family by spatial periodicity.
  intro t ht x w hw
  obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
  apply QBound.of_step hp (mem_interior_iff_mem_nhds.mp ht.2) (k := k)
  let b : ℝ × Z := (t, w - d.jet x)
  have hb : b ∈ Metric.closedBall p r := by
    change max (dist t t₀) (dist (w - d.jet x) 0) ≤ r
    rw [dist_zero_right]
    exact max_le ht.1 hw
  have ez : z (b, x + step k) = w := by
    change w - d.jet x + d.jet (x + step k) = w
    rw [hp' x k, sub_add_cancel]
  exact ez ▸ hM (b, x + step k) ⟨hb, subset_closure hk⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
