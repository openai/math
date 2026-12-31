module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HighData.CauchyHighData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyJetCur
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TimeMask
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary

/-!
# Uniform jet estimates for classical waves

Once qualitative regularity is in place, recover pointwise bounds
from slice data by trading time derivatives with the equation.
This avoids extension constants and is uniform even on very short
slabs. Shared implementation for Regularity, LinearExtra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HighData

set_option autoImplicit false

public section
noncomputable section

open scoped EO

open Set Filter Gauge
open scoped Topology Nested
open scoped Accelerate FastAdditive
open TimeMask

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
variable {n k : ℕ}

/-! ## Pointwise recovery

Use `TimeMask` to trade time derivatives. Initialization by
slice data; transfer through the equation even at the boundary.
-/

section Recovery
variable [FiniteDimensional ℝ E] {x : ℋ (X 4)} {B : ℋ ℝ}

private theorem pure_space {f : ℋ (X 3 → E)} (hs : Ev (Torus.Bd ↑(n+2 : ℕ) f B)) :
    ordinary.Sym n f x.tail 1 B := by
  have gap : (3 : ℝ) / 2 + n < ↑(n+2 : ℕ) := by push_cast; linarith only
  refine ⟨?_, fun w hw _ => ?_⟩
  · exact fun _ le => hs.mono fun h => ((h.embed gap).reg.of_le (by exact_mod_cast le)).contDiffAt
  · simp only [Pi.one_def, List.map_const', List.prod_replicate, one_pow, mul_one]
    apply Dom.of_const (C := Torus.embedCost 3 n ↑(n+2 : ℕ))
    evt [hs]
    rw [abs_of_nonneg hs.nonneg]
    exact (hs.embed gap).bound w (Nat.cast_le.mp hw) _

private theorem recover {u rhs : ℋ (X 4 → E)}
    (hc : Ev (CAt n u x))
    (hy : Ev (YHas (n+3) (ydata u (x 0)) ∧ ynorm (n+3) (ydata u (x 0)) ≤ B))
    {a b : ℋ ℝ}
    (he : Ev (a < b ∧ x ∈ slab (Icc a b) ∧ EqOn (pds [0, 0] u) rhs (slab (Icc a b))))
    (step : ∀ k, 2 ≤ n → ordinary.Sym n u x (fun _ => 1) B (mask (k+1)) →
      ordinary.Sym ↑(n-2 : ℕ) rhs x (fun _ => 1) B (mask k)) :
    ordinary.Sym n u x 1 B := by
  apply reach (L := 1)
  · refine start (fun _ hl => hc.mono fun h => h.lower hl) ?_ (fun _ => ?_)
    · refine (pure_space (n := n+1) ?_).lower (by enat_omega)
      exact hy.mono fun h => h.1.1.bd.mono ((le_max_left ..).trans h.2)
    · simp only [mul_one]
      refine (pure_space (n := n) ?_).lower (by enat_omega)
      exact hy.mono fun h => h.1.2.bd.mono ((le_max_right ..).trans h.2)
  · intro k hn hu
    simp only [one_pow, mul_one]
    refine (step k hn hu).via_thick ?_ (he.mono fun h => FIR.strip_regular h.1 h.2.1) ?_
    · intro l hl
      exact hc.mono fun h => h.pds [0, 0] (by change (l : ℕ∞) + 2 ≤ _; enat_omega)
    · exact he.mono fun h => Eventually.of_forall fun _ hz => (h.2.2 hz).symm

end Recovery

section Step
variable {x : ℋ (X 4)} {B : ℋ ℝ}

/-- Extra hypotheses for preserving smallness. -/
@[expose] def Extra (n : ℕ) (Q : QEq ι) (x : X 4) (J : Option (Fin 4) → ι → ℝ) (M B : ℝ) : Prop :=
  1 ≤ B ∨
    ((∀ z ∈ segment ℝ 0 J, QBound n Q x z M) ∧
      JetBound n (fun y => Q.low (y, 0)) x B)

/-- Symbolic induction step for the quasilinear acceleration.
Principal part: `TimeMask` and composition. Lower order term:
for `B` bounded below use plain composition; for small `B`,
split off `Q.low (z, 0)` and use segment estimates. -/
private theorem quasilinear_sym (hn : 2 ≤ n) {u : ℋ (X 4 → ι → ℝ)}
    (hu : ordinary.Sym n u x 1 B (mask (k+1)))
    {Q : ℋ (QEq ι)} {M : ℝ} (hB : ordinary.Dom B 1)
    (hb : Ev (QBound n Q x (jet u (pd 0 u) x) M))
    (he : Ev (Extra n Q x (jet u (pd 0 u) x) M B)) :
    ordinary.Sym ↑(n-2 : ℕ) (Q.acc u) x 1 B (mask k) := by
  classical
  let J : ℋ (X 4 → Option (Fin 4) → ι → ℝ) := jet u (pd 0 u)
  have hj : ordinary.Sym ↑(n-2 : ℕ) J x 1 B (mask k) := by
    simpa only [one_pow, mul_one] using! jet_acc (L := 1) hn hu .refl
  have hJ := (hj.mono hB).drift
  have hp : ordinary.Sym n Q.wp (x, u x) 1 1 :=
    .of_jetBound (hb.mono (fun h => h.wp)) (.const M)
  have hid : ordinary.Drift ↑(n-2 : ℕ) (fun z => z) x 1 1 (mask k) := .id
  refine Sym.add ?_ ?_
  · have h := (hp.lower (show ↑(n-2 : ℕ) ≤ (n : ℕ∞) by enat_omega)).comp
      (f := fun z => (z, u z))
      ((hid.prodMk (hJ.apply none)).fits (fun _ => Dom.const _))
    simpa only [one_pow, mul_one] using! principal_acc (L := 1) hn hu h
  · change ordinary.Sym _ (fun z => Q.low (z, J z)) _ _ _ _
    rcases Ev.or_iff.mp he with big | small
    · have hl : ordinary.Sym n Q.low (x, J x) 1 1 :=
        .of_jetBound (hb.mono (fun h => h.low)) (.const M)
      refine ((hl.lower (by enat_omega)).comp (f := fun z => (z, J z))
        ((hid.prodMk hJ).fits (fun _ => Dom.const _))).mono (.of_le ?_)
      evt [big]
      rw [norm_one]
      exact big.trans (le_abs_self _)
    have zero : ordinary.Sym n (fun z => Q.low (z, 0)) x 1 B :=
      .of_jetBound (small.mono (fun h => h.2)) .refl
    have diff : ordinary.Sym ↑(n-2 : ℕ) (fun z => (z, J z) - (z, 0)) x 1 B (mask k) :=
      (Sym.zero.prodMk hj).congr (Ev.all (Eventually.of_forall fun _ => by simp))
    have hd : ordinary.Sym ↑(n-2 : ℕ) (fun z => Q.low (z, J z) - Q.low (z, 0)) x 1 B (mask k) := by
      refine diff.comp_sub_one (hid.prodMk hJ) (hid.prodMk (.const 0)) ?_
      intro y hy
      have hh : Ev (JetBound n Q.low y M) := by
        evt [small, hy]
        rcases hy with ⟨a, b, ha, hb, hab, e⟩
        rw [← e, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul]
        exact (small.1 _ ⟨a, b, ha, hb, hab, rfl⟩).low
      exact (Sym.of_jetBound (P := ordinary) hh (.const M)).drift.lower (by enat_omega)
    simpa only [sub_add_cancel] using hd.add ((zero.lower (by enat_omega)).mask le_top)

end Step

private theorem spill {P : ℝ → Prop} (h : ∀ C : ℋ ℝ, Tendsto @C curU atTop → Ev (P C)) :
    ∃ C, 1 ≤ C ∧ P C := by
  let C : ℋ ℝ := Cur.n
  have hC : Tendsto @C curU atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop.2 (fun _ => Ev.le_n _))
  apply Ev.const_iff.mp
  evt [h C hC, hC.eventually (eventually_ge_atTop 1)] with h h₁
  exact ⟨_, h₁, h⟩

/-! ### From recovery to quantitative pointwise estimates on slabs

Using the ordinary gauge kept constants implicit. We now transfer to
actual constants, uniform in slab width.
-/

variable (ι E) in
private theorem pointL [FiniteDimensional ℝ E] (n : ℕ) (M : ℝ) :
    ∃ C, 1 ≤ C ∧ ∀ {a b} {x : X 4} {A : LinearEq ι} {f u : X 4 → ι → E} {B},
      a < b → x ∈ slab (Icc a b) → LSol (n+3) (Icc a b) A f u → CAt n u x →
      ynorm (n+3) (ydata u (x 0)) ≤ B →
      JetBound n A x M → JetBound n f x B →
      JetBound n u x (C*B) := by
  apply spill
  intro C hC
  simp only [Ev.imp_iff, Ev.forall_iff]
  intro a b x A f u B hab hx h hc hy ha hf
  have sym : ordinary.Sym n u x 1 B := by
    refine recover (rhs := fun z => (A z).acc u z + f z) (a := a) (b := b) hc ?_ ?_ ?_
    · evt [hy, hx, h]
      exact ⟨h.path.has _ hx, hy⟩
    · evt [hab, hx, h]
      exact ⟨hab, hx, fun z hz => h.eqn z hz⟩
    · intro k hn hu
      have v := linear_acc (L := 1) hn hu
        (((Sym.of_jetBound ha (.const M)).lower (by enat_omega)).mask le_top) .refl
      simp only [one_pow, mul_one] at v
      exact v.add (((Sym.of_jetBound hf .refl).lower (by enat_omega)).mask le_top)
  evt [sym.jetBound hC, hf] with h hf
  rwa [abs_of_nonneg hf.nonneg] at h

variable (ι) in
private theorem pointQ (n : ℕ) (M : ℝ) :
    ∃ C, 1 ≤ C ∧ ∀ {a b} {x : X 4} {Q : QEq ι} {u : X 4 → ι → ℝ} {B},
      a < b → x ∈ slab (Icc a b) → QSol (n+3) (Icc a b) Q 0 u → CAt n u x →
      ynorm (n+3) (ydata u (x 0)) ≤ B → B ≤ max M 1 →
      QBound n Q x (jet u (pd 0 u) x) M → Extra n Q x (jet u (pd 0 u) x) M B →
      JetBound n u x (C*B) := by
  apply spill
  intro C hC
  simp only [Ev.imp_iff, Ev.forall_iff]
  intro a b x Q u B hab hx h hc hy hb hq he
  have h₀ : Ev (0 ≤ B) := hy.mono fun h => (ynorm_nonneg ..).trans h
  have hB : ordinary.Dom B 1 := by
    apply Dom.of_const (C := max M 1)
    evt [hb, h₀]
    rwa [Real.norm_of_nonneg h₀, abs_one, mul_one]
  have sym : ordinary.Sym n u x 1 B := by
    refine recover (rhs := Q.acc u) (a := a) (b := b) hc ?_ ?_
      (fun k hn hu => quasilinear_sym hn hu hB hq he)
    · evt [hy, hx, h]
      exact ⟨h.path.has _ hx, hy⟩
    · evt [hab, hx, h]
      exact ⟨hab, hx, fun z hz => by rw [h.eqn z hz, Pi.zero_apply, add_zero]⟩
  evt [sym.jetBound hC, h₀] with h h₀
  rwa [abs_of_nonneg h₀] at h

theorem qBound_lower {Q : QEq ι} {x J M} (h : QBound k Q x J M) (hn : n ≤ k) :
    QBound n Q x J M :=
  ⟨h.wp.lower hn, h.low.lower hn, h.good, h.elliptic⟩

variable (ι) in
theorem quasilinear (hn : 6 ≤ n) (M : ℝ) :
    ∃ C > 0, ∀ {a b}, a < b →
      ∀ {Q : QEq ι} {u : X 4 → ι → ℝ}, QSol n (Icc a b) Q 0 u →
      (∀ t ∈ Icc a b, ∀ x, QBound (n-1) Q (X.cons t x) ((ydata u t).jet x) M) →
      ∀ B, B ≤ max M 1 →
      (∀ t ∈ Icc a b, ynorm n (ydata u t) ≤ B) →
      (∀ t ∈ Icc a b, ∀ x, Extra (n-3) Q (X.cons t x) ((ydata u t).jet x) M B) →
    ∃ v, QSol n (Icc a b) Q 0 v ∧ EqOn (ydata v) (ydata u) (Icc a b) ∧
      ∀ x ∈ slab (Icc a b), JetBound (n-3) v x (C * B) := by
  obtain ⟨C, hc, hC⟩ := pointQ ι (n-3) M
  rw [show n-3+3 = n by omega] at hC
  refine ⟨C, zero_lt_one.trans_le hc, ?_⟩
  intro a b hab Q u hu hq B hb hy he
  obtain ⟨v, hv, heq, hcv⟩ := upgradeQ hab hn hu hq
  refine ⟨v, hv, heq, slab_cons ?_⟩
  intro t ht x
  have ej := jet_ydata ((hv.smooth (X.cons t x) ht).diff (by decide))
  rw [heq ht] at ej
  refine hC hab ht hv (hcv _ ht) ?_ hb ?_ ?_
  · exact (heq ht).symm ▸ hy _ ht
  · rw [← ej]
    exact qBound_lower (hq t ht x) (by omega)
  · rw [← ej]
    exact he t ht x

variable [FiniteDimensional ℝ E]

/-! ## Synthesis finish

Both real/complex synthesis: first synthesize an LSol with prescribed
state; this bounds its slice data via norm comparison (factor K). -/

variable (ι E) in
theorem finish {a b : ℝ} (hab : a < b) (hn : 6 ≤ n) (M K : ℝ) :
    ∃ C > 0, ∀ {A : LinearEq ι} {f : X 4 → ι → E} {B},
      (∀ x ∈ slab (Icc a b), JetBound (n-1) A x M) →
      (∀ x ∈ slab (Icc a b), JetBound (n-1) f x B) →
      (∀ t ∈ Icc a b, Torus.Per (slice f t)) →
      ∀ P : ℝ → YData (ι → E) → Prop,
      (ContinuousOn A (slab (Icc a b)) → HPath (n-1) (Icc a b) (slice f) →
        ∃ u, LSol n (Icc a b) A f u ∧ ∀ t ∈ Icc a b, P t (ydata u t)) →
      (∀ t ∈ Icc a b, ∀ d, YHas n d → P t d → ynorm n d ≤ K * B) →
    ∃ u, LSol n (Icc a b) A f u ∧ (∀ t ∈ Icc a b, P t (ydata u t)) ∧
      ∀ x ∈ slab (Icc a b), JetBound (n-3) u x (C * B) := by
  obtain ⟨C, hc, hC⟩ := pointL E ι (n-3) M
  rw [show n-3+3 = n by omega] at hC
  refine ⟨C * max 1 K, by positivity, ?_⟩
  intro A f B ha hf hp P hs hK
  have ca : COn ↑(n-1 : ℕ) A (slab (Icc a b)) := fun x hx => (ha x hx).smooth
  have cf : COn ↑(n-1 : ℕ) f (slab (Icc a b)) := fun x hx => (hf x hx).smooth
  obtain ⟨u, hu, pu⟩ := hs ca.continuousOn (hPath_slice cf hp)
  obtain ⟨v, hv, he, cv⟩ := upgradeL hab hn hu ca cf
  have pv t (ht : t ∈ Icc a b) : P t (ydata v t) := by rw [he ht]; exact pu t ht
  refine ⟨v, hv, pv, fun x hx => ?_⟩
  have h₀ := (hf x hx).nonneg
  rw [mul_assoc]
  exact hC hab hx hv (cv x hx)
    ((hK _ hx _ (hv.path.has _ hx) (pv _ hx)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) h₀))
    ((ha x hx).lower (by omega))
    (((hf x hx).lower (by omega)).mono (le_mul_of_one_le_left h₀ (le_max_left ..)))

/-! ## Uniform linear zero-data result

Using high regularity of coefficients to bound the low level,
we need only the coarse energy estimate (through the desired level +3).
The final bound thus costs only that much regularity of the source,
even for solutions taken at a higher existence level.
-/

structure SmoothCoeff (k : ℕ) (M : ℝ) (I : Set ℝ) (A : LinearEq ι) : Prop where
  jet : ∀ x ∈ slab I, JetBound k A x M
  per : ∀ t ∈ I, Torus.Per (slice A t)
  good : ∀ x ∈ slab I, (A x).p.Good
  quad : ∀ x ∈ slab I, ∀ ξ, ‖ξ‖ ^ 2 ≤ M * (A x).p.quad ξ

variable (ι) in
private theorem bounds (hk : 5 ≤ k) (M : ℝ) :
    ∃ L N : ℝ, ∀ {a b} {A : LinearEq ι},
      SmoothCoeff k M (Icc a b) A → A.Bounds .raw (Icc a b) k L N := by
  obtain ⟨C, _, hC⟩ := LinearEq.low_of_COn ι
  obtain ⟨D, hd, hD⟩ := bd_of_jetBound (Coeff ι) k
  refine ⟨C * max 1 M, D * max 1 M, ?_⟩
  intro a b A h
  have ha x hx := (h.jet x hx).mono (le_max_right 1 M)
  refine ⟨ordConnected_Icc, isCompact_Icc, ?_, by positivity, fun _ => by linarith only, ?_⟩
  · exact hC (le_max_left ..) (fun x hx => ((ha x hx).lower hk).smooth) h.per h.good
      (fun x hx ξ => (h.quad x hx ξ).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) ((h.good x hx).quad_nonneg _)))
      (fun x hx w hw => ((ha x hx).pds w (m := 0) (by omega)).norm_le)
  · exact fun _ t ht => (hD (h.per _ ht) (fun x => (ha (X.cons t x) ht).slice)).lower
      (sub_le_self _ zero_le_one)

theorem solve (hk : 6 ≤ k) {a b t₀ M : ℝ} {A : LinearEq ι} {f : X 4 → ι → E}
    (hab : a < b) (ht : t₀ ∈ Icc a b) (h : SmoothCoeff k M (Icc a b) A)
    (hf : COn k f (slab (Icc a b))) (hp : ∀ t ∈ Icc a b, Torus.Per (slice f t)) :
    ∃ u, LSol k (Icc a b) A f u ∧ ydata u t₀ = 0 ∧
      COn (↑(k-3 : ℕ)) u (slab (Icc a b)) := by
  obtain ⟨_, _, hb⟩ := bounds ι (k := k) (by omega) M
  have cf : COn (↑(k-1 : ℕ)) f (slab (Icc a b)) := hf.lower (by enat_omega)
  obtain ⟨u, hu, hd⟩ := (hb h).valid.cauchy hab ht (by omega) yHas_zero (hPath_slice cf hp)
  obtain ⟨v, hv, he, cv⟩ := upgradeL hab hk hu
    (fun x hx => ((h.jet x hx).lower (by omega)).smooth) cf
  exact ⟨v, hv, (he ht).trans hd, cv⟩

variable (ι E) in
theorem zero_bound (hk : 5 ≤ k) (M : ℝ) :
    ∃ C > 0, ∀ n ∈ Iic (k-3), ∀ {a b t₀}, a < b → t₀ ∈ Icc a b →
      ∀ {A : LinearEq ι}, SmoothCoeff k M (Icc a b) A →
      ∀ {f u : X 4 → ι → E}, LSol k (Icc a b) A f u →
      ydata u t₀ = 0 → COn (↑(k-3 : ℕ)) u (slab (Icc a b)) →
      (∀ t ∈ Icc a b, Torus.Per (slice f t)) →
      ∀ {F}, (∀ x ∈ slab (Icc a b), JetBound (n+3) f x F) →
      ∀ x ∈ slab (Icc a b), JetBound n u x (C * Real.exp (C * (b-a)) * F) := by
  obtain ⟨L, N, hb⟩ := bounds ι hk M
  apply Eventually.exists (f := atTop)
  refine eventually_and.mpr ⟨eventually_gt_atTop _, (eventually_all_finite (finite_Iic _)).mpr ?_⟩
  intro n hn
  change n ≤ k-3 at hn
  have hl : n+3 ≤ k := by omega
  obtain ⟨D, hd, hD⟩ := bd_of_jetBound (ι → E) (n+3-1)
  obtain ⟨C, hc, hC⟩ := linear_energy_coarse E ι (n+3) (by omega) L N
  obtain ⟨K, _, hK⟩ := pointL E ι n M
  let R := max 1 (C*D)
  have hR : 1 ≤ R := le_max_left ..
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (K * R)] with Z hZ hZ'
  intro a b t₀ hab ht A ha f u hu h₀ cu hp F hf x hx
  have hf' y hy := (hf y hy).lower (Nat.sub_le _ 1)
  have hu' : LSol (n+3) (Icc a b) A f u := ⟨hu.smooth, hu.eqn, hu.path.lower hl⟩
  have hy := hC hab ht ((hb ha).lower (Nat.cast_le.mpr hl) (fun _ => by linarith only)) hu'
    (hPath_slice (fun y hy => (hf' y hy).smooth) hp)
    (fun t ht => (hD (hp _ ht) (fun y => (hf' (X.cons t y) ht).slice)).le)
    (x 0) hx
  rw [h₀, ynorm_zero, zero_add] at hy
  have hF := (hf x hx).nonneg
  -- Apply pointwise recovery with B absorbing the source and energy.
  have hcost : 1 ≤ R * Real.exp (C * (b-a)) :=
    one_le_mul_of_one_le_of_one_le hR (Real.one_le_exp (by positivity))
  have src := ((hf x hx).mono (le_mul_of_one_le_left hF hcost)).lower
    (show n ≤ n+3 by omega)
  refine (hK hab hx hu' ((cu x hx).lower (Nat.cast_le.mpr hn)) ?_
    ((ha.jet x hx).lower (by omega)) src).mono ?_
  · refine hy.trans ?_
    rw [← mul_assoc, mul_right_comm C _ D]
    gcongr
    exact le_max_right ..
  · rw [← mul_assoc, ← mul_assoc]
    gcongr
    exact hc.le.trans hZ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HighData
