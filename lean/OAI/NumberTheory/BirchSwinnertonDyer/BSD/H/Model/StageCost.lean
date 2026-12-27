module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Rates

/-! Cost on workspace jobs; Chinese remainder additivity. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open Ink NumberField P2 Count Filter MeasureTheory Topology

variable {σ : Scale} {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {c : Coords σ}

namespace Job

def spot (U : Job p K c) (n : ℕ) (r : ℝ) := len ⊤ (U n r)

def due (U : Job p K c) (n : ℕ) := (∫ r, U.spot n r ∂ringMeasure p) / normalizer σ n

def cost (U : Job p K c) := limUnder σ.f U.due

variable {U : Job p K c} {x t : ℝ} {f : Trace p (digits K c p x)}

lemma Presents.spot_eq (h : U.Presents f) :
    ∀ᶠ n in σ.f, U.spot n =ᵐ[ringMeasure p] (fun r => len ⊤ (f.ker n r)) := by
  filter_upwards [h] with n hn
  filter_upwards [belt_ae p] with r hr
  rw [spot, ← hn r hr,len_top_comap_surj (print_surj K c p x n)]

lemma Presents.tendsto (h : U.Presents f) : Tendsto U.due σ.f (𝓝 f.cost) := by
  refine f.cost_limit.congr' ?_
  filter_upwards [h.spot_eq] with n hn
  exact congrArg (· / _) (integral_congr_ae hn.symm)

lemma Presents.cost_eq (h : U.Presents f) : U.cost = f.cost := h.tendsto.limUnder_eq

lemma Finishes.tendsto (h : U.Finishes t) : Tendsto U.due σ.f (𝓝 U.cost) := by
  obtain ⟨_,_,_,hf⟩ := h
  exact hf.cost_eq.symm ▸ hf.tendsto

lemma Finishes.integrable (h : U.Finishes t) :
    ∀ᶠ n in σ.f, Integrable (U.spot n) (ringMeasure p) := by
  obtain ⟨_,f,_,hf⟩ := h
  filter_upwards [hf.spot_eq] with n hn using ((f.val n).integrable _).congr hn.symm

lemma Finishes.thin (h : U.Finishes t) :
    ∀ᶠ n in σ.f, ∀ r ∈ belt p, Thin (U n r) := by
  obtain ⟨_,f,_,hf⟩ := h
  filter_upwards [hf] with n hn r hr
  rw [← hn r hr]
  exact ((f.val n).thin _ _ |>.comap _)

variable {ι : Type} [Fintype ι]

private lemma len_multi {M : Type*} [AddCommGroup M] [Module (Ink p) M]
    (V : ι → Submodule (Ink p) M) (hv : ∀ i, Thin (V i))
    (h : ∀ s : Finset ι, ∀ i ∉ s, V i ⊔ (⨅ j ∈ s, V j) = ⊤) :
    len ⊤ (⨅ i, V i) = ∑ i, len ⊤ (V i) := by
  classical
  suffices ∀ s : Finset ι, len ⊤ (⨅ i ∈ s, V i) = ∑ i ∈ s, len ⊤ (V i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← ih,Finset.iInf_insert,
      ← len_sup_inf (hv i) (Thin.iInf_finset fun j _ => hv j),h s i hi,len_top,zero_add]

lemma cost_multi (U : ι → Job p K c) (hu : ∀ i, (U i).Finishes t)
    (h : ∀ n, ∀ r ∈ belt p, ∀ s : Finset ι, ∀ i ∉ s,
      U i n r ⊔ (⨅ j ∈ s, U j n r) = ⊤) :
    cost (⨅ i, U i) = ∑ i, cost (U i) := by
  refine tendsto_nhds_unique (Finishes.iInf hu).tendsto
    ((tendsto_finsetSum _ (fun i _ => (hu i).tendsto)).congr' ?_)
  filter_upwards [eventually_all.mpr fun i => (hu i).thin,
    eventually_all.mpr fun i => (hu i).integrable] with n hv hi
  dsimp only [due]
  rw [← Finset.sum_div, ← integral_finsetSum _ (fun i _ => hi i)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [belt_ae p] with r hr
  simp only [spot,iInf_apply]
  exact (len_multi _ (fun i => hv i _ hr) (h n r hr)).symm

end Job

namespace Wash

/-- Joint cost under comaximality, even tested at a larger duration. -/
lemma cost_multi {ι : Type} [Fintype ι] (W : ι → Wash p K) (B : ι → FreqBox)
    (c : Coords σ) {t D : ℝ} (ht : 0 ≤ t) (hd : t ≤ D)
    (h : ∀ n, ∀ r ∈ belt p, Pairwise (fun i j =>
      cellIdeal p σ (W i).gen D (B i) n r ⊔ cellIdeal p σ (W j).gen D (B j) n r = ⊤)) :
    Job.cost (⨅ i, (W i).job (B i) c t) = ∑ i, Job.cost ((W i).job (B i) c t) := by
  refine Job.cost_multi _ (fun i => ((W i).steep _ _).finishes ht) ?_
  intro n r hr s i hi
  let V j := cellIdeal p σ (W j).gen t (B j) n r
  have mono j := cell_duration p σ (W j).gen hd (B j) n (belt_pos p hr).le
  have hv : V i ⊔ (⨅ j ∈ s, V j) = ⊤ :=
    Ideal.sup_iInf_eq_top fun j hj => top_unique
      ((h n r hr (ne_of_mem_of_not_mem hj hi).symm).ge.trans (sup_le_sup (mono _) (mono _)))
  apply top_unique
  intro x _
  have he (k) : x k ∈ V i ⊔ (⨅ j ∈ s, V j) := hv.symm ▸ Submodule.mem_top
  choose y hy z hz hx using fun k => Submodule.mem_sup.mp (he k)
  refine Submodule.mem_sup.mpr ⟨y,(mem_job ..).mpr hy,z,?_,funext hx⟩
  simp only [Submodule.mem_iInf,mem_job]
  simp only [Submodule.mem_iInf] at hz
  exact fun j hj k => hz k j hj

end Wash

/-- Affine pieces after unfolding the belt: the linear depth and
a width fee (eventually the scalar saving). -/
lemma integral_affine (B : FreqBox) (N t w : ℝ) (g : ℝ → ℝ)
    (on_ : ∀ r ∈ belt p, ∀ j, r ∈ slice p B j → g r = N * (r*t - w/stretch p j))
    (off : ∀ r ∈ belt p, (∀ j, r ∉ slice p B j) → g r = 0) :
    ∫ r, g r ∂ringMeasure p =
      N * (t * B.len - w * (B.a⁻¹ - B.b⁻¹)) := by
  have : IsFiniteMeasure (Lam.restrict (Set.Ioc B.a B.b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Lam_finite_Ioc B.a_pos _⟩
  have hw : IntegrableOn (fun _ => w) (Set.Ioc B.a B.b) Lam := integrable_const _
  have ht : IntegrableOn (fun r => t*r) (Set.Ioc B.a B.b) Lam :=
    (integrable_Lam B.a_pos _).const_mul _
  have hu (r) (hr : r ∈ belt p) (j) (hj : r ∈ slice p B j) :
      g r = N * (t*(stretch p j*r)-w) / stretch p j := by
    rw [on_ r hr j hj]
    have := stretch_pos p j
    field_simp
  have hi : IntegrableOn (fun r => N * (t*r-w)) (Set.Ioc B.a B.b) Lam :=
    (ht.sub hw).const_mul _
  rw [(band_integral p B hi hu off).2,integral_const_mul,integral_sub ht hw,
    integral_const_mul,setIntegral_const,integral_Lam B.a_pos B.a_lt_b.le]
  rw [B.len_eq,mass_Lam B.a_pos B.a_lt_b.le,smul_eq_mul]
  ring

omit [NumberField K] in
lemma Job.cost_affine (U : Job p K c) (B : FreqBox) (t : ℝ) {fee : ℕ → ℝ} {w}
    (hw : Tendsto (fun n => fee n / σ.k n) σ.f (𝓝 w))
    (on_ : ∀ᶠ n in σ.f, ∀ r ∈ belt p, ∀ j, r ∈ slice p B j →
      U.spot n r = c.card n * (rounds σ B.h n * (σ.k n*r*t - fee n / stretch p j)))
    (off : ∀ᶠ n in σ.f, ∀ r ∈ belt p, (∀ j, r ∉ slice p B j) → U.spot n r = 0) :
    U.cost = t * (c.volume * B.μ) - c.volume * B.ν * w := by
  have hx : t * (c.volume * B.μ) - c.volume * B.ν * w =
      c.volume * B.h * (t*B.len - w * (B.a⁻¹-B.b⁻¹)) := by rw [FreqBox.μ,B.ν_eq]; ring
  rw [hx]
  refine Tendsto.limUnder_eq ?_
  refine ((c.tendsto.mul (rounds_tendsto σ B.pos.le)).mul
    (tendsto_const_nhds.sub (hw.mul_const _))).congr' ?_
  filter_upwards [on_,off] with n hn hoff
  have hi := integral_affine B (c.card n * rounds σ B.h n) (σ.k n*t) (fee n) (U.spot n)
    (fun r hr j hj => by rw [hn r hr j hj]; ring) hoff
  dsimp [Job.due]
  rw [hi,normalizer]
  have := Radix.k_pos σ n
  field_simp

lemma other_prime_unit {q : Nat.Primes} (hq : q ≠ p) : IsUnit (q : Ink p) := by
  have h := (Nat.coprime_primes q.prop p.prop).mpr (fun h => hq (Subtype.ext h))
  have hz : (p : Tilt p (CPlus p)) = 0 := CharP.cast_eq_zero _ _
  rw [Font.unit_iff,map_natCast]
  have hc := h.isCoprime.map (Int.castRingHom (Tilt p (CPlus p)))
  rw [map_natCast,map_natCast,hz] at hc
  exact hc.isUnit_of_dvd (dvd_zero _)

omit [NumberField K] in
lemma Job.pull_other (U : Job p K c) {q : Nat.Primes} (hq : q ≠ p) (e : ℕ → ℕ) :
    Job.pull (scal K c (fun n => (q:ℕ)^e n)) U = U := by
  funext n r
  ext x
  rw [scal_mem, ← Nat.cast_smul_eq_nsmul (Ink p),Nat.cast_pow]
  obtain ⟨a,ha⟩ := isUnit_iff_dvd_one.mp ((other_prime_unit hq).pow (e n))
  refine ⟨fun h => ?_, fun h => (U n r).smul_mem _ h⟩
  simpa only [← mul_smul,mul_comm a,← ha,one_smul] using (U n r).smul_mem a h

/-- Elementary halving estimate used for active evaluation costs. Splitting
the duration does not decrease total loss; on short intervals the loss is
bounded via the marginal precision. -/
lemma precision_loss {τ D : ℝ} (hτ : 0 < τ) (hD : 0 ≤ D) (C B : ℝ) (f : ℝ → ℝ)
    (hs : ∀ t, 0 ≤ t → t+t ≤ D → f (t+t) ≤ f t + f t)
    (hu : ∀ t, 0 ≤ t → t ≤ D → ∀ x y : ℝ, τ+C*t < x → τ ≤ x → 0 ≤ y → y < τ →
      f t ≤ t * (B*(x-y))) : f D ≤ 0 := by
  have bound (t : ℝ) (ht : 0 ≤ t) (hd : t ≤ D) : f t ≤ B*C⁺*t^2 := by
    have hz : Continuous (fun e : ℝ => t * (B*((τ+C⁺*t+e)-(τ-e)))) := by fun_prop
    have he : t * (B*((τ+C⁺*t+0)-(τ-0))) = B*C⁺*t^2 := by ring
    rw [← he]
    refine ge_of_tendsto ((hz.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hτ)] with e he hk
    change 0 < e at he
    change e ≤ τ at hk
    have ha := mul_le_mul_of_nonneg_right (le_posPart C) ht
    have hb := mul_nonneg (posPart_nonneg C) ht
    exact hu t ht hd _ _ (by linarith) (by linarith) (by linarith) (by linarith)
  have refine_bound (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hd : t ≤ D) :
      f t ≤ B*C⁺*t^2 / 2^n := by
    induction n generalizing t with
    | zero => simpa using bound t ht hd
    | succ n ih =>
      have h := hs (t/2) (by positivity) (by simpa using hd)
      rw [add_halves] at h
      have h' := ih (t/2) (by positivity) (by linarith)
      refine h.trans ((add_le_add h' h').trans ?_)
      exact le_of_eq (by rw [pow_succ]; ring)
  exact ge_of_tendsto' (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    fun n => refine_bound n D hD le_rfl

/-- Lines through the scalar `p^(e n)`. -/
def pScale (p : Nat.Primes) (K : Type) [Field K] (c : Coords σ) (e : ℕ → ℕ) : Lines K c K c :=
  scal K c (fun n => (p:ℕ)^e n)

namespace Wash
open Job
variable (τ : K →+* CPlus p) (B : FreqBox) (c : Coords σ)

private lemma on_job (t : ℝ) (n : ℕ) {r : ℝ} {j : ℤ} (hj : r ∈ slice p B j) :
    (basic τ).job B c t n r =
      Submodule.pi Set.univ (fun _ =>
        tintSub j τ (rounds σ B.h n) (σ.k n*r*t)) := by
  unfold job
  rw [cell_on _ _ _ _ _ hj]
  simp only [slab,basic,tintSub,Ink.pair, Ideal.span_insert]

lemma off_job (t : ℝ) (n : ℕ) {r : ℝ} (hr : ∀ j, r ∉ slice p B j) :
    (basic τ).job B c t n r = ⊤ := by
  apply top_unique
  intro x _
  rw [mem_job, cell_off _ _ _ _ _ hr]
  exact fun _ => Submodule.mem_top

/-- Single branch cost, all durations. -/
lemma cost_basic {t : ℝ} (ht : 0 ≤ t) :
    ((basic τ).job B c t).cost = t * (c.volume * B.μ) := by
  have hw : Tendsto (fun n => (0:ℝ) / σ.k n) σ.f (𝓝 0) := by
    simp only [zero_div]; exact tendsto_const_nhds
  rw [Job.cost_affine _ B t (fee := fun _ => 0) hw]
  · ring
  · filter_upwards with n r hr j hj
    rw [spot,on_job _ _ _ _ _ hj,len_top_pi (fun _ => thin_tintSub _ _ _ _)]
    have h0 : 0 ≤ σ.k n * r * t := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (belt_pos p hr).le) ht
    simp [len_tintSub,posPart_of_nonneg h0,Index.card]
  · filter_upwards with n r _ hr
    rw [spot,off_job _ _ _ _ _ hr,len_top]

private lemma on_pull (t : ℝ) (n : ℕ) (e : ℕ → ℕ) {r : ℝ} {j : ℤ} (hj : r ∈ slice p B j) :
    pull (pScale p K c e) ((basic τ).job B c t) n r =
      Submodule.pi Set.univ (fun _ =>
        (tintSub j τ (rounds σ B.h n) (σ.k n*r*t)).comap
          (LinearMap.mulLeft (Ink p) ((p : Twist (Ink p) K)^e n))) := by
  ext
  rw [pScale,scal_mem,on_job _ _ _ _ _ hj]
  simp only [Submodule.mem_pi, Submodule.mem_comap, LinearMap.mulLeft_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul,Nat.cast_pow]

lemma cost_saving {e : ℕ → ℕ} {w}
    (hw : Tendsto (fun n => e n * Real.log p / σ.k n) σ.f (𝓝 w)) :
    ∀ᶠ t in atTop, (pull (pScale p K c e) ((basic τ).job B c t)).cost =
      t * (c.volume * B.μ) - c.volume * B.ν * w := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    eventually_gt_atTop ((B.h * Real.log p + w)/B.a)] with t ht hb
  rw [div_lt_iff₀ B.a_pos] at hb
  refine cost_affine _ B t (fee := fun n => e n * Real.log p) hw ?_ ?_
  · have hh := ((rounds_tendsto σ B.pos.le).mul_const (Real.log p)).add hw
    filter_upwards [hh.eventually (ge_mem_nhds hb)] with n hn r _ j hj
    have hk := Radix.k_pos σ n
    have hu := hn.trans
      (mul_le_mul_of_nonneg_left ((mem_slice p B).mp hj).1.le ht)
    rw [div_mul_eq_mul_div, ← add_div, ← add_mul, div_le_iff₀ hk] at hu
    have hz : (rounds σ B.h n + (e n : ℝ)) * (Real.log p / (p:ℝ)^j) ≤ σ.k n*r*t := by
      rw [← mul_div_assoc, div_le_iff₀ (pz_pos p j)]
      exact hu.trans (le_of_eq (by unfold stretch; ring))
    rw [spot,on_pull _ _ _ _ _ _ hj,len_top_pi
      (fun _ => (thin_tintSub _ _ _ _).comap _)]
    simp only [len_comap_pow_tintSub _ _ _ _ hz,Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul,Index.card,stretch]
    ring
  · filter_upwards with n r _ hr
    rw [spot,pull,off_job _ _ _ _ _ hr,Submodule.comap_top,len_top]

end Wash
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
