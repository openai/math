module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VectorCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Taylor
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Order

/-!
# Cauchy preliminaries and operator norm
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter TopologicalSpace
open scoped ENNReal Topology


namespace BSD.P3.ArcCat

open Vol

variable {S : Probe} [S.Saturated] {X Y Z : Ban ℂ S}

open Vol.Ban

def Short (f : X ⟶ Y) (r : ℝ) :=
  ∀ x : X.E, x.Bd 1 → (f.act x).Bd r

lemma short_exp {f : X ⟶ Y} {t : ℝ} :
    Short f (Real.exp t) ↔ ocost f t = 0 := ocost_zero_iff_act.symm

namespace Short

variable {f g : X ⟶ Y} {r s : ℝ}

section
omit [S.Saturated]

lemma nonneg (h : Short f r) : 0 ≤ r := (h 0 (by simp)).nonneg

lemma mono (h : Short f r) (hrs : r ≤ s) : Short f s :=
  fun x hx => (h x hx).mono hrs

lemma of_lt (h : ∀ s > r, Short f s) : Short f r :=
  fun x hx => E.Bd.of_lt fun s hs => h s hs x hx

lemma zero : Short (0 : X ⟶ Y) 0 := by simp [Short]

lemma add (h : Short f r) (k : Short g s) : Short (f + g) (r + s) := by
  intro x hx
  simpa using (h x hx).add (k x hx)

lemma neg (h : Short f r) : Short (-f) r := by
  intro x hx; simpa using h x hx

lemma smul (h : Short f r) (a : ℂ) : Short (a • f) (‖a‖ * r) := by
  intro x hx; simpa using (h x hx).smul a

end

lemma precomp (h : Short f r) {g : Z ⟶ X} (hg : ocost g 0 = 0) : Short (g ≫ f) r := by
  intro x hx
  simpa using h _ (hx.contract hg)

lemma eq_zero (h : Short f 0) : f = 0 :=
  ocost_sep _ fun t => short_exp.mp (h.mono (Real.exp_pos t).le)

lemma of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → (X ⟶ Y)}
    (hu : Tendsto u l (𝓝 f)) (h : ∀ᶠ i in l, Short (u i) r) : Short f r := by
  have hr := h.exists.choose_spec.nonneg
  apply of_lt
  intro s hs
  obtain ⟨t,ht,hst⟩ := exists_between hs
  rw [← Real.exp_log (by grind : 0 < s), short_exp, ← nonpos_iff_eq_zero]
  exact ocost_le_of_tendsto hu (Real.log_lt_log (by grind) hst)
    (h.mono fun i hi => by
      rw [nonpos_iff_eq_zero, ← short_exp, Real.exp_log (by grind)]
      exact hi.mono ht.le)

end Short

def operators (X Y : Ban ℂ S) : Submodule ℂ (X ⟶ Y) where
  carrier := { f | ∃ r, Short f r }
  zero_mem' := ⟨_,Short.zero⟩
  add_mem' := by rintro _ _ ⟨_,hf⟩ ⟨_,hg⟩; exact ⟨_,hf.add hg⟩
  smul_mem' := by rintro c _ ⟨_,hf⟩; exact ⟨_,hf.smul c⟩

def Operator (X Y : Ban ℂ S) : Type _ := operators X Y

namespace Operator

section
omit [S.Saturated]

instance : AddCommGroup (Operator X Y) := inferInstanceAs (AddCommGroup (operators X Y))
instance : Module ℂ (Operator X Y) := inferInstanceAs (Module ℂ (operators X Y))

def valLin : Operator X Y →ₗ[ℂ] (X ⟶ Y) := (operators X Y).subtype

def size (f : Operator X Y) := sInf {r | Short (valLin f) r}

lemma short_size (f : Operator X Y) : Short (valLin f) (size f) :=
  .of_lt fun _ hr => by
    obtain ⟨_,h,lt⟩ := exists_lt_of_csInf_lt f.2 hr
    exact Short.mono h lt.le

lemma size_le {f : Operator X Y} {r : ℝ} (h : Short (valLin f) r) : size f ≤ r :=
  csInf_le ⟨0,fun _ => Short.nonneg⟩ h

end

instance : NormedAddCommGroup (Operator X Y) :=
  AddGroupNorm.toNormedAddCommGroup {
    toFun := size
    map_zero' := le_antisymm (size_le Short.zero) (short_size _).nonneg
    add_le' f g := size_le (by rw [map_add]; exact (short_size f).add (short_size g))
    neg' f := by
      have h (g : Operator X Y) : size (-g) ≤ size g :=
        size_le (by rw [map_neg]; exact (short_size g).neg)
      exact le_antisymm (h f) (by simpa using h (-f))
    eq_zero_of_map_eq_zero' f hf :=
      Subtype.ext ((short_size f).mono hf.le).eq_zero
  }

instance : NormedSpace ℂ (Operator X Y) where
  norm_smul_le c f := size_le (by rw [map_smul]; exact (short_size f).smul c)

/-- Forget the bound; continuous for convergence in cost. -/
def un : Operator X Y →L[ℂ] (X ⟶ Y) where
  toLinearMap := valLin
  cont := continuous_of_continuousAt_zero valLin (by
    rw [ContinuousAt, map_zero, tendsto_zero_iff_ocost]
    intro t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.ball_mem_nhds 0 (Real.exp_pos t)] with f hf
    have h : ‖f‖ < Real.exp t := by simpa [Metric.mem_ball] using hf
    exact (short_exp.mp ((short_size f).mono h.le)).symm)

lemma un_injective : Function.Injective (un (X := X) (Y := Y)) := fun _ _ => Subtype.ext

lemma short_norm (f : Operator X Y) : Short (un f) ‖f‖ := short_size f

lemma norm_le_iff {f : Operator X Y} {r : ℝ} : ‖f‖ ≤ r ↔ Short (un f) r :=
  ⟨fun h => (short_norm f).mono h, size_le⟩

lemma norm_le_exp {f : Operator X Y} {t : ℝ} : ‖f‖ ≤ Real.exp t ↔ ocost (un f) t = 0 :=
  norm_le_iff.trans short_exp

instance : CompleteSpace (Operator X Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (un.uniformContinuous.comp_cauchySeq hu)
  have h (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, Short (v - un (u n)) r := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu r hr
    filter_upwards [eventually_ge_atTop N] with n hn
    refine .of_tendsto (hv.sub tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    simpa using norm_le_iff.mp (by simpa only [dist_eq_norm_sub] using
      (hN m hm n hn).le : ‖u m - u n‖ ≤ r)
  obtain ⟨n,hn⟩ := (h 1 one_pos).exists
  have hb := hn.add (short_norm (u n))
  rw [sub_add_cancel] at hb
  let w : Operator X Y := ⟨v,_,hb⟩
  refine ⟨w, Metric.tendsto_nhds.mpr fun r hr => ?_⟩
  filter_upwards [h (r/2) (by positivity)] with m hm
  refine lt_of_le_of_lt ?_ (half_lt_self hr)
  rw [dist_comm,dist_eq_norm_sub,norm_le_iff,map_sub]
  exact hm

def preLinear {g : Z ⟶ X} (hg : ocost g 0 = 0) :
    Operator X Y →ₗ[ℂ] Operator Z Y where
  toFun f := ⟨g ≫ un f, _, (short_norm f).precomp hg⟩
  map_add' f f' := by
    apply un_injective
    change g ≫ un (f + f') = (g ≫ un f) + (g ≫ un f')
    rw [map_add,Preadditive.comp_add]
  map_smul' c f := by
    apply un_injective
    change g ≫ un (c • f) = c • (g ≫ un f)
    rw [map_smul,Linear.comp_smul]

def pre {g : Z ⟶ X} (hg : ocost g 0 = 0) :
    Operator X Y →L[ℂ] Operator Z Y :=
  (preLinear hg).mkContinuous 1 fun f => by
    rw [one_mul,norm_le_iff]
    exact (short_norm f).precomp hg

@[simp] lemma un_pre {g : Z ⟶ X} (hg : ocost g 0 = 0) (f : Operator X Y) :
    un (pre hg f) = g ≫ un f := rfl

end Operator

end BSD.P3.ArcCat

/-!
## Ordinary analytic preliminaries

Taylor coefficients in a Banach space, especially their behavior
under analytic substitution.
-/

namespace BSD.P3.ArcCat

open Metric Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : ℂ → E} {z : ℂ}

def tay (F : ℂ → E) (z : ℂ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n F z

@[simp] lemma tay_zero (F : ℂ → E) (z : ℂ) : tay F z 0 = F z := by simp [tay]

variable [CompleteSpace E]

lemma tay_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (L : E →L[ℂ] E') (h : AnalyticAt ℂ F z) (n : ℕ) :
    tay (L ∘ F) z n = L (tay F z n) := by
  simp only [tay,map_smul,iteratedDeriv]
  rw [L.iteratedFDeriv_comp_left h.contDiffAt le_rfl]
  rfl


/-- Cauchy estimate on a nonnegative-radius disk. -/
lemma norm_tay_le {r C : ℝ} (hr : 0 ≤ r)
    (h : AnalyticOnNhd ℂ F (closedBall z r)) (b : ∀ w ∈ closedBall z r, ‖F w‖ ≤ C)
    (n : ℕ) : ‖(r : ℂ)^n • tay F z n‖ ≤ C := by
  have bz := b z (mem_closedBall_self hr)
  rcases hr.eq_or_lt with rfl | hr
  · cases n
    · simpa
    · simpa using (norm_nonneg _).trans bz
  rw [tay,norm_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,
    norm_inv,Complex.norm_natCast]
  have est := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (h.differentiableOn.diffContOnCl_ball (by rfl))
    (fun w hw => b w (sphere_subset_closedBall hw))
  have hn := n.factorial_pos
  field_simp at est ⊢
  linarith

lemma hasSum_tay {r : ℝ} (h : AnalyticOnNhd ℂ F (ball z r)) {w : ℂ} (hw : ‖w‖ < r) :
    HasSum (fun n => w^n • tay F z n) (F (z + w)) := by
  refine (Complex.hasSum_taylorSeries_on_ball h.differentiableOn
    (by simpa [mem_ball,dist_eq_norm])).congr_fun ?_
  intro n; simp only [tay,add_sub_cancel_left]
  exact smul_comm ..

private lemma vanish {g : ℂ → ℂ} (h : AnalyticAt ℂ F z) (hg : AnalyticAt ℂ g z) (h0 : g z = 0)
    (n : ℕ) : iteratedDeriv n (g^(n+1) • F) z = 0 := by
  have b : (↑(n+1 : ℕ)) ≤ analyticOrderAt (g^(n+1) • F) z := by
    rw [analyticOrderAt_smul (hg.pow _) h,analyticOrderAt_pow hg,nsmul_eq_mul]
    apply le_add_right
    exact le_mul_of_one_le_right' (Order.one_le_iff_ne_zero.mpr
      (hg.analyticOrderAt_ne_zero.mpr h0))
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    ((hg.pow _).smul h)).mp b n (by omega)

lemma tay_comp {g : ℂ → ℂ} (h : AnalyticAt ℂ F (g z)) (hg : AnalyticAt ℂ g z) (n : ℕ) :
    tay (F ∘ g) z n = ∑ k ∈ range (n+1), tcoef g z k n • tay F (g z) k := by
  let w x := g x - g z
  have hw : AnalyticAt ℂ w z := hg.sub analyticAt_const
  have wz : w z = 0 := sub_self _
  let u k x := w x ^ k • tay F (g z) k
  have hu (k : ℕ) : ContDiffAt ℂ n (u k) z :=
    ((hw.pow k).smul analyticAt_const).contDiffAt
  have hh : AnalyticAt ℂ (fun x => F (x + g z)) 0 :=
    AnalyticAt.comp (by simpa) (analyticAt_id.add analyticAt_const)
  obtain ⟨R,hR,E⟩ := hh.exists_eq_sum_add_pow_mul (n+1)
  have hr : AnalyticAt ℂ (R ∘ w) z := .comp (by rwa [wz]) hw
  have eq : F ∘ g = (fun x => ∑ k ∈ range (n+1), u k x) + w^(n+1) • (R ∘ w) := by
    ext x
    simpa [u,w,tay,iteratedDeriv_comp_add_const,div_eq_mul_inv,smul_smul] using E (w x)
  rw [eq,tay,iteratedDeriv_add (.sum fun k _ => hu k) (((hw.pow _).smul hr).contDiffAt),
    vanish hr hw wz,add_zero,iteratedDeriv_fun_sum (fun k _ => hu k),smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [tcoef,div_eq_inv_mul]
  rw [← smul_smul]
  exact congrArg _ (iteratedDeriv_smul_const ((hw.pow k).contDiffAt) _)

lemma eval_unit {a : ℕ → E} {M : ℝ} (h : ∀ n, ‖a n‖ ≤ M) (hz : ‖z‖ < 1) :
    Summable (fun n => z^n • a n) ∧ AnalyticAt ℂ (fun x => ∑' n, x^n • a n) z := by
  obtain ⟨r,hz',hr⟩ := exists_between hz
  have hs := (summable_geometric_of_lt_one ((norm_nonneg _).trans hz'.le) hr).mul_right M
  have b (n : ℕ) (x : ℂ) (hx : x ∈ ball 0 r) : ‖x^n • a n‖ ≤ r^n * M := by
    rw [norm_smul,norm_pow]
    rw [mem_ball_zero_iff] at hx
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx.le _) (h n)
      (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hx.le) _)
  have hz' := mem_ball_zero_iff.mpr hz'
  refine ⟨hs.of_norm_bounded (fun n => b n z hz'), ?_⟩
  exact (Complex.differentiableOn_tsum_of_summable_norm hs
    (by intro; fun_prop) isOpen_ball b).analyticAt (isOpen_ball.mem_nhds hz')

end BSD.P3.ArcCat

end OAI.NumberTheory.BirchSwinnertonDyer
