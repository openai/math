module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Weigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Ray
import Mathlib.MeasureTheory.Integral.DominatedConvergence


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H
open Ink MeasureTheory Filter Model

namespace Tests

variable {p : Nat.Primes} {D E : Type} [AddCommGroup D] [AddCommGroup E]
  (F G : Tests p D ℝ)

def gap (k t : ℝ) := ∫ r, F.loss G r (k*r*t) ∂ringMeasure p

def energy (k : ℝ) := area (F.gap G k) (G.gap F k)

lemma gap_nonneg (k t) : 0 ≤ F.gap G k t := integral_nonneg fun _ => loss_nonneg ..

lemma gap_zero_of_le (h : ∀ r ∈ belt p, G.kernel r ≤ F.kernel r) (k t : ℝ) :
    F.gap G k t = 0 := integral_eq_zero_of_ae ((belt_ae p).mono fun r hr => F.loss_of_le G (h r hr) _)

lemma energy_eq_zero (h : ∀ r ∈ belt p, F.kernel r = G.kernel r) (k : ℝ) :
    F.energy G k = 0 := by
  unfold energy area
  simp [F.gap_zero_of_le G (fun r hr => (h r hr).ge), G.gap_zero_of_le F (fun r hr => (h r hr).le)]

lemma gap_vanish {k t m : ℝ} (hf : F.Ribbon m) (hm : m ≤ k*t) :
    F.gap G k t = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [belt_ae p] with r hr
  refine F.loss_vanish G ((slide_anti ?_ _).trans (hf.slide_le hr))
  rw [mul_right_comm k]
  exact mul_le_mul_of_nonneg_right hm (belt_pos p hr).le

open Set Topology

variable {F G} [Finite D] (hd : Dies p D) {m n k : ℝ}
include hd

lemma loss_integrable (hf : F.Ribbon m) (hg : G.Ribbon n) (k t : ℝ) :
    Integrable (fun r => F.loss G r (k*r*t)) (ringMeasure p) :=
  F.integrable_loss G hd hf.tame hg.tame (((ring_integrable p).const_mul _).mul_const _)

lemma gap_le_bill (hf : F.Ribbon m) (hg : G.Ribbon n) (k t : ℝ) :
    F.gap G k t ≤ F.bill :=
  integral_mono (loss_integrable hd hf hg k t) hf.tame.integrable fun r => F.loss_le_weight G r _

lemma declines (hf : F.Ribbon m) (hg : G.Ribbon n) (hk : 0 ≤ k) :
    Declines (Real.log (Nat.card D) * k) (F.gap G k) := by
  intro s t hs hst
  have hi := loss_integrable hd hf hg k
  have hm {r} (hr : r ∈ belt p) : 0 ≤ k*r := mul_nonneg hk (belt_pos p hr).le
  refine ⟨integral_mono_ae (hi t) (hi s) ((belt_ae p).mono fun r hr =>
    F.loss_anti G r (mul_le_mul_of_nonneg_left hst (hm hr))), ?_⟩
  rw [mul_assoc,← linear_integral p,gap,gap,← integral_add (hi t)
    (((ring_integrable p).const_mul _).const_mul _)]
  refine integral_mono_ae (hi s) ((hi t).add (((ring_integrable p).const_mul _).const_mul _)) ?_
  filter_upwards [belt_ae p] with r hr
  have h := F.loss_sub G hd r (k*r*s) (k*r*t)
  have he : ((k*r*t)⁺ - (k*r*s)⁺)⁺ = k*(t-s)*r := by
    rw [posPart_of_nonneg (mul_nonneg (hm hr) hs),posPart_of_nonneg (mul_nonneg (hm hr) (hs.trans hst)),
      ← mul_sub,posPart_of_nonneg (mul_nonneg (hm hr) (sub_nonneg.mpr hst)),mul_right_comm]
  rw [he] at h
  exact sub_le_iff_le_add'.mp h

lemma gap_integrable (hf : F.Ribbon m) (hg : G.Ribbon n) (hk : 0 < k) :
    IntegrableOn (F.gap G k) (Ici 0) :=
  (declines hd hf hg hk.le).integrable (div_nonneg hf.nn hk.le)
    fun _ ht => F.gap_vanish G hf ((div_le_iff₀' hk).mp ht)

variable {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]

def Stabilizes (l : Filter ι) (A : ι → Tests p D ℝ) (F : Tests p D ℝ) : Prop :=
  ∀ᵐ r ∂ringMeasure p, ∀ᶠ i in l, (A i).kernel r = F.kernel r

variable {A B : ι → Tests p D ℝ}
  (fa : ∀ᶠ i in l, Ribbon (A i) m) (gb : ∀ᶠ i in l, Ribbon (B i) n)
  (sf : Stabilizes l A F) (sg : Stabilizes l B G)

include fa gb sf sg

omit [l.NeBot] in
lemma gap_limit (k t : ℝ) :
    Tendsto (fun i => (A i).gap (B i) k t) l (𝓝 (F.gap G k t)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r => Real.log (Nat.card D) / Real.log p * (m*r)) ?_ ?_
      (((ring_integrable p).const_mul _).const_mul _) ?_
  · filter_upwards [fa,gb] with i a b using (loss_integrable hd a b k t).1
  · filter_upwards [fa] with i a
    filter_upwards [belt_ae p] with r hr
    rw [Real.norm_of_nonneg (loss_nonneg ..)]
    exact (loss_le_weight ..).trans (a.weight_le hd hr)
  · filter_upwards [sf,sg] with r f g
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [f,g] with i a b
    simp only [loss,a,b]

private lemma half_limit (hk : 0 < k) :
    Tendsto (fun i => ∫ t in Ici 0, (A i).gap (B i) k t) l (𝓝 (∫ t in Ici 0, F.gap G k t)) :=
  Declines.integral_lim tendsto_const_nhds
    ((fa.and gb).mono fun _ h => declines hd h.1 h.2 hk.le)
    (fun t _ => gap_limit hd fa gb sf sg k t)
    (div_nonneg fa.exists.choose_spec.nn hk.le)
    (fa.mono fun _ a _ ht => gap_vanish _ _ a ((div_le_iff₀' hk).mp ht))

/-- Approximate by tests, e.g. piecewise-linear tents approximating a step
threshold. Only eventual equality at almost every frequency is needed. -/
lemma energy_limit (hk : 0 < k) :
    Tendsto (fun i => (A i).energy (B i) k) l (𝓝 (F.energy G k)) :=
  ((half_limit hd fa gb sf sg hk).add (half_limit hd gb fa sg sf hk)).const_mul _

end Tests

namespace Model.Profile
variable {p : Nat.Primes} {D E : Type} [AddCommGroup D] [AddCommGroup E]
  (f g : Profile p D) (k : ℝ)

def cost := (f.tests k).bill

def gap := (f.tests k).gap (g.tests k) k

def energy := (f.tests k).energy (g.tests k) k

lemma cost_def : f.cost k = ∫ r, len ⊤ (f.ker k r) ∂ringMeasure p := rfl

lemma gap_def (t : ℝ) : f.gap g k t =
    ∫ r, len (slide (k*r*t) (g.ker k r)) (f.ker k r) ∂ringMeasure p := rfl

@[simp] lemma thin (r : ℝ) : Thin (f.ker k r) := Tests.thin _ _

lemma integrable : Integrable (fun r => len ⊤ (f.ker k r)) (ringMeasure p) :=
  (f.tests k).integrable_weight (f.threshold_integrable k)

lemma cost_nonneg : 0 ≤ f.cost k := Tests.bill_nonneg _

lemma cost_le (h : ∀ r ∈ belt p, f.ker k r ≤ g.ker k r) : g.cost k ≤ f.cost k :=
  integral_mono_ae (g.integrable k) (f.integrable k)
    ((belt_ae p).mono fun r hr => len_mono (f.thin k r) le_rfl (h r hr))

lemma cost_congr (h : ∀ r ∈ belt p, f.ker k r = g.ker k r) : f.cost k = g.cost k :=
  Tests.bill_eq _ _ h

@[simp] lemma cost_empty : (empty : Profile p D).cost k = 0 := by simp [cost_def]

lemma cost_comp_of_surj {e : E →+ D} (he : Function.Surjective e) :
    (f.comp e).cost k = f.cost k :=
  (f.tests k).bill_comp_of_surj he

variable {k}

lemma ribbon (hk : 0 ≤ k) : ∃ m, (f.tests k).Ribbon m :=
  let ⟨_,ht,h⟩ := f.exists_cap; ⟨_,h.ribbon hk ht⟩

variable [Finite D] (hd : Dies p D)
include hd

variable {f} in
lemma Cap.cost_le {t : ℝ} (h : f.Cap t) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    f.cost k ≤ Real.log (Nat.card D) * k * t := by
  rw [mul_assoc]
  exact (h.ribbon hk ht).bill_le hd

lemma cost_full (hk : 0 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (full p D t).cost k = Real.log (Nat.card D) * k * t := by
  rw [mul_assoc]
  refine Tests.bill_of_slide hd (mul_nonneg hk ht) fun r hr => ?_
  rw [mul_right_comm]
  exact ker_full hd hr ..

lemma cost_shift (hk : 0 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (f.shift t).cost k = Real.log (Nat.card D) * k * t + f.cost k := by
  rw [mul_assoc]
  refine Tests.bill_of_shift hd (f.ribbon hk).choose_spec (mul_nonneg hk ht) fun r hr => ?_
  rw [mul_right_comm]
  exact f.ker_shift hd hk hr _

lemma gap_cost (hk : 0 ≤ k) (t : ℝ) : f.gap g k t =
    ((g.shift t).concat f).cost k - (g.shift t).cost k := by
  rw [gap_def,cost_def,cost_def,← integral_sub (integrable ..) (integrable ..)]
  refine integral_congr_ae ?_
  filter_upwards [belt_ae p] with r hr
  rw [ker_concat,len_top_inf (thin _ _ _) (thin _ _ _), ker_shift _ hd hk hr]
  ring

lemma declines (hk : 0 ≤ k) : Declines (Real.log (Nat.card D) * k) (f.gap g k) :=
  Tests.declines hd (f.ribbon hk).choose_spec (g.ribbon hk).choose_spec hk

omit [Finite D] hd in
lemma gap_vanish (hk : 0 ≤ k) {s t : ℝ} (h : f.Cap s) (hs : 0 ≤ s) (ht : s ≤ t) :
    f.gap g k t = 0 :=
  Tests.gap_vanish _ _ (h.ribbon hk hs) (mul_le_mul_of_nonneg_left ht hk)

end BSD.H.Model.Profile



namespace BSD.H
open Ink MeasureTheory Filter Model

namespace Tests

variable {p : Nat.Primes} {D E : Type} [AddCommGroup D] [AddCommGroup E]
  (F G : Tests p D ℝ)

def cross (r d : ℝ) : ℝ :=
  if 0 ≤ d then Real.log (Nat.card D) / Real.log p * d + G.weight r + F.loss G r d
  else F.weight r + G.loss F r (-d)

section
variable [Finite D] (hd : Dies p D)
include hd

lemma joint {T : Type*} (r d : T → ℝ) (x : T) :
    ((F.reindex r).concat ((G.reindex r).shift d)).weight x =
      F.cross G (r x) (d x) := by
  unfold cross
  split
  · exact forward _ _ hd (by assumption)
  · exact backward _ _ hd (le_of_not_ge (by assumption))

lemma cross_neg (r : ℝ) {d} (h : 0 ≤ d) :
    F.cross G r (-d) = F.weight r + G.loss F r d := by
  rw [← joint F G hd (fun r => r) (fun _ => -d) r,
    backward _ _ hd (t := fun _ => -d) (neg_nonpos.mpr h)]
  simp only [neg_neg]
  rfl
end

open SlopeLaw (law)

private lemma rad_belt (p : Nat.Primes) :
    ∀ᵐ r ∂(Collar.unit p).radial, |r| ∈ belt p :=
  (Collar.ae _).mono fun _ hr =>
    ⟨hr.1, by simpa [Collar.b,Collar.unit] using hr.2.le⟩

private lemma rad_int (p : Nat.Primes) : Integrable (fun r => r) (Collar.unit p).radial :=
  (Collar.abs_integrable _).mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl)

private lemma rad_reduce {f g : ℝ → ℝ} (hi : Integrable f (Collar.unit p).radial)
    (h : ∀ r, 0 ≤ r → f r = g r) (hn : ∀ r, r ≤ 0 → f r = 0) :
    ∫ r, f r ∂(Collar.unit p).radial = ∫ r, g r ∂ringMeasure p := by
  rw [Collar.radial_integral _ hi,Collar.sun_unit,
    integral_eq_zero_of_ae (f := fun r => f (-r))
      ((belt_ae p).mono fun r hr => hn _ (neg_nonpos.mpr (belt_pos p hr).le)),add_zero]
  exact integral_congr_ae ((belt_ae p).mono fun r hr => h r (belt_pos p hr).le)

def subtotal (H y : ℝ) :=
  ∫ r, F.cross G r (H * (|r| * y)) ∂(Collar.unit p).radial

variable {F G} {m n : ℝ}

lemma Ribbon.rad_tame (hf : F.Ribbon m) (df : F.Dim) : F.Tame (Collar.unit p).radial :=
  hf.tame_signed df (rad_int p) (rad_belt p)

lemma rad_bill (hf : F.Ribbon m) (df : F.Dim) :
    ∫ r, F.weight r ∂(Collar.unit p).radial = F.bill :=
  rad_reduce (hf.rad_tame df).integrable (fun _ _ => rfl)
    fun _ hr => by rw [weight,df.kernel hr,len_top]

variable [Finite D] (hd : Dies p D) (hf : F.Ribbon m) (hg : G.Ribbon n) (df : F.Dim) (dg : G.Dim)
include hd hf hg df dg

private lemma rad_loss_int (H y : ℝ) :
    Integrable (fun r => F.loss G r (H * (|r| * y))) (Collar.unit p).radial :=
  F.integrable_loss G hd (hf.rad_tame df) (hg.rad_tame dg)
    (((Collar.abs_integrable _).mul_const _).const_mul _)

lemma rad_gap (H y : ℝ) {k : ℝ} (hk : 0 < k) :
    ∫ r, F.loss G r (H * (|r| * y)) ∂(Collar.unit p).radial = F.gap G k (H*y/k) :=
  rad_reduce (rad_loss_int hd hf hg df dg H y)
    (fun r hr => by rw [abs_of_nonneg hr, show k*r*(H*y/k) = H*(r*y) by field_simp])
    (fun _ hr => by rw [loss,df.kernel hr,len_top])

variable {k H y : ℝ}

lemma subtotal_neg (hk : 0 < k) (hp : 0 ≤ H) (hy : 0 ≤ y) :
    F.subtotal G H (-y) = F.bill + G.gap F k (H*y/k) := by
  rw [← rad_bill hf df, ← rad_gap hd hg hf dg df H y hk,
    ← integral_add (hf.rad_tame df).integrable (rad_loss_int hd hg hf dg df H y)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [mul_neg]
  exact cross_neg F G hd r (by positivity)

lemma subtotal_pos (hk : 0 < k) (hp : 0 ≤ H) (hy : 0 ≤ y) :
    F.subtotal G H y =
      2*Real.log (Nat.card D)*H*y + G.bill + F.gap G k (H*y/k) := by
  let d := Real.log (Nat.card D) / Real.log p
  have hi := (((Collar.unit p).abs_integrable.mul_const y).const_mul H).const_mul d
  have he : ∫ r, d * (H * (|r| * y)) ∂(Collar.unit p).radial =
      2*Real.log (Nat.card D)*H*y := by
    rw [integral_const_mul,integral_const_mul,integral_mul_const,Collar.abs_integral]
    unfold d
    have := Real.log_pos (p_one p)
    field_simp
  rw [← he, ← rad_bill hg dg, ← rad_gap hd hf hg df dg H y hk,
    ← integral_add hi (hg.rad_tame dg).integrable,
    ← integral_add (f := fun r => d*(H*(|r| * y)) + G.weight r)
      (hi.add (hg.rad_tame dg).integrable) (rad_loss_int hd hf hg df dg H y)]
  exact integral_congr_ae (Eventually.of_forall fun r => _root_.ite_eq_left (by positivity))

lemma cross_integrable {T : Type*} [MeasurableSpace T] {μ : Measure T} {r d : T → ℝ}
    (hr : Integrable r μ) (hb : ∀ᵐ x ∂μ, |r x| ∈ belt p)
    (hd' : Integrable d μ) :
    Integrable (fun x => F.cross G (r x) (d x)) μ :=
  ((hf.tame_signed df hr hb).concat ((hg.tame_signed dg hr hb).shift hd')).integrable.congr
    (Eventually.of_forall (joint F G hd r d))

lemma cross_prod (H : ℝ) :
    Integrable (fun ry => F.cross G ry.1 (H * (|ry.1| * ry.2))) ((Collar.unit p).radial.prod law) :=
  cross_integrable hd hf hg df dg ((rad_int p).comp_fst _)
    (Measure.quasiMeasurePreserving_fst.ae (rad_belt p))
    (((Collar.abs_integrable _).mul_prod SlopeLaw.integrable).const_mul _)

lemma subtotal_expands (hk : 0 < k) :
    Expands (Real.log (Nat.card D)) (k*F.energy G k)
      (fun H => (∫ y, F.subtotal G H y ∂law) - (F.bill + G.bill)/2) := by
  apply gap_expands hk (gap_integrable hd hf hg hk) (gap_integrable hd hg hf hk)
  · exact fun H _ => (cross_prod hd hf hg df dg H).integral_prod_right
  · intro H hH y hy
    rw [subtotal_pos hd hf hg df dg hk hH.le hy.le,
      subtotal_neg hd hf hg df dg hk hH.le hy.le]
    ring

open scoped RealInnerProductSpace

variable {e f : Axis}

/-- Joint presentation after an orthogonal displacement. -/
def crossTests (F G : Tests p D ℝ) (e f : Axis) (H : ℝ) :=
  (F.reindex (horizontal e)).concat
    ((G.reindex (horizontal e)).shift fun q => H * horizontal f q)

lemma contraction (hef : ⟪(e:Base),(f:Base)⟫ = 0) (H : ℝ) :
    Integrable (F.crossTests G e f H).weight ((Collar.unit p).shell e) ∧
      ∫ q, (F.crossTests G e f H).weight q ∂(Collar.unit p).shell e =
        ∫ y, F.subtotal G H y ∂law := by
  rw [show (F.crossTests G e f H).weight =
      (fun q => F.cross G (horizontal e q) (H * horizontal f q)) from
        funext (joint F G hd (horizontal e) (fun q => H * horizontal f q))]
  have hi := cross_prod hd hf hg df dg H
  obtain ⟨ha,hb⟩ := (Collar.unit p).lift hef (fun r z => F.cross G r (H*z)) hi
  exact ⟨ha,hb.trans (integral_prod_symm _ hi)⟩

lemma expands (hef : ⟪(e:Base),(f:Base)⟫ = 0) (hk : 0 < k) :
    Expands (Real.log (Nat.card D)) (k*F.energy G k)
      (fun H => (∫ q, (F.crossTests G e f H).weight q ∂(Collar.unit p).shell e)
        - (F.bill + G.bill)/2) :=
  (subtotal_expands hd hf hg df dg hk).congr fun H _ =>
    congrArg (· - _) (contraction hd hf hg df dg hef H).2.symm

end BSD.H.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
