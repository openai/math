module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.TapeApprox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.CellsGeo


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Filter Topology Set Film

set_option autoImplicit false
namespace Tape.K10.Far
namespace Price
open Real MeasureTheory

variable {p : Profile}


/-- Cell minimum after displacement. -/
def minimum (p : Profile) (V : Set TimeAxis) (θ : TimeAxis) :=
  sInf ((fun x => p (x * θ)) '' V)

section
variable {V : Set TimeAxis}
variable (hp : p.Lsc)
include hp

lemma minimum_hit (c : IsCompact V) (h : V.Nonempty) (θ) :
    ∃ x ∈ V, minimum p V θ = p (x * θ) := by
  obtain ⟨x,hx,m⟩ :=
    ((hp.lsc.comp (continuous_id'.mul (continuous_const (y := θ)))).lowerSemicontinuousOn _
      ).exists_isMinOn h c
  refine ⟨x,hx,IsLeast.csInf_eq ⟨⟨x,hx,rfl⟩,?_⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact m hy

lemma minimum_le {x} (hx : x ∈ V) (θ) : minimum p V θ ≤ p (x * θ) := by
  exact csInf_le ⟨0,by rintro _ ⟨y,-,rfl⟩; exact hp.nonneg _⟩ ⟨x,hx,rfl⟩

lemma minimum_lsc (c : IsCompact V) (h : V.Nonempty) :
    LowerSemicontinuous (minimum p V) := by
  intro θ b hb
  have h0 : V ×ˢ {θ} ⊆ {z | b < p (z.1 * z.2)} := by
    rintro ⟨x,u⟩ ⟨hx,rfl : u = θ⟩
    exact hb.trans_le (minimum_le hp hx _)
  obtain ⟨_,_,_,o,s,t,good⟩ := generalized_tube_lemma c isCompact_singleton
    ((hp.lsc.comp (continuous_fst.mul continuous_snd)).isOpen_preimage b) h0
  filter_upwards [o.mem_nhds (t (mem_singleton θ))] with u hu
  obtain ⟨x,hx,e⟩ := minimum_hit hp c h u
  exact (show b < p (x*u) from good (show (x,u) ∈ _ from ⟨s hx,hu⟩)).trans_eq e.symm

end

def central (r : ℝ) : TimeAxis := ⟨r,1⟩
def ball (δ : ℝ) := central '' Icc (-δ) δ

/-- Eroded weight to integrate, in H's estimate of the shorter duration from below. -/
def soft (p : Profile) (δ : ℝ) (z : TimeAxis) :=
  exp (-δ) * z.R * max (minimum p (ball δ) z - δ) 0

lemma central_cont : Continuous central := by unfold central; fun_prop

lemma ball_compact (δ) : IsCompact (ball δ) := isCompact_Icc.image central_cont

variable {δ h : ℝ}

lemma ball_one (hδ : 0 ≤ δ) : (1 : TimeAxis) ∈ ball δ :=
  ⟨0,⟨neg_nonpos.mpr hδ,hδ⟩,rfl⟩

section
variable (hp : p.Lsc)
include hp

lemma minimum_self (hδ : 0 ≤ δ) (z) : minimum p (ball δ) z ≤ p z := by
  simpa using minimum_le hp (ball_one hδ) z

lemma norm_soft (hδ : 0 ≤ δ) (z) : ‖soft p δ z‖ ≤ z.R * p z := by
  have h := minimum_self hp hδ z
  have t := TimeType.R_pos z
  rw [soft, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul
    (mul_le_of_le_one_left t.le (exp_le_one_iff.mpr (neg_nonpos.mpr hδ)))
    (max_le ((sub_le_self _ hδ).trans h) (hp.nonneg _)) (le_max_right ..) t.le

lemma measurable_soft (hδ : 0 ≤ δ) : Measurable (soft p δ) := by
  have m := (minimum_lsc hp (ball_compact δ) ⟨_,ball_one hδ⟩).measurable
  exact (measurable_const.mul TimeType.continuous_R.measurable).mul
    ((m.sub measurable_const).sup measurable_const)

lemma integrable_soft (hδ : 0 ≤ δ) : Integrable (soft p δ) :=
  p.integrable_R.mono' (measurable_soft hp hδ).aestronglyMeasurable (.of_forall (norm_soft hp hδ))

lemma limit_soft (z : TimeAxis) :
    Tendsto (fun δ => soft p δ z) (𝓝[>] 0) (𝓝 (z.R * p z)) := by
  have t : Tendsto (fun δ => minimum p (ball δ) z) (𝓝[>] 0) (𝓝 (p z)) := by
    apply tendsto_order.2
    refine ⟨?_,fun b hb => ?_⟩
    · intro a ha
      have g := (hp.lsc.comp (central_cont.mul (continuous_const (y := z))))
        0 a (by simpa [show central 0 = 1 from rfl])
      obtain ⟨ε,he,sg⟩ := Metric.eventually_nhds_iff.mp g
      filter_upwards [Ioo_mem_nhdsGT he] with δ ⟨hδ,lt⟩
      obtain ⟨_,⟨r,hr,rfl⟩,e⟩ := minimum_hit hp (ball_compact _) ⟨_,ball_one hδ.le⟩ z
      rw [e]
      exact sg (by simpa using (abs_le.mpr hr).trans_lt lt)
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact (minimum_self hp hδ.le z).trans_lt hb
  have i : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa [soft,sup_of_le_left (show 0 ≤ p z from hp.nonneg z)] using
    (i.neg.rexp.mul_const z.R).mul ((t.sub i).sup_nhds (tendsto_const_nhds (x := 0)))

lemma integral_soft :
    Tendsto (fun δ => ∫ z, soft p δ z) (𝓝[>] 0) (𝓝 p.nu) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ p.integrable_R
    (.of_forall (limit_soft hp))
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (measurable_soft hp hδ.le).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact .of_forall (norm_soft hp hδ.le)
end

/-- An integration certificate for a single cell.
`V` denotes the closure of that cell. `t` is the intended thickness. -/
structure Clockwork (p : Profile) (δ t h : ℝ) (V : Set TimeAxis) (x : TimeAxis) where
  /-- Short duration -/
  d : TimeAxis → ℝ
  d_int : Integrable d
  d_cpt : HasCompactSupport d
  d_bound : ∃ K, ∀ z, d z ≤ K
  short_total : (∫ z, soft p δ z) ≤ (∫ z, d z)
  /-- α times long duration -/
  loss : TimeAxis → ℝ
  loss_int : Integrable loss
  loss_cpt : HasCompactSupport loss
  loss_nn : ∀ θ, 0 ≤ loss θ
  loss_total : (∫ z, loss z) ≤ p.nu * exp δ * (t+h)
  data (θ : TimeAxis) (pos : 0 < d θ) :
    ∃ α b : ℝ, δ < α ∧ d θ ≤ b ∧
      loss θ = α * b ∧
      (∀ y ∈ V, α ≤ p (y * θ) ∧ (t + α) * (y * θ).R ≤ b ∧
        d θ ≤ (α - δ) * (y * θ).R) ∧
      b ≤ exp δ * ((t + α) * (x * θ).R)

variable {F : Level} {I : Stripe F} {V : Set TimeAxis} {x : TimeAxis}

private lemma minimum_soft_le (hp : p.Lsc) (pf : p.AtLevel F)
    (c : IsCompact V) (hx : x ∈ V) (sub : V ⊆ closure I.set)
    (len : I.len ≤ δ) (θ : TimeAxis) :
    minimum p (ball δ) (x * θ) ≤ minimum p V θ := by
  obtain ⟨y,hy,e⟩ := minimum_hit hp c ⟨_,hx⟩ θ
  rw [e]
  have hb : central (y.t-x.t) ∈ ball δ :=
    ⟨_,abs_le.mp ((I.abs_sub_le (sub hy) (sub hx)).trans len),rfl⟩
  refine (minimum_le hp hb (x*θ)).trans_eq (pf ?_)
  ext
  · simp [central]; ring
  · simp [central,((I.mem_closure _).mp (sub hx)).2,
      ((I.mem_closure _).mp (sub hy)).2]

private lemma Rsub (sub : V ⊆ closure I.set) (len : I.len ≤ δ)
    (hx : x ∈ V) {y} (hy : y ∈ V) (θ) :
    exp (-δ) * (x * θ).R ≤ (y * θ).R ∧
    (y * θ).R ≤ exp δ * (x * θ).R := by
  obtain ⟨l,r⟩ := abs_le.mp ((I.abs_sub_le (sub hy) (sub hx)).trans len)
  simp only [TimeType.R,TimeType.mul_t,← exp_add,exp_le_exp]
  constructor <;> linarith only [l,r]

private lemma control (hp : p.Lsc) {f : TimeAxis → ℝ} (m : Measurable f)
    (nn : ∀ z, 0 ≤ f z) {C : ℝ} (hC : 0 ≤ C)
    (le : ∀ θ, f θ ≤ ((x*θ).R * p (x*θ)) * C) :
    Integrable f ∧ HasCompactSupport f ∧ (∃ K, ∀ z, f z ≤ K) ∧
      (∫ z, f z) ≤ p.nu * C := by
  have i := (p.integrable_R.comp_mul_left x).mul_const C
  have fi := i.mono' m.aestronglyMeasurable (.of_forall fun z => by
    rw [Real.norm_of_nonneg (nn z)]
    exact le z)
  refine ⟨fi,?_,?_,(integral_mono fi i le).trans_eq ?_⟩
  · apply (hp.compact.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x)).mono
    intro z hz
    change p (x*z) ≠ 0
    intro e
    apply hz
    apply le_antisymm _ (nn z)
    simpa [e] using le z
  · obtain ⟨M,hM⟩ := p.bounded_R
    exact ⟨M*C,fun z => (le z).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM _)) hC)⟩
  · rw [integral_mul_const, integral_mul_left_eq_self (fun z => z.R * p z)]
    rfl

lemma clockwork (hp : p.Lsc) (pf : p.AtLevel F) (bound : ∀ z, p z ≤ h) {t} (ht : 0 ≤ t)
    (c : IsCompact V) (hx : x ∈ V) (sub : V ⊆ closure I.set) (len : I.len ≤ δ) :
    Nonempty (Clockwork p δ t h V x) := by
  have hδ := I.len_pos.le.trans len
  have v : V.Nonempty := ⟨_,hx⟩
  obtain ⟨lo,loV,min⟩ := c.exists_isMinOn v TimeType.continuous_R.continuousOn
  obtain ⟨hi,hiV,maxi⟩ := c.exists_isMaxOn v TimeType.continuous_R.continuousOn
  have limits (θ) y (hy : y ∈ V) :
      (lo*θ).R ≤ (y*θ).R ∧ (y*θ).R ≤ (hi*θ).R := by
    simp only [TimeType.mul_R, mul_le_mul_iff_left₀ (TimeType.R_pos θ)]
    exact ⟨min hy,maxi hy⟩
  let a := minimum p V
  let b θ := (t + a θ) * (hi*θ).R
  let d θ := (lo*θ).R * max (a θ - δ) 0
  have am : Measurable a := (minimum_lsc hp c v).measurable
  have dm : Measurable d :=
    (TimeType.continuous_R.comp (continuous_const.mul continuous_id')).measurable.mul
      ((am.sub measurable_const).sup measurable_const)
  have bm : Measurable b := (measurable_const.add am).mul
    (TimeType.continuous_R.comp (continuous_const.mul continuous_id')).measurable
  have ann θ : 0 ≤ a θ := by
    obtain ⟨y,_,e⟩ := minimum_hit hp c v θ
    exact (hp.nonneg _).trans_eq e.symm
  have ax θ : a θ ≤ p (x*θ) := minimum_le hp hx θ
  have d0 θ : 0 ≤ d θ := mul_nonneg (TimeType.R_pos _).le (le_max_right ..)
  obtain ⟨di,dc,db,-⟩ := control hp dm d0 zero_le_one (x := x) (fun θ => by
    rw [mul_one]
    exact mul_le_mul (limits θ _ hx).1
      (max_le ((sub_le_self _ hδ).trans (ax θ)) (hp.nonneg _)) (le_max_right ..) (TimeType.R_pos _).le)
  have hh : 0 ≤ h := (hp.nonneg _).trans (bound x)
  have b0 θ : 0 ≤ b θ := mul_nonneg (add_nonneg ht (ann θ)) (TimeType.R_pos _).le
  have bu θ : b θ ≤ exp δ * ((t + a θ) * (x * θ).R) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Rsub sub len hx hiV θ).2 (add_nonneg ht (ann θ))
  have loss0 θ := mul_nonneg (ann θ) (b0 θ)
  obtain ⟨li,lc,-,ltot⟩ := control hp (am.mul bm) loss0
    (mul_nonneg (exp_pos δ).le (add_nonneg ht hh)) (x := x) (fun θ => by
      have gb : b θ ≤ exp δ * ((t + h) * (x * θ).R) := (bu θ).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by gcongr; exact (ax θ).trans (bound _)) (TimeType.R_pos _).le) (exp_pos _).le)
      exact (mul_le_mul (ax θ) gb (b0 θ) (hp.nonneg _)).trans_eq (by ring))
  rw [← mul_assoc] at ltot
  refine ⟨d,di,dc,db,?_,_,li,lc,loss0,ltot,?_⟩
  · rw [← integral_mul_left_eq_self (soft p δ) x]
    exact integral_mono ((integrable_soft hp hδ).comp_mul_left x) di (fun θ =>
      mul_le_mul (Rsub sub len hx loV θ).1
        (max_le_max (sub_le_sub (minimum_soft_le hp pf c hx sub len θ) le_rfl) le_rfl)
        (le_max_right ..) (TimeType.R_pos _).le)
  · intro θ hd
    have hpos : δ < a θ := by
      by_contra! hn
      unfold d at hd
      rw [max_eq_right (sub_nonpos.mpr hn), mul_zero] at hd
      exact lt_irrefl _ hd
    have val : d θ = (a θ-δ) * (lo * θ).R := by
      rw [mul_comm, ← max_eq_left (sub_nonneg.mpr hpos.le)]
    have nn := add_nonneg ht (ann θ)
    refine ⟨a θ,b θ,hpos,?_,rfl, fun y hy => ⟨minimum_le hp hy θ,
      mul_le_mul_of_nonneg_left (limits θ y hy).2 nn,
      val.trans_le (mul_le_mul_of_nonneg_left (limits θ y hy).1 (sub_nonneg.mpr hpos.le))⟩,bu θ⟩
    exact val.trans_le (mul_le_mul ((sub_le_self _ hδ).trans (le_add_of_nonneg_left ht))
      (limits θ lo loV).2 (TimeType.R_pos _).le nn)

end Price
end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
