module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Request.UniquenessOfFlow
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Statement
public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
public import OAI.Analysis.AsymptoticField.DescendJet
public import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Divergence
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds
import OAI.Analysis.AsymptoticField.VecDescent

/-! # Descending a bounded compact motion

`descend` gives an actual request for the Colombeau machine out of
ordinary bounded interior costs. Crucial also for going the *other*
way: after lifting a request, it will suffice to match velocities
to know that the whole motion matches.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.AsymptoticSynthesis

open Analysis.AsymptoticField Set Function
open Real (exp)
open scoped FastCol FastVector Matrix Matrix.Norms.Elementwise

/-! ## Vector fields

Transfer between our external model in coordinates and another using
Euclidean representatives.
-/

variable [Scale]

abbrev E3 := CEu 3
abbrev VF := ℝ → R3 → R3
abbrev FieldC := 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- A Colombeau field with the model switched to Euclidean representatives. -/
def eu (v : FieldC) (t : 𝓡) (x : E3) : E3 := CEu.ofVc (v t x.toVc)

abbrev SmoothVF (V : RepresentativeSequence VF) (v : FieldC) :=
  SMRep (fun i => uncurry (V i)) (uncurry (eu v))

def Represents (V : RepresentativeSequence VF) (v : FieldC) : Prop :=
  ∀ ⦃s t y x⦄, Analysis.AsymptoticField.Represents s t →
    VRep y x → VRep (fun i => V i (s i) (y i)) (v t x)

section
variable {V : RepresentativeSequence VF} {v : FieldC}

theorem eu_regular : Regular (uncurry (eu v)) ↔ Regular (uncurry v) := by
  have hv := (CEu.toVc_smooth (d := 3)).regOn
  have he := (CEu.ofVc_smooth (d := 3)).regOn
  constructor
  · intro h
    have hj : Regular (fun p : 𝓡 × AsymptoticVector3 => (p.1, CEu.ofVc p.2)) :=
      .prod RegularOn.id.fst (he.after RegularOn.id.snd)
    exact hv.after (h.after hj)
  · intro h
    have hj : Regular (fun p : 𝓡 × E3 => (p.1, p.2.toVc)) :=
      .prod RegularOn.id.fst (hv.after RegularOn.id.snd)
    exact he.after (h.after hj)

theorem SmoothVF.reg (h : SmoothVF V v) : Regular (uncurry v) := eu_regular.mp h.regOn

theorem SmoothVF.represents (h : SmoothVF V v) : Represents V v :=
  fun _ _ _ x ht hx => h.repOn trivial (ht.prod (show _root_.OAI.Analysis.AsymptoticField.Represents
    _ (_root_.OAI.Analysis.AsymptoticField.SmoothRepresentative.CEu.ofVc x) from hx))

theorem Represents.eq (h : Represents V v) {w} (h' : Represents V w) : v = w := by
  funext t x
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  have ht := represents_reprSeq t
  exact (h ht hy).eq (h' ht hy)

private theorem SmoothVF.slice (h : SmoothVF V v) {s : RepresentativeSequence ℝ}
    {t} (ht : Analysis.AsymptoticField.Represents s t) :
    SMVOn (fun i => V i (s i)) (v t) univ :=
  h.comp_univ (.prodMk (.const ht) .id)

theorem SmoothVF.divg (h : SmoothVF V v) {s : RepresentativeSequence ℝ}
    {y : RepresentativeSequence R3} {t x}
    (ht : Analysis.AsymptoticField.Represents s t) (hx : VRep y x) :
    Analysis.AsymptoticField.Represents
      (fun i => coordDivergence (V i (s i)) (y i)) (cdiv univ (v t) x) :=
  ((h.slice ht).coordDivergence isOpen_univ).repOn trivial hx

end

/-! ## Rates -/

theorem growth_const {E : Type} [SeminormedAddCommGroup E] (x : E) :
    (fun _ => x) ≼ scalePower 0 := by
  rw [scalePower_zero]
  exact Growth.const x

theorem poly_interval {s : RepresentativeSequence ℝ}
    (hs : Ev i, s i ∈ Icc (0 : ℝ) 1) : PolyGrowth s :=
  (PolyGrowth.const (1 : ℝ)).mono (hs.mono fun i hi => by
    simpa [Real.norm_of_nonneg hi.1] using hi.2)

section
variable {a b : ℝ}

theorem relax {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : X → Y} {x} (h : Rate a f x) (hab : a ≤ b) : Rate b f x :=
  (h.mono_set (fun _ hx => le_trans hx (Real.exp_le_exp.mpr (neg_le_neg hab)))).mono
    (Real.exp_le_exp.mpr hab)

variable {t : 𝓡} {x : AsymptoticVector3} {f : 𝓡 × AsymptoticVector3 → AsymptoticVector3}

theorem time_rate (h : Rate a f (t, x)) : Rate a (fun s => f (s, x)) t :=
  h.left fun v hv => by simpa [Prod.norm_def, Real.exp_nonneg] using hv

theorem space_rate (h : Rate a f (t, x)) : Rate a (fun y => f (t, y)) x :=
  h.right fun v hv => by simpa [Prod.norm_def, Real.exp_nonneg] using hv

theorem jac_rate {g : AsymptoticVector3 → AsymptoticVector3} (ha : 0 ≤ a) (h : Rate a (g - id) x) :
    JetBound {v | ‖v‖ ≤ exp (-a)} (jacobianWithin univ g) x (exp (2 * a)) := by
  have hj := h.cjac (Real.exp_pos (-a)) (fun _ hv => by simpa using hv)
  have he : exp a / exp (-a) = exp (2 * a) := by rw [← Real.exp_sub]; congr 1; ring
  rw [he] at hj
  refine ((hj.add (.const 1)).mono (max_le le_rfl ?_)).congr ?_
  · rw [norm_one]
    exact Real.one_le_exp (by positivity)
  · filter_upwards [h.reg.eventually] with y hy
    simpa only [jacobianWithin_id, sub_add_cancel] using jacobianWithin_add hy.diff
      (differentiableAt_id (x := y))

end

/-! ## Projecting onto a Colombeau motion -/

structure Projects (G : RepresentativeSequence Motion) (m : Travel) : Prop where
  f : SmoothVF (fun i => (G i).toFun) m.f
  b : SmoothVF (fun i => (G i).symm.toFun) m.b
  v : SmoothVF (fun i => (G i).velocity) m.v

namespace Projects

variable {G : RepresentativeSequence Motion} {m : Travel}

theorem left (h : Projects G m) (t x) : m.b t (m.f t x) = x := by
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  have ht := represents_reprSeq t
  exact (h.b.represents ht (h.f.represents ht hy)).eq_of_eq hy
    (holds_of_all fun i => (G i).symm_apply_apply _ _)

theorem right (h : Projects G m) (t x) : m.f t (m.b t x) = x := by
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  have ht := represents_reprSeq t
  exact (h.f.represents ht (h.b.represents ht hy)).eq_of_eq hy
    (holds_of_all fun i => (G i).apply_symm_apply _ _)

theorem sol (h : Projects G m) (t x) : cdiv univ (m.v t) x = 0 := by
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  exact (h.v.divg (represents_reprSeq t) hy).eq
    (Represents.zero.congr
      (holds_of_all fun i => (congrFun ((G i).coordDivergence_velocity _) _).symm))

theorem det (h : Projects G m) (t x) : (jacobianWithin univ (m.f t) x).det = 1 := by
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  obtain ⟨s, hs⟩ := exists_represents t
  exact ((h.f.slice hs).fderiv isOpen_univ trivial hy).det.eq
    (Represents.one.congr (holds_of_all fun i => ((G i).det ..).symm))

theorem ode (h : Projects G m) (t x) :
    HasDerivAt (fun s => m.f s x) (m.v t (m.f t x)) t := by
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  obtain ⟨s, hs⟩ := exists_represents t
  have hd : VRep (fun i => deriv (fun u => G i u (y i)) (s i))
      (dirDerivWithin univ 1 (fun u => m.f u x) t) :=
    (h.f.deriv_fst isOpen_univ).repOn trivial
      (hs.prod (show Analysis.AsymptoticField.Represents _ (CEu.ofVc x) from hy))
  have e := hd.eq_of_eq (h.v.represents hs (h.f.represents hs hy))
    (holds_of_all fun i => ((G i).hasDerivAt ..).deriv)
  rw [← e, dirDerivWithin, fderivWithin_univ]
  exact (differentiableOn_univ.mp
    (h.f.reg.after (.prod .id (.const x))).diff t).hasFDerivAt.hasDerivAt

theorem before (h : Projects G m) (hg : Ev i, (G i).IsMove) {t} (ht : t ≤ 0) :
    m.f t = id ∧ m.v t = 0 := by
  have hs := (represents_reprSeq t).min Represents.zero
  rw [min_eq_left ht] at hs
  constructor
  · funext x
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    exact (h.f.represents hs hy).eq_of_eq hy
      (hg.mono fun _ hi => congrFun (hi.start _ (min_le_right ..)) _)
  · funext x
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    exact (h.v.represents hs hy).eq_of_eq VRep.zero
      (hg.mono fun _ hi => congrFun (hi.velocity_start _ (min_le_right ..)) _)

theorem after (h : Projects G m) (hg : Ev i, (G i).IsMove) {t} (ht : 1 ≤ t) :
    m.f t = m.f 1 ∧ m.v t = 0 := by
  have hs := (represents_reprSeq t).max Represents.one
  rw [max_eq_left ht] at hs
  constructor
  · funext x
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    exact (h.f.represents hs hy).eq_of_eq (h.f.represents Represents.one hy)
      (hg.mono fun _ hi => congrFun (hi.stop _ (le_max_right ..)) _)
  · funext x
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    exact (h.v.represents hs hy).eq_of_eq VRep.zero
      (hg.mono fun _ hi => congrFun (hi.velocity_stop _ (le_max_right ..)) _)

theorem support (h : Projects G m) {r : 𝓡} {R} (hr : Analysis.AsymptoticField.Represents R r)
    (hg : Ev i, (G i).SupportedIn (Metric.ball 0 (R i))) (t) {x} (hx : r < clen x) :
    m.f t x = x ∧ m.v t x = 0 := by
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  have he : Ev i, y i ∉ Metric.ball 0 (R i) :=
    (hr.lt hy.clen hx).mono fun _ hi => by simpa using hi.le
  have ht := represents_reprSeq t
  exact ⟨(h.f.represents ht hy).eq_of_eq hy
    ((hg.and he).mono fun _ hi => hi.1 _ _ hi.2),
    (h.v.represents ht hy).eq_of_eq VRep.zero
      ((hg.and he).mono fun _ hi => hi.1.velocity _ hi.2)⟩

end Projects

/-! ## Bounds descend -/

variable {a b : ℝ} {P : RepresentativeSequence ℝ}

private theorem funded {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : RepresentativeSequence (E → R3)} {z : RepresentativeSequence E} (hp : P ≼ scalePower a)
    (hj : Ev i, 0 < P i ∧ ∀ k, JetBoundAt k 2 (P i)⁻¹ (g i) (z i) (P i)) :
    FundedJet g z (-a) a :=
  .of_budget (R := P⁻¹) (by simpa) hp
    (fun k => hj.mono fun _ hi => ⟨inv_pos.mpr hi.1, hi.2 k⟩)

private theorem descend_vf {V : RepresentativeSequence VF} (hp : P ≼ scalePower a)
    (hj : Ev i, 0 < P i ∧ ∀ k z, JetBoundAt k 2 (P i)⁻¹ (uncurry (V i)) z (P i)) :
    ∃ v, SmoothVF V v ∧ ∀ p, Rate a (uncurry v) p := by
  obtain ⟨u, hu, paid⟩ := FundedJet.descend (g := fun i => uncurry (V i)) (𝓡 × E3) E3
    (fun z => funded hp (hj.mono fun _ hi => ⟨hi.1, fun k => hi.2 k _⟩))
  let v : FieldC := fun t x => (u (t, CEu.ofVc x)).toVc
  have hv : SmoothVF V v := hu
  exact ⟨v, hv, fun p => ⟨hv.reg.regAt Filter.univ_mem, (paid (p.1, CEu.ofVc p.2)).bound⟩⟩

abbrev joint (a : ℝ) (f : FieldC) :=
  ∀ p, Rate a (fun z : 𝓡 × AsymptoticVector3 => f z.1 z.2 - z.2) p

variable {G : RepresentativeSequence Motion}

private theorem descend_maps (hp : P ≼ scalePower a) (hg : Ev i, (G i).Bound (P i)) :
    ∃ f, SmoothVF (fun i => (G i).toFun) f ∧ joint a f := by
  obtain ⟨u, hu, hj⟩ := descend_vf (V := fun i => curry (G i).disp) hp
    (hg.mono fun _ hi => ⟨hi.pos, hi.jetNorm⟩)
  refine ⟨fun t x => u t x + x, ?_, ?_⟩
  · apply (hu.add SMRepOn.id.snd).congr_represents
    intro _ _ _ _
    exact holds_of_all fun _ => Filter.Eventually.of_forall fun _ => (sub_add_cancel ..).symm
  · intro p
    simp only [add_sub_cancel_right]
    exact hj p

/-- Project a bounded interior sequence. Rates in displacement and inverse
displacement give Colombeau rates as well as Jacobian bounds.
All constants include the loss when estimating velocity from displacement. -/
theorem descend (hp : P ≼ scalePower a) (ha : 0 ≤ a) (hb : 3 * a ≤ b)
    {r s : 𝓡} {R} (hr : Analysis.AsymptoticField.Represents R r) (hs : r ≤ s)
    (hg : Ev i, PotentialSynthesis.Device.Input (R i) (P i) (G i)) :
    ∃ m, Projects G m ∧ Request b s m ∧ joint b m.f ∧ joint b m.b := by
  obtain ⟨f, hf, hf'⟩ := descend_maps hp (hg.mono fun _ hi => hi.bound)
  obtain ⟨u, hu, hu'⟩ := descend_maps hp (hg.mono fun _ hi => hi.bound.symm)
  have hvp : (fun i => 8 * P i ^ 3) ≼ scalePower b :=
    ((growth_const (8 : ℝ)).mul_scalePower (hp.pow_scalePower 3)).mono_scalePower
      (by push_cast; linarith)
  obtain ⟨v, hv, hv'⟩ := descend_vf hvp (hg.mono fun i hi =>
    ⟨by have := hi.bound.pos; positivity, hi.bound.velBound⟩)
  let m : Travel := ⟨f, u, v⟩
  have h : Projects G m := ⟨hf, hu, hv⟩
  have hm := hg.mono fun _ hi => hi.move
  have hab : a ≤ b := by linarith
  have hab' : exp (2 * a) ≤ exp b := Real.exp_le_exp.mpr (by linarith)
  refine ⟨m, h, ?_, fun p => relax (hf' p) hab, fun p => relax (hu' p) hab⟩
  exact {
    regular_f := hf.reg
    regular_b := hu.reg
    regular_v := hv.reg
    start := (h.before hm le_rfl).1
    left_inv := h.left
    right_inv := h.right
    ode := h.ode
    sol := h.sol
    supp := fun t _ hx =>
      (h.support hr (hg.mono fun _ hi => hi.supp) t (hs.trans_lt hx)).2
    silent := by
      intro t ht
      rcases le_or_gt t 0 with he | he
      · exact (h.before hm he).2
      · exact (h.after hm (le_of_not_gt fun he' => ht ⟨he, he'⟩)).2
    rate_v := hv'
    jac_f := fun t x => (jac_rate ha (space_rate (hf' (t, x)))).norm.trans hab'
    jac_b := fun t x => (jac_rate ha (space_rate (hu' (t, x)))).norm.trans hab'
  }

/-- Transfer an individual spatial width, charging also the location. -/
theorem local_rate {V : RepresentativeSequence VF} {f} (h : SmoothVF V f) (hp : P ≼ scalePower a)
    (ha : 0 ≤ a) {t : 𝓡} {x : AsymptoticVector3} (hx : ‖x‖ ≤ exp a)
    {t₀ x₀} (ht₀ : Analysis.AsymptoticField.Represents t₀ t) (hx₀ : VRep x₀ x)
    (hj : Ev i, 0 < P i ∧ ∀ k,
      JetBoundAt k 2 (P i)⁻¹ (fun y => V i (t₀ i) y - y) (x₀ i) (P i)) :
    Rate a (f t) x := by
  have hg : SMRep (fun i y => V i (t₀ i) y - y) (fun y => eu f t y - y) :=
    (h.slice ht₀).sub .id
  have hr : Regular (fun y => f t y - y) :=
    (h.reg.after (.prod (.const t) .id)).sub .id
  have hc := (funded hp hj).univ hg (show Analysis.AsymptoticField.Represents _ (CEu.ofVc x) from hx₀)
  have hc' : Rate a (fun y => f t y - y) x := ⟨hr.regAt Filter.univ_mem, hc.bound⟩
  have hi : Rate a (fun y => y) x :=
    JetBound.id hx fun _ hv => le_trans hv (Real.exp_le_exp.mpr (by linarith))
  simpa only [sub_add_cancel, max_self] using hc'.add hi

theorem represents_two : Analysis.AsymptoticField.Represents (fun _ => 2)
    (2 : 𝓡) := by simpa using Represents.natCast (𝕜 := ℝ) 2

/-! ## Matching velocities is enough -/

structure Lifted (R N : RepresentativeSequence ℝ) (m : Travel)
    (F : RepresentativeSequence Motion) : Prop where
  represents : Represents (fun i => (F i).velocity) m.v
  input : Ev i, PotentialSynthesis.Device.Input (2 * R i) (N i) (F i)

theorem Lifted.projects {R m} (hl : Lifted R P m G)
    {r : 𝓡} (hr : Analysis.AsymptoticField.Represents R r) (hm : Request a r m)
    (hp : P ≼ scalePower b) (hb : 0 ≤ b) :
    Projects G m := by
  obtain ⟨m', h, hm', _⟩ := descend hp hb le_rfl (represents_two.mul hr) le_rfl hl.input
  rwa [hm.unique hm' (hl.represents.eq h.v.represents)]

end VorticityPreparation.AsymptoticSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
