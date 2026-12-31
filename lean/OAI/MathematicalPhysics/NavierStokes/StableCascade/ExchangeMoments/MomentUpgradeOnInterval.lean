module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.InteriorJetCharges
public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution
public import OAI.Analysis.AsymptoticField.VectorRepresentatives
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.AsymptoticField.Magnitude


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set Filter Topology

open scoped ContDiff FastVector

local notation "Field" => ℝ → R3 → R3

/-- Hyper interval with chamber logs. -/
structure Reel where
  (a b L : RepresentativeSequence ℝ)
  (ν σ : RepresentativeSequence (ℝ → ℝ))
  (H J K : RepresentativeSequence (Field))

def Reel.vel (w : Reel) : RepresentativeSequence (Field) :=
  fun i t => w.H i t + w.σ i t • biotSavart (w.L i) (w.J i t)

def Reel.echo (w : Reel) (r : RepresentativeSequence ℝ) : RepresentativeSequence (Field) :=
  fun i t => biotSavart (w.L i) (w.J i t) - biotSavart (r i) (w.J i t)

structure Rolls (a b L : ℝ) (ν σ : ℝ → ℝ) (H J K : Field) : Prop where
  hab : a ≤ b
  period : 1 ≤ L
  nu : ContinuousOnR ν (Ico a b)
  speed : ContinuousOnR σ (Ico a b)
  bounds : ∀ t ∈ Ico a b, ν t ∈ Ioc 0 1 ∧ σ t ∈ Icc (1 / 2) 2
  ambient : CxRPer ∞ L H (Ico a b)
  vort : CxRPer ∞ L J (Icc a b)
  corr : CxPer ∞ L K (Icc a b)
  hdiv : ∀ t ∈ Ico a b, coordDivergence (H t) = 0
  kdiv : ∀ t ∈ Icc a b, coordDivergence (K t) = 0
  eqn : HasDtR K (fun t x =>
    ν t • coordLaplacian (J t) x - lieTwo (H t + σ t • biotSavart L (J t)) (J t) x) (Icc a b)

def Reel.Has (w : Reel) (t : RepresentativeSequence ℝ) := Ev i, t i ∈ Icc (w.a i) (w.b i)
def Reel.At (w : Reel) (t : RepresentativeSequence ℝ) := Ev i, t i ∈ Ico (w.a i) (w.b i)

section
variable [Scale]

structure Logs (w : Reel) : Prop where
  rolls : Ev i, Rolls (w.a i) (w.b i) (w.L i) (w.ν i) (w.σ i) (w.H i) (w.J i) (w.K i)
  per : PolyGrowth w.L
  hpoly (t : RepresentativeSequence ℝ) : w.At t → PolyGrowth fun i => bcNorm 20 (w.H i (t i))
  jpoly (t : RepresentativeSequence ℝ) : w.Has t → PolyGrowth fun i => bcNorm 20 (w.J i (t i))
  kpoly (t : RepresentativeSequence ℝ) : w.Has t → PolyGrowth fun i => bcNorm 20 (w.K i (t i))
  corr (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3) :
    w.Has t → Rapid fun i => w.K i (t i) (x i) - w.J i (t i) (x i)

def Fee (u : RepresentativeSequence ℝ) (P : ℝ) : Prop :=
  ∃ x : 𝓡, Represents u x ∧ ‖x‖ ≤ P

/-- Low vorticity and velocity prices only. -/
structure Fees (w : Reel) (P : ℝ) (ν σ : 𝓡) : Prop where
  nu_pos : 0 < ν
  nu (t : RepresentativeSequence ℝ) : w.At t → Represents (fun i => w.ν i (t i)) ν
  speed (t : RepresentativeSequence ℝ) : w.At t → Represents (fun i => w.σ i (t i)) σ
  ambient (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3) :
    w.At t → Fee (fun i => ‖w.H i (t i) (x i)‖) P
  vort (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3) :
    w.At t → Fee (fun i => ‖w.J i (t i) (x i)‖) P
  vel (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3) :
    w.At t → Fee (fun i => ‖w.vel i (t i) (x i)‖) P

end

def Reel.adjacent (w z : Reel) : Prop :=
  Ev i, w.b i = z.a i ∧ w.L i = z.L i

def Reel.join (w z : Reel) : Reel where
  a := w.a
  b := z.b
  L := w.L
  ν i t := if t < w.b i then w.ν i t else z.ν i t
  σ i t := if t < w.b i then w.σ i t else z.σ i t
  H i t := if t < w.b i then w.H i t else z.H i t
  J i t := if t < w.b i then w.J i t else z.J i t
  K i t := if t < w.b i then w.K i t
    else z.K i t + (w.K i (w.b i) - z.K i (z.a i))

section
variable [Scale]

structure Terms (P R : ℝ) (r : RepresentativeSequence ℝ) : Prop where
  pay : 1 < P
  rate : 0 < R
  small : R * P ^ 20000 < 1
  hear : Ev i, r i ∈ Ioc 0 1
  floor : Fee r⁻¹ P

def Copies (a b : Hyper ℝ) (u : RepresentativeSequence (Field))
    (F : Hyper ℝ → AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ ⦃t⦄, Hyper.mk t ∈ Ico a b → ∀ ⦃x X⦄, VRep x X →
    VRep (fun i => u i (t i) (x i)) (F (Hyper.mk t) X)

/-- This raw record has the upgrade. -/
structure Receipt (a b : Hyper ℝ) (u : RepresentativeSequence (Field)) (P R : ℝ) : Prop where
  span : Span a b
  paid : ∃ F, Copies a b u F ∧ WarpFee a b R P⁻¹ F P

end

class Moment : Prop where
  joinLogs [Scale] {w z : Reel} :
    Logs w → Logs z → w.adjacent z →
    (∀ x : RepresentativeSequence R3, Rapid fun i => w.J i (w.b i) (x i) - z.J i (z.a i) (x i)) →
    Logs (w.join z)
  joinFees [Scale] {w z : Reel} {P : ℝ} {ν σ : 𝓡} :
    Fees w P ν σ → Fees z P ν σ → w.adjacent z →
    Fees (w.join z) P ν σ
  /-- Ambient warp ⇒ readout warp, **with the same rates**. -/
  collect [Scale] {w : Reel} {a b : Hyper ℝ} {P R : ℝ} {r : RepresentativeSequence ℝ}
      {ν σ : 𝓡} {H : Hyper ℝ → AsymptoticVector3 → AsymptoticVector3} :
    Logs w → Fees w P ν σ →
    Hyper.mk w.a = a → Hyper.mk w.b = b → Short a b → Terms P R r →
    Copies a b w.H H → Warp a b R P⁻¹ H →
    Receipt a b (w.echo r) P R

/-! ## Some costs -/

variable [Scale]

variable {P Q : ℝ}

namespace Fee

variable {u v : RepresentativeSequence ℝ}

theorem ofRep {x : 𝓡} (h : Represents u x) : Fee u ‖x‖ := ⟨x, h, le_rfl⟩

theorem bound (h : Fee u P) {x : 𝓡} (hx : Represents u x) : ‖x‖ ≤ P := by
  obtain ⟨_, hx', he⟩ := h
  rwa [hx.eq hx']

theorem vec {v : RepresentativeSequence R3}
    (h : Fee (fun i => ‖v i‖) P) {y} (hy : VRep v y) : ‖y‖ ≤ P := by
  simpa [norm_cmag] using h.bound hy.rep.cmag

theorem poly (h : Fee u P) : PolyGrowth u := h.choose_spec.1.poly

theorem nonneg (h : Fee u P) : 0 ≤ P := (norm_nonneg _).trans h.choose_spec.2

theorem mono (h : Fee u P) (hle : P ≤ Q) : Fee u Q :=
  ⟨_, h.choose_spec.1, h.choose_spec.2.trans hle⟩

theorem of_abs_le (h : Fee v P) (hle : Ev i, |u i| ≤ |v i|) : Fee u P := by
  have r := DCol.represents_lift (h.poly.mono (x := u) hle)
  exact (ofRep r).mono ((norm_le_norm_of_abs_le_abs (r.abs.le h.choose_spec.1.abs hle)).trans
    h.choose_spec.2)

theorem of_norm_le {X : Type} [SeminormedAddCommGroup X] {w : RepresentativeSequence X}
    (h : Fee v P) (hle : Ev i, ‖w i‖ ≤ v i) :
    Fee (fun i => ‖w i‖) P :=
  h.of_abs_le (hle.mono fun _ e => by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact e.trans (le_abs_self _))

theorem fixed (c : ℝ) : Fee (fun _ => c) 1 :=
  (ofRep (represents_fixed c)).mono (norm_fixed_le _)

theorem power (α : ℝ) : Fee (scalePower α) (Real.exp α) :=
  (ofRep (represents_cpowN α)).mono (norm_cpowN α).le

theorem add (h : Fee u P) (g : Fee v Q) : Fee (fun i => u i + v i) (max P Q) := by
  obtain ⟨_, hu, hu'⟩ := h
  obtain ⟨_, hv, hv'⟩ := g
  exact (ofRep (hu.add hv)).mono ((IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max hu' hv'))

theorem mul (h : Fee u P) (g : Fee v Q) : Fee (fun i => u i * v i) (P * Q) := by
  refine (ofRep (h.choose_spec.1.mul g.choose_spec.1)).mono ?_
  rw [norm_mul]
  exact mul_le_mul h.choose_spec.2 g.choose_spec.2 (norm_nonneg _) h.nonneg

theorem const_mul (c : ℝ) (h : Fee u P) : Fee (fun i => c * u i) P :=
  ((fixed c).mul h).mono (one_mul _).le

end Fee

variable {w : Reel} {ν σ : 𝓡}

section
variable [KernelTheory]

omit [Scale] in
private theorem pick_bs {r : ℝ} (hr : 0 < r) (f : R3 → R3) (x) :
    ∃ y, ‖biotSavart r f x‖ ≤ 2 * (shellC 3 * newtonC) * r * ‖f y‖ := by
  by_contra! hn
  have hp : 0 < 2 * (shellC 3 * newtonC) * r :=
    mul_pos (mul_pos (by norm_num) (mul_pos shellC_pos newtonC_pos)) hr
  have hx : 0 < ‖biotSavart r f x‖ :=
    (mul_nonneg hp.le (norm_nonneg _)).trans_lt (hn x)
  have h := norm_biotSavart_local (x := x) hr (fun y _ => (le_div_iff₀' hp).mpr (hn y).le)
  rw [← mul_div_assoc, le_div_iff₀ hp] at h
  nlinarith [mul_pos hx hp]

theorem Fee.bs {r : RepresentativeSequence ℝ}
    {f : RepresentativeSequence (R3 → R3)} (h : Fee r Q) (hr : Ev i, 0 < r i)
    (hf : ∀ y : RepresentativeSequence R3, Fee (fun i => ‖f i (y i)‖) P)
      (x : RepresentativeSequence R3) :
    Fee (fun i => ‖biotSavart (r i) (f i) (x i)‖) (Q * P) := by
  obtain ⟨y, hy⟩ := Eventually.choice (hr.mono fun i hi => pick_bs hi (f i) (x i))
  exact ((h.const_mul _).mul (hf y)).of_norm_le hy

theorem Fees.echo {r : RepresentativeSequence ℝ} (h : Fees w P ν σ) (hl : Logs w)
    (hr : Ev i, r i ∈ Ioc 0 1)
    {t} (ht : w.At t) (x : RepresentativeSequence R3) :
    Fee (fun i => ‖w.echo r i (t i) (x i)‖) P := by
  have short : Fee r 1 := (Fee.fixed 1).of_abs_le (hr.mono fun _ he => by
    rw [abs_of_pos he.1, abs_one]; exact he.2)
  have bs₁ := (short.bs (hr.mono fun _ he => he.1)
    (f := fun i => w.J i (t i)) (fun y => h.vort t y ht) x).mono (one_mul _).le
  suffices bs₂ : Fee (fun i => ‖biotSavart (w.L i) (w.J i (t i)) (x i)‖) P from
    ((bs₂.add bs₁).mono (max_le le_rfl le_rfl)).of_norm_le
      (holds_of_all fun _ => norm_sub_le ..)
  refine ((((h.vel t x ht).add (h.ambient t x ht)).const_mul 2).mono
    (max_le le_rfl le_rfl)).of_norm_le ?_
  filter_upwards [hl.rolls, ht] with i hw hi
  let y := biotSavart (w.L i) (w.J i (t i)) (x i)
  have ha := (hw.bounds _ hi).2.1
  have he : w.vel i (t i) (x i) - w.H i (t i) (x i) = w.σ i (t i) • y :=
    add_sub_cancel_left _ _
  have hn := norm_sub_le (w.vel i (t i) (x i)) (w.H i (t i) (x i))
  rw [he, norm_smul, Real.norm_of_nonneg (by linarith)] at hn
  change ‖y‖ ≤ _
  linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg y)]

end

/-! ## Spending and receiving -/

omit [Scale] in
theorem raw_Ico {t a b : RepresentativeSequence ℝ} :
    Hyper.mk t ∈ Ico (Hyper.mk a) (Hyper.mk b) ↔ (Ev i, t i ∈ Ico (a i) (b i)) := by
  simp only [mem_Ico]
  constructor <;> intro h <;> transfer i [h] <;> exact h

variable {a b : Hyper ℝ} {R : ℝ} {r : RepresentativeSequence ℝ}
variable {u : RepresentativeSequence (Field)} {F G : Hyper ℝ → AsymptoticVector3 → AsymptoticVector3}

theorem Copies.unique (h : Copies a b u F) (g : Copies a b u G) :
    EqOn F G (Ico a b) := by
  intro t ht
  funext X
  obtain ⟨x, hx⟩ := VRep.exists_rep X
  rw [← Hyper.mk_seq t] at ht ⊢
  exact (h ht hx).eq (g ht hx)

theorem Receipt.use (h : Receipt a b u P R) (g : Copies a b u F) :
    WarpFee a b R P⁻¹ F P := by
  obtain ⟨_, old, price⟩ := h.paid
  exact price.congr h.span (g.unique old)

theorem Terms.slow (h : Terms P R r) : R ≤ 1 :=
  (le_mul_of_one_le_right h.rate.le (one_le_pow₀ h.pay.le)).trans h.small.le

theorem Terms.radius {P R α : ℝ}
    (hp : 1 < P) (hr : 0 < R) (hs : R * P ^ 20000 < 1)
    (h0 : 0 ≤ α) (hα : Real.exp α ≤ P) :
    Terms P R (scalePower α)⁻¹ :=
  ⟨hp, hr, hs, holds_of_all (fun i =>
    ⟨inv_pos.mpr (scalePower_pos _ _), inv_le_one_of_one_le₀ (one_le_scalePower h0 i)⟩),
    by rw [inv_inv]; exact (Fee.power _).mono hα⟩

theorem ambient_warp {G : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {S M : ℝ}
    (d : Short a b) (hr : R ∈ Icc 0 S)
    (reg : Regular (Function.uncurry G))
    (jet : ∀ z, JetBound {v | ‖v‖ ≤ S} (Function.uncurry G) z M) :
    Warp a b R S (fun t => G t.col) := by
  refine ⟨M, warpFee_mk d.toSpan (F := Function.uncurry G) (by intros; rfl)
    (reg.ni.mono (subset_univ _)) (reg.mono (subset_univ _)) (fun t ht x => (jet _).mono_set ?_)⟩
  rintro v ⟨hv, hv'⟩
  exact max_le (le_trans hv ((d.tiny_le hr.1 (Ioo_subset_Icc_self ht)).trans hr.2)) hv'

theorem WarpFee.slice {S : ℝ} {x : AsymptoticVector3}
    (h : WarpFee a b R S F P) (hr : 0 ≤ R) (hs : 0 ≤ S) :
    SilkFee a b R (fun t => F t x) P := by
  constructor
  · exact fun ht => h.pay ht x
  · exact h.ni.comp (NearlyInternalOn.id.prod (NearlyInternalOn.const x)) (fun _ ht => ⟨ht, trivial⟩)
  · exact h.reg.comp (RegularOn.id.prod (RegularOn.const x)) (fun _ ht => ⟨ht, trivial⟩)
  · intro t ht
    have e : 0 ∈ taps a b R t := by rw [taps, mem_ofPred, norm_zero]; exact tiny_nonneg hr
    exact (h.jet ht x).comp (f := fun y => (y, x))
      ((PositiveOrderJetBound.id e Subset.rfl).prod
        (PositiveOrderJetBound.const x (Q := {v | ‖v‖ ≤ S})
      (by simpa)))

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
