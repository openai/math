module

public import OAI.NumberTheory.BSD.C11.H.Dimension.Sign
public import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.BSD.C11.Tag.Basic

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter

namespace OAI.NumberTheory.BSD.C11.Tape
open G

section Algebra
variable {X : Type*} [Add X] (L : RawMean X)

private def delta : RawMean X :=
  show _ →ₗ[ℝ] ℝ from
  { toFun := fun p => L (fun x => L fun y => p (x+y) - p x - p y)
    map_add' := by intros; simp only [Pi.add_apply, RawMean.sub, RawMean.add]; ring
    map_smul' := by
      intros
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
        ← mul_sub, RawMean.cmul] }

private theorem delta_def (p) :
    delta L p = L (fun x => L fun y => p (x+y) - p x - p y) := rfl

private def Additive (f : X → ℝ) := ∀ x y, f (x+y) = f x + f y

variable {f g h k : X → ℝ}

private theorem delta_one (hf : Additive f) : delta L f = 0 := by
  unfold Additive at hf
  simp only [delta_def, hf, add_sub_cancel_left, sub_self, RawMean.zero]

private theorem delta_two (hf : Additive f) (hg : Additive g) :
    delta L (fun x => f x * g x) = 2 * L f * L g := by
  have e (x y) :
      f (x+y) * g (x+y) - f x * g x - f y * g y = f x * g y + g x * f y := by
    rw [hf, hg]
    ring
  simp only [delta_def, e, RawMean.add, RawMean.cmul, RawMean.mulc]
  ring

private theorem delta_three (hf : Additive f) (hg : Additive g) (hh : Additive h)
    (eg : L g = 0) (eh : L h = 0) :
    delta L (fun x => f x * (g x * h x)) = 2 * L f * L (fun x => g x * h x) := by
  have e (x y) :
      f (x+y)*(g (x+y)*h (x+y)) - f x*(g x*h x) - f y*(g y*h y) =
        f x*(g y*h y) + g x*(f y*h y) + h x*(f y*g y) +
        g x*h x*f y + f x*h x*g y + f x*g x*h y := by
    rw [hf, hg, hh]
    ring
  simp only [delta_def, e, RawMean.add, RawMean.cmul, RawMean.mulc, eg, eh]
  ring

private theorem delta_four (hf : Additive f) (hg : Additive g)
    (hh : Additive h) (hk : Additive k)
    (ef : L f = 0) (eg : L g = 0) (eh : L h = 0) (ek : L k = 0) :
    delta L (fun x => f x * g x * (h x * k x)) =
      2 * (L (fun x => f x*g x) * L (fun x => h x*k x) +
        L (fun x => f x*h x) * L (fun x => g x*k x) +
        L (fun x => f x*k x) * L (fun x => g x*h x)) := by
  have e (x y) :
      f (x+y)*g (x+y)*(h (x+y)*k (x+y)) - f x*g x*(h x*k x) - f y*g y*(h y*k y) =
        f x*g x*(h y*k y) + h x*k x*(f y*g y) +
        f x*h x*(g y*k y) + g x*k x*(f y*h y) +
        f x*k x*(g y*h y) + g x*h x*(f y*k y) +
        f x*(g y*h y*k y) + g x*(f y*h y*k y) +
        h x*(f y*g y*k y) + k x*(f y*g y*h y) +
        g x*h x*k x*f y + f x*h x*k x*g y +
        f x*g x*k x*h y + f x*g x*h x*k y := by
    rw [hf, hg, hh, hk]
    ring
  simp only [delta_def, e, RawMean.add, RawMean.cmul, RawMean.mulc,
    ef, eg, eh, ek, zero_mul, mul_zero, add_zero]
  ring

end Algebra

section Polynomial

private def g (i j : Fin 2) (s : Stats) := s.1.g i j
private def t (i j : Fin 2) (s : Stats) := s.1.T i j
private def tr (s : Stats) := s.2.1
private def sumsq (s : Stats) := s.2.2

private theorem ag (i j) : Additive (g i j) := fun _ _ => rfl
private theorem at' (i j) : Additive (t i j) := fun _ _ => rfl
private theorem atr : Additive tr := fun _ _ => rfl
private theorem asq : Additive sumsq := fun _ _ => rfl

private def cov (c : ℝ) (i j k l : Fin 2) :=
  c / 2 * ((if i = k then 1 else 0) * (if j = l then 1 else 0)
         + (if i = l then 1 else 0) * (if j = k then 1 else 0))

private theorem det_eq (s : Stats) :
    s.1.T.det = t 0 0 s*t 1 1 s - t 0 1 s*t 0 1 s := by
  rw [Herm.det_eq, Matrix.det_fin_two, s.1.T.symm 1 0]
  rfl

private structure Moments (c : ℝ) (L : RawMean Stats) : Prop where
  g0 (i j) : L (g i j) = 0
  t0 (i j) : L (t i j) = 0
  trace : L tr = c
  det : L (fun s => s.1.T.det) = 0
  cross (i j k l) : L (fun s => g i j s * t k l s) = cov c i j k l

namespace Moments

variable {c : ℝ} {L : RawMean Stats} (h : Moments c L)
include h

private theorem triple (i j) :
    delta L (fun s => tr s * (g i j s * t i j s)) = 2 * c * cov c i j i j := by
  rw [delta_three L atr (ag i j) (at' i j) (h.g0 ..) (h.t0 ..), h.trace, h.cross]

private theorem pair (β) :
    delta L (fun s => tr s * Plane.pair β s.1.g s.1.T) = 2*(2+β)*c^2 := by
  have e (s : Stats) :
      tr s * Plane.pair β s.1.g s.1.T =
        tr s * (g 0 0 s * t 0 0 s) + tr s * (g 1 1 s * t 1 1 s) +
          2*β * (tr s * (g 0 1 s * t 0 1 s)) := by
    unfold Plane.pair g t
    ring
  simp only [e, RawMean.add, RawMean.cmul, h.triple]
  norm_num [cov]
  ring

private theorem four_det (i j k l) :
    delta L (fun s => g i j s * g k l s * s.1.T.det) =
      2 * (cov c i j 0 0 * cov c k l 1 1 + cov c i j 1 1 * cov c k l 0 0 -
        2 * cov c i j 0 1 * cov c k l 0 1) := by
  have d := h.det
  simp only [det_eq, RawMean.sub, sub_eq_zero] at d
  simp only [det_eq, mul_sub, RawMean.sub]
  rw [delta_four L (ag i j) (ag k l) (at' 0 0) (at' 1 1) (h.g0 ..) (h.g0 ..)
    (h.t0 ..) (h.t0 ..),
    delta_four L (ag i j) (ag k l) (at' 0 1) (at' 0 1) (h.g0 ..) (h.g0 ..)
    (h.t0 ..) (h.t0 ..)]
  rw [d]
  simp only [h.cross]
  ring

private theorem penalty (β) :
    delta L (fun s => s.1.T.det * Plane.penalty β s.1.g) = (2+β)*c^2 := by
  have e (s : Stats) :
      s.1.T.det * Plane.penalty β s.1.g =
        g 0 0 s * g 1 1 s * s.1.T.det - β * (g 0 1 s * g 0 1 s * s.1.T.det) := by
    unfold Plane.penalty g
    ring
  simp only [e, RawMean.sub, RawMean.cmul, h.four_det]
  norm_num [cov]
  ring

private theorem drift (β k) : delta L (K β k) = (2 + β - 2*k) * c^2 := by
  change delta L (fun s => 2 * sumsq s + tr s * Plane.pair β s.1.g s.1.T -
      s.1.T.det * Plane.penalty β s.1.g - k * tr s^2) = _
  rw [RawMean.sub, RawMean.sub, RawMean.add, RawMean.cmul, RawMean.cmul, h.pair, h.penalty,
    delta_one L asq]
  simp only [sq]
  rw [delta_two L atr atr, h.trace]
  ring

end Moments
end Polynomial

section Doubling

variable {Ω X : Type*} [MeasurableSpace Ω]

private def pushMean (μ : Measure Ω) (f : Ω → X) : RawMean X :=
  show _ →ₗ[ℝ] ℝ from
  { toFun := fun p => rawMean μ (fun x => p (f x))
    map_add' := by intros; simp only [Pi.add_apply, RawMean.add]
    map_smul' := by
      intros
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, RawMean.cmul] }

private theorem delta_integral [Add X] [MeasurableSpace X] [MeasurableAdd₂ X]
    {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'}
    {f : Ω → X} {f' : Ω' → X} {p : X → ℝ}
    (mf : Measurable f) (mf' : Measurable f') (mp : Measurable p)
    (hi : Integrable (fun x => p (f x)) μ) (hi' : Integrable (fun x => p (f' x)) ν)
    (e : ν.map f' = (μ.prod μ).map (fun z => f z.1 + f z.2)) :
    delta (pushMean μ f) p = (∫ x, p (f' x) ∂ν) - 2 * ∫ x, p (f x) ∂μ := by
  let F (z : Ω × Ω) := f z.1 + f z.2
  have mF : Measurable F := (mf.comp measurable_fst).add (mf.comp measurable_snd)
  have h : Integrable p (ν.map f') :=
    (integrable_map_measure mp.aestronglyMeasurable mf'.aemeasurable).mpr hi'
  rw [e] at h
  have ip : Integrable (fun z => p (F z)) (μ.prod μ) :=
    (integrable_map_measure mp.aestronglyMeasurable mF.aemeasurable).mp h
  rw [← integral_map mf'.aemeasurable mp.aestronglyMeasurable, e]
  rw [show (fun z : Ω × Ω => f z.1 + f z.2) = F from rfl,
    integral_map mF.aemeasurable mp.aestronglyMeasurable, ← raw_prod_eq ip, ← raw_eq hi]
  change (rawMean μ).prod (rawMean μ) (fun z => p (F z) - p (f z.1) - p (f z.2)) = _
  rw [RawMean.sub, RawMean.sub, raw_prod_fst (fun x => p (f x)), raw_prod_snd (fun x => p (f x))]
  ring

end Doubling

variable {a : ℕ}

private def amount (a : ℕ) (ι : Type*) [Fintype ι] : ℝ :=
  (a:ℝ) * Fintype.card ι

private def drift (a : ℕ) : ℝ := 2 + (a:ℝ)⁻¹ - 2 * weight a

private theorem drift_neg (ha : 0 < a) : drift a < 0 := by
  unfold drift weight
  have ha' : 0 < (a:ℝ) := by positivity
  have hd : 0 < 4*(a:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < 4*a by omega))
  rw [mul_add, ← mul_div_assoc, inv_eq_one_div]
  have h : 1/(a:ℝ) < (2*2)/(4*(a:ℝ)-1) := (div_lt_div_iff₀ ha' hd).mpr (by linarith)
  linear_combination h

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def cost (a : ℕ) (μ : Measure (Tape ι)) :=
  (∫ x, potential a x ∂μ) / amount a ι

omit [DecidableEq ι] in
private theorem amount_ge [Nonempty ι] (ha : 0 < a) : 1 ≤ amount a ι := by
  unfold amount
  exact_mod_cast (show 1 ≤ a * Fintype.card ι from Nat.mul_pos ha Fintype.card_pos)

variable {μ : Measure (Tape ι)} [IsProbabilityMeasure μ]

private theorem Quality.moments (h : Quality a μ) :
    Moments (amount a ι) (pushMean μ stats) where
  g0 := h.tagLaw.raw_g_entry
  t0 := h.tagLaw.raw_T_entry
  trace := (raw_eq (h.memLp_trace.integrable (by norm_num))).trans h.mean_trace
  det := h.tagLaw.raw_det
  cross := h.tagLaw.raw_cross_entry

private theorem decrease_aux (ha : 0 < a) {c x y : ℝ} (hc : 1 ≤ c)
    (e : y - 2*x = drift a * c^2) :
    y / (2*c) ≤ x / c + drift a / 2 := by
  have hc' := one_pos.trans_le hc
  have h : drift a * c ≤ drift a := by
    simpa only [mul_one] using
      mul_le_mul_of_nonpos_left hc (drift_neg ha).le
  field_simp
  linear_combination e + c*h

private theorem decrease [Nonempty ι] {ν : Measure (Tape (ι ⊕ ι))}
    (ha : 0 < a) (h : Quality a μ) (h' : Quality a ν)
    (e : ν.map stats = (μ.prod μ).map (fun z => z.1.stats + z.2.stats)) :
    cost a ν ≤ cost a μ + drift a / 2 := by
  unfold cost
  have am : amount a (ι ⊕ ι) = 2 * amount a ι := by simp [amount]; ring
  rw [am]
  refine decrease_aux ha (amount_ge ha) ?_
  exact (delta_integral continuous_stats.measurable continuous_stats.measurable
    (continuous_K (a:ℝ)⁻¹ (weight a)).measurable
    h.integrable_potential h'.integrable_potential e).symm.trans (h.moments.drift _ _)

end

public abbrev Laws :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι], Measure (Tape ι)

public structure Calibrated (a : ℕ) (μ : Laws) : Prop where
  prob (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsProbabilityMeasure (μ ι)
  quality (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Quality a (μ ι)
  sub {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (e : κ ↪ ι) : (μ ι).map (fun x => x.gram.minor e) = (μ κ).map gram
  pair (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (μ (ι ⊕ ι)).map (fun x => (x.gram.left,x.gram.right)) =
      ((μ ι).map gram).prod ((μ ι).map gram)
  double (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (μ (ι ⊕ ι)).map stats = ((μ ι).prod (μ ι)).map (fun z => z.1.stats + z.2.stats)

namespace Calibrated

variable {μ : Laws} [Nonempty (Fin (4*a))] (h : Calibrated a μ)

private theorem pos (a : ℕ) [Nonempty (Fin (4*a))] : 0 < a := by
  have h : 0 < 4*a := Fin.pos'
  omega

include h

omit [Nonempty (Fin (4*a))] in
private theorem ae_sub {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (e : κ ↪ ι) {s : Set (Gram κ)} (hs : MeasurableSet s)
    (h0 : (μ κ).map gram s = 0) : ∀ᵐ x ∂μ ι, x.gram.minor e ∉ s := by
  have m : Measurable (fun x : Tape ι => x.gram.minor e) :=
    ((Gram.continuous_minor e).comp continuous_gram).measurable
  rw [← h.sub e, Measure.map_apply m hs] at h0
  rw [ae_iff]
  simp only [not_not]
  exact h0

private theorem lower
    (hb : (μ (Fin (4*a))).map gram {q | q.Definite} = 0)
    (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (n:ℝ) * (-(drift a / 2)) ≤ cost a (μ ι) := by
  induction n generalizing ι with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    refine div_nonneg ((h.quality ι).potential_nonneg (pos a) ?_)
      (zero_le_one.trans (amount_ge (pos a)))
    apply ae_all_iff.mpr
    intro e
    exact h.ae_sub e Gram.measurable_definite hb
  | succ n ih =>
    have := h.prob ι
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_eq_add_neg, sub_le_iff_le_add]
    exact (ih (ι ⊕ ι)).trans (decrease (pos a) (h.quality _) (h.quality _) (h.double _))

public theorem definite : (μ (Fin (4*a))).map gram {q | q.Definite} ≠ 0 := by
  intro he
  obtain ⟨n,hn⟩ := exists_nat_gt (cost a (μ Unit) / (-(drift a / 2)))
  have hd : 0 < -(drift a / 2) :=
    neg_pos.mpr (div_neg_of_neg_of_pos (drift_neg (pos a)) (by norm_num))
  exact ((div_lt_iff₀ hd).mp hn).not_ge (h.lower he n Unit)

public theorem chart : ∃ C : Gram.Chart (Fin (4*a)) a,
    0 < μ _ (gram ⁻¹' C.U) := by
  by_contra! hall
  let I := Fin (4*a)
  have := h.prob I
  let s : Set (Gram I) := {q | q.Definite}
  have freq : ∃ᵐ x ∂μ (I ⊕ I), x.gram.left.Definite ∧ x.gram.right.Definite := by
    let f (x : Tape (I ⊕ I)) := (x.gram.left,x.gram.right)
    have mf : Measurable f :=
      ((Gram.continuous_left.prodMk Gram.continuous_right).comp continuous_gram).measurable
    have ms : MeasurableSet s := Gram.measurable_definite
    apply frequently_ae_iff.mpr
    change μ _ (f ⁻¹' (s ×ˢ s)) ≠ 0
    rw [← Measure.map_apply mf (ms.prod ms), h.pair I, Measure.prod_prod]
    exact mul_ne_zero h.definite h.definite
  obtain ⟨C,hC⟩ := Gram.cover (Fintype.card_fin (4*a))
  have avoids : ∀ᵐ x ∂μ (I ⊕ I), ∀ n, x.gram.left ∉ (C n).U := by
    simp_rw [← Gram.minor_inl]
    apply ae_all_iff.mpr
    intro n
    apply h.ae_sub ⟨_,Sum.inl_injective⟩ (C n).mU
    rw [Measure.map_apply continuous_gram.measurable (C n).mU]
    exact nonpos_iff_eq_zero.mp (hall (C n))
  obtain ⟨x, ⟨hl,hr⟩, hv,hk,ha⟩ := (freq.and_eventually
    ((h.quality _).score.and ((h.quality _).rank.and avoids))).exists
  obtain ⟨y,hy⟩ := hv.realize hk (κ := I) (Fintype.card_fin _)
    (f := Sum.inl) (g := Sum.inr) (by simp)
    (by rw [Gram.minor_inl]; exact hl) (by rw [Gram.minor_inr]; exact hr)
  have hm := hy.minor Sum.inl
  rw [Gram.minor_inl] at hm
  obtain ⟨n,hn⟩ := hC _ _ hm hl
  exact ha n hn

end Calibrated
end OAI.NumberTheory.BSD.C11.Tape
