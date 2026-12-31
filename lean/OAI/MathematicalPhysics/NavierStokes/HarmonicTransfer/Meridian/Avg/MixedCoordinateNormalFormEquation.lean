module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.FilteredAlgebraForAveraging
import OAI.Analysis.AsymptoticField.StandardScale.Asymptotic
import OAI.Analysis.AsymptoticField.StandardScale.Inverse
import OAI.Analysis.AsymptoticField.OpenImage


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Avg
open NavierStokes Analysis.AsymptoticField Set Filter
open scoped FastNormed FastCol FastAv

variable [Scale]

section

/-- Oscillatory corrector. -/
def correct (L : Symb) := primitive (fun x => mean L x - L x)

variable (p : Params)

/-- λ-1 where λ scales the area coordinate in mixed variables. -/
def kick (f : Symb) (x : X) := p.δ * D eZ f x
def slide (f : Symb) (x : X) := x.2.1 * kick p f x
def rise (f : Symb) (x : X) := p.δ * (f x + x.2.1 * D eA f x)

/-- Map mixed to source coordinates. -/
def source (f : Symb) := push eA (slide p f)
/-- Map mixed to target coordinates. -/
def target (f : Symb) := push eZ (rise p f)

/-- Transformed stream evaluated in mixed variables (at the target point). -/
def mixed (P f : Symb) (x : X) :=
  (1 + kick p f x) * P (source p f x) + D eS f x + p.δ * D eT f x

def recoil (P f Q : Symb) (x : X) :=
  (pull eA (slide p f) P x - P x) + kick p f x * pull eA (slide p f) P x +
    p.δ * D eT f x - (pull eZ (rise p f) Q x - Q x)

def advance (P L : Symb) (x : X) :=
  P x + recoil p P (correct L) (mean L) x

/-- Residual: transformed stream agrees with the slow `Q` to
every order. Accuracy: and so with prescribed mean to order two. -/
structure Normal (P f Q : Symb) : Prop where
  gen : Order p 0 f
  origin : Origin f
  seam : Seam f
  stream : Order p 0 Q
  slow : Slow Q
  accuracy : Order p 2 (fun x => Q x - mean P x)
  residual : ∀ n, Order p n (fun x => mixed p P f x - Q (target p f x))

variable {p} {f g L M P Q R : Symb} {k : ℕ} {x : X}

namespace Order

theorem correction (h : Order p k L) : Order p k (correct L) := by
  refine (h.average.sub h).integrate (fun _ hx => ?_)
  rw [h.average.mean_sub h hx, mean_slow (slow_mean L) hx, sub_self]

theorem homological (h : Order p k L) (hx : x ∈ Ω) :
    D eS (correct L) x = mean L x - L x :=
  (h.average.sub h).fast_primitive hx

theorem correction_shape (ho : Origin L) : Origin (correct L) :=
  Origin.integrate (fun t => by rw [ho.average t, ho t, sub_self])

theorem correction_odd (h : Order p k L) (he : EvenS L) :
    OddS (correct L) := by
  refine (h.average.sub h).primitive_odd (fun x hx => ?_)
  dsimp only
  rw [he x hx]
  rfl

theorem kick_order (h : Order p k f) : Order p (k + 1) (kick p f) :=
  (h.diff ltZ).step

theorem slide_order (h : Order p k f) : Order p (k + 1) (slide p f) :=
  area.mul_left h.kick_order

theorem rise_order (h : Order p k f) : Order p (k + 1) (rise p f) :=
  (h.add (area.mul_left (h.diff ltA))).step

theorem recoil_order (hf : Order p 0 f) (hP : Order p 0 P) (hQ : Order p 0 Q) :
    Order p 1 (recoil p P f Q) :=
  (((hP.difference ltA hf.slide_order).add
    (hf.kick_order.mul (hP.shift ltA hf.slide_order))).add
    (hf.diff ltT).step).sub (hQ.difference ltZ hf.rise_order)

theorem advance_order (hP : Order p 0 P) (hL : Order p 0 L) :
    Order p 0 (advance p P L) :=
  hP.add (hL.correction.recoil_order hP hL.average).base

end Order

@[simp] theorem source_zero (p : Params) (f) (t) : source p f (t, 0) = (t, 0) := by
  simp [source, push, slide]

theorem Origin.target_zero (ho : Origin f) (p : Params) (t) :
    target p f (t, 0) = (t, 0) := by
  simp [target, push, rise, ho t]

theorem Origin.mixed_zero (ho : Origin f) (hP : Origin P) (hf : Order p 0 f) :
    Origin (mixed p P f) := by
  intro t
  simp [mixed, hP t, eS, eT, ho.time hf _ t]

theorem Order.residual_eq (hL : Order p 0 L) (P) (hx : x ∈ Ω) :
    mixed p P (correct L) x - mean L (target p (correct L) x) = advance p P L x - L x := by
  rw [mixed, hL.homological hx]
  unfold advance recoil source target pull
  ring

theorem Origin.step (hP : Origin P) (ho : Origin L) (hL : Order p 0 L) :
    Origin (advance p P L) := by
  intro t
  have h := hL.residual_eq P (origin_mem t)
  have hc := Order.correction_shape ho
  rw [hc.mixed_zero hP hL.correction t, hc.target_zero p t, ho.average t, ho t,
    sub_self, sub_zero] at h
  exact h.symm

/-! ## Contraction -/

namespace Order

theorem mean_change (h : Order p 0 L) (h' : Order p 0 M)
    (hd : Order p k (fun x => L x - M x)) :
    Order p k (fun x => mean L x - mean M x) :=
  hd.average.congr (fun _ hx => (h.mean_sub h' hx).symm)

theorem correct_change (h : Order p 0 L) (h' : Order p 0 M)
    (hd : Order p k (fun x => L x - M x)) :
    Order p k (fun x => correct L x - correct M x) := by
  refine hd.correction.congr (fun x hx => ?_)
  unfold correct primitive
  rw [← intervalIntegral_sub ((h.average.sub h).slice_on hx) ((h'.average.sub h').slice_on hx)]
  refine intervalIntegral_congr (fun s _ => ?_)
  simp only [slice, h.mean_sub h' (at_mem hx s)]
  ring

theorem diff_change (h : Order p 0 f) (h' : Order p 0 g)
    (hd : Order p k (fun x => f x - g x)) {d} (hl : Limited d) :
    Order p k (fun x => D d f x - D d g x) :=
  (hd.diff hl).congr (fun _ hx => ((h.regAt hx).cdr.dirDerivWithin_sub (h'.regAt hx).cdr d).symm)

theorem recoil_change (hf : Order p 0 f) (hg : Order p 0 g)
    (hP : Order p 0 P) (hQ : Order p 0 Q)
    (hd : Order p k (fun x => f x - g x))
    (he : Order p k (fun x => Q x - R x)) :
    Order p (k + 1) (fun x => recoil p P f Q x - recoil p P g R x) := by
  have hk : Order p (k + 1) (fun x => kick p f x - kick p g x) :=
    (hf.diff_change hg hd ltZ).step.congr (fun _ _ => (mul_sub ..).symm)
  have hs : Order p (k + 1) (fun x => slide p f x - slide p g x) :=
    (area.mul_left hk).congr (fun _ _ => (mul_sub ..).symm)
  have hr : Order p (k + 1) (fun x => rise p f x - rise p g x) := by
    refine (hd.add (area.mul_left (hf.diff_change hg hd ltA))).step.congr (fun x _ => ?_)
    unfold rise
    ring
  have ha := hP.shift_pair ltA hf.slide_order hg.slide_order hs
  have hb := hQ.shift_pair ltZ hf.rise_order hg.rise_order hr
  have hc := he.difference ltZ hg.rise_order
  rw [zero_add] at ha hb
  have hx := hk.mul (hP.shift ltA hf.slide_order)
  have hy := hg.kick_order.base.mul_left ha
  refine (((ha.add (hx.add hy)).add (hf.diff_change hg hd ltT).step).sub
    (hb.add hc)).congr (fun _ _ => ?_)
  simp only [recoil, pull]
  ring

theorem contraction (hP : Order p 0 P)
    (h : Order p 0 L) (h' : Order p 0 M)
    (hd : Order p k (fun x => L x - M x)) :
    Order p (k + 1) (fun x => advance p P L x - advance p P M x) :=
  (h.correction.recoil_change h'.correction hP h.average
    (h.correct_change h' hd) (h.mean_change h' hd)).congr
      (fun x _ => by simp [advance])

end Order

/-! ## First advance by parity -/

private theorem pull_mirror {d : X} (hd : d.1.2 = 0) (hl : Limited d)
    (hg : Order p k g) (ho : OddS g) (he : EvenS f) (hx : x ∈ Ω) :
    pull d g f (mirror x) = pull d (fun y => -g y) f x := by
  unfold pull push
  rw [ho x hx, ← mirror_add _ _ (by simp [hd])]
  exact he _ (hg.neg.push_mem hl hx)

namespace Order

theorem mean_recoil (hf : Order p 0 f) (hP : Order p 0 P) (hQ : Order p 0 Q)
    (ho : OddS f) (he : EvenS P) (he' : EvenS Q) :
    Order p 2 (mean (recoil p P f Q)) := by
  have hT : OddS (D eT f) := ho.diff hf rfl
  have hA : OddS (D eA f) := ho.diff hf rfl
  have hZ : OddS (D eZ f) := ho.diff hf rfl
  have hk : OddS (kick p f) := fun x hx => by rw [kick, kick, hZ _ hx, mul_neg]
  have hs : OddS (slide p f) := fun x hx => by
    rw [slide, slide, hk _ hx, mul_neg]; rfl
  have hr : OddS (rise p f) := fun x hx => by
    rw [rise, rise, ho _ hx, hA _ hx, mul_neg, ← neg_add, mul_neg]; rfl
  have ha := hP.centered ltA hf.slide_order
  have hb := hQ.centered ltZ hf.rise_order
  have hc := hf.kick_order.mul ((hP.difference ltA hf.slide_order).sub
    (hP.difference ltA hf.slide_order.neg))
  refine (hf.recoil_order hP hQ).by_parity (((ha.add hc).sub hb).congr (fun x hx => ?_))
  unfold recoil
  rw [pull_mirror (by rfl) ltA hf.slide_order hs he hx,
    pull_mirror (by rfl) ltZ hf.rise_order hr he' hx, hk _ hx, hT _ hx, he _ hx, he' _ hx]
  ring

theorem mean_first (hP : Order p 0 P) (he : EvenS P) :
    Order p 2 (fun x => mean (advance p P P) x - mean P x) := by
  refine (hP.correction.mean_recoil hP hP.average (hP.correction_odd he) he
    (fun _ _ => rfl)).congr (fun x hx => ?_)
  unfold advance
  rw [hP.mean_add (hP.correction.recoil_order hP hP.average) hx]
  ring

end Order

/-! ## Solution modulo flat symbols -/

open Asymptotic

private theorem closed_shape (p : Params) : Closed Ω (fun f => Origin f ∧ Stable p f) := by
  have hor : Closed Ω Origin := by
    unfold Origin
    simpa only [mem_univ, true_implies] using (Closed.vanishing (Y := 𝓡) (a := fun t => (t, 0))
      .univ (by fun_prop) (fun t _ => origin_mem t))
  have eq {a : X → X} (ha : RegularOn a Ω) (hm : MapsTo a Ω Ω) :
      Closed Ω (fun f : Symb => ∀ x ∈ Ω, f (a x) = f x) :=
    Closed.equal openΩ ha.ni hm (b := id) (by fun_prop) (fun _ h => h)
  refine hor.and (Closed.and (eq (by fun_prop) (fun _ h => h))
    (Closed.and (eq (by fun_prop) (fun _ h => h)) ?_))
  by_cases h : p.stationary
  · simp only [h, true_implies]
    exact eq (by fun_prop) (fun _ h => h)
  · simp only [h, false_implies]
    exact Closed.const _

private theorem order_close (hr : RegularOn f Ω) (hs : Stable p f) (hg : Order p 0 g) :
    Order p k (fun x => f x - g x) ↔ Close Ω (p.δ ^ k) f g := by
  rw [close_iff aΩ hr hg.reg (pow_pos p.δ_pos k).ne', Params.δ, inv_pow, inv_inv]
  exact ⟨fun h x hx => h.bound hx, fun h =>
    ⟨hr.sub hg.reg, fun hu x hx => by rw [hs.inv hr hu hx, hg.inv hu hx], fun _ hx => h _ hx⟩⟩

/-- Completeness for sequences of symbols with order-improving increments. -/
theorem order_limit {s : ℕ → Symb}
    (hs : ∀ n, Order p 0 (s n)) (ho : ∀ n, Origin (s n))
    (hc : ∀ n, Order p n (fun x => s (n + 1) x - s n x)) :
    ∃ L, Order p 0 L ∧ Origin L ∧ ∀ n, Order p n (fun x => L x - s n x) := by
  obtain ⟨L, hL, ⟨ho', hst⟩, h⟩ := realize openΩ p.δ_pos p.small (closed_shape p)
    (fun n => (hs n).reg) (fun n => ⟨ho n, (hs n).stable⟩)
    (fun n => (order_close (hs _).reg (hs _).stable (hs n)).mp (hc n))
  have hdiff n := (order_close hL hst (hs n)).mpr (h n)
  exact ⟨L, ((hdiff 0).add (hs 0)).congr (fun x _ => (sub_add_cancel _ _).symm), ho', hdiff⟩

private theorem fixed_mod_flat (hP : Order p 0 P) (ho : Origin P) :
    ∃ L, Order p 0 L ∧ Origin L ∧ ∀ n, Order p n (fun x => advance p P L x - L x) := by
  let s (n : ℕ) := (advance p P)^[n] P
  have eq (n) : s (n + 1) = advance p P (s n) := Function.iterate_succ_apply' ..
  have hs n : Order p 0 (s n) := by
    induction n with
    | zero => exact hP
    | succ n ih => rw [eq]; exact hP.advance_order ih
  have hor n : Origin (s n) := by
    induction n with
    | zero => exact ho
    | succ n ih => rw [eq]; exact ho.step ih (hs n)
  have hc n : Order p n (fun x => s (n + 1) x - s n x) := by
    induction n with
    | zero => exact (hs _).sub (hs 0)
    | succ n ih =>
      have h := hP.contraction (hs _) (hs _) ih
      rwa [← eq, ← eq] at h
  obtain ⟨L, hL, ho', hd⟩ := order_limit hs hor hc
  refine ⟨L, hL, ho', fun n => ?_⟩
  have h := hP.contraction hL (hs n) (hd n)
  rw [← eq] at h
  exact ((h.sub (hd (n + 1))).lower (Nat.le_succ n)).congr fun x _ => by ring

theorem normal_form (hP : Order p 0 P) (ho : Origin P) (he : EvenS P) :
    ∃ f Q, Normal p P f Q := by
  obtain ⟨L, hL, ho', hd⟩ := fixed_mod_flat hP ho
  have h : Order p 1 (fun x => L x - P x) :=
    ((hL.correction.recoil_order hP hL.average).sub (hd 1)).congr fun x _ => by
      unfold advance; ring
  have h2 : Order p 2 (fun x => L x - advance p P P x) :=
    ((hP.contraction hL hP h).sub (hd 2)).congr fun x _ => by ring
  have h3 := hL.mean_change (hP.advance_order hP) h2
  exact ⟨correct L, mean L, {
    gen := hL.correction
    origin := Order.correction_shape ho'
    seam := primitive_seam _
    stream := hL.average
    slow := slow_mean L
    accuracy := (h3.add (hP.mean_first he)).congr fun x _ => by ring
    residual := fun n => (hd n).congr (fun _ => hL.residual_eq P) }⟩

end

variable {p : Params} {f : Symb} {x : X}

/-! ## Inverse of a small push -/

/-- Local inverses globalize: their neighborhoods include the monad,
and the map sends each monad into itself. -/
private theorem inverse {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [FiniteDimensional ℝ Y₀]
    [Model Y (fun _ => Y₀)] [ModelNorm Y (fun _ => Y₀)]
    {U : Set Y} (hu : OpenRep U) (hU : AOpen U) {F : Y → Y}
    (hr : RegularOn F U)
    (ha : ∀ x ∈ U, AvMapAt F x)
    (hn : ∀ x ∈ U, F x ≈ₛ x)
    (hd : ∀ x ∈ U, AvOnto (fderiv 𝓡 F x)) :
    ∃ G, RegularOn G U ∧ (∀ x ∈ U, AvMapAt G x) ∧ MapsTo G U U ∧
      LeftInvOn G F U ∧ RightInvOn G F U := by
  have loc x hx := av_inverse (ha x hx) (hd x hx)
  have hi : InjOn F U := by
    intro x hx y hy he
    obtain ⟨K, _, hk, _⟩ := loc x hx
    have hs : y ≈ₛ x := (hn y hy).symm.trans (he ▸ (hn x hx))
    have h := hs.mem hk
    rw [← of_aNhd hk, he]
    exact h
  let G := Function.invFunOn F U
  have hl : LeftInvOn G F U := hi.leftInvOn_invFunOn
  have hg x (hx : x ∈ U) : AvMapAt G x ∧ G x ∈ U ∧ F (G x) = x := by
    obtain ⟨K, hk, hx', h⟩ := loc x hx
    have hm : ∀ᶠ y in aNhd (F x), K y ∈ U := hk.tendsto (hU (by rwa [of_aNhd hx']))
    have he : G =ᶠ[aNhd (F x)] K := by
      filter_upwards [hm, h] with y hy e
      exact (congrArg G e).symm.trans (hl hy)
    refine ⟨(hn x hx).symm.mem (hk.congr he).eventually, ?_⟩
    rw [(hn x hx).symm.mem he]
    exact (hn x hx).symm.mem (hm.and h)
  have hreg := hr.leftInv hu (fun x hx => (hd x hx).bij) hl
  exact ⟨G, hreg.mono (fun x hx => ⟨G x, (hg x hx).2⟩),
    fun x hx => (hg x hx).1, fun x hx => (hg x hx).2.1, hl, fun x hx => (hg x hx).2.2⟩

theorem Order.near_zero (hf : Order p 1 f) (hx : x ∈ Ω) : f x ≈ₛ 0 := by
  have h := (VScale.arch.refl p.δ).mul (limited_real.mp (hf.bound hx).limited)
  rw [pow_one, Params.δ, ← mul_assoc, inv_mul_cancel₀ p.ne, one_mul, mul_one] at h
  exact anear_zero.mpr (fun hg => p.small (VScale.le.trans (v := .arch) hg h))

/-- Rank-one update by a row that is infinitesimal in ordinary comparisons. -/
private theorem Order.onto (hf : Order p 1 f) {d} (hd : Limited d) (hx : x ∈ Ω) :
    AvOnto (fderiv 𝓡 (push d f) x) := by
  let L := fderiv 𝓡 f x
  have h₀ : 1 + L d ≈ₛ 1 := by
    have h := (hf.diff hd).near_zero hx
    simpa only [ANear, D_eq, L, sub_zero, add_sub_cancel_left] using h
  have h₁ := h₀.mem (unit_eventually (VScale.arch.refl 1))
  intro v hv
  let c := (1 + L d)⁻¹ * L v
  have hc : c * (1 + L d) = L v :=
    mul_right_comm _ _ _ |>.trans (by rw [inv_mul_cancel₀ (ne_zero_arch_unit h₁), one_mul])
  have hl : Limited c := (limited_inv_of_unit h₁).mul ((hf.av hx).map.fderiv hv)
  refine ⟨_, hv.sub (hl.smul hd), ?_⟩
  unfold push
  rw [fderiv_fun_add differentiableAt_fun_id ((hf.regAt hx).diff.smul_const d),
    fderiv_smul_const (hf.regAt hx).diff, fderiv_fun_id]
  change v - c • d + L (v - c • d) • d = v
  rw [map_sub, map_smul, smul_eq_mul, ← hc, mul_add, add_sub_cancel_right,
    mul_one, sub_add_cancel]

/-- Inverse shift is again of order one. -/
theorem Order.unshift (hf : Order p 1 f) {d} (hd : Limited d) :
    ∃ g, Order p 1 g ∧ LeftInvOn (push d g) (push d f) Ω ∧
      RightInvOn (push d g) (push d f) Ω := by
  have hn x (hx : x ∈ Ω) : push d f x ≈ₛ x := by
    have h := (AvRegAt.id limited_zero).smul (.const hd)
    have h' : AvMapAt (fun t : 𝓡 => x + t • d) 0 := .add (.const _) h.map
    simpa [push] using tendsto_anear h'.tendsto (hf.near_zero hx)
  obtain ⟨G, hr, ha, hm, hl, hg⟩ :=
    inverse openΩ aΩ (hf.push_reg d) (fun _ => hf.push_av hd) hn (fun _ => hf.onto hd)
  have hi u (hu : Period p u) x (hx : x ∈ Ω) :
      G (x + timeVec u) = G x + timeVec u := by
    have e := hl (time_mem (hm hx) u)
    have h : push d f (G x + timeVec u) = x + timeVec u := by
      rw [push, hf.inv hu (hm hx), add_right_comm, ← push, hg hx]
    rwa [h] at e
  let g x := -f (G x)
  have hfn := hf.neg
  have ho : Order p 1 g := by
    refine ⟨hfn.reg.comp hr hm, fun {u} hu x hx => ?_,
      fun x hx => (ha x hx).thenAv (hfn.bound (hm hx))⟩
    unfold g
    rw [hi u hu x hx, hf.inv hu (hm hx)]
  have he x (hx : x ∈ Ω) : push d g x = G x := by
    unfold g
    rw [push, neg_smul, ← sub_eq_add_neg]
    exact sub_eq_iff_eq_add.mpr (hg hx).symm
  exact ⟨g, ho, fun _ hx => (he _ (hf.push_mem hd hx)).trans (hl hx),
    fun _ hx => by rw [he _ hx, hg hx]⟩

/-! ## Normal coordinates -/

/-- Insert a function of fast phase only. -/
def osc (b : 𝓡 → 𝓡) (x : X) := b x.1.2

/-- Strain and reported strain. -/
structure Fits (p : Params) (b d : 𝓡 → 𝓡) : Prop where
  initial : b 0 = 1
  ne : ∀ s, b s ≠ 0
  base : Order p 0 (osc b)
  baseInv : Order p 0 (fun x => (osc b x)⁻¹)
  gap : Order p 1 (fun x => osc b x - osc d x)
  gapInv : Order p 1 (fun x => (osc b x)⁻¹ - (osc d x)⁻¹)

/-- Solution and data for both directions of the coordinate change. -/
structure Lift (p : Params) (P : Symb) (b d : 𝓡 → 𝓡) where
  fits : Fits p b d
  smooth : Order p 0 P
  fixed : Origin P
  f : Symb
  Q : Symb
  normal : Normal p P f Q
  up : Symb
  upOrd : Order p 1 up
  takeBack : LeftInvOn (push eZ up) (target p f) Ω
  takeOut : RightInvOn (push eZ up) (target p f) Ω
  back : Symb
  backOrd : Order p 1 back
  giveBack : LeftInvOn (push eA back) (source p f) Ω
  giveOut : RightInvOn (push eA back) (source p f) Ω

variable {P : Symb} {b d : 𝓡 → 𝓡}

theorem exists_lift (h : Fits p b d)
    (hP : Order p 0 P) (ho : Origin P) (he : EvenS P) :
    Nonempty (Lift p P b d) := by
  obtain ⟨f, Q, hn⟩ := normal_form hP ho he
  obtain ⟨u, hu, hul, hur⟩ := hn.gen.rise_order.unshift ltZ
  obtain ⟨v, hv, hvl, hvr⟩ := hn.gen.slide_order.unshift ltA
  exact ⟨⟨h, hP, ho, f, Q, hn, u, hu, hul, hur, v, hv, hvl, hvr⟩⟩

def stretchX (b : 𝓡 → 𝓡) (x : X) : X :=
  (x.1, ((osc b x)⁻¹ * x.2.1, osc b x * x.2.2))
def undo (b : 𝓡 → 𝓡) (x : X) : X :=
  (x.1, (osc b x * x.2.1, (osc b x)⁻¹ * x.2.2))

namespace Fits

theorem stretch_mem (h : Fits p b d) (hx : x ∈ Ω) : stretchX b x ∈ Ω :=
  ((h.baseInv.mul Order.area).limited hx).prod ((h.base.mul Order.axial).limited hx)

theorem undo_mem (h : Fits p b d) (hx : x ∈ Ω) : undo b x ∈ Ω :=
  ((h.base.mul Order.area).limited hx).prod ((h.baseInv.mul Order.axial).limited hx)

theorem left (h : Fits p b d) (x) : undo b (stretchX b x) = x := by
  simp [undo, stretchX, osc, h.ne]

theorem right (h : Fits p b d) (x) : stretchX b (undo b x) = x := by
  simp [undo, stretchX, osc, h.ne]

theorem order_undo (h : Fits p b d) {k} (hf : Order p k f) :
    Order p k (fun x => f (undo b x)) := by
  have ha := h.base.mul Order.area
  have hz := h.baseInv.mul Order.axial
  have hr : RegularOn (undo b) Ω := .prod (.fst .id) (ha.reg.prod hz.reg)
  have hv x (hx : x ∈ Ω) : AvMapAt (undo b) x :=
    .prod (.fst .id) ((ha.av hx).prod (hz.av hx)).map
  refine ⟨hf.reg.comp hr (fun _ => h.undo_mem), ?_,
    fun _ hx => (hv _ hx).thenAv (hf.bound (h.undo_mem hx))⟩
  intro u hu x hx
  have e : undo b (x + timeVec u) = undo b x + timeVec u := by
    simp only [undo, h.base.inv hu hx]
    simp [timeVec]
  rw [e, hf.inv hu (h.undo_mem hx)]

theorem reported (h : Fits p b d) : Order p 0 (osc d) :=
  (h.base.sub h.gap.base).congr (fun x _ => by ring)

end Fits

@[simp] theorem pushZ (f : Symb) (x) :
    push eZ f x = (x.1, (x.2.1, x.2.2 + f x)) := by
  simp [push, eZ, spaceVec, Prod.ext_iff]

@[simp] theorem pushA (f : Symb) (x) :
    push eA f x = (x.1, (x.2.1 + f x, x.2.2)) := by
  simp [push, eA, spaceVec, Prod.ext_iff]

namespace Lift

variable (L : Lift p P b d)

/-- From effective into mixed. -/
def mid := push eZ L.up

/-- From effective to physical. -/
def forth (x) := stretchX b (source p L.f (L.mid x))
def scale (x) := (osc b x)⁻¹ * (1 + kick p L.f (L.mid x))
/-- From physical to effective. -/
def reverseX (x) := target p L.f (push eA L.back (undo b x))
/-- Effective stream, divided by `A`, in effective coordinates. -/
def eff (x) := mixed p P L.f (L.mid x)

theorem target_mem (hx : x ∈ Ω) : target p L.f x ∈ Ω :=
  L.normal.gen.rise_order.push_mem ltZ hx

theorem source_mem (hx : x ∈ Ω) : source p L.f x ∈ Ω :=
  L.normal.gen.slide_order.push_mem ltA hx

theorem mid_mem (hx : x ∈ Ω) : L.mid x ∈ Ω :=
  L.upOrd.push_mem ltZ hx

theorem mid_eq (x) : L.mid x = (x.1, (x.2.1, x.2.2 + L.up x)) := pushZ ..

theorem target_mid (hx : x ∈ Ω) : target p L.f (L.mid x) = x :=
  L.takeOut hx

theorem forth_mem (hx : x ∈ Ω) : L.forth x ∈ Ω :=
  L.fits.stretch_mem (L.source_mem (L.mid_mem hx))

theorem reverse_mem (hx : x ∈ Ω) : L.reverseX x ∈ Ω :=
  L.target_mem (L.backOrd.push_mem ltA (L.fits.undo_mem hx))

@[simp] theorem time_forth (x) : (L.forth x).1 = x.1 := by
  simp [forth, stretchX, source, mid]

@[simp] theorem time_reverse (x) : (L.reverseX x).1 = x.1 := by
  simp [reverseX, target, undo]

theorem left (hx : x ∈ Ω) : L.reverseX (L.forth x) = x := by
  rw [reverseX, forth, L.fits.left, L.giveBack (L.mid_mem hx), L.target_mid hx]

theorem right (hx : x ∈ Ω) : L.forth (L.reverseX x) = x := by
  have hu := L.fits.undo_mem hx
  rw [forth, reverseX, mid, L.takeBack (L.backOrd.push_mem ltA hu),
    L.giveOut hu, L.fits.right]

theorem mid_origin (t) : L.mid (t, 0) = (t, 0) := by
  have h := L.takeBack (origin_mem t)
  rw [L.normal.origin.target_zero] at h
  exact h

theorem forth_origin (t) : L.forth (t, 0) = (t, 0) := by
  simp [forth, L.mid_origin, stretchX]

theorem eff_origin : Origin L.eff := by
  intro t
  rw [eff, L.mid_origin, L.normal.origin.mixed_zero L.fixed L.normal.gen t]

theorem forth_seam (hx : x ∈ Ω) (hs : x.1.2 = 0) : L.forth x = x := by
  have e : atS x 0 = x := by simp [atS, ← hs]
  have h : L.f x = 0 := e ▸ (L.normal.seam x hx)
  have ha : D eA L.f x = 0 := e ▸ (L.normal.seam.space L.normal.gen (1, 0) x hx)
  have hz : D eZ L.f x = 0 := e ▸ (L.normal.seam.space L.normal.gen (0, 1) x hx)
  have ht : target p L.f x = x := by simp [target, rise, h, ha]
  have hm : L.mid x = x := (congrArg L.mid ht.symm).trans (L.takeBack hx)
  simp [forth, hm, source, slide, kick, hz, stretchX, osc, hs, L.fits.initial]

theorem forth_area (x) : (L.forth x).2.1 = x.2.1 * L.scale x := by
  simp only [forth, stretchX, source, pushA, slide, L.mid_eq, osc, scale]
  ring

theorem forth_axial (x) : (L.forth x).2.2 = osc b x * (x.2.2 + L.up x) := by
  simp [forth, stretchX, source, L.mid_eq, osc]

theorem scale_order : Order p 0 L.scale :=
  L.fits.baseInv.mul ((Order.const limited_one).add
    (L.normal.gen.kick_order.base.shift ltZ L.upOrd))

theorem scale_error : Order p 1 (fun x => L.scale x - (osc d x)⁻¹) :=
  (L.fits.gapInv.add (L.fits.baseInv.mul (L.normal.gen.kick_order.shift ltZ L.upOrd))).congr
    fun x _ => by unfold scale pull mid; ring

theorem area_order : Order p 0 (fun x => (L.forth x).2.1) :=
  (Order.area.mul L.scale_order).congr fun _ _ => L.forth_area _

theorem axial_order : Order p 0 (fun x => (L.forth x).2.2) :=
  (L.fits.base.mul (Order.axial.add L.upOrd.base)).congr fun _ _ => L.forth_axial _

theorem axial_error : Order p 1 (fun x => (L.forth x).2.2 - osc d x * x.2.2) :=
  ((L.fits.gap.mul Order.axial).add (L.fits.base.mul L.upOrd)).congr
    fun _ _ => by rw [L.forth_axial]; ring

theorem reverse_area : Order p 0 (fun x => (L.reverseX x).2.1) :=
  L.fits.order_undo ((Order.area.shift ltZ L.normal.gen.rise_order).shift ltA L.backOrd)

theorem reverse_axial : Order p 0 (fun x => (L.reverseX x).2.2) :=
  L.fits.order_undo ((Order.axial.shift ltZ L.normal.gen.rise_order).shift ltA L.backOrd)

theorem reverse_error_area : Order p 1 (fun x => (L.reverseX x).2.1 - osc d x * x.2.1) := by
  refine ((L.fits.gap.mul Order.area).add (L.fits.order_undo L.backOrd)).congr (fun _ _ => ?_)
  simp only [reverseX, target, pushZ, pushA, undo]
  ring

theorem reverse_error_axial : Order p 1 (fun x => (L.reverseX x).2.2 - (osc d x)⁻¹ * x.2.2) := by
  refine ((L.fits.gapInv.mul Order.axial).add (L.fits.order_undo
    (L.normal.gen.rise_order.shift ltA L.backOrd))).congr (fun _ _ => ?_)
  simp only [reverseX, target, pushZ, pushA, undo, pull]
  ring

theorem flat (n) : Order p n (fun x => L.eff x - L.Q x) := by
  refine ((L.normal.residual n).shift ltZ L.upOrd).congr (fun x hx => ?_)
  change _ = L.eff x - L.Q (target p L.f (L.mid x))
  rw [L.target_mid hx]

theorem eff_order : Order p 0 L.eff :=
  ((L.flat 0).add L.normal.stream).congr fun _ _ => (sub_add_cancel _ _).symm

end Lift

end HarmonicTransfer.Meridian.Avg

end

end OAI.MathematicalPhysics.NavierStokes
