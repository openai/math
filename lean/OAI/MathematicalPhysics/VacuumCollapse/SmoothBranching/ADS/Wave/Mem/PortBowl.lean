module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon

/-!
# Transverse normalization

Bowl changes of variables on profiles preserve the *sharp* frequency
bounds. Proof by testing on small analytic discs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Pack

section
variable [Zoom]

/-- A scalar arc of exact price p which varies slowly,
only swinging on an additional price s. -/
structure Swing (s p : ℝ) (a : K → K) : Prop where
  arc : Arc a
  exactAt (t : K) : t ∈ delta → ExactPrice p (a t)
  osc (t : K) : t ∈ delta → High (p+s) (a t - a 0)

namespace Swing
variable {s p q : ℝ} {a b : K → K}

theorem const {a : K} (h : ExactPrice p a) : Swing s p (fun _ => a) :=
  ⟨.const _, fun _ _ => h, by simp⟩

theorem atZero (h : Swing s p a) : ExactPrice p (a 0) :=
  h.exactAt _ zero_mem_delta

theorem mul (h : Swing s p a) (g : Swing s q b) : Swing s (p+q) (fun t => a t * b t) where
  arc := h.arc.mul g.arc
  exactAt _ ht := (h.exactAt _ ht).mul (g.exactAt _ ht)
  osc t ht := by
    rw [show a t * b t - a 0 * b 0 =
      a t * (b t - b 0) + (a t - a 0) * b 0 by ring]
    exact (((h.exactAt t ht).price.mul_high (g.osc t ht)).mono (by linarith)).add
      (((h.osc t ht).mul_price g.atZero.price).mono (by linarith))

theorem inv [ArcTheory] (h : Swing s p a) : Swing s (-p) (fun t => (a t)⁻¹) where
  arc := h.arc.inv (fun _ ht => (h.exactAt _ ht).price) h.atZero.low
  exactAt _ ht := (h.exactAt _ ht).inv
  osc t ht := by
    have et := h.exactAt t ht
    have e := h.atZero
    have nt := et.ne_zero
    have n := e.ne_zero
    rw [show (a t)⁻¹ - (a 0)⁻¹ = -((a t - a 0) * (a t * a 0)⁻¹) by field_simp; ring]
    exact ((h.osc t ht).mul_price (et.mul e).inv.price).neg.mono (by linarith)

theorem sqrt [ElemTheory] (h : Swing s p a) (hn : ∀ t ∈ delta, 0 ≤ a t) :
    Swing s (p/2) (fun t => (a t).sqrt) where
  arc := h.arc.sqrt h.atZero.low fun _ ht => (h.exactAt _ ht).price.sub h.atZero.price
  exactAt _ ht := (h.exactAt _ ht).sqrt (hn _ ht)
  osc t ht := by
    have nt := hn t ht
    have n := hn 0 zero_mem_delta
    have e : Low (p/2) ((a t).sqrt + (a 0).sqrt) :=
      (h.atZero.sqrt n).low.of_abs_le (by
        rw [abs_of_nonneg (K.sqrt_nonneg _)]
        exact (le_add_of_nonneg_left (K.sqrt_nonneg _)).trans (le_abs_self _))
    rw [show (a t).sqrt - (a 0).sqrt =
        (a t - a 0) * ((a t).sqrt + (a 0).sqrt)⁻¹ by
      rw [← div_eq_mul_inv, eq_div_iff e.ne_zero, mul_comm, ← sq_sub_sq,
        K.sq_sqrt nt, K.sq_sqrt n]]
    exact ((h.osc t ht).mul_price e.inv).mono (by linarith)

theorem abs [ElemTheory] (h : Swing s p a) : Swing s p (fun t => |a t|) := by
  simpa only [← pow_two, K.sqrt_sq_eq_abs, add_self_div_two] using
    (h.mul h).sqrt (fun _ _ => mul_self_nonneg _)

end Swing

namespace BowlCalc
variable {p q d : ℝ}

-- `d` is the price of the dilation *argument*, i.e. minus the
-- price of the width.

theorem band {s : K} (hs : ExactPrice (-d) s) (a : K) {u}
    (hu : PhaseBand p q u) : PhaseBand (p+d) (q-d) (a • qDil s u) where
  lifts :=
    (LiftsOn.const a).smul ((LiftsOn.const s⁻¹).smul
      (((LiftsOn.const s⁻¹).smul .id).post hu.lifts))
  support y h := by
    have hn : u (s⁻¹ • y) ≠ 0 := by
      intro e
      simp [qDil, e] at h
    have g := hs.price.smul (hu.support _ hn)
    rw [smul_inv_smul₀ hs.ne_zero] at g
    exact g.mono (by linarith)
  hol y _ hy hys :=
    (Arc.const a).smul <| (Arc.const s⁻¹).smul <|
      hu.hol (s⁻¹ • y) ((Arc.const _).smul hy) fun _ ht => mem_disc.mpr <| by
        rw [← smul_sub]
        exact (hs.inv.price.smul_high (mem_disc.mp (hys ht))).mono (by linarith)

variable [RibbonTheory]

theorem evalBand {u : K → Y → KC} (hu : ∀ t ∈ delta, PhaseBand p q (u t))
    (ua : Arc u) {y : K → Y} (ya : Arc y)
    (hy : ∀ t ∈ delta, High q (y t - y 0)) :
    Arc (fun t => u t (y t)) :=
  RibbonTheory.arc_eval_web (p := 0) (u := fun t _ => u t)
    (fun _ ht => Web.const (hu _ ht)) (fun _ => ua)
    (.const 0) (by simp) ya hy

theorem hol {r : ℝ} {u : Pattern KC}
    (hu : ∀ ψ, PhaseBand p q (u ψ))
    (hw : ∀ ψ, Hol u (disc r ψ)) (ψ : K) (y : Y) :
    Hol (Function.uncurry u) (disc r ψ ×ˢ disc q y) := by
  intro z za hz
  exact evalBand (u := fun t => u (z t).1) (fun _ _ => hu _)
    (hw ψ za.fst (fun _ ht => (hz ht).1))
    za.snd fun _ ht => by
      rw [← sub_sub_sub_cancel_right _ _ y]
      exact High.sub (hz ht).2 (hz zero_mem_delta).2

variable [ArcTheory]

theorem arc {s a : K → K} (hs : Swing (p+q) d s) (ha : Arc a)
    {u} (ua : Arc u) (hu : ∀ t ∈ delta, PhaseBand p q (u t)) :
    Arc (fun t => a t • qDil (s t) (u t)) := by
  intro y
  apply ha.smul
  have hs' := hs.inv
  apply hs'.arc.smul
  by_cases hy : Price (-p+d) y
  · exact evalBand hu ua (hs'.arc.smul (.const y)) fun _ ht => by
      rw [← sub_smul]
      exact ((hs'.osc _ ht).smul_price hy).mono (by linarith)
  · refine (Arc.const 0).congr fun t ht => Eq.symm (not_ne_iff.mp fun hn => hy ?_)
    have he := hs.exactAt t ht
    have g := he.price.smul ((hu t ht).support _ hn)
    rw [smul_inv_smul₀ he.ne_zero] at g
    exact g.mono (by linarith)

variable [ElemTheory]

theorem arcPair {β f : K → K} (hb : Swing (p+q) 0 β) (hf : Swing (p+q) d f)
    (hn : ∀ t ∈ delta, 0 < f t)
    {u} (ua : Arc u) (hu : ∀ t ∈ delta, PhaseBand p q (u t)) :
    Arc (fun t => qStd (β t) (f t) (u t)) ∧ Arc (fun t => qPhys (β t) (f t) (u t)) :=
  let hs := (hb.abs.mul hf).sqrt fun _ ht => mul_nonneg (abs_nonneg _) (hn _ ht).le
  let ha := hf.sqrt fun _ ht => (hn _ ht).le
  ⟨arc hs ha.arc ua hu, arc hs.inv ha.inv.arc ua hu⟩

variable {r b e : ℝ} {a : Bowl}

theorem arcWeb (h : a.Fit r b e) {u} (hu : Web r q p u)
    (e' : p+q = 2*(r-e)) (ψ : K)
    {z} (za : Arc z) (hz : Set.MapsTo z delta (disc r ψ)) :
    Arc (fun t => a.std u (z t)) ∧ Arc (fun t => a.phys u (z t)) :=
  have g : Swing (p+q) (2*b-2*e) (fun t => a.f (z t)) :=
    ⟨h.ribbon.hol ψ za hz, fun _ _ => (h.freq _).2, fun _ ht => by
      rw [e']
      apply h.osc
      rw [← sub_sub_sub_cancel_right _ _ ψ]
      exact High.sub (hz ht) (hz zero_mem_delta)⟩
  arcPair (.const h.beta) g (fun _ _ => (h.freq _).1)
    (fun y => (hu.ribbon y).hol ψ za hz)
    (fun _ _ => hu.band _)
end BowlCalc

variable {β f : K} {p q d : ℝ}

theorem qScale_pos (hb : β ≠ 0) (hf : 0 < f) : 0 < (|β| * f).sqrt :=
  K.sqrt_pos.mpr (mul_pos (abs_pos.mpr hb) hf)

section
variable {A R : Type} [Reps A R] {S : Set A}
  {b F : A → K} {u : A → Y → KC} {y : A → Y}

theorem liftsOn_resize {a s : A → K} (ha : LiftsOn a S) (hs : LiftsOn s S)
    (hn : ∀ x ∈ S, s x ≠ 0) (hy : LiftsOn y S)
    (hu : LiftsOn (Function.uncurry u) (S ×ˢ Set.univ)) :
    LiftsOn (fun x => a x • qDil (s x) (u x) (y x)) S :=
  let h := hs.inv hn
  ha.smul (h.smul (hu.comp (.pair .id (h.smul hy)) fun _ hx => ⟨hx, trivial⟩))

theorem liftsOn_qStd (hb : LiftsOn b S) (hf : LiftsOn F S)
    (hn : ∀ x ∈ S, b x ≠ 0 ∧ 0 < F x) (hy : LiftsOn y S)
    (hu : LiftsOn (Function.uncurry u) (S ×ˢ Set.univ)) :
    LiftsOn (fun x => qStd (b x) (F x) (u x) (y x)) S :=
  liftsOn_resize hf.sqrt (hb.abs.mul hf).sqrt
    (fun _ hx => (qScale_pos (hn _ hx).1 (hn _ hx).2).ne') hy hu

theorem liftsOn_qPhys (hb : LiftsOn b S) (hf : LiftsOn F S)
    (hn : ∀ x ∈ S, b x ≠ 0 ∧ 0 < F x) (hy : LiftsOn y S)
    (hu : LiftsOn (Function.uncurry u) (S ×ˢ Set.univ)) :
    LiftsOn (fun x => qPhys (b x) (F x) (u x) (y x)) S :=
  let h x hx := (qScale_pos (hn x hx).1 (hn x hx).2).ne'
  liftsOn_resize (hf.sqrt.inv (fun _ hx => (K.sqrt_pos.mpr (hn _ hx).2).ne'))
    ((hb.abs.mul hf).sqrt.inv h) (fun _ hx => inv_ne_zero (h _ hx)) hy hu
end

theorem qScale_exact (hb : ExactPrice 0 β) (hf : 0 < f) (he : ExactPrice (-2*d) f) :
    ExactPrice (-d) (|β| * f).sqrt := by
  simpa only [show (0+ -2*d)/2 = -d by ring] using
    (hb.abs.mul he).sqrt (mul_nonneg (abs_nonneg _) hf.le)

namespace BowlCalc

theorem bandStd (hb : ExactPrice 0 β) (hf : 0 < f) (he : ExactPrice (-2*d) f)
    {u} (hu : PhaseBand p q u) : PhaseBand (p+d) (q-d) (qStd β f u) :=
  band (qScale_exact hb hf he) _ hu

theorem bandPhys (hb : ExactPrice 0 β) (hf : 0 < f) (he : ExactPrice (-2*d) f)
    {u} (hu : PhaseBand p q u) : PhaseBand (p-d) (q+d) (qPhys β f u) := by
  rw [← sub_neg_eq_add, sub_eq_add_neg p]
  exact band (qScale_exact hb hf he).inv _ hu

theorem priceStd (hb : ExactPrice 0 β) (hf : 0 < f)
    {u} (hu : Price p u) : Price p (qStd β f u) := by
  intro y
  simp only [qStd, Pi.smul_apply, qDil, ← mul_smul]
  rw [K.sqrt_mul (abs_nonneg _), mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (K.sqrt_pos.mpr hf).ne', one_mul]
  exact ((hb.abs.sqrt (abs_nonneg _)).inv.price.smul (hu.apply _)).mono (by linarith)

theorem pricePhys (hb : ExactPrice 0 β) (hf : 0 < f)
    {u} (hu : Price p u) : Price p (qPhys β f u) := by
  intro y
  simp only [qPhys, Pi.smul_apply, qDil, inv_inv, ← mul_smul]
  rw [mul_comm, K.sqrt_mul (abs_nonneg _), mul_assoc,
    mul_inv_cancel₀ (K.sqrt_pos.mpr hf).ne', mul_one]
  exact ((hb.abs.sqrt (abs_nonneg _)).price.smul (hu.apply _)).mono (by linarith)

theorem stdPhys (hb : β ≠ 0) (hf : 0 < f) (u) : qStd β f (qPhys β f u) = u := by
  have hs := (qScale_pos hb hf).ne'
  funext y
  simp only [qStd, qPhys, Pi.smul_apply, qDil, inv_inv]
  rw [smul_inv_smul₀ hs, smul_comm _ f.sqrt⁻¹, inv_smul_smul₀ hs,
      smul_inv_smul₀ (K.sqrt_pos.mpr hf).ne']

theorem physStd (hb : β ≠ 0) (hf : 0 < f) (u) : qPhys β f (qStd β f u) = u := by
  have hs := (qScale_pos hb hf).ne'
  funext y
  simp only [qStd, qPhys, Pi.smul_apply, qDil, inv_inv]
  rw [inv_smul_smul₀ hs, smul_comm _ f.sqrt, smul_inv_smul₀ hs,
      inv_smul_smul₀ (K.sqrt_pos.mpr hf).ne']

variable [ArcTheory] [ElemTheory] [RibbonTheory] {r e : ℝ} {a : Bowl}

theorem stdWeb (h : a.Fit p r e) {u} (hu : CutWeb p r e u) :
    Web p (p-e) (p-e) (a.std u) := by
  have g (ψ) : PhaseBand (p-e) (p-e) (a.std u ψ) :=
    (bandStd (d := e-r) h.beta (h.freq ψ).1 (by
      rw [show -2*(e-r) = 2*r-2*e by ring]; exact (h.freq ψ).2)
      (hu.band ψ)).mono (by linarith) (by linarith)
  exact {
    periodic := by
      intro ψ k hk
      simp only [Bowl.std, Bowl.D, h.ribbon.periodic ψ hk, hu.periodic ψ hk]
    lifts := liftsOn_qStd (u := fun z : K × Y => u z.1)
      (.const _) (LiftsOn.id.fst.post h.ribbon.lifts)
      (fun _ _ => ⟨h.beta.ne_zero, (h.freq _).1⟩) LiftsOn.id.snd
      ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post hu.lifts)
    hol := hol g (fun ψ _ za hz => (arcWeb h hu (by ring) ψ za hz).1)
    support ψ := (g ψ).support
  }

theorem physWeb (h : a.Fit p r e) {u} (hu : Web p (p-e) (p-e) u) :
    CutWeb p r e (a.phys u) := by
  have g (ψ) : PhaseBand (p+r-2*e) (p-r) (a.phys u ψ) :=
    (bandPhys (d := e-r) h.beta (h.freq ψ).1 (by
      rw [show -2*(e-r) = 2*r-2*e by ring]; exact (h.freq ψ).2)
      (hu.band ψ)).mono (by linarith) (by linarith)
  exact {
    periodic := by
      intro ψ k hk
      simp only [Bowl.phys, Bowl.D, h.ribbon.periodic ψ hk, hu.periodic ψ hk]
    lifts := liftsOn_qPhys (u := fun z : K × Y => u z.1)
      (.const _) (LiftsOn.id.fst.post h.ribbon.lifts)
      (fun _ _ => ⟨h.beta.ne_zero, (h.freq _).1⟩) LiftsOn.id.snd
      ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post hu.lifts)
    hol := hol g (fun ψ _ za hz => (arcWeb h hu (by ring) ψ za hz).2)
    support ψ := (g ψ).support
  }

end BowlCalc
end

open BowlCalc in
theorem bowlOfUnitary [ArcTheory] [ElemTheory] [RibbonTheory]
    (unitary : ∀ [Zoom] {s}, 0 < s → ∀ {u v}, SoftZ u → SoftZ v →
      kip2 (qDil s u) (qDil s v) = kip2 u v) : BowlTheory where
  qStd_qPhys := stdPhys
  qPhys_qStd := physStd
  kip2_qStd hb hf _ _ hu hv := by
    rw [qStd, qStd, kip2_real_left, kip2_real_right, unitary (qScale_pos hb hf) hu hv,
      ← mul_smul, ← sq, K.sq_sqrt hf.le]
  kip2_qPhys hb hf _ _ hu hv := by
    rw [qPhys, qPhys, kip2_real_left, kip2_real_right,
      unitary (inv_pos.mpr (qScale_pos hb hf)) hu hv,
      ← mul_smul, ← sq, inv_pow, K.sq_sqrt hf.le]
  price_qStd := priceStd
  price_qPhys := pricePhys
  band_qStd := bandStd
  band_qPhys := bandPhys
  arc_pair _ h ba fa ua e :=
    arcPair ⟨ba, fun _ ht => (h _ ht).1, fun _ ht => by rw [zero_add]; exact (e _ ht).1⟩
      ⟨fa, fun _ ht => (h _ ht).2.2.1, fun _ ht => (e _ ht).2⟩
      (fun _ ht => (h _ ht).2.1) ua (fun _ ht => (h _ ht).2.2.2)
  std_web h g := stdWeb h g
  phys_web h g := physWeb h g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
