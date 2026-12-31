module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitudeHol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Two films, one bandwidth

Polar energy E and radiation time t are Fourier dual, with angular
variables y. A film has support and joint modulated smoothness
conditions (`FilmHol`). Here we prove the sharp exchange under
Fourier transform, as needed for ADS qpackwall.

Key simplification: `hol_prod` lets us separate angular from radial
tests. Angular smoothness of a film modulated by an angular phase
holds iff the same assertion holds on the other side: arcs of Fourier
pairs can be tested pointwise on either side. For each fixed angle,
modulated smoothness exchanges exactly with support.

This is convenient even though the carrier is frozen at the central
longitude of the box. The permitted frequency variation is
compatible with the angular product decomposition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc

variable [Zoom]

/-! ## Prices at a row scale -/

/-- Good row, with energy exponent `-2*b`. -/
structure Dial (p b : ℝ) (s : RayRow) : Prop extends RowGood p s where
  exact : ExactPrice (-2*b) (s.F 0)

variable {p b : ℝ} {s : RayRow}

theorem exists_dial (h : RowGood p s) : ∃ b, Dial p b s :=
  let ⟨b, _, _, hb⟩ := h.scale
  ⟨b, h, hb⟩

namespace Dial

variable (d : Dial p b s)
include d

theorem sep : p < 2*b := by linarith only [d.lower.lt d.exact.inv.low]
theorem le : b ≤ p := by linarith only [d.upper.le d.exact.low]
theorem pulse : 0 < p := d.toRowGood.width_pos
theorem pos : 0 < b := by linarith only [d.pulse, d.sep]

theorem fuel (φ : K) : ExactPrice (-2*b) (s.F φ) :=
  d.toRowGood.exactF d.exact φ
theorem turn (φ : K) : Price (-2*b) (s.G φ) :=
  d.toRowGood.priceG d.exact.price φ

theorem radial {x : K} :
    High p (x / s.F 0) ↔ High (p-2*b) x := by
  constructor
  · intro h
    have h' := h.mul_price d.exact.price
    rw [div_mul_cancel₀ _ d.exact.low.ne_zero] at h'
    exact h'.mono (by linarith)
  · intro h
    exact (h.div d.exact.low).mono (by linarith)

theorem offset {x : K} :
    Price (-p) (s.F 0 * x) ↔ Price (2*b-p) x := by
  constructor
  · intro h
    have h' := h.div d.exact.low
    rw [mul_div_cancel_left₀ _ d.exact.low.ne_zero] at h'
    exact h'.mono (by linarith)
  · intro h
    exact (d.exact.price.mul h).mono (by linarith)

theorem offset_high {x : K} (h : Price (-p) (s.F 0 * x)) : High 0 x :=
  (d.offset.mp h).high (sub_pos.mpr d.sep)

theorem energy {E φ : K} (h : Price (-p) (E - s.F φ)) : ExactPrice (-2*b) E := by
  simpa using (d.fuel φ).add (h.high (by linarith only [d.sep]))

theorem energy_pos {E φ : K} (h : Price (-p) (E - s.F φ)) : 0 < E := by
  have v := abs_lt.mp ((h.high (by linarith only [d.sep])).abs_lt (d.fuel φ).low)
  rw [abs_of_pos (d.positive φ)] at v
  linarith only [v.1]

end Dial

def Short (q : ℝ) (f : Film) : Prop :=
  ∀ t y, f (t, y) ≠ 0 → Price q t

theorem Short.mono {q : ℝ} {f : Film} (h : Short p f) (l : q ≤ p) :
    Short q f :=
  fun _ _ hn => (h _ _ hn).mono l

theorem short_polar (hs : RowGood p s) {f : Film} (hf : PolarTube p s f) :
    Short (-2*p) f :=
  let ⟨_, d⟩ := exists_dial hs
  fun _ _ h => (d.energy (hf.support _ _ _ h).1).price.mono (by linarith only [d.le])

theorem short_screen (hs : RowGood p s) {f : Film} (hf : ScreenTube p s f) :
    Short 0 f := by
  obtain ⟨_, d⟩ := exists_dial hs
  intro t y h
  simpa using (d.offset_high (hf.support _ _ _ h).1).price.add hs.time

/-! ## Phase changes -/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Module KC A] [IsScalarTower K KC A]
  [Prices A] [Arcs A] [Cart A] {P Q : K → K} {f : K → A}

theorem adjust_arc [ElemTheory]
    (h : Arc (fun t => KC.phase (P t) • f t))
    (a : Arc (fun t => Q t - P t))
    (v : ∀ t ∈ delta, Price 0 ((Q t - P t) - (Q 0 - P 0))) :
    Arc (fun t => KC.phase (Q t) • f t) :=
  ((a.phase v).smul' h).congr fun _ _ => by dsimp only; rw [← mul_smul, ← KC.phase_add, sub_add_cancel]

variable {X : Type} [Arcs X] {P Q : X → K} {f : X → A} {U : Set X}

theorem adjust [ElemTheory]
    (h : Hol (fun x => KC.phase (P x) • f x) U)
    (a : Hol (fun x => Q x - P x) U)
    (v : ∀ x ∈ U, ∀ y ∈ U, Price 0 ((Q x - P x) - (Q y - P y))) :
    Hol (fun x => KC.phase (Q x) • f x) U :=
  fun _ l m => adjust_arc (h l m) (a l m) fun _ ht => v _ (m ht) _ (m zero_mem_delta)

theorem demod [ElemTheory]
    (h : Hol (fun x => KC.phase (P x) • f x) U)
    (a : Hol P U)
    (v : ∀ x ∈ U, ∀ y ∈ U, Price 0 (P x - P y)) :
    Hol f U := by
  have b := adjust (Q := fun _ => 0) h ((Hol.const _).sub a) fun x hx y hy => by
    simpa only [zero_sub, neg_sub_neg] using v y hy x hx
  simpa only [KC.phase_zero, one_smul] using b

theorem adjust_const
    (h : Hol (fun x => KC.phase (P x) • f x) U)
    (c : K) (e : ∀ x, Q x = c + P x) :
    Hol (fun x => KC.phase (Q x) • f x) U :=
  ((Hol.const (KC.phase c)).smul' h).congr fun x _ => by rw [e, KC.phase_add, mul_smul]

end

/-! ## Product tests -/

/-- Angular variable, longitude and latitude coordinates. -/
abbrev Ang := K × K

/-- Radial slice of the film. -/
def reel (f : Film) (y : Ang) (t : K) : Hel := f (t, y)

def Radial (q : ℝ) (ω : K → K) (f : Film) : Prop :=
  ∀ (y : Ang) (t : K),
    Hol (fun x => KC.phase (ω y.1 * x) • reel f y x) (disc q t)

/-- Angular test fixed for both films. -/
def Angular (p : ℝ) (s : RayRow) (f : Film) : Prop :=
  ∀ (t : K) (y : Ang),
    Hol (fun x => KC.phase (-(s.G y.1 * x.1)) • reel f x t) (disc p y)

variable {f g : Film}

section

variable [ArcTheory] [ElemTheory]

private theorem product_test {q : ℝ} {ω : K → K} {c : K}
    (disc_eq : ∀ x, High p (x/c) ↔ High q x)
    (osc : ∀ a b, High p (a-b) → Price (-q) (ω a - ω b)) :
    FilmHol p s c ω f ↔ Angular p s f ∧ Radial q ω f := by
  simp only [FilmHol, Prod.forall, disc_eq]
  constructor
  · intro h
    constructor
    · rintro t ⟨φ, z⟩
      have h' : Hol (fun x : Ang => KC.phase (ω φ * t - s.G φ * x.1) • reel f x t)
          (disc p (φ, z)) :=
        fun c l m => @h t φ z (fun x => (t, c x)) ((Arc.const t).pair l) fun _ hr =>
          ⟨show High q (t-t) by simp, m hr⟩
      exact adjust_const h' (-(ω φ * t)) fun x => by dsimp; ring
    · rintro ⟨φ, z⟩ t
      have h' : Hol (fun x => KC.phase (ω φ * x - s.G φ * φ) • reel f (φ, z) x)
          (disc q t) :=
        fun c l m => @h t φ z (fun x => (c x, φ, z)) (l.pair (.const (φ, z))) fun _ hr =>
          ⟨m hr, show High p ((φ, z) - (φ, z)) by simp⟩
      exact adjust_const h' (s.G φ * φ) fun x => by dsimp; ring
  · rintro ⟨ha, hr⟩ t φ z
    refine hol_prod (S := disc q t) (T := disc p (φ, z)) ?_ ?_
    · intro x _
      exact adjust_const (ha x (φ, z)) (ω φ * x) fun _ => sub_eq_add_neg ..
    · intro y hy
      have hv := osc φ y.1 hy.fst.sub_symm
      change Hol (fun x => KC.phase (ω φ * x - s.G φ * y.1) • reel f y x) (disc q t)
      refine adjust (hr y t) (.sub (.sub (.mul (.const _) .id) (.const _))
        (.mul (.const _) .id)) ?_
      intro x hx x' hx'
      rw [show _ - _ = (ω φ - ω y.1) * (x-x') from by ring]
      exact (hv.mul (hx.sub_trans hx'.sub_symm).price).mono (by linarith)

theorem polar_test (d : Dial p b s) :
    FilmHol p s (s.F 0) (fun _ => -s.τ) f ↔
      Angular p s f ∧ Radial (p-2*b) (fun _ => -s.τ) f :=
  product_test (fun _ => d.radial) (by simp)

theorem screen_test (hs : RowGood p s) :
    FilmHol p s 1 s.F f ↔ Angular p s f ∧ Radial p s.F f :=
  product_test (by simp) fun _ _ h => hs.oscF h.price

end

section
variable [ElemTheory]

theorem plain {A : Type} [AddCommGroup A] [Module K A] [Module KC A]
    [IsScalarTower K KC A] [Prices A] [Arcs A] [Cart A] {f : Polar → A}
    {ω : K → K} {c : K} {d e : ℝ}
    (hf : FilmHol p s c ω f)
    (hω : ∀ φ, Price (-d) (ω φ))
    (hG : ∀ φ, Price (-d) (s.G φ))
    (hc : Low e c) (ht : p ≤ d-e) (hd : p ≤ d)
    (x : Polar) :
    Hol f (disc d x) := by
  refine demod ((hf x).mono (fun _ h => ⟨(h.fst.div hc).mono ht, h.snd.mono hd⟩))
    (.sub (.mul (.const _) Hol.id.fst) (.mul (.const _) Hol.id.snd.fst)) ?_
  intro y hy z hz
  have h := (hy.sub_trans hz.sub_symm).price
  rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  exact ((hω _ |>.mul h.fst).sub ((hG _).mul h.snd.fst)).mono (by linarith)

theorem plain_polar (hs : RowGood p s) (hf : PolarTube p s f) (x) :
    Hol f (disc (2*p) x) := by
  have hp := hs.width_pos
  have h : Price (-(2*p)) (s.F 0) := hs.upper.mono (by linarith)
  obtain ⟨_, d⟩ := exists_dial hs
  exact plain hf.hol (fun _ => hs.time.neg.mono (by linarith)) (hs.priceG h)
    d.exact.low (by linarith only [d.pos, hp]) (by linarith) _

theorem plain_screen (hs : RowGood p s) (hf : ScreenTube p s f) (x) :
    Hol f (disc (2*p) x) := by
  have hp := hs.width_pos
  have h : Price (-(2*p)) (s.F 0) := hs.upper.mono (by linarith)
  exact plain hf.hol (hs.priceF h) (hs.priceG h)
    ExactPrice.one.low (by linarith) (by linarith) _

end

theorem reel_soft {a : ℝ}
    (hf : ∀ x, Hol f (disc p x)) (lf : Lifts f) (sf : Short a f)
    (y) : SoftZ (reel f y) := by
  refine PhaseBand.softZ (p := -a) (q := p)
    ⟨(LiftsOn.id.pair (.const y)).post lf, ?_, ?_⟩
  · rw [neg_neg]
    exact fun _ => sf _ y
  · intro x c l m
    exact @hf (x, y) (fun t => (c t, y)) (l.pair (.const y)) fun _ ht =>
      show High p (_, y-y) from (m ht).pair (by simp)

theorem soft_polar [ElemTheory] (hs : RowGood p s) (hf : PolarTube p s f) (y) :
    SoftZ (reel f y) :=
  reel_soft (plain_polar hs hf) hf.lifts (short_polar hs hf) y

theorem soft_screen [ElemTheory] (hs : RowGood p s) (hf : ScreenTube p s f) (y) :
    SoftZ (reel f y) :=
  reel_soft (plain_screen hs hf) hf.lifts (short_screen hs hf) y

/-! ## Fourier pairs -/

def project (f : Film) : Film :=
  fun x => fourierZ (reel f x.2) x.1

def restore (g : Film) : Film :=
  fun x => fourierInvZ (reel g x.2) x.1

theorem card_k : Nat.card (Cart.Index K) = 1 := by
  change Nat.card Unit = _
  simp

theorem project_eq (f : Film) (t : K) (y) :
    project f (t, y) =
      (K.sqrt (2*K.pi))⁻¹ • ∫ᶻ x, KC.phase (-(t*x)) • f (x, y) := by
  simp only [project, fourierZ_apply, reel, pairZ_k, fourierScale, card_k, pow_one]

theorem restore_eq (g : Film) (E : K) (y) :
    restore g (E, y) =
      (K.sqrt (2*K.pi))⁻¹ • ∫ᶻ t, KC.phase (E*t) • g (t, y) := by
  simp only [restore, fourierInvZ_apply, reel, pairZ_k, fourierScale, card_k, pow_one]

theorem radiation_eq (r : KS3) (x : Rad) :
    radiation r x = project (polar r x) :=
  funext fun _ => (project_eq _ _ _).symm

theorem unradiation_eq (r : KS3) (g : Film) :
    unradiation r g = unpolar r (restore g) :=
  congrArg (unpolar _) (funext fun _ => (restore_eq _ _ _).symm)

/-- At each angle, two soft functions that are exact Fourier transforms. -/
structure Match (f g : Film) : Prop where
  left (y : Ang) : SoftZ (reel f y)
  ft (y : Ang) : fourierZ (reel f y) = reel g y

theorem match_project (h : ∀ y, SoftZ (reel f y)) : Match f (project f) :=
  ⟨h, fun _ => rfl⟩

theorem Match.forward (h : Match f g) :
    project f = g :=
  funext fun x => congrFun (h.ft x.2) x.1

variable [FourierTheory]

theorem match_restore (h : ∀ y, SoftZ (reel g y)) : Match (restore g) g :=
  ⟨fun y => (h y).fourierInvZ, fun y => (h y).fourierZ_fourierInvZ⟩

namespace Match

theorem ift (h : Match f g) (y : Ang) :
    fourierInvZ (reel g y) = reel f y := by
  rw [← h.ft, (h.left _).fourierInvZ_fourierZ]

theorem backward (h : Match f g) :
    restore g = f :=
  funext fun x => congrFun (h.ift x.2) x.1

theorem right (h : Match f g) (y : Ang) :
    SoftZ (reel g y) := by
  rw [← h.ft]
  exact (h.left _).fourierZ

theorem eq_iff (h : Match f g) (y z : Ang) :
    (∀ t, f (t, y) = f (t, z)) ↔ ∀ t, g (t, y) = g (t, z) := by
  constructor
  · intro e t
    exact congrFun (show reel g y = reel g z by rw [← h.ft, ← h.ft,
      show reel f y = reel f z from funext e]) t
  · intro e t
    exact congrFun (show reel f y = reel f z by rw [← h.ift, ← h.ift,
      show reel g y = reel g z from funext e]) t

theorem zero_iff (h : Match f g) (y : Ang) :
    (∀ t, f (t, y) = 0) ↔ ∀ t, g (t, y) = 0 := by
  constructor
  · intro e t
    change reel g y t = 0
    rw [← h.ft, show reel f y = fun _ => 0 from funext e, fourierZ_zero]
  · intro e t
    change reel f y t = 0
    rw [← h.ift, show reel g y = fun _ => 0 from funext e, fourierInvZ, fourierZ_zero]

theorem support_y (h : Match f g) (y : Ang) (P : Prop) :
    (∀ t, f (t, y) ≠ 0 → P) ↔ (∀ t, g (t, y) ≠ 0 → P) := by
  by_cases hp : P
  · simp [hp]
  · simpa only [hp, imp_false, not_ne_iff] using h.zero_iff y

end Match

/-! ## Angular smoothness -/

private theorem fft_arc {f g : K → K → Hel}
    (a : ∀ t ∈ delta, SoftZ (f t))
    (e : ∀ t ∈ delta, fourierZ (f t) = g t) :
    (∀ x, Arc (fun t => f t x)) ↔ ∀ x, Arc (fun t => g t x) := by
  rw [arc_iff_fourierZ (fun _ h => (a _ h).lifts) (fun _ h => (a _ h).boundSupportZ)]
  exact forall_congr' fun _ => ⟨fun h => h.congr fun _ ht => congrFun (e _ ht) _,
    fun h => h.congr fun _ ht => congrFun (e _ ht).symm _⟩

theorem arc_match {f g : K → Film}
    (h : ∀ t ∈ delta, Match (f t) (g t)) :
    Arc f ↔ Arc g := by
  have e (y : Ang) : (∀ x, Arc (fun t => reel (f t) y x)) ↔
      ∀ x, Arc (fun t => reel (g t) y x) :=
    fft_arc (fun _ ht => (h _ ht).left _) (fun _ ht => (h _ ht).ft _)
  exact ⟨fun a x => (e x.2).mp (fun _ => a (_, _)) x.1,
    fun a x => (e x.2).mpr (fun _ => a (_, _)) x.1⟩

theorem Match.angular_iff (h : Match f g) :
    Angular p s f ↔ Angular p s g := by
  have e (y : Ang) (x : K → Ang) :
      (∀ t, Arc (fun z => KC.phase (-(s.G y.1 * (x z).1)) • reel f (x z) t)) ↔
       ∀ t, Arc (fun z => KC.phase (-(s.G y.1 * (x z).1)) • reel g (x z) t) :=
    fft_arc
      (f := fun z t => KC.phase (-(s.G y.1 * (x z).1)) • reel f (x z) t)
      (g := fun z t => KC.phase (-(s.G y.1 * (x z).1)) • reel g (x z) t)
      (fun _ _ => (h.left _).const_smul _)
      (fun _ _ => funext fun t => by rw [fourierZ_smul, h.ft])
  exact ⟨fun a t y x l m => (e y x).mp (fun u => @a u y x l m) t,
    fun a t y x l m => (e y x).mpr (fun u => @a u y x l m) t⟩

/-! ## Radial smoothness -/

private theorem hol_mod_iff {q : ℝ} {l : K → Hel} (h : SoftZ l) (w : K) :
    (∀ t, Hol (fun x => KC.phase (w * x) • l x) (disc q t)) ↔
    ∀ ξ, fourierZ l ξ ≠ 0 → Price (-q) (ξ + w) := by
  let m := fun x => KC.phase (w * x) • l x
  have lm : Lifts m :=
    ((LiftsOn.const w).mul LiftsOn.id).phase.smul h.lifts
  have bm : BoundSupportZ m :=
    let ⟨_, a⟩ := h.boundSupportZ
    ⟨_, fun _ hn => a _ <| by intro e; apply hn; unfold m; rw [e, smul_zero]⟩
  have em (ξ : K) : fourierZ m ξ = fourierZ l (ξ-w) := by
    simpa only [m, pairZ_k] using fourierZ_modulate l w ξ
  rw [hol_iff_fourierZ lm bm]
  simp_rw [em]
  constructor
  · intro a ξ
    simpa only [add_sub_cancel_right] using a (ξ + w)
  · intro a ξ
    simpa only [sub_add_cancel] using a (ξ - w)

theorem Match.radial_polar_iff (h : Match f g) (d : Dial p b s) :
    Radial (p-2*b) (fun _ => -s.τ) f ↔
    ∀ (y : Ang) t, g (t, y) ≠ 0 → Price (-p) (s.F 0 * (t - s.τ)) := by
  refine forall_congr' fun y => ?_
  rw [hol_mod_iff (h.left y), h.ft, neg_sub]
  exact forall_congr' fun t => imp_congr_right fun _ => by
    rw [d.offset, sub_eq_add_neg t]

theorem Match.radial_screen_iff (h : Match f g) :
    Radial p s.F g ↔ ∀ (y : Ang) t, f (t, y) ≠ 0 → Price (-p) (t - s.F y.1) := by
  refine forall_congr' fun y => ?_
  rw [hol_mod_iff (h.right y)]
  have e (t : K) : fourierZ (reel g y) t = f (-t, y) := by
    rw [← h.ft, (h.left y).fourierZ_fourierZ]
    rfl
  simp_rw [e]
  constructor
  · intro a t ht
    simpa [sub_eq_add_neg, add_comm] using (a (-t) (by rwa [neg_neg])).neg
  · intro a t ht
    simpa [sub_eq_add_neg, add_comm] using (a (-t) ht).neg

/-! ## Lifting and prices of the transform -/

theorem price_project {a q : ℝ} (h : Lifts f) (s : Short q f) (c : Price a f) :
    Price (a+q) (project f) := by
  intro x
  have h' : Lifts (reel f x.2) := (LiftsOn.id.pair (.const _)).post h
  simpa only [project, card_k, Nat.cast_one, one_mul] using
    price_fourierZ h' (fun _ => s _ _) (p := a) (fun _ => c _) x.1

theorem price_restore {a q : ℝ} (h : Lifts g) (s : Short q g) (c : Price a g) :
    Price (a+q) (restore g) :=
  fun x => price_project h s c (-x.1, x.2)

section

variable {A R : Type} [Reps A R] {s : Set A} {f : A → Film} {q : ℝ}

theorem liftsOn_project (h : LiftPacket f s) (hf : ∀ a ∈ s, Short q (f a)) :
    LiftPacket (fun a => project (f a)) s :=
  liftsOn_fourierZ (s := Prod.fst ⁻¹' s) (f := fun a : A × Polar => reel (f a.1) a.2.2)
    (h.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd)) fun _ h => h.1)
    ⟨_, fun _ ha _ => hf _ ha _ _⟩ LiftsOn.id.snd.fst

theorem liftsOn_restore (h : LiftPacket f s) (hf : ∀ a ∈ s, Short q (f a)) :
    LiftPacket (fun a => restore (f a)) s :=
  (liftsOn_project h hf).comp (LiftsOn.id.fst.pair
    (LiftsOn.id.snd.fst.neg.pair LiftsOn.id.snd.snd)) fun _ h => h

end

theorem lifts_project {q : ℝ} (h : Lifts f) (hf : Short q f) :
    Lifts (project f) :=
  liftsOn_fourierZ (f := fun a => reel f a.2)
    ((LiftsOn.id.snd.pair LiftsOn.id.fst.snd).post h)
    ⟨_, fun _ _ _ => hf _ _⟩ LiftsOn.id.fst

theorem lifts_restore {q : ℝ} (h : Lifts f) (hf : Short q f) :
    Lifts (restore f) :=
  (LiftsOn.id.fst.neg.pair LiftsOn.id.snd).post (lifts_project h hf)

/-! ## Intertwining -/

variable [ElemTheory] [ArcTheory]

theorem Match.tube (h : Match f g) (hs : RowGood p s) :
    PolarTube p s f ↔ ScreenTube p s g := by
  obtain ⟨_, d⟩ := exists_dial hs
  constructor
  · intro h₁
    have z := (polar_test d).mp h₁.hol
    exact {
      lifts := h.forward ▸ lifts_project h₁.lifts (short_polar hs h₁)
      periodic := fun t φ z _ hi =>
        (h.eq_iff _ _).mp (fun _ => h₁.periodic _ φ z hi) t
      support := fun t φ v hn =>
        ⟨(h.radial_polar_iff d).mp z.2 _ _ hn,
          (h.support_y (φ, v) _).mp (fun _ h => (h₁.support _ _ _ h).2) t hn⟩
      hol := (screen_test hs).mpr ⟨h.angular_iff.mp z.1,
        h.radial_screen_iff.mpr fun _ _ h => (h₁.support _ _ _ h).1⟩ }
  · intro h₁
    have z := (screen_test hs).mp h₁.hol
    exact {
      lifts := h.backward ▸ lifts_restore h₁.lifts (short_screen hs h₁)
      periodic := fun t φ z _ hi =>
        (h.eq_iff _ _).mpr (fun _ => h₁.periodic _ φ z hi) t
      support := fun t φ v hn =>
        ⟨h.radial_screen_iff.mp z.2 _ _ hn,
          (h.support_y (φ, v) _).mpr (fun _ h => (h₁.support _ _ _ h).2) t hn⟩
      hol := (polar_test d).mpr ⟨h.angular_iff.mpr z.1,
        (h.radial_polar_iff d).mpr fun _ _ h => (h₁.support _ _ _ h).1⟩ }

end

/-! ## Returning from longitude coordinates

A spherical scalar supported near a rotated equator. To test for arcs,
we can lift the angular coordinate to the sheet of longitude around
an active point, within the same resolution disc. We record implications
for the physical WallTube and for angular valuations.
-/

open ZoomCalc Matrix

variable [Zoom]

theorem rot_back (r : KS3) (v : KS2) :
    KS2.rotate r (KS2.rotate r⁻¹ v) = v :=
  let h := Reads.rep r
  (h.ks2_rotate (h.ks3_inv.ks2_rotate (.rep v))).eq (.rep v)
    (.of_forall (by intro; rw [← S2.rotate_mul, mul_inv_cancel, S2.rotate_one]))

theorem back_rot (r : KS3) (v : KS2) :
    KS2.rotate r⁻¹ (KS2.rotate r v) = v := by
  simpa only [inv_inv] using rot_back r⁻¹ v

theorem krad_rotate_sub (r : KS3) (x y : KS2) :
    krad ((KS2.rotate r x).1 - (KS2.rotate r y).1) = krad (x.1-y.1) := by
  change krad (r.rotate *ᵥ x.1 - r.rotate *ᵥ y.1) = _
  rw [← mulVec_sub, krad_def, KS3.rotate_dot, krad_def]

theorem arc_rotate (r : KS3) {x : K → KS2} (hx : Arc x) :
    Arc (fun t => KS2.rotate r (x t)) := by
  apply KSph.arc_iff.mpr
  change Arc (fun t => r.rotate *ᵥ (x t).1)
  apply arc_pi_iff.mpr
  intro i
  change Arc (fun t => ∑ j, r.rotate i j * (x t).1 j)
  exact Arc.sum fun j _ => (Arc.const _).mul ((KSph.arc_iff.mp hx).apply j)

variable {p : ℝ}

/-- An angular arc in a small ball around `n` can be lifted with
the same resolution. Equatorial hypothesis at the center. -/
theorem lift_angle [ArcTheory] [ElemTheory] {r : KS3}
    (hp : 0 ≤ p) (n : KS2)
    (hn : High 0 ((KS2.rotate r⁻¹ n).1 2))
    {x : K → KS2} (hx : Arc x) (hw : Set.MapsTo x delta (kBall p n)) :
    ∃ y : K → Ang, ∃ a : Ang,
      Arc y ∧ Set.MapsTo y delta (disc p a) ∧
      ∀ t ∈ delta, lon r (y t).1 (y t).2 = x t := by
  let n' := KS2.rotate r⁻¹ n
  let z := n'.1 2
  obtain ⟨φ, e⟩ := KS2.exists_longitude n'
  let u := fun t => KS2.rotate r⁻¹ (x t)
  have au := KSph.arc_iff.mp (arc_rotate r⁻¹ hx)
  have du {t} (ht : t ∈ delta) : High p ((u t).1 - n'.1) := by
    rw [← high_krad_iff, krad_rotate_sub, high_krad_iff]
    exact hw ht
  have du' {t} (ht : t ∈ delta) :
      High p ((u t).1 - (KS2.longitude φ z).1) := e.symm ▸ du ht
  have hz : High 0 z := hn
  refine ⟨fun t => (KS2.azimuth φ (u t).1, (u t).1 2), (φ, z), ?_, ?_, ?_⟩
  · exact (KS2.hol_azimuth hz au (fun _ ht => (du' ht).mono hp)).pair (au.apply 2)
  · intro t ht
    exact (KS2.high_azimuth_sub hz hp (du' ht)).pair ((du ht).apply 2)
  · intro t ht
    simp only [lon]
    rw [KS2.longitude_azimuth _ (KS2.fore_pos hz ((du' ht).mono hp)), rot_back]

theorem regular_sphere [ArcTheory] [ElemTheory] {r : KS3}
    (hp : 0 ≤ p) {f : KS2 → KC}
    (lf : Lifts f)
    (hf : ∀ a : Ang, Hol (fun y : Ang => f (lon r y.1 y.2)) (disc p a))
    (sf : ∀ n, f n ≠ 0 → High 0 ((KS2.rotate r⁻¹ n).1 2)) :
    RegularZ p f Set.univ := by
  refine ⟨lf.restrict _, ?_⟩
  intro _ _ x l m
  by_cases h : ∀ t ∈ delta, f (x t) = 0
  · exact (Arc.const _).congr (fun _ ht => (h _ ht).symm)
  push Not at h
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨y, a, ly, my, e⟩ := lift_angle hp (x t) (sf _ h) l
    (fun _ hu => kBall_trans (m hu) (kBall_symm (m ht)))
  exact (@hf a y ly my).congr fun _ hu => congrArg f (e _ hu)

theorem regular_wall [ArcTheory] [ElemTheory] {p U : ℝ} {q u : K} {s : RayRow}
    {f : K → KS2 → KC} (hf : WallTube q u p s f)
    (hs : RowGood p s) (hu : ExactPrice U u) (hU : 0 ≤ U) :
    RegularZ (U+2*p) (Function.uncurry f) Set.univ := by
  obtain ⟨_, d⟩ := exists_dial hs
  have hp := hs.width_pos
  have eqr {t : K} {n : KS2} (h : f t n ≠ 0) :
      High 0 ((KS2.rotate s.r⁻¹ n).1 2) := by
    obtain ⟨φ, e⟩ := KS2.exists_longitude (KS2.rotate s.r⁻¹ n)
    exact d.offset_high (hf.support t φ _ (by rw [lon, e, rot_back]; exact h)).2
  have hw (a) : Hol (fun x : Polar => f x.1 (lon s.r x.2.1 x.2.2)) (disc (U+2*p) a) :=
    plain hf.hol
      (fun φ => ((hs.priceF hs.upper φ).div hu.low).mono (by linarith))
      (fun φ => (hs.priceG hs.upper φ).mono (by linarith)) hu.low (by linarith) (by linarith) a
  refine ⟨hf.lifts.restrict _, ?_⟩
  intro c _ x l m
  by_cases h : ∀ t ∈ delta, f (x t).1 (x t).2 = 0
  · exact (Arc.const _).congr (fun _ ht => (h _ ht).symm)
  push Not at h
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨y, a, ly, my, e⟩ := lift_angle (p := U+2*p) (x := fun u => (x u).2)
    (by linarith) (x t).2 (eqr h) l.snd
    (fun _ hu => (mem_kBall_prod.mp (kBall_trans (m hu) (kBall_symm (m ht)))).2)
  have ar := @hw (c.1, a) (fun u => ((x u).1, y u)) (l.fst.pair ly)
    (fun _ hu => High.pair (mem_kBall_prod.mp (m hu)).1 (my hu))
  exact ar.congr fun _ hu => congrArg (f _) (e _ hu)

/-! For liftability: a finite open cover instead of a single arc chart. -/

private def sectors : Bool × Bool → K
  | (false, false) => 0
  | (false, true) => K.pi
  | (true, false) => K.pi/2
  | (true, true) => -(K.pi/2)

private theorem sector_cover (n : KS2) :
    1/2 < |n.1 2| ∨ ∃ i, 0 < KS2.fore (sectors i) n.1 := by
  by_cases h : ∃ i, 0 < KS2.fore (sectors i) n.1
  · exact .inr h
  push Not at h
  have h₀ : n.1 0 = 0 := le_antisymm
    (by simpa [sectors, KS2.fore] using h (false, false))
    (by simpa [sectors, KS2.fore] using h (false, true))
  have h₁ : n.1 1 = 0 := le_antisymm
    (by simpa [sectors, KS2.fore] using h (true, false))
    (by simpa [sectors, KS2.fore] using h (true, true))
  have hn := n.2
  rw [dotProduct, Fin.sum_univ_three, h₀, h₁, mul_zero, add_zero, zero_add] at hn
  left
  rw [← sq_lt_sq₀ (by norm_num) (abs_nonneg _), sq_abs, sq (n.1 2), hn]
  norm_num

variable {A R B S : Type} [Reps A R] [Reps B S] [Zero B]

/-- For liftability of an output supported near the equator (relative to
a given heading map), it's enough to handle each patch where we have
liftable angular coordinates. -/
theorem lifts_angle {U : Set A} {f : A → B} {n : A → KS2}
    (hn : LiftsOn n U)
    (s : ∀ a ∈ U, f a ≠ 0 → High 0 ((n a).1 2))
    (h : ∀ V ⊆ U, ∀ y : A → Ang, LiftsOn y V →
      (∀ a ∈ V, KS2.longitude (y a).1 (y a).2 = n a) → LiftsOn f V) :
    LiftsOn f U := by
  have l : LiftsOn (fun a => (n a).1) U :=
    ⟨fun x => (hn.model x).val, fun _ ha _ hx => (hn.models ha hx).ksph_val⟩
  let P (i : Option (Bool × Bool)) (a : A) := match i with
    | none => 1/2 < |(n a).1 2|
    | some i => 0 < KS2.fore (sectors i) (n a).1
  refine LiftsOn.glue P ?_ ?_ ?_
  · rintro (_ | i)
    · exact DetectOn.lt (.const _) (l.apply 2).abs
    · exact DetectOn.lt (.const _) ((LiftsOn.const (sectors i)).fore l)
  · intro a _
    rcases sector_cover (n a) with e|⟨i, e⟩
    · exact ⟨none, e⟩
    · exact ⟨some i, e⟩
  · rintro (_ | i)
    · refine (LiftsOn.const 0).congr ?_
      intro a ha
      symm
      by_contra h
      have wh : 1/2 < |(n a).1 2| := ha.2
      have d : Low 0 ((1:K)/2) := by
        have g : Price 0 (2 : K) := by
          simpa only [one_add_one_eq_two] using (Price.one (A := K)).add Price.one
        simpa using (ExactPrice.one (A := K)).low.div g two_ne_zero
      exact wh.not_ge (by simpa using ((s _ ha.1 h).abs_lt d).le)
    · let V := {a ∈ U | P (some i) a}
      have j : V ⊆ U := fun _ ha => ha.1
      have w : ∀ a ∈ V, 0 < KS2.fore (sectors i) (n a).1 := fun _ ha => ha.2
      exact h V j _
        (((LiftsOn.const (sectors i)).azimuth (l.mono j) (fun _ ha => (w _ ha).ne')).pair
          ((l.mono j).apply 2))
        (fun _ ha => KS2.longitude_azimuth _ (w _ ha))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant
