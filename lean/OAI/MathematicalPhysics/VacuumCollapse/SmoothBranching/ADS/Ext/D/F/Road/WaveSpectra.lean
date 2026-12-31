module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveSpool

/-!
# Wave spectra

In the emission argument we frequency-project on an axial circle and an auxiliary
"stamp" circle. After projection each harmonic has a well-defined *label*
(tracking constituent rays and gliders up to the collision relations).
The pointwise spectrum test, common to both global fields (`Road.Sings`) and
cylindrical fields, is `Road.Hums`.

Includes convolution, synthesis and analyticity of amplitudes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Road

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Spool
open scoped ComplexConjugate
open scoped FastAdd

variable [Request] [Design] [Forecast] [Zoom] (R : Road)

/-- Pocket time pair and spatial coordinates. -/
abbrev Plays (n : ℕ) (p : Place) (ℓ : R.r.Label) : Prop :=
  R.LiveAt n ℓ p.1.1 p.2.1 p.2.2

abbrev Tickets (ℓ : R.r.Label) : Prop := R.pay.Allowed R.c.wall ℓ

/-- Local hypotheses used in spectrum calculations. -/
structure Chamber (p : Place) : Prop extends R.Keyed where
  braid : R.Braided R.c.wall p.1.1 p.2.1 p.2.2
  finite : {ℓ | R.Plays R.c.wall p ℓ}.Finite

open Classical in
/-- The finite cast, under chamber hypotheses. -/
@[no_expose] def roll (p : Place) : Finset R.r.Label :=
  if h : {ℓ | R.Plays R.c.wall p ℓ}.Finite then h.toFinset else ∅

variable {R} {m n : ℕ} {p : Place} {ℓ : R.r.Label}

namespace Chamber
variable (h : R.Chamber p)
include h

theorem mem : ℓ ∈ R.roll p ↔ R.Plays R.c.wall p ℓ := by
  simp only [roll, dite_eq_left h.finite, Set.Finite.mem_toFinset, Set.mem_ofPred]

theorem mem_of (hl : R.Plays n p ℓ) (hn : n ≤ R.c.wall) : ℓ ∈ R.roll p :=
  h.mem.mpr (hl.mono h.braid le_rfl hn)

theorem tickets (hℓ : ℓ ∈ R.roll p) : R.Tickets ℓ := (h.mem.mp hℓ).toAllowed

end Chamber

variable
  {V SV : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V SV] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]
  [Module KC V] [IsScalarTower K KC V]
  {W SW : Type} [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W]
  [Reps W SW] [AddCommGroup SW] [Module ℝ SW] [RepsCart W SW]
  [Module KC W] [IsScalarTower K KC W]
  {U SU : Type} [AddCommGroup U] [Module K U] [Prices U] [Arcs U] [Cart U]
  [Reps U SU] [AddCommGroup SU] [Module ℝ SU] [RepsCart U SU]
  [Module KC U] [IsScalarTower K KC U]
  (R)

/-- Fourier coefficient at a label. -/
def chime (f : Pair → V) (ℓ : R.r.Label) : V := fourierCoeffZ f (R.pairFreq ℓ)

structure Hums (n : ℕ) (p : Place) (f : Pair → V) : Prop where
  lifts : Lifts f
  period : PeriodicZ f
  spectrum ⦃k⦄ : CartInt k → fourierCoeffZ f k ≠ 0 → ∃ ℓ, R.Plays n p ℓ ∧ R.pairFreq ℓ = k

namespace Hums
variable {R} {f g : Pair → V}

section

omit [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] [IsScalarTower K KC V]

theorem mono (hf : R.Hums m p f) (h : R.Chamber p) (hn : n ≤ R.c.wall) (hle : m ≤ n) :
    R.Hums n p f where
  lifts := hf.lifts
  period := hf.period
  spectrum _ hk he :=
    match hf.spectrum hk he with
    | ⟨ℓ, hℓ, eq⟩ => ⟨ℓ, hℓ.mono h.braid hn hle, eq⟩

theorem plays (hf : R.Hums n p f) (key : R.Keyed) (hn : n ≤ R.c.wall)
    (ht : R.Tickets ℓ) (hc : R.chime f ℓ ≠ 0) :
    R.Plays n p ℓ := by
  obtain ⟨_, h, e⟩ := hf.spectrum (key.pair_int _) hc
  exact key.inj (h.toAllowed.mono hn) ht e ▸ h

theorem zero : R.Hums n p (fun _ => (0 : V)) :=
  ⟨.const _, fun _ _ _ => rfl, fun _ _ hc => (hc (fourierCoeffZ_zero _)).elim⟩

end

section

omit [IsScalarTower K KC V]

theorem add (hf : R.Hums n p f) (hg : R.Hums n p g) :
    R.Hums n p (fun x => f x + g x) := by
  refine ⟨hf.lifts.add hg.lifts, fun x z hz => ?_, fun k hk hc => ?_⟩
  · rw [hf.period x z hz, hg.period x z hz]
  · rw [fourierCoeffZ_add] at hc
    by_cases e : fourierCoeffZ f k = 0
    · exact hg.spectrum hk (by rwa [e, zero_add] at hc)
    · exact hf.spectrum hk e

theorem sum {ι : Type*} {s : Finset ι} {F : ι → Pair → V}
    (h : ∀ i ∈ s, R.Hums n p (F i)) :
    R.Hums n p (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (zero (R := R) (p := p) (n := n) (V := V))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end

theorem linear (hf : R.Hums n p f) (L : V →ₗ[KC] W) :
    R.Hums n p (fun x => L (f x)) where
  lifts := hf.lifts.linear (L.restrictScalars K)
  period x z hz := congrArg L (hf.period x z hz)
  spectrum k hk hc := hf.spectrum hk (fun e => hc (by rw [← map_fourierCoeffZ, e, map_zero]))

theorem conjugate (key : R.Keyed) {f : Pair → KC} (hf : R.Hums n p f) :
    R.Hums n p (fun x => conj (f x)) where
  lifts := hf.lifts.conj
  period x z hz := congrArg (starRingEnd KC) (hf.period x z hz)
  spectrum k hk hc := by
    obtain ⟨a, ha, e⟩ := hf.spectrum hk.neg (fun hz => hc (by
      simpa only [hz, map_zero, neg_neg] using (conj_fourierCoeffZ f (-k)).symm))
    exact ⟨-a, ha.neg, by rw [key.pair_neg, e, neg_neg]⟩

variable [FourierTheory]

theorem translate (hf : R.Hums n p f) (y : Pair) :
    R.Hums n p (fun x => f (x + y)) where
  lifts := hf.lifts.comp (LiftsOn.id.add (.const y)) (fun _ _ => trivial)
  period x z hz := by change f (x + z + y) = _; rw [add_right_comm]; exact hf.period _ _ hz
  spectrum k hk hc := hf.spectrum hk (fun e => hc (by
    rw [fourierCoeffZ_translate hf.lifts hf.period y hk, e, smul_zero]))

/-- A single harmonic. -/
theorem single (key : R.Keyed) (b : V) (h : b ≠ 0 → R.Plays n p ℓ) :
    R.Hums n p (fun x => waveZ (R.pairFreq ℓ) x • b) := by
  have hw : Lifts (waveZ (R.pairFreq ℓ)) :=
    ((LiftsOn.const _).mul ((LiftsOn.const _).pairZ LiftsOn.id)).phase
  have int := key.pair_int ℓ
  refine ⟨hw.linear (((LinearMap.id : KC →ₗ[KC] KC).smulRight b).restrictScalars K), ?_, ?_⟩
  · exact fun x z hz => congrArg (· • b) (periodicZ_waveZ int x z hz)
  · intro k hk hc
    rw [fourierCoeffZ_waveZ_smul b int hk] at hc
    split at hc
    · exact ⟨_, h hc, Eq.symm ‹_›⟩
    · exact False.elim (hc rfl)

theorem const (key : R.Keyed) (b : V) : R.Hums n p (fun _ => b) := by
  simpa [key.pair_zero] using single key b (fun _ => LiveAt.zero (n := n) (t := p.1.1))

/-- A field is determined by its chimes on the roll. -/
theorem eq_of (hf : R.Hums m p f) (hg : R.Hums n p g) (h : R.Chamber p)
    (hm : m ≤ R.c.wall) (hn : n ≤ R.c.wall)
    (he : ∀ a ∈ R.roll p, R.chime f a = R.chime g a) : f = g := by
  apply fourierCoeffZ_inj hf.lifts hf.period hg.lifts hg.period
  intro k hk
  by_cases cf : fourierCoeffZ f k = 0
  · by_cases cg : fourierCoeffZ g k = 0
    · rw [cf, cg]
    obtain ⟨a, ha, rfl⟩ := hg.spectrum hk cg
    exact he _ (h.mem_of ha hn)
  obtain ⟨a, ha, rfl⟩ := hf.spectrum hk cf
  exact he _ (h.mem_of ha hm)

end Hums

open Classical

omit [IsScalarTower K KC V] in
theorem chime_add (f g : Pair → V) (a : R.r.Label) :
    R.chime (fun x => f x + g x) a = R.chime f a + R.chime g a :=
  fourierCoeffZ_add ..

omit [IsScalarTower K KC V] in
@[simp] theorem chime_zero (a : R.r.Label) : R.chime (fun _ => (0 : V)) a = 0 :=
  fourierCoeffZ_zero _

omit [IsScalarTower K KC V] in
theorem chime_sum {ι : Type*} (s : Finset ι) (f : ι → Pair → V) (a : R.r.Label) :
    R.chime (fun x => ∑ i ∈ s, f i x) a = ∑ i ∈ s, R.chime (f i) a := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, chime_add, ih]

theorem chime_linear (L : V →ₗ[KC] W) (f : Pair → V) (a : R.r.Label) :
    R.chime (fun x => L (f x)) a = L (R.chime f a) :=
  (map_fourierCoeffZ ..).symm

variable {R}

theorem chime_conj (key : R.Keyed) (f : Pair → KC) :
    R.chime (fun x => conj (f x)) ℓ = conj (R.chime f (-ℓ)) := by
  simp only [chime, key.pair_neg, conj_fourierCoeffZ, neg_neg]

variable [FourierTheory]

theorem Hums.chime_translate {f : Pair → V} (hf : R.Hums n p f)
    (key : R.Keyed) (y : Pair) :
    R.chime (fun x => f (x + y)) ℓ = waveZ (R.pairFreq ℓ) y • R.chime f ℓ :=
  fourierCoeffZ_translate hf.lifts hf.period y (key.pair_int _)

theorem chime_single (key : R.Keyed) (ht : R.Tickets ℓ)
    (a : R.r.Label) (b : V) (ha : b ≠ 0 → R.Tickets a) :
    R.chime (fun x => waveZ (R.pairFreq a) x • b) ℓ = if a = ℓ then b else 0 := by
  rw [chime, fourierCoeffZ_waveZ_smul b (key.pair_int _) (key.pair_int _)]
  by_cases hb : b = 0
  · simp [hb]
  by_cases e : a = ℓ
  · simp [e]
  · exact (ite_eq_right (fun eq => e (key.inj ht (ha hb) eq).symm)).trans (ite_eq_right e).symm

theorem chime_const (key : R.Keyed) (ht : R.Tickets ℓ) (b : V) :
    R.chime (fun _ => b) ℓ = if 0 = ℓ then b else 0 := by
  simpa only [key.pair_zero, waveZ_zero_left, one_smul] using
    chime_single key ht 0 b (fun _ => .zero _)

/-- Finite synthesis. -/
theorem chime_roll (h : R.Chamber p) (b : R.r.Label → V) (ht : R.Tickets ℓ) :
    R.chime (fun x => ∑ a ∈ R.roll p, waveZ (R.pairFreq a) x • b a) ℓ =
      if ℓ ∈ R.roll p then b ℓ else 0 := by
  rw [chime_sum]
  refine (Finset.sum_congr rfl (fun a ha =>
    chime_single h.toKeyed ht a (b a) (fun _ => h.tickets ha))).trans ?_
  simp

namespace Hums
variable {f : Pair → V}

/-- Finite recomposition. -/
theorem expand (hf : R.Hums n p f) (h : R.Chamber p) (hn : n ≤ R.c.wall) :
    f = fun x => ∑ a ∈ R.roll p, waveZ (R.pairFreq a) x • R.chime f a := by
  refine hf.eq_of (sum fun a ha => single h.toKeyed _ (fun _ => h.mem.mp ha)) h hn le_rfl ?_
  intro a ha
  rw [chime_roll h _ (h.tickets ha), ite_eq_left ha]

theorem expand_zero (hf : R.Hums n p f) (h : R.Chamber p) (hn : n ≤ R.c.wall) :
    f 0 = ∑ a ∈ R.roll p, R.chime f a := by
  simpa using congrFun (hf.expand h hn) 0

theorem price [PriceSMul KC V] (hf : R.Hums n p f) (h : R.Chamber p) (hn : n ≤ R.c.wall)
    {q : ℝ} (hp : ∀ a ∈ R.roll p, Price q (R.chime f a)) (x : Pair) :
    Price q (f x) := by
  rw [hf.expand h hn]
  refine Price.sum fun a ha => ?_
  simpa only [zero_add] using (Price.waveZ _ _).smul (hp a ha)

theorem price_iff [PriceSMul KC V] (hf : R.Hums n p f)
    (h : R.Chamber p) (hn : n ≤ R.c.wall) (q : ℝ) :
    (∀ x, Price q (f x)) ↔ ∀ a ∈ R.roll p, Price q (R.chime f a) :=
  ⟨fun hp _ _ => price_fourierCoeffZ (hf.lifts.mono (Set.subset_univ _)) (fun x _ => hp x) _,
   hf.price h hn⟩

/-! ### Spectral products -/

section
variable {g : Pair → W} (L : V →ₗ[KC] W →ₗ[KC] U)
  (hf : R.Hums m p f) (hg : R.Hums n p g)
  (h : R.Chamber p) (hn : m + n ≤ R.c.wall)

include hf hg h hn

omit [Module K U] [Prices U] [Arcs U] [Cart U] [IsScalarTower K KC U] in
private theorem product_eq :
    (fun x => L (f x) (g x)) = fun x =>
      ∑ a ∈ R.roll p, ∑ b ∈ R.roll p, waveZ (R.pairFreq (R.pay.see (a + b))) x •
        L (R.chime f a) (R.chime g b) := by
  funext x
  calc
    L (f x) (g x) =
        L (∑ a ∈ R.roll p, waveZ (R.pairFreq a) x • R.chime f a)
          (∑ b ∈ R.roll p, waveZ (R.pairFreq b) x • R.chime g b) :=
      congrArg₂ (fun a b => L a b)
         (congrFun (hf.expand h (by omega)) x) (congrFun (hg.expand h (by omega)) x)
    _ = _ := by
      rw [map_sum L, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, map_sum, h.pair_multiply, waveZ_add_left,
        mul_smul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

omit [FourierTheory] [Module K U] [Prices U] [Arcs U] [Cart U] [IsScalarTower K KC U]
  [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] [IsScalarTower K KC V]
  [AddCommGroup SW] [Module ℝ SW] [RepsCart W SW] [IsScalarTower K KC W] in
private theorem duo {a b : R.r.Label} (ha : a ∈ R.roll p) (hb : b ∈ R.roll p)
    (nz : L (R.chime f a) (R.chime g b) ≠ 0) :
    R.Plays (m + n) p (R.pay.see (a + b)) :=
  (hf.plays h.toKeyed (by omega) (h.tickets ha) (fun e => nz (by simp [e]))).add
    (hg.plays h.toKeyed (by omega) (h.tickets hb) (fun e => nz (by simp [e]))) h.braid hn

/-- Spectrum closure for bilinear products. -/
theorem product : R.Hums (m + n) p (fun x => L (f x) (g x)) := by
  rw [hf.product_eq L hg h hn]
  exact sum fun a ha => sum fun b hb => single h.toKeyed _ (hf.duo L hg h hn ha hb)

/-- The coefficient convolution, retaining *all* contributing pairs. -/
theorem convolution (ht : R.Tickets ℓ) :
    R.chime (fun x => L (f x) (g x)) ℓ =
      ∑ a ∈ R.roll p, ∑ b ∈ R.roll p,
        if R.pay.see (a + b) = ℓ then L (R.chime f a) (R.chime g b) else 0 := by
  rw [hf.product_eq L hg h hn]
  simp only [chime_sum]
  exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    chime_single h.toKeyed ht _ _ fun hnz => (hf.duo L hg h hn ha hb hnz).toAllowed.mono hn

theorem factors (ht : R.Tickets ℓ) (hnz : R.chime (fun x => L (f x) (g x)) ℓ ≠ 0) :
    ∃ a b, R.Plays m p a ∧ R.Plays n p b ∧ R.pay.see (a + b) = ℓ ∧
      R.chime f a ≠ 0 ∧ R.chime g b ≠ 0 := by
  rw [hf.convolution L hg h hn ht] at hnz
  obtain ⟨a, ha, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  obtain ⟨b, hb, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha'
  split at hb' <;> [rename_i he; contradiction]
  have fne : R.chime f a ≠ 0 := fun e => hb' (by simp [e])
  have gne : R.chime g b ≠ 0 := fun e => hb' (by simp [e])
  exact ⟨_, _, hf.plays h.toKeyed (by omega) (h.tickets ha) fne,
    hg.plays h.toKeyed (by omega) (h.tickets hb) gne, he, fne, gne⟩

end
end Hums

section
variable (R)

/-- A choice of demodulation phases, one per label. -/
abbrev Tuning := R.r.Label → K

def sound (t : R.Tuning) (f : Pair → V) (a : R.r.Label) :=
  KC.phase (-t a) • R.chime f a

/-- Intermodulation mismatch at one pair. -/
def beat (t : R.Tuning) (a b : R.r.Label) :=
  KC.phase (t a + t b - t (R.pay.see (a + b)))

end

section
variable {t : R.Tuning} {f : Pair → V}

omit [FourierTheory] [IsScalarTower K KC V] in
theorem chime_sound (t : R.Tuning) (a : R.r.Label) :
    R.chime f a = KC.phase (t a) • R.sound t f a := by
  simp [sound, ← mul_smul, ← KC.phase_add]

omit [FourierTheory] [IsScalarTower K KC V] in
@[simp] theorem sound_eq_zero : R.sound t f ℓ = 0 ↔ R.chime f ℓ = 0 := by
  simp [sound]

namespace Hums

theorem sound_expand (hf : R.Hums n p f) (h : R.Chamber p) (hn : n ≤ R.c.wall)
    (t : R.Tuning) :
    f 0 = ∑ a ∈ R.roll p, KC.phase (t a) • R.sound t f a := by
  simpa only [← chime_sound] using hf.expand_zero h hn

section
variable (L : V →ₗ[KC] W →ₗ[KC] U) {g : Pair → W}
  (hf : R.Hums m p f) (hg : R.Hums n p g)
  (h : R.Chamber p) (hn : m + n ≤ R.c.wall)

include hf hg h hn

theorem sound_product (ht : R.Tickets ℓ) (t : R.Tuning) :
    R.sound t (fun x => L (f x) (g x)) ℓ =
      ∑ a ∈ R.roll p, ∑ b ∈ R.roll p,
       if R.Plays m p a ∧ R.Plays n p b ∧ R.pay.see (a + b) = ℓ then
         R.beat t a b • L (R.sound t f a) (R.sound t g b) else 0 := by
  rw [sound, hf.convolution L hg h hn ht]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  split
  · rename_i e
    by_cases cf : R.chime f a = 0
    · simp [sound, cf]
    by_cases cg : R.chime g b = 0
    · simp [sound, cg]
    rw [ite_eq_left ⟨hf.plays h.toKeyed (by omega) (h.tickets ha) cf,
       hg.plays h.toKeyed (by omega) (h.tickets hb) cg, e⟩, chime_sound t a, chime_sound t b,
       map_smul L, LinearMap.smul_apply, map_smul]
    unfold beat
    rw [← mul_smul, ← mul_smul, ← KC.phase_add, ← KC.phase_add, e]
    congr 2
    abel
  · rename_i e
    simp [e]

theorem sound_product_eq (ht : R.Tickets ℓ)
    {f' : Pair → V} {g' : Pair → W}
    (hf' : R.Hums m p f') (hg' : R.Hums n p g') {t' : R.Tuning}
    (ef : ∀ a, R.Tickets a → R.sound t f a = R.sound t' f' a)
    (eg : ∀ b, R.Tickets b → R.sound t g b = R.sound t' g' b)
    (e : ∀ a b, R.Plays m p a → R.Plays n p b → R.beat t a b = R.beat t' a b) :
    R.sound t (fun x => L (f x) (g x)) ℓ = R.sound t' (fun x => L (f' x) (g' x)) ℓ := by
  rw [hf.sound_product L hg h hn ht, hf'.sound_product L hg' h hn ht]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  split
  · rename_i hab
    rw [e _ _ hab.1 hab.2.1, ef _ (h.tickets ha), eg _ (h.tickets hb)]
  · rfl

end

end Hums

end

/-! ### Analytic variation of waves -/

section
variable (R)
variable {X : Type} [Arcs X]

/-- Analyticity of the demodulated coefficients on a parameter set.
The place is frozen to provide the list of allowed harmonics. -/
structure Envelopes (n : ℕ) (p : Place) (A : Set X) (t : X → R.Tuning)
    (f : X → Pair → V) : Prop where
  hums : ∀ x ∈ A, R.Hums n p (f x)
  hol : ∀ a, R.Tickets a → Hol (fun x => R.sound (t x) (f x) a) A

end

namespace Envelopes

variable {X : Type} [Arcs X] {A : Set X} {t : X → R.Tuning}
  {f : X → Pair → V} {g : X → Pair → W}

theorem product [SMulCommClass K KC U] (L : V →ₗ[KC] W →ₗ[KC] U)
    (hf : R.Envelopes m p A t f) (hg : R.Envelopes n p A t g)
    (h : R.Chamber p) (hn : m + n ≤ R.c.wall)
    (beat : ∀ a b, R.Plays m p a → R.Plays n p b → Hol (fun x => R.beat (t x) a b) A) :
    R.Envelopes (m + n) p A t (fun x s => L (f x s) (g x s)) := by
  refine ⟨fun x hx => (hf.hums x hx).product L (hg.hums x hx) h hn, fun ℓ ht => ?_⟩
  refine Hol.congr ?_ (fun x hx =>
    ((hf.hums x hx).sound_product L (hg.hums x hx) h hn ht _).symm)
  refine Hol.sum fun a ha => Hol.sum fun b hb => ?_
  split_ifs with hab
  · exact (beat _ _ hab.1 hab.2.1).smul'
      ((hf.hol _ (h.tickets ha)).bilinear (hg.hol _ (h.tickets hb))
        (L.restrictScalars₁₂ K K))
  · exact .const _

/-- If all the participating phases are themselves analytic we can recompose. -/
theorem holistic [SMulCommClass K KC V] (hf : R.Envelopes n p A t f)
    (h : R.Chamber p) (hn : n ≤ R.c.wall)
    (phase : ∀ a, R.Plays n p a → Hol (fun x => KC.phase (t x a)) A) :
    Hol (fun x => f x 0) A := by
  refine Hol.congr ?_ (fun x hx => ((hf.hums x hx).sound_expand h hn (t x)).symm)
  refine Hol.sum fun a ha => ?_
  by_cases hap : R.Plays n p a
  · exact (phase a hap).smul' (hf.hol a (h.tickets ha))
  · refine (Hol.const 0).congr ?_
    intro x hx
    simpa only [← chime_sound] using
      (not_ne_iff.mp (mt ((hf.hums x hx).plays h.toKeyed hn (h.tickets ha)) hap)).symm

end Envelopes

/-! ### Trivializing beats -/

namespace Tuning

omit [FourierTheory]
variable {a b : R.r.Label}

/-- Paying for a pair of harmonics. -/
theorem collision (ha : R.Plays m p a) (hb : R.Plays n p b)
    (P : R.r.Label → Prop) (zero : P 0)
    (add : ∀ i j, P i → P j → P (i + j))
    (neg : ∀ i, P i → P (-i))
    (change : ∀ τ, R.Meets (m + n) τ p.1.1 p.2.1 p.2.2 → P (R.pay.change τ)) :
    P (a + b - R.pay.see (a + b)) := by
  let H : AddSubgroup R.r.Label := ⟨⟨⟨{x | P x}, add _ _⟩, zero⟩, neg _⟩
  rw [Payee.see, sub_add_cancel_left]
  exact H.neg_mem (H.sum_mem (fun τ h => H.zsmul_mem
    (change τ (ha.meets hb (Finsupp.mem_support_iff.mp h))) _))

def Additive (t : R.Tuning) : Prop := ∀ i j, t (i + j) = t i + t j

variable {t t' : R.Tuning}

theorem Additive.zero (h : Additive t) : t 0 = 0 := (AddMonoidHom.mk' t h).map_zero

theorem Additive.neg (h : Additive t) (i) : t (-i) = -t i :=
  map_neg (AddMonoidHom.mk' t h) i

theorem Additive.beat (h : Additive t) (i j) :
    R.beat t i j = KC.phase (t (i + j - R.pay.see (i + j))) := by
  simp only [Road.beat, sub_eq_add_neg, h _ _, h.neg]

theorem beat_eq (h : Additive t) (h' : Additive t')
    (ha : R.Plays m p a) (hb : R.Plays n p b)
    (eq : ∀ τ, R.Meets (m + n) τ p.1.1 p.2.1 p.2.2 →
      KC.phase (t (R.pay.change τ)) = KC.phase (t' (R.pay.change τ))) :
    R.beat t a b = R.beat t' a b := by
  rw [h.beat, h'.beat]
  refine collision ha hb (fun i => KC.phase (t i) = KC.phase (t' i)) ?_ ?_ ?_ eq
  · rw [h.zero, h'.zero]
  · intro i j hi hj; rw [h i j, h' i j, KC.phase_add, KC.phase_add, hi, hj]
  · intro i hi; rw [h.neg, h'.neg, ← KC.conj_phase, ← KC.conj_phase, hi]

theorem beat_hol {X : Type} [Arcs X] {t : X → R.Tuning} {s : Set X}
    (h : ∀ x, Additive (t x)) (ha : R.Plays m p a) (hb : R.Plays n p b)
    (hh : ∀ τ, R.Meets (m + n) τ p.1.1 p.2.1 p.2.2 →
      Hol (fun x => KC.phase (t x (R.pay.change τ))) s) :
    Hol (fun x => R.beat (t x) a b) s := by
  simp only [(h _).beat]
  refine collision ha hb (fun i => Hol (fun x => KC.phase (t x i)) s) ?_ ?_ ?_ hh
  · simp only [(h _).zero]; exact .const _
  · intro i j hi hj
    simp only [h _ i j, KC.phase_add]; exact hi.mul hj
  · intro i hi
    simp only [(h _).neg, ← KC.conj_phase]
    exact hi.linear (starLinearEquiv K).toLinearMap

end Tuning

/-! ## Cylindrical fields -/

variable {A : Set Place} {w : GaugeWidth}

abbrev onCyl (A : Set Place) : Set Cyl := {z | z.2.2 ∈ A}

section
variable (R)

/-- The orbit through the origin at a place. -/
def wheel {B : Type} (f : Cyl → B) (p : Place) (s : Pair) : B :=
  f (R.spin (origin p) s)

def tuning (z : Cyl) : R.Tuning := fun a => R.arg a z

/-- Finite reconstitution on each orbit. We define this pointwise;
liftability on a set will be checked via a separate internal formula. -/
def play (H : R.r.Label → Place → V) (z : Cyl) : V :=
  ∑ a ∈ R.roll z.2.2, R.stage a (H a) z

/-- Spectrum, regularity and analyticity of envelopes on a region. -/
structure Wheels (A : Set Place) (w : GaugeWidth) (n : ℕ) (f : Cyl → V) : Prop where
  hums : ∀ p ∈ A, R.Hums n p (R.wheel f p)
  hol : ∀ p ∈ A, ∀ a, R.Tickets a → Hol (R.band a f) (R.hood w p)

/-- The corresponding conditions for the amplitude list. -/
structure Bands (A : Set Place) (w : GaugeWidth) (n : ℕ)
    (H : R.r.Label → Place → V) : Prop where
  plays ⦃a p⦄ : R.Tickets a → p ∈ A → H a p ≠ 0 → R.Plays n p a
  hol : ∀ p ∈ A, ∀ a, R.Tickets a → Hol (H a) (R.hood w p)

/-- Road geometry on a region; stable players, regular carriers,
and analytic intermodulation beats. -/
structure Stage (A : Set Place) (w : GaugeWidth) : Prop extends R.Keyed where
  room : ∀ p ∈ A, R.Chamber p
  closed : ∀ p ∈ A, R.hood w p ⊆ A
  stable ⦃p q n a⦄ : p ∈ A → q ∈ R.hood w p → n ≤ R.c.wall →
    (R.Plays n p a ↔ R.Plays n q a)
  space ⦃p a⦄ : p ∈ A → R.Plays R.c.wall p a →
    Hol (R.space a) (R.cellXY w p.2)
  beat ⦃p m n a b⦄ : p ∈ A → m + n ≤ R.c.wall → R.Plays m p a → R.Plays n p b →
    Hol (fun q => R.beat (R.tuning (origin q)) a b) (R.hood w p)

end

section Elementary

omit [FourierTheory] [IsScalarTower K KC V]

theorem band_sound (f : Cyl → V) (p : Place) (a : R.r.Label) :
    R.band a f p = R.sound (R.tuning (origin p)) (R.wheel f p) a := rfl

theorem band_add (f g : Cyl → V) (a : R.r.Label) :
    R.band a (fun x => f x + g x) = fun p => R.band a f p + R.band a g p := by
  funext p; rw [band, fourierCoeffZ_add, smul_add]; rfl

theorem band_congr {f g : Cyl → V} (he : (onCyl A).EqOn f g)
    (a : R.r.Label) : A.EqOn (R.band a f) (R.band a g) := by
  intro p hp
  have e : R.wheel f p = R.wheel g p := funext fun _ => he hp
  rw [band_sound, band_sound, e]

theorem Stage.roll_eq (g : R.Stage A w) {q} (hp : p ∈ A) (hq : q ∈ R.hood w p) :
    R.roll q = R.roll p := by
  ext a
  rw [(g.room q (g.closed p hp hq)).mem, (g.room p hp).mem, g.stable hp hq le_rfl]

omit [Module K V] [Prices V] [Arcs V] [Cart V] in
theorem wheel_play (key : R.Keyed) (H : R.r.Label → Place → V) :
    R.wheel (R.play H) p = fun x =>
      ∑ a ∈ R.roll p, waveZ (R.pairFreq a) x • R.stage a (H a) (origin p) := by
  funext x
  simp only [wheel, play, key.stage_spin]
  rfl

end Elementary

theorem Hums.expand_stage {f : Cyl → V} {z : Cyl}
    (hf : R.Hums n z.2.2 (R.wheel f z.2.2)) (h : R.Chamber z.2.2) (hn : n ≤ R.c.wall) :
    f z = R.play (fun a => R.band a f) z := by
  obtain ⟨s, e⟩ := h.exists_spin z
  rw [← e]
  change R.wheel f _ s = R.wheel (R.play _) _ s
  rw [wheel_play h.toKeyed, congrFun (hf.expand h hn) s]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg (_ • ·) (chime_sound (R.tuning (origin z.2.2)) _)

/-- Pointwise synthesis. -/
theorem hums_play (h : R.Chamber p) (H : R.r.Label → Place → V)
    (hs : ∀ a ∈ R.roll p, H a p ≠ 0 → R.Plays n p a) :
    R.Hums n p (R.wheel (R.play H) p) := by
  rw [wheel_play h.toKeyed]
  exact Hums.sum fun a ha => Hums.single h.toKeyed _ fun h' =>
    hs _ ha (fun e => h' (by simp [stage_def, origin, e]))

theorem band_play (h : R.Chamber p) (H : R.r.Label → Place → V)
    (ht : R.Tickets ℓ) (hs : H ℓ p ≠ 0 → ℓ ∈ R.roll p) :
    R.band ℓ (R.play H) p = H ℓ p := by
  rw [band_sound, sound, wheel_play h.toKeyed, chime_roll h _ ht]
  split
  · simp [stage_def, tuning, ← mul_smul, ← KC.phase_add, origin]
  · rename_i hno
    rw [not_ne_iff.mp (mt hs hno), smul_zero]

namespace Wheels
variable {f : Cyl → V}

omit [FourierTheory] [IsScalarTower K KC V]
  [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] in
theorem bands (hf : R.Wheels A w n f) (key : R.Keyed) (hn : n ≤ R.c.wall) :
    R.Bands A w n (fun a => R.band a f) where
  plays _ _ ht hp hne := (hf.hums _ hp).plays key hn ht
    (fun e => hne (by rwa [band_sound, sound_eq_zero]))
  hol := hf.hol

theorem expand (hf : R.Wheels A w n f) (g : R.Stage A w) (hn : n ≤ R.c.wall) :
    (onCyl A).EqOn f (R.play fun a => R.band a f) :=
  fun _ hp => (hf.hums _ hp).expand_stage (g.room _ hp) hn

end Wheels

namespace Bands
variable {H : R.r.Label → Place → V}

/-- Reconstruction theorem; a field has the prescribed amplitudes if it
is pointwise the finite synthesis of those amplitudes. -/
theorem synth {f : Cyl → V} (h : R.Bands A w n H) (g : R.Stage A w)
    (hn : n ≤ R.c.wall) (eq : (onCyl A).EqOn f (R.play H)) :
    R.Wheels A w n f ∧ ∀ a, R.Tickets a → A.EqOn (R.band a f) (H a) := by
  have e a (ht : R.Tickets a) : A.EqOn (R.band a f) (H a) := by
    intro p hp
    rw [band_congr eq a hp]
    exact band_play (g.room _ hp) H ht fun nz => (g.room _ hp).mem_of (h.plays ht hp nz) hn
  refine ⟨⟨fun p hp => ?_, fun p hp a ht =>
    (h.hol p hp a ht).congr (fun _ hq => (e _ ht (g.closed _ hp hq)).symm)⟩, e⟩
  rw [show R.wheel f p = R.wheel (R.play H) p from funext fun _ => eq hp]
  exact hums_play (g.room _ hp) _ fun a ha => h.plays ((g.room _ hp).tickets ha) hp

end Bands

namespace Wheels
variable {f : Cyl → V}

/-! ### Spectral products on a stage -/

omit [FourierTheory] [IsScalarTower K KC V] [AddCommGroup SV]
  [Module ℝ SV] [RepsCart V SV] in
theorem envelopes (hf : R.Wheels A w n f) (g : R.Stage A w)
    (hn : n ≤ R.c.wall) (hp : p ∈ A) :
    R.Envelopes n p (R.hood w p) (fun q => R.tuning (origin q)) (R.wheel f) := by
  refine ⟨?_, hf.hol p hp⟩
  intro q hq
  have h := hf.hums _ (g.closed _ hp hq)
  refine ⟨h.lifts, h.period, fun k hk hnz => ?_⟩
  obtain ⟨a, ha, e⟩ := h.spectrum hk hnz
  exact ⟨a, (g.stable hp hq hn).mpr ha, e⟩

theorem product [SMulCommClass K KC U] (L : V →ₗ[KC] W →ₗ[KC] U)
    {f' : Cyl → W} (hf : R.Wheels A w m f) (hf' : R.Wheels A w n f')
    (g : R.Stage A w) (hn : m + n ≤ R.c.wall) :
    R.Wheels A w (m + n) (fun z => L (f z) (f' z)) where
  hums p hp := (hf.hums p hp).product L (hf'.hums p hp) (g.room p hp) hn
  hol _ hp := ((hf.envelopes g (by omega) hp).product L
    (hf'.envelopes g (by omega) hp) (g.room _ hp) hn (fun _ _ => g.beat hp hn)).hol

theorem factors (L : V →ₗ[KC] W →ₗ[KC] U)
    {f' : Cyl → W} (hf : R.Wheels A w m f) (hf' : R.Wheels A w n f')
    (g : R.Stage A w) (hn : m + n ≤ R.c.wall)
    (ht : R.Tickets ℓ) (hp : p ∈ A)
    (hnz : R.band ℓ (fun z => L (f z) (f' z)) p ≠ 0) :
    ∃ a b, R.Plays m p a ∧ R.Plays n p b ∧ R.pay.see (a + b) = ℓ ∧
      R.band a f p ≠ 0 ∧ R.band b f' p ≠ 0 := by
  simp only [band_sound, Ne, sound_eq_zero] at hnz ⊢
  exact (hf.hums p hp).factors L (hf'.hums p hp) (g.room p hp) hn ht hnz

end Wheels

/-! ### Differentiating -/
open Filter

attribute [local irreducible] HolAt

namespace Stage

omit [FourierTheory]

theorem wideXY {q} : WideZ (R.cellXY w q) := .prod (.disc ..) (.disc ..)

theorem wide : WideZ (R.hood w p) := .prod (.disc ..) wideXY

theorem self_mem : p ∈ R.hood w p := ⟨mem_disc_self, mem_disc_self, mem_disc_self⟩

theorem hood_near : NearZ p (R.hood w p) := wide.near self_mem

variable (g : R.Stage A w)
include g

theorem spaceAt (hp : p ∈ A) (hl : ℓ ∈ R.roll p) :
    HolAt (R.space ℓ) p.2 :=
  (g.space hp ((g.room _ hp).mem.mp hl)).atZ (wideXY.near ⟨mem_disc_self, mem_disc_self⟩)

theorem hol_momentum [ArcTheory] (hp : p ∈ A) (hl : R.Plays R.c.wall p ℓ) :
    Hol (R.momentum ℓ) (R.hood w p) :=
  (R.chirp ℓ).hol_momentum R.c (g.space hp hl) wideXY fun _ h => h.2

end Stage

namespace Bands
variable {H : R.r.Label → Place → V}

omit [FourierTheory]

omit [Module K V] [Prices V] [Cart V] [Module KC V] [IsScalarTower K KC V] in
theorem vacant (h : R.Bands A w n H) (g : R.Stage A w) (hn : n ≤ R.c.wall)
    (ht : R.Tickets ℓ) (hp : p ∈ A) (hl : ¬ R.Plays n p ℓ) :
    H ℓ =ᶠ[nhdsZ p] fun _ => 0 := by
  have hm : ∀ᶠ q in nhdsZ p, q ∈ R.hood w p := Stage.hood_near
  filter_upwards [hm] with q hq
  exact not_ne_iff.mp (fun nz => hl ((g.stable hp hq hn).mpr
    (h.plays ht (g.closed _ hp hq) nz)))

theorem der [ArcTheory] [SMulCommClass K KC V] (h : R.Bands A w n H)
    (g : R.Stage A w) (hn : n ≤ R.c.wall) (i : Fin 4) :
    R.Bands A w n (fun a => R.c.der (R.momentum a) i (H a)) := by
  have zero {a p} (ht : R.Tickets a) (hp : p ∈ A) (hl : ¬ R.Plays n p a) :
      R.c.der (R.momentum a) i (H a) p = 0 := by
    rw [R.c.der_congr (h.vacant g hn ht hp hl) rfl i]
    simp
  refine ⟨fun _ _ ht hp hz => by_contra fun hl => hz (zero ht hp hl), fun p hp a ht => ?_⟩
  by_cases hl : R.Plays n p a
  · exact R.c.hol_der (h.hol p hp a ht) (g.hol_momentum hp
      (hl.mono (g.room _ hp).braid le_rfl hn)) Stage.wide i
  · exact (Hol.const 0).congr fun _ hq =>
      (zero ht (g.closed _ hp hq) (mt (g.stable hp hq hn).mpr hl)).symm

end Bands

namespace Wheels

variable {f : Cyl → V} (hf : R.Wheels A w n f) (g : R.Stage A w)
  (hn : n ≤ R.c.wall) {z : Cyl}

include hf g hn

theorem expand_near (hz : z ∈ onCyl A) :
    f =ᶠ[nhdsZ z] fun y => ∑ a ∈ R.roll z.2.2, R.stage a (R.band a f) y := by
  have hu : Set.univ ×ˢ (Set.univ ×ˢ R.hood w z.2.2) ∈ nhdsZ z :=
    (WideZ.prod .univ (.prod .univ Stage.wide)).near ⟨trivial, trivial, Stage.self_mem⟩
  filter_upwards [hu] with y hy
  rw [hf.expand g hn (show y ∈ onCyl A from g.closed _ hz hy.2.2), play, g.roll_eq hz hy.2.2]

variable [ArcTheory] [ElemTheory] [SMulCommClass K KC V]

omit hn [FourierTheory] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] in
theorem holAt_stage (hz : z ∈ onCyl A) (hl : ℓ ∈ R.roll z.2.2) :
    HolAt (R.stage ℓ (R.band ℓ f)) z :=
  (R.chirp ℓ).holAt_wave _ (g.spaceAt hz hl)
    ((hf.hol _ hz _ ((g.room _ hz).tickets hl)).atZ Stage.hood_near)

theorem holAt (hz : z ∈ onCyl A) : HolAt f z :=
  (HolAt.sum (f := fun y a => R.stage a (R.band a f) y)
    (fun _ ha => hf.holAt_stage g hz ha)).congr (hf.expand_near g hn hz).symm

theorem differentiated (i : Fin 4) :
    R.Wheels A w n (dx R.c i f) ∧
    ∀ a, R.Tickets a →
      A.EqOn (R.band a (dx R.c i f)) (R.c.der (R.momentum a) i (R.band a f)) := by
  apply ((hf.bands g.toKeyed hn).der g hn i).synth g hn
  intro z hz
  rw [dx, difZ_congr (hf.expand_near g hn hz),
    HolAt.difZ_sum (fun _ ha => hf.holAt_stage g hz ha)]
  exact Finset.sum_congr rfl fun a ha =>
    (R.chirp a).dx_wave R.c _ (g.spaceAt hz ha)
      ((hf.hol _ hz _ ((g.room _ hz).tickets ha)).atZ Stage.hood_near) i

end Wheels

omit [FourierTheory] in
theorem Bands.pack [ArcTheory] {H : R.r.Label → Place → KM}
    (h : R.Bands A w n H) (g : R.Stage A w) (hn : n ≤ R.c.wall) :
    R.Bands A w n (fun a => R.c.pack (R.momentum a) (H a)) := by
  have zero {a p} (ht : R.Tickets a) (hp : p ∈ A) (hl : ¬ R.Plays n p a) :
      R.c.pack (R.momentum a) (H a) p = 0 := by
    rw [R.c.pack_congr (h.vacant g hn ht hp hl) EventuallyEq.rfl, R.c.pack_zero]
  refine ⟨fun _ _ ht hp hz => by_contra fun hl => hz (zero ht hp hl), fun p hp a ht => ?_⟩
  by_cases hl : R.Plays n p a
  · exact R.c.hol_pack (h.hol p hp a ht) (g.hol_momentum hp
      (hl.mono (g.room _ hp).braid le_rfl hn)) Stage.wide
  · exact (Hol.const 0).congr fun _ hq =>
      (zero ht (g.closed _ hp hq) (mt (g.stable hp hq hn).mpr hl)).symm

theorem Wheels.jet [ArcTheory] [ElemTheory] {f : Cyl → KM}
    (hf : R.Wheels A w n f) (g : R.Stage A w) (hn : n ≤ R.c.wall) :
    R.Wheels A w n (R.c.jet f) ∧
    ∀ a, R.Tickets a →
      A.EqOn (R.band a (R.c.jet f)) (R.c.pack (R.momentum a) (R.band a f)) := by
  apply ((hf.bands g.toKeyed hn).pack g hn).synth g hn
  intro z hz
  rw [R.c.jet_congr (hf.expand_near g hn hz), R.c.jet_sum _ _ (fun _ ha => hf.holAt_stage g hz ha)]
  exact Finset.sum_congr rfl fun a ha =>
    R.jet_stage a (g.spaceAt hz ha)
      ((hf.hol _ hz _ ((g.room _ hz).tickets ha)).atZ Stage.hood_near)

/-! ### Other operations on spectra -/

section

omit [FourierTheory]

theorem band_linear (L : V →ₗ[KC] W) (f : Cyl → V) :
    R.band ℓ (fun z => L (f z)) = fun p => L (R.band ℓ f p) := by
  funext p
  unfold band
  rw [map_smul, map_fourierCoeffZ]

namespace Wheels
variable {f g : Cyl → V}

theorem linear (hf : R.Wheels A w n f) (L : V →ₗ[KC] W) :
    R.Wheels A w n (fun z => L (f z)) where
  hums p hp := (hf.hums p hp).linear L
  hol p hp a ha := by
    rw [band_linear]
    exact (hf.hol p hp a ha).linear (L.restrictScalars K)

omit [IsScalarTower K KC V]

theorem add (hf : R.Wheels A w n f) (hg : R.Wheels A w n g) :
    R.Wheels A w n (fun z => f z + g z) where
  hums p hp := (hf.hums p hp).add (hg.hums p hp)
  hol p hp a ha := by
    rw [band_add]
    exact (hf.hol p hp a ha).add (hg.hol p hp a ha)

omit [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]

theorem mono (hf : R.Wheels A w m f) (g : R.Stage A w) (hn : n ≤ R.c.wall) (hle : m ≤ n) :
    R.Wheels A w n f :=
  ⟨fun p hp => (hf.hums p hp).mono (g.room p hp) hn hle, hf.hol⟩

theorem congr (hf : R.Wheels A w n f) (st : R.Stage A w) (e : (onCyl A).EqOn f g) :
    R.Wheels A w n g where
  hums p hp := by
    rw [← show R.wheel f p = R.wheel g p from funext fun _ => e hp]
    exact hf.hums _ hp
  hol p hp a ha := (hf.hol p hp a ha).congr ((band_congr e a).mono (st.closed p hp))

end Wheels
end

theorem band_place (key : R.Keyed) (ht : R.Tickets ℓ) (f : Place → V) :
    R.band ℓ (fun z => f z.2.2) = if 0 = ℓ then f else fun _ => 0 := by
  funext p
  rw [band_sound, sound]
  change _ • R.chime (fun _ => f p) ℓ = _
  rw [chime_const key ht]
  split
  · rename_i e; subst ℓ
    simp [tuning, key.arg_zero]
  · simp

theorem Wheels.place (key : R.Keyed) {f : Place → V} (hf : ∀ p ∈ A, Hol f (R.hood w p)) :
    R.Wheels A w n (fun z => f z.2.2) where
  hums p _ := Hums.const key (f p)
  hol p hp _ ha := by
    rw [band_place key ha]
    split
    · exact hf p hp
    · exact .const _

theorem Wheels.eq_of {f g : Cyl → V} (hf : R.Wheels A w m f) (hg : R.Wheels A w n g)
    (h : R.Stage A w) (hm : m ≤ R.c.wall) (hn : n ≤ R.c.wall)
    (e : ∀ a, R.Tickets a → A.EqOn (R.band a f) (R.band a g)) :
    (onCyl A).EqOn f g := by
  intro z hz
  rw [hf.expand h hm hz, hg.expand h hn hz]
  unfold play
  exact Finset.sum_congr rfl fun a ha =>
    congrArg (KC.phase (R.arg a z) • ·) (e _ ((h.room _ hz).tickets ha) hz)

theorem Wheels.price [PriceSMul KC V] {f : Cyl → V} (hf : R.Wheels A w n f)
    (h : R.Stage A w) (hn : n ≤ R.c.wall) {q : ℝ} {z : Cyl}
    (hz : z ∈ onCyl A) (hp : ∀ a ∈ R.roll z.2.2, Price q (R.band a f z.2.2)) :
    Price q (f z) := by
  rw [hf.expand h hn hz]
  unfold play
  refine Price.sum fun a ha => ?_
  simpa only [stage_def, zero_add] using (Price.phase (R.arg a z)).smul (hp a ha)

theorem Wheels.band_price [PriceSMul KC V] {f : Cyl → V} (hf : R.Wheels A w n f)
    {q : ℝ} (hp : p ∈ A) (hz : ∀ θ t, Price q (f (θ, t, p))) :
    Price q (R.band ℓ f p) := by
  have t := hf.hums p hp
  have h : Price q (R.chime (R.wheel f p) ℓ) :=
    price_fourierCoeffZ (t.lifts.mono (Set.subset_univ _)) (fun x _ => hz _ _) _
  simpa only [band_sound, sound, zero_add] using (Price.phase (-R.tuning (origin p) ℓ)).smul h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Road
