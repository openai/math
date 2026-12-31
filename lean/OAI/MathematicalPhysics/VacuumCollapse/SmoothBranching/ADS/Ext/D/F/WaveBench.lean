module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Road.WaveSpectra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveRig

/-!
# Emission bands on the active bench

Multilinear convolution at a fixed point and holomorphy of amplitudes. Also
introduced are the more specialized `Tunes` and `Detunes` conditions: the former
records envelope holomorphy, deck symmetry and lifting, on the active bench
(used in sharp asymptotic calculations). The latter is for the detuning-only
part of the construction: it uses slightly wider analytic neighborhoods,
and has stationary envelopes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

namespace Road

open Classical
variable (R : Road) {ι : Type} [Fintype ι]

def broad (m : ι → ℕ) (p : Place) : Finset (ι → R.r.Label) :=
  Fintype.piFinset fun i => (R.roll p).filter (R.Plays (m i) p)

def total (a : ι → R.r.Label) : R.r.Label :=
  R.pay.see (∑ i, a i)

def flash (s : R.Tuning) (a : ι → R.r.Label) : KC :=
  KC.phase ((∑ i, s (a i)) - s (R.total a))

def flicker (a : ι → R.r.Label) (p : Place) : KC :=
  R.flash (R.tuning (origin p)) a

variable {R} {ℓ : R.r.Label} {p : Place} {n : ℕ} {m : ι → ℕ}
  {a : ι → R.r.Label}

theorem Chamber.mem_broad (h : R.Chamber p) (hm : ∑ i, m i ≤ R.c.wall) :
    a ∈ R.broad m p ↔ ∀ i, R.Plays (m i) p (a i) := by
  simp only [broad, Fintype.mem_piFinset, Finset.mem_filter]
  exact ⟨fun g i => (g i).2, fun g i => ⟨h.mem_of (g i)
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hm), g i⟩⟩

theorem Keyed.pair_total (k : R.Keyed) (a : ι → R.r.Label) :
    R.pairFreq (R.total a) = ∑ i, R.pairFreq (a i) := by
  rw [total, k.pair_see]
  exact map_sum (AddMonoidHom.mk' _ k.pair_add) a _

theorem see_add_see (k l : R.r.Label) :
    R.pay.see (k + R.pay.see l) = R.pay.see (k + l) := by
  rw [← R.pay.see_add, R.pay.see_see, R.pay.see_add]

/-- Induction for seen-label sums. `step` inserts a summand. -/
theorem total_induction (h : R.Chamber p) (hm : ∑ i, m i ≤ R.c.wall)
    (ha : a ∈ R.broad m p)
    (P : Finset ι → R.r.Label → Prop) (zero : P ∅ 0)
    (step : ∀ s i b, i ∉ s → m i + ∑ j ∈ s, m j ≤ R.c.wall →
      R.Plays (m i) p (a i) → R.Plays (∑ j ∈ s, m j) p b →
      P s b → P (insert i s) (R.pay.see (a i + b))) :
    R.Plays (∑ i, m i) p (R.total a) ∧ P Finset.univ (R.total a) := by
  unfold total
  suffices ∀ s : Finset ι,
      R.Plays (∑ i ∈ s, m i) p (R.pay.see (∑ i ∈ s, a i)) ∧
      P s (R.pay.see (∑ i ∈ s, a i)) from this _
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, R.pay.see_zero]
    exact ⟨.zero, zero⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← see_add_see]
    have ht : m i + ∑ j ∈ s, m j ≤ R.c.wall := by
      rw [← Finset.sum_insert hi]
      exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hm
    have hl := (h.mem_broad hm).mp ha i
    exact ⟨hl.add ih.1 h.braid ht, step _ _ _ hi ht hl ih.1 ih.2⟩

theorem Chamber.plays_total (h : R.Chamber p) (hm : ∑ i, m i ≤ R.c.wall)
    (ha : a ∈ R.broad m p) : R.Plays (∑ i, m i) p (R.total a) :=
  (total_induction h hm ha (fun _ _ => True) trivial (by intros; trivial)).1

variable {A : Set Place} {w : GaugeWidth}

theorem Stage.hol_flicker (st : R.Stage A w) (hp : p ∈ A)
    (hm : ∑ i, m i ≤ R.c.wall) (ha : a ∈ R.broad m p) :
    Hol (R.flicker a) (R.hood w p) := by
  let f (s : Finset ι) (b : R.r.Label) (q : Place) :=
    KC.phase ((∑ j ∈ s, R.arg (a j) (origin q)) - R.arg b (origin q))
  refine (total_induction (st.room p hp) hm ha
    (fun s b => Hol (f s b) (R.hood w p)) ?_ ?_).2
  · intro x _ _
    simp only [f, Finset.sum_empty, st.toKeyed.arg_zero]
    exact Arc.const _
  · intro s i b hi hn hl hb h
    have ef : f (insert i s) (R.pay.see (a i + b)) =
        fun q => f s b q * R.beat (R.tuning (origin q)) (a i) b := by
      funext q
      simp only [f, Road.beat, tuning, Finset.sum_insert hi, ← KC.phase_add]; congr 1; ring
    rw [ef]
    exact h.mul (st.beat hp hn hl hb)

theorem Keyed.wave_total (k : R.Keyed) (a : ι → R.r.Label) (x : Pair) :
    waveZ (R.pairFreq (R.total a)) x = ∏ i, waveZ (R.pairFreq (a i)) x := by
  rw [k.pair_total]; generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, waveZ_add_left, Finset.prod_insert hi, ih]

omit [Request] [Design] [Forecast] [Fintype ι] in
theorem phase_sum (x : ι → K) (s : Finset ι) :
    KC.phase (∑ i ∈ s, x i) = ∏ i ∈ s, KC.phase (x i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, KC.phase_add, Finset.prod_insert hi, ih]

variable [FourierTheory]
  {V SV : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V SV] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]
  [Module KC V] [IsScalarTower K KC V]
  {W SW : Type} [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W]
  [Reps W SW] [AddCommGroup SW] [Module ℝ SW] [RepsCart W SW]
  [Module KC W] [IsScalarTower K KC W]

namespace Hums

theorem expand_exact {f : Pair → V} (hf : R.Hums n p f)
    (h : R.Chamber p) (hn : n ≤ R.c.wall) (x : Pair) :
    f x = ∑ a ∈ (R.roll p).filter (R.Plays n p),
      waveZ (R.pairFreq a) x • R.chime f a := by
  refine (congrFun (hf.expand h hn) x).trans (Finset.sum_subset (Finset.filter_subset ..) ?_).symm
  intro a ha g
  rw [Finset.mem_filter] at g
  have hz : R.chime f a = 0 := by
    by_contra hnz; exact g ⟨ha, hf.plays h.toKeyed hn (h.tickets ha) hnz⟩
  rw [hz, smul_zero]

variable (G : MultilinearMap KC (fun _ : ι => V) W)
  {f : ι → Pair → V} (hf : ∀ i, R.Hums (m i) p (f i))
  (h : R.Chamber p) (hm : ∑ i, m i ≤ R.c.wall)

include hf h hm

omit [Module K W] [Prices W] [Arcs W] [Cart W] [IsScalarTower K KC W] in
theorem multilinear_expand :
    (fun x => G (fun i => f i x)) =
      fun x => ∑ a ∈ R.broad m p,
        waveZ (R.pairFreq (R.total a)) x • G (fun i => R.chime (f i) (a i)) := by
  funext x
  rw [funext (fun i => (hf i).expand_exact h
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hm) x),
    G.map_sum_finset]
  apply Finset.sum_congr rfl
  intro a _
  rw [G.map_smul_univ, h.toKeyed.wave_total]

theorem multilinear :
    R.Hums (∑ i, m i) p (fun x => G (fun i => f i x)) := by
  rw [multilinear_expand G hf h hm]
  exact sum fun a ha => single h.toKeyed _ fun _ => h.plays_total hm ha

theorem multilinear_chime (ht : R.Tickets ℓ) :
    R.chime (fun x => G (fun i => f i x)) ℓ =
      ∑ a ∈ R.broad m p, if R.total a = ℓ then G (fun i => R.chime (f i) (a i)) else 0 := by
  rw [multilinear_expand G hf h hm, chime_sum]
  exact Finset.sum_congr rfl fun a ha => chime_single h.toKeyed ht (R.total a) _
    (fun _ => (h.plays_total hm ha).toAllowed.mono hm)

theorem multilinear_sound (t : R.Tuning) (ht : R.Tickets ℓ) :
    R.sound t (fun x => G (fun i => f i x)) ℓ =
      ∑ a ∈ R.broad m p, if R.total a = ℓ then
        R.flash t a • G (fun i => R.sound t (f i) (a i)) else 0 := by
  rw [sound, multilinear_chime G hf h hm ht, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split
  · subst ℓ
    rw [funext (fun i => chime_sound (f := f i) t (a i)), G.map_smul_univ,
      smul_smul, ← phase_sum, ← KC.phase_add, flash, neg_add_eq_sub]
  · exact smul_zero _

end Hums

/-- Pointwise multilinear action; we do not require specifying a
multilinear-map family everywhere. -/
theorem band_multilinear {f : ι → Cyl → V} (G : Place → (ι → V) → W)
    (hg : ∃ B : MultilinearMap KC (fun _ : ι => V) W, G p = B)
    (hf : ∀ i, R.Hums (m i) p (R.wheel (f i) p))
    (h : R.Chamber p) (hm : ∑ i, m i ≤ R.c.wall) (ht : R.Tickets ℓ) :
    R.band ℓ (fun z => G z.2.2 (fun i => f i z)) p =
      ∑ a ∈ R.broad m p, if R.total a = ℓ then
        R.flicker a p • G p (fun i => R.band (a i) (f i) p) else 0 := by
  rw [band_sound]
  change R.sound _ (fun x => G p (fun i => R.wheel (f i) p x)) _ = _
  obtain ⟨B,e⟩ := hg
  rw [e]
  exact Hums.multilinear_sound _ hf h hm _ ht

omit [FourierTheory] in
theorem Stage.broad (st : R.Stage A w) (hp : p ∈ A)
    (hm : ∑ i, m i ≤ R.c.wall) {q} (hq : q ∈ R.hood w p) :
    R.broad m p = R.broad m q := by
  ext a
  rw [(st.room _ hp).mem_broad hm, (st.room _ (st.closed _ hp hq)).mem_broad hm]
  exact forall_congr' fun i => st.stable hp hq
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hm)

theorem Wheels.multilinear [SMulCommClass K KC W]
    {f : ι → Cyl → V} (G : Place → (ι → V) → W)
    (hg : ∀ p ∈ A, ∃ B : MultilinearMap KC (fun _ : ι => V) W, G p = B)
    (hw : ∀ p ∈ A, ∀ g : ι → Place → V, (∀ i, Hol (g i) (R.hood w p)) →
      Hol (fun q => G q (fun i => g i q)) (R.hood w p))
    (hf : ∀ i, R.Wheels A w (m i) (f i))
    (st : R.Stage A w) (hm : ∑ i, m i ≤ R.c.wall) :
    R.Wheels A w (∑ i, m i) (fun z => G z.2.2 (fun i => f i z)) := by
  refine ⟨fun p hp => ?_, fun p hp ℓ ht => ?_⟩
  · change R.Hums _ _ (fun x => G p (fun i => R.wheel (f i) p x))
    obtain ⟨B,e⟩ := hg _ hp
    rw [e]
    exact Hums.multilinear _ (fun i => (hf i).hums _ hp) (st.room _ hp) hm
  · refine Hol.congr (f := fun q => ∑ a ∈ R.broad m p, if R.total a = ℓ then
        R.flicker a q • G q (fun i => R.band (a i) (f i) q) else 0) ?_ ?_
    · refine Hol.sum fun a ha => ?_
      split_ifs
      · exact (st.hol_flicker hp hm ha).smul' (hw _ hp _ fun i =>
          (hf i).hol _ hp _ ((st.room _ hp).tickets
            (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha i)).1))
      · exact .const _
    · intro q hq
      rw [st.broad hp hm hq]
      have hq' := st.closed _ hp hq
      exact (band_multilinear _ (hg _ hq') (fun i => (hf i).hums _ hq')
        (st.room _ hq') hm ht).symm

omit [FourierTheory] in
/-- Beat residual independent of time. -/
theorem flicker_time (h : R.toneS.Balanced R.pay) (a : ι → R.r.Label)
    (p q : Place) (e : p.2 = q.2) : R.flicker a p = R.flicker a q := by
  have ht : R.tone (R.total a) = ∑ i, R.tone (a i) :=
    (h.see _).trans (map_sum (AddMonoidHom.mk' _ R.tone_add) a _)
  simp only [flicker, flash, tuning, arg_def, origin, mul_zero, add_zero, e,
    Finset.sum_add_distrib, ← Finset.sum_mul, ht]
  congr 1
  ring

end Road

/-! ### Pure detuning labels -/

namespace Foundry

open Register

variable (k : Foundry)

/-- Only detuning transactions. -/
structure Det (ℓ : k.register.Label) : Prop where
  e : ℓ.E = 0
  g : ℓ.G = 0
  beam (a j) : ℓ.D (.inr a, j) = 0

namespace Det

open J

variable {k} {ℓ ℓ' : k.register.Label}

theorem zero : k.Det 0 := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem leg (a : k.Detuner) (j : k.Leg) (n : ℤ) :
    k.Det (.beam (.inl a, j) n) := by
  refine ⟨rfl, rfl, fun b i => ?_⟩
  exact Finsupp.single_eq_of_ne (by intro e; cases e)

theorem add (h : k.Det ℓ) (h' : k.Det ℓ') : k.Det (ℓ + ℓ') := by
  constructor
  · rw [Label.E_add, h.e, h'.e, zero_add]
  · rw [Label.G_add, h.g, h'.g, zero_add]
  · intro a j; rw [Label.D_add, Finsupp.add_apply, h.beam, h'.beam, zero_add]

theorem neg (h : k.Det ℓ) : k.Det (-ℓ) := by
  constructor
  · rw [Label.E_neg, h.e, neg_zero]
  · rw [Label.G_neg, h.g, neg_zero]
  · intro a j; rw [Label.D_neg, Finsupp.neg_apply, h.beam, neg_zero]

theorem sum {ι : Type} (s : Finset ι) {a : ι → k.register.Label}
    (h : ∀ i ∈ s, k.Det (a i)) :
    k.Det (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem shift (w : Word k.register.Txn) (hw : ∀ b, w (.inr b) = 0) :
    k.Det (k.pay.shift w) := by
  constructor
  · rw [Payee.E_shift]
    refine (w.dot_congr ?_).trans w.dot_zero
    rintro (a|b) ha
    · rfl
    · exact ((Finsupp.mem_support_iff.mp ha) (hw b)).elim
  · rw [Payee.G_shift]
    refine (w.dot_congr ?_).trans w.dot_zero
    rintro (a|b) ha
    · rfl
    · exact ((Finsupp.mem_support_iff.mp ha) (hw b)).elim
  · intro a j; rw [Payee.D_shift, hw, neg_zero]

theorem see (h : k.Det ℓ) : k.Det (k.pay.see ℓ) :=
  h.add (shift _ fun a => (ℓ.color_apply _).trans (h.beam a _))

theorem code (h : k.Det ℓ) : k.Det (k.pay.code ℓ) :=
  h.add (shift _ fun a => h.beam a _)

end Det
end Foundry

/-- Another loading of the same foundry. -/
abbrev Gateway.reload (f : Gateway) (g : f.Needles) (s : f.Emit → f.Leg → Arrow) :
    Gateway := ⟨f.toFoundry, g, s⟩

namespace Gateway
open J
variable (f : Gateway)

section

variable (g : f.Needles) (s : f.Emit → f.Leg → Arrow)
  {ℓ : f.register.Label} (h : f.Det ℓ)

include h

theorem read_reload {B : Type} [AddCommGroup B] (u : Chirp → B) :
    ((f.reload g s).road.ofChirp u).read ℓ = (f.road.ofChirp u).read ℓ := by
  change Score.read (r := f.register) _ _ = Score.read (r := f.register) _ _
  simp only [Score.read, h.e, h.g, Word.zero_dot, add_zero]
  refine Word.dot_congr _ ?_
  rintro ⟨a|b, i⟩ hi
  · rfl
  · exact ((Finsupp.mem_support_iff.mp hi) (h.beam b i)).elim

theorem pair_reload :
    (f.reload g s).road.pairFreq ℓ = f.road.pairFreq ℓ :=
  Prod.ext (f.read_reload g s h (·.freq)) rfl

theorem chirp_reload :
    (f.reload g s).road.chirp ℓ = f.road.chirp ℓ := by
  unfold Road.chirp
  exact congr (congr (congrArg Chirp.mk (f.read_reload g s h (·.freq)))
    (f.read_reload g s h (·.tone)))
    (funext fun x => f.read_reload g s h (·.space x))

theorem arg_reload :
    (f.reload g s).road.arg ℓ = f.road.arg ℓ := by
  unfold Road.arg
  rw [f.chirp_reload g s h]
  rfl

theorem momentum_reload :
    (f.reload g s).road.momentum ℓ = f.road.momentum ℓ := by
  unfold Road.momentum
  rw [f.chirp_reload g s h]

theorem live_reload {n : ℕ} {t x y : K} (hl : f.road.LiveAt n ℓ t x y) :
    (f.reload g s).road.LiveAt n ℓ t x y where
  toAllowed := hl.toAllowed
  inner := hl.inner
  outer := hl.outer
  coupon := hl.coupon
  halo := hl.halo
  tube := by
    rintro ⟨a|b, i⟩ hi
    · exact hl.tube hi
    · exact (hi (h.beam b i)).elim

end

/-! ### On the bench -/

open Road

abbrev bench : Set Place := {p | f.road.Act p.2.1}
abbrev onBench : Set Cyl := onCyl f.bench

/-- A small local radius on which even the carriers are analytic functions. -/
abbrev brush : ℝ := 2 * f.c.Hfreq

structure Benched : Prop where
  rock : f.bench ⊆ f.c.rock
  shoe (w p) : p ∈ f.bench → f.road.hood w p ⊆ Set.univ ×ˢ disc f.c.flagFee p.2
  pairs : Lifts f.road.pairFreq
  arg : Lifts (Function.uncurry f.road.arg)
  stage (w) : f.road.Stage f.bench w
  tone : f.road.toneS.Balanced f.pay
  regular (p) : f.road.hood .regular p ⊆ f.road.hood .glow p
  brush {p} : p ∈ f.bench → ∀ w, disc f.brush p ⊆ f.road.hood w p
  wave {z : Cyl} : z ∈ f.onBench → ∀ ℓ ∈ f.road.roll z.2.2,
    Hol (fun x => KC.phase (f.road.arg ℓ x)) (disc f.brush z)

variable
  {V SV : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V SV] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]
  [Module KC V] [IsScalarTower K KC V]
  {W SW : Type} [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W]
  [Reps W SW] [AddCommGroup SW] [Module ℝ SW] [RepsCart W SW]
  [Module KC W] [IsScalarTower K KC W]

/-- Only detuning labels occur, and their envelopes are stationary. -/
structure SoloDet (u : Cyl → V) : Prop where
  det {ℓ p} : f.road.Tickets ℓ → p ∈ f.bench → f.road.band ℓ u p ≠ 0 → f.Det ℓ
  still {ℓ p q} : f.road.Tickets ℓ → p ∈ f.bench → p.2 = q.2 →
    f.road.band ℓ u p = f.road.band ℓ u q

/-- A wheel field on the bench, liftable and with y deck symmetry.
The `.glow` version additionally has pure detuning content; the
weights `n` are outer bounds on label cost and are taken at most
`wall` in the results on spectral synthesis and closure. -/
structure Voices (w : GaugeWidth) (n : ℕ) (u : Cyl → V) : Prop where
  wheels : f.road.Wheels f.bench w n u
  lift : LiftsOn u f.onBench
  deck {z y} : z ∈ f.onBench → f.c.DeckY y →
    u (z + (0, 0, 0, 0, y)) = u z
  solo : w = .glow → f.SoloDet u

abbrev Tunes (n : ℕ) (u : Cyl → V) : Prop := f.Voices .regular n u
abbrev Detunes (n : ℕ) (u : Cyl → V) : Prop := f.Voices .glow n u

namespace Benched

variable {f} {z : Cyl} (b : f.Benched)
include b

theorem chamber {p} (hp : p ∈ f.bench) : f.road.Chamber p :=
  (b.stage .regular).room _ hp

theorem small (hz : z ∈ f.onBench) : disc f.brush z ⊆ f.onBench :=
  fun _ hx => (b.stage .regular).closed _ hz
    (b.brush hz .regular (High.snd (High.snd hx)))

theorem wide : WideZ f.onBench := ⟨_, fun _ => b.small⟩

theorem wheels_hol [FourierTheory] [SMulCommClass K KC V] {u : Cyl → V} {w n}
    (h : f.road.Wheels f.bench w n u) (hn : n ≤ f.c.wall) (hz : z ∈ f.onBench) :
    Hol u (disc f.brush z) := by
  have hs := b.stage w
  have hb {x} (hx : x ∈ disc f.brush z) : x.2.2 ∈ f.road.hood w z.2.2 :=
    b.brush hz _ (High.snd (High.snd hx))
  refine Hol.congr (f := fun x => ∑ a ∈ f.road.roll z.2.2,
    f.road.stage a (f.road.band a u) x) ?_ ?_
  · refine Hol.sum fun a ha => ?_
    exact (b.wave hz a ha).smul' ((h.hol _ hz _ ((b.chamber hz).tickets ha)).comp
      (.snd (.snd .id)) (fun _ hx => hb hx))
  · intro x hx
    rw [← hs.roll_eq hz (hb hx)]
    exact (h.expand hs hn (b.small hz hx)).symm

end Benched

namespace Voices
variable {f} {w : GaugeWidth} {u u' : Cyl → V} {m n : ℕ}
variable (b : f.Benched)

include b in
theorem hol [FourierTheory] [SMulCommClass K KC V] (h : f.Voices w n u)
    (hn : n ≤ f.c.wall) {z} (hz : z ∈ f.onBench) :
    Hol u (disc f.brush z) :=
  b.wheels_hol h.wheels hn hz

section
omit [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] [IsScalarTower K KC V]

theorem det {ℓ p} (h : f.Detunes n u) :
    f.road.Tickets ℓ → p ∈ f.bench → f.road.band ℓ u p ≠ 0 → f.Det ℓ :=
  (h.solo rfl).det

theorem still {ℓ p q} (h : f.Detunes n u) :
    f.road.Tickets ℓ → p ∈ f.bench → p.2 = q.2 →
    f.road.band ℓ u p = f.road.band ℓ u q :=
  (h.solo rfl).still

include b in
theorem regular (h : f.Detunes n u) : f.Tunes n u where
  wheels := ⟨h.wheels.hums, fun p hp a ht => (h.wheels.hol p hp a ht).mono (b.regular p)⟩
  lift := h.lift
  deck := h.deck
  solo := by intro; contradiction

include b in
theorem mono (h : f.Voices w m u)
    (hn : n ≤ f.c.wall) (hle : m ≤ n) : f.Voices w n u where
  wheels := h.wheels.mono (b.stage w) hn hle
  lift := h.lift
  deck := h.deck
  solo := h.solo

include b in
theorem congr (h : f.Voices w n u) (e : f.onBench.EqOn u u') : f.Voices w n u' where
  wheels := h.wheels.congr (b.stage w) e
  lift := h.lift.congr e
  deck {z y} hz hy := by
    rw [← e hz, ← e (show z + (0, 0, 0, 0, y) ∈ f.onBench from by
      change f.road.Act (z.2.2.2.1 + 0)
      rw [add_zero]; exact hz)]
    exact h.deck hz hy
  solo hw := by
    constructor
    · intro ℓ p ht hp; rw [← f.road.band_congr e ℓ hp]
      exact (h.solo hw).det ht hp
    · intro ℓ p q ht hp he; have hq : q ∈ f.bench := by
        change f.road.Act _; rw [← he]; exact hp
      rw [← f.road.band_congr e ℓ hp, ← f.road.band_congr e ℓ hq]
      exact (h.solo hw).still ht hp he

end

omit [IsScalarTower K KC V] in
theorem add (h : f.Voices w n u) (h' : f.Voices w n u') :
    f.Voices w n (fun z => u z + u' z) where
  wheels := h.wheels.add h'.wheels
  lift := h.lift.add h'.lift
  deck hz hy := congrArg₂ (· + ·) (h.deck hz hy) (h'.deck hz hy)
  solo hw := by
    constructor
    · intro ℓ p ht hp
      rw [band_add]
      contrapose!
      intro ha
      simp only [not_ne_iff.mp (mt ((h.solo hw).det ht hp) ha),
        not_ne_iff.mp (mt ((h'.solo hw).det ht hp) ha), add_zero]
    · intro ℓ p q ht hp he
      rw [band_add]
      exact congrArg₂ (· + ·) ((h.solo hw).still ht hp he) ((h'.solo hw).still ht hp he)

theorem linear (L : V →ₗ[KC] W) (h : f.Voices w n u) :
    f.Voices w n (fun z => L (u z)) where
  wheels := h.wheels.linear L
  lift := h.lift.linear (L.restrictScalars K)
  deck hz hy := congrArg L (h.deck hz hy)
  solo hw := by
    constructor
    · intro ℓ p ht hp
      rw [band_linear]
      contrapose!
      intro ha
      simp only [not_ne_iff.mp (mt ((h.solo hw).det ht hp) ha), map_zero]
    · intro ℓ p q ht hp he
      rw [band_linear]
      exact congrArg L ((h.solo hw).still ht hp he)

variable [FourierTheory]
include b

theorem place (v : Place → V) (hl : LiftsOn v f.bench)
    (hw : ∀ p ∈ f.bench, Hol v (f.road.hood w p))
    (hd : ∀ p ∈ f.bench, ∀ y, f.c.DeckY y → v (p + (0, 0, y)) = v p)
    (hs : w = .glow → ∀ p ∈ f.bench, ∀ q : Place, p.2 = q.2 → v p = v q) :
    f.Voices w n (fun z => v z.2.2) where
  wheels := .place (b.stage w).toKeyed hw
  lift := hl.comp (.snd (.snd .id)) (fun _ hx => hx)
  deck hz := hd _ hz _
  solo h := by
    constructor
    · intro ℓ p ht _
      classical
      rw [band_place (b.stage w).toKeyed ht]
      split
      · subst ℓ; intro; exact .zero
      intro h0; exact (h0 rfl).elim
    · intro ℓ p q ht hp he
      classical
      rw [band_place (b.stage w).toKeyed ht]
      split
      · exact hs h _ hp _ he
      · rfl

theorem const (v : V) : f.Voices w n (fun _ => v) :=
  place b (fun _ => v) (.const _) (fun _ _ => .const _)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

theorem sum {ι : Type} (s : Finset ι) {u : ι → Cyl → V}
    (h : ∀ i ∈ s, f.Voices w n (u i)) :
    f.Voices w n (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact const b 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

omit [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] [IsScalarTower K KC V]
  [FourierTheory] in
theorem hums_back {p q : Place} (h : f.Detunes n u)
    (hn : n ≤ f.c.wall) (hp : p ∈ f.bench) (he : p.2 = q.2) :
    f.road.Hums n p (f.road.wheel u q) := by
  have hq : q ∈ f.bench := by change f.road.Act _; rw [← he]; exact hp
  have k := h.wheels.hums q hq
  refine ⟨k.lifts, k.period, fun r hr e => ?_⟩
  obtain ⟨ℓ, a, rfl⟩ := k.spectrum hr e
  have ht := a.toAllowed.mono hn
  refine ⟨ℓ, (h.wheels.bands (b.chamber hp).toKeyed hn).plays ht hp ?_, rfl⟩
  rw [h.still ht hp he, band_sound, Ne, sound_eq_zero]
  exact e

open Classical in
theorem multilinear [SMulCommClass K KC W]
    {ι : Type} [Fintype ι] {m : ι → ℕ} {v : ι → Cyl → V}
    (G : Place → (ι → V) → W)
    (hg : ∀ p ∈ f.bench, ∃ B : MultilinearMap KC (fun _ : ι => V) W, G p = B)
    (hw : ∀ p ∈ f.bench, ∀ g : ι → Place → V, (∀ i, Hol (g i) (f.road.hood w p)) →
      Hol (fun q => G q (fun i => g i q)) (f.road.hood w p))
    (hl : LiftsOn (Function.uncurry G) (f.bench ×ˢ Set.univ))
    (hd : ∀ p ∈ f.bench, ∀ y, f.c.DeckY y → G (p + (0, 0, y)) = G p)
    (hs : w = .glow → ∀ p ∈ f.bench, ∀ q : Place, p.2 = q.2 → G p = G q)
    (h : ∀ i, f.Voices w (m i) (v i)) (hm : ∑ i, m i ≤ f.c.wall) :
    f.Voices w (∑ i, m i) (fun z => G z.2.2 (fun i => v i z)) where
  wheels := .multilinear G hg hw (fun i => (h i).wheels) (b.stage w) hm
  lift := hl.comp (f := fun z : Cyl => (z.2.2, fun i => v i z))
    (.pair (.snd (.snd .id)) (.pi fun i => (h i).lift)) (fun _ hz => ⟨hz, trivial⟩)
  deck hz hy := _root_.congr (hd _ hz _ hy) (funext fun i => (h i).deck hz hy)
  solo he := by
    subst w
    have hn i : m i ≤ f.c.wall :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hm
    constructor
    · intro ℓ p ht hp
      rw [band_multilinear G (hg _ hp) (fun i => (h i).wheels.hums _ hp)
        (b.chamber hp) hm ht]
      intro ne
      obtain ⟨a, ha, nea⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
      split at nea
      · subst ℓ
        obtain ⟨B, hB⟩ := hg _ hp
        rw [hB] at nea
        apply Foundry.Det.see
        apply Foundry.Det.sum
        intro i _
        refine (h i).det (((b.chamber hp).mem_broad hm |>.mp ha i).toAllowed.mono (hn i)) hp
          (fun h0 => nea ?_)
        rw [B.map_coord_zero i, smul_zero]; exact h0
      · exact (nea rfl).elim
    · intro ℓ p q ht hp e
      rw [band_sound, band_sound]
      change f.road.sound _ (fun x => G p (fun i => f.road.wheel (v i) p x)) ℓ =
        f.road.sound _ (fun x => G q (fun i => f.road.wheel (v i) q x)) ℓ
      obtain ⟨B, hB⟩ := hg _ hp
      rw [← hs rfl _ hp _ e, hB,
        Hums.multilinear_sound B (fun i => (h i).wheels.hums _ hp) (b.chamber hp) hm _ ht,
        Hums.multilinear_sound B (fun i => hums_back b (h i) (hn i) hp e) (b.chamber hp) hm _ ht]
      apply Finset.sum_congr rfl
      intro a ha
      split
      · refine congrArg₂ (· • ·) (f.road.flicker_time b.tone a _ _ e) (congrArg B (funext fun i => ?_))
        exact (h i).still (((b.chamber hp).mem_broad hm |>.mp ha i).toAllowed.mono (hn i)) hp e
      · rfl

section

open Filter

variable [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory]

theorem dx [SMulCommClass K KC V] (h : f.Voices w n u)
    (hn : n ≤ f.c.wall) (i : Fin 4) :
    f.Voices w n (Spool.dx f.c i u) := by
  have st := b.stage w
  obtain ⟨wh, e⟩ := h.wheels.differentiated st hn i
  refine ⟨wh, ?_, ?_, fun hw => ?_⟩
  · exact (h.lift.difZ_local (fun _ hz => ⟨b.small hz, h.hol b hn hz⟩)).comp
      (.pair .id (.const _)) (fun _ hz => ⟨hz, trivial⟩)
  · intro z y hz hy
    apply difZ_congr_line
    filter_upwards [(limZ_line z (step f.c i)).tendsto.eventually
      (show ∀ᶠ x in nhdsZ z, x ∈ f.onBench from b.wide.near hz)] with t ht
    rw [add_right_comm]
    exact h.deck ht hy
  · subst w
    have hood p : ∀ᶠ q in nhdsZ p, q ∈ f.road.hood .glow p := Stage.hood_near
    constructor
    · intro ℓ p ht hp
      rw [e _ ht hp]
      contrapose!
      intro g
      have ez : f.road.band ℓ u =ᶠ[nhdsZ p] fun _ => 0 := by
        filter_upwards [hood p] with q hq
        exact not_ne_iff.mp (mt (h.det ht (st.closed _ hp hq)) g)
      rw [f.c.der_congr ez rfl, f.c.der_zero]
    · intro ℓ p q ht hp he
      have hq : q ∈ f.bench := by change f.road.Act _; rw [← he]; exact hp
      have em : f.road.momentum ℓ p = f.road.momentum ℓ q := by
        simp only [momentum, Chance.momentum, he]
      rw [e _ ht hp, e _ ht hq]
      simp only [Chance.der, em, h.still ht hp he]
      congr 1
      apply difZ_congr_line
      filter_upwards [(limZ_line p (f.c.velocity i)).tendsto.eventually
        (hood p)] with t ht'
      exact h.still ht (st.closed _ hp ht') (by rw [Prod.snd_add, Prod.snd_add, he])

end

omit b [FourierTheory] in
theorem pair {v : Cyl → W} (h : f.Voices w n u) (g : f.Voices w n v) :
    f.Voices w n (fun z => (u z, v z)) := by
  simpa using (h.linear (LinearMap.inl KC V W)).add (g.linear (LinearMap.inr KC V W))

theorem pi {ι : Type} [Fintype ι] {v : ι → Cyl → V} (h : ∀ i, f.Voices w n (v i)) :
    f.Voices w n (fun z i => v i z) := by
  classical
  have e (z : Cyl) : (fun i => v i z) = ∑ i, Pi.single i (v i z) :=
    (Finset.univ_sum_single _).symm
  rw [funext e]
  exact sum b _ (fun i _ => (h i).linear (LinearMap.single KC (fun _ => V) i))

theorem jet [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory]
    {u : Cyl → KM} (h : f.Voices w n u)
    (hn : n ≤ f.c.wall) :
    f.Voices w n (f.c.jet u) :=
  h.pair ((pi b (h.dx b hn)).pair (pi b fun i => pi b fun j =>
    (h.dx b hn j).dx b hn i))

end Voices

/-! ### Stability on reloading the gliders -/

section

omit [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV] [IsScalarTower K KC V]

variable {f} {u : Cyl → V} {n : ℕ} (g : f.Needles) (s : f.Emit → f.Leg → Arrow)

theorem band_det_reload (f : Gateway) (g : f.Needles) (s : f.Emit → f.Leg → Arrow)
    {ℓ : f.register.Label} (hd : f.Det ℓ) (u : Cyl → V) :
    (f.reload g s).road.band ℓ u = f.road.band ℓ u := by
  funext p
  rw [band, band, f.arg_reload g s hd, f.pair_reload g s hd]
  rfl

variable (hu : f.Detunes n u) (hn : n ≤ f.c.wall)

include hu hn

theorem Voices.reload_wheel {p} (hp : p ∈ f.bench) :
    (f.reload g s).road.Hums n p (f.road.wheel u p) ∧
      (∀ k, CartInt k → fourierCoeffZ (f.road.wheel u p) k ≠ 0 →
        ∃ ℓ, (f.reload g s).road.Plays n p ℓ ∧
          (f.reload g s).road.pairFreq ℓ = k ∧ f.Det ℓ) := by
  have h := hu.wheels.hums _ hp
  refine and_iff_right_of_imp ?_ |>.mpr ?_
  · exact fun e => ⟨h.lifts, h.period, fun k hk he =>
      match e k hk he with
      | ⟨ℓ,hl,eq,_⟩ => ⟨ℓ,hl,eq⟩⟩
  intro k hk he
  obtain ⟨ℓ,hl,rfl⟩ := h.spectrum hk he
  have hd := hu.det (hl.toAllowed.mono hn) hp (by rw [band_sound, Ne, sound_eq_zero]; exact he)
  exact ⟨ℓ, f.live_reload g s hd hl, f.pair_reload g s hd, hd⟩

theorem Voices.reload_band (b : (f.reload g s).Benched)
    {ℓ : f.register.Label} (ht : f.road.Tickets ℓ) :
    f.bench.EqOn ((f.reload g s).road.band ℓ u) (f.road.band ℓ u) := by
  by_cases hd : f.Det ℓ
  · rw [f.band_det_reload g s hd]; exact fun _ _ => rfl
  intro p hp
  rw [not_ne_iff.mp (mt (hu.det ht hp) hd), band_sound, sound_eq_zero]
  by_contra he
  have k := (b.chamber hp).toKeyed
  obtain ⟨_, hl, eq, ha⟩ := (hu.reload_wheel g s hn hp).2 _ (k.pair_int ℓ) he
  exact hd ((k.inj (hl.toAllowed.mono hn) ht eq) ▸ ha)

theorem Voices.reload (b : (f.reload g s).Benched) :
    (f.reload g s).Detunes n u where
  wheels :=
    { hums := fun _ hp => (hu.reload_wheel g s hn hp).1
      hol := fun p hp ℓ ht => (hu.wheels.hol p hp ℓ ht).congr fun _ hq =>
        (hu.reload_band g s hn b ht ((b.stage .glow).closed _ hp hq)).symm }
  lift := hu.lift
  deck := hu.deck
  solo _ := by
    constructor
    · intro ℓ p ht hp
      rw [hu.reload_band g s hn b ht hp]
      exact hu.det ht hp
    · intro ℓ p q ht hp he
      have hq : q ∈ f.bench := by change f.road.Act _; rw [← he]; exact hp
      rw [hu.reload_band g s hn b ht hp, hu.reload_band g s hn b ht hq]
      exact hu.still ht hp he

end
end Gateway

/-!
## Bare vertices through the acting region

Uses the pocket geometry estimates to give the widths and deck and
detuning compatibility of vertex operations.
-/

namespace Chance
variable (c : Chance)

abbrev floorBox (p : Place) : Set Place :=
  Set.univ ×ˢ disc c.flagFee p.2

theorem mem_floorBox (p) : p ∈ c.floorBox p := ⟨trivial, by simp⟩

theorem wide_floorBox (p) : WideZ (c.floorBox p) := .prod .univ (.disc ..)

theorem floorBox_rock {p} (hp : p ∈ c.rock) : c.floorBox p ⊆ c.rock := by
  intro z hz
  have h := hz.2
  change High _ _ at h
  show Price _ z.2.1
  exact (sub_add_cancel z.2.1 p.2.1) ▸ h.fst.price.add hp

theorem vel_xy (i : Fin 4) : Price 0 (c.velocity i).2 := by
  show Price 0 ((Pi.single i 1 : Fin 4 → K) 2, (Pi.single i 1 : Fin 4 → K) 3)
  constructor <;> simp only [Pi.single_apply] <;> split <;> first | exact .zero | exact .one

theorem floorBox_line {p z} (hz : z ∈ c.floorBox p)
    (i : Fin 4) (t : K) (ht : High c.flagFee t) :
    z + t • c.velocity i ∈ c.floorBox p := by
  refine ⟨trivial, ?_⟩
  have h : High c.flagFee (t • (c.velocity i).2) :=
    by simpa only [add_zero] using ht.smul_price (c.vel_xy i)
  change High _ (z.2 + t • (c.velocity i).2 - p.2)
  rw [add_sub_right_comm]
  exact High.add hz.2 h

namespace Rock
variable {c} (r : c.Rock)
include r

theorem metric {p} (hp : p ∈ c.rock) : EE.IsMetric (c.met p) where
  isSymm := Matrix.IsSymm.map (r.close hp).symm _
  isUnit_det := by
    let a := algebraMap K KC
    change IsUnit ((a.mapMatrix (c.gp p)).det)
    rw [← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr (r.det hp).ne).map _

section
variable [ArcTheory]

theorem spot {p} (hp : p ∈ c.rock) : Hol c.spot (c.floorBox p) :=
  c.hol_pack (r.met.wide hp) (.const _) (c.wide_floorBox p)

theorem ground {p} (hp : p ∈ c.rock) {Λp : KC}
    (h : Price (- (0:ℝ) - 2 * c.flagFee) Λp) :
    Bare.Ground 0 c.flagFee Λp (c.volume p) (c.spot p) where
  nonneg := le_rfl
  metric := r.metric hp
  cosmo := h
  vol := by rw [neg_zero]; exact r.vol.price hp
  inv := by rw [neg_zero]; exact r.met_inv.price hp
  jet := by
    rw [neg_zero]
    exact c.count_pack (c.wide_floorBox p) (r.met.wide hp) (.const _)
      (fun x hx => r.met.price (c.floorBox_rock hp hx)) (fun _ _ => .zero)
      (fun _ hx => c.floorBox_line hx) (c.mem_floorBox p)
end

theorem volume_sq {p} (hp : p ∈ c.rock) :
    c.volume p ^ 2 = -(c.met p).det := by
  rw [volume, ← KC.ofK_pow, K.sq_sqrt (neg_nonneg.mpr (r.det hp).le), KC.ofK_neg]
  exact congrArg (-·) ((algebraMap K KC).map_det _)

theorem det_inv {p} (hp : p ∈ c.rock) :
    -((c.volume p)⁻¹ ^ 2) = (c.met p).det⁻¹ := by
  rw [inv_pow, r.volume_sq hp, inv_neg, neg_neg]

theorem wide_di {p} (hp : p ∈ c.rock) : Hol (fun z => (c.met z).det⁻¹) (c.floorBox p) :=
  ((r.vol_inv.wide hp).pow 2).neg.congr (fun _ hz => r.det_inv (c.floorBox_rock hp hz))

theorem lift_di : LiftsOn (fun z => (c.met z).det⁻¹) c.rock :=
  (r.vol_inv.lifts.pow 2).neg.congr (fun _ hz => r.det_inv hz)

omit r in
theorem disc_floorBox (c : Chance) (p : Place) : disc c.flagFee p ⊆ c.floorBox p :=
  fun _ h => ⟨trivial, High.snd h⟩

theorem deck {p y} (hp : p ∈ c.rock) (hy : c.DeckY y) :
    c.spot (p + (0, 0, y)) = c.spot p := by
  rw [Chance.spot, pack_shift]
  refine c.pack_congr ?_ (.refl ..)
  filter_upwards [disc_mem_nhdsZ c.flagFee] with z hz
  exact r.met.deck (c.floorBox_rock hp (disc_floorBox c p hz)) hy
end Rock

theorem spot_eq {p q : Place} (e : p.2 = q.2) :
    c.spot p = c.spot q := by
  have eq : p = q + (p.1 - q.1, (0 : Pair)) := Prod.ext (by simp) (by simpa using e)
  refine (congrArg c.spot eq).trans ((c.pack_shift (P := 0) _ _ _).trans
    (c.pack_congr ?_ (.refl ..)))
  refine Filter.Eventually.of_forall fun z => ?_
  simp [met, gp, mid]

end Chance

/-! ## Joint lifts -/

namespace Spool

variable {P Q : Type} [Reps P Q]
  {A R B S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

/-- Disc-wise holomorphy, jointly liftable on a disc-saturated domain. -/
structure Filament (U : Set (P × A)) (r : ℝ) (f : P → A → B) : Prop where
  lifts : LiftsOn (Function.uncurry f) U
  wide (p a) : (p, a) ∈ U → Hol (f p) (disc r a)
  reach (p a) : (p, a) ∈ U → ∀ b ∈ disc r a, (p, b) ∈ U

variable [TransferTheory] [FilterTheory] [ArcTheory]

omit [Request] [Design] [Forecast] in
theorem Filament.dif {U : Set (P × A)} {r f}
    (h : Filament U r f) (v : A) :
    Filament U r (fun p a => (difZ (f p) a v : B)) where
  lifts := by
    refine LiftsOn.difZ_family (f := fun z : P × A => f z.1) (a := Prod.snd)
      (v := fun _ => v) ?_ (fun _ hz => h.wide _ _ hz) (.snd .id) (.const _)
    exact h.lifts.comp (f := fun z : (P × A) × A => (z.1.1, z.2))
      (.pair (.fst (.fst .id)) (.snd .id)) (fun _ hz => h.reach _ _ hz.1 _ hz.2)
  wide _ _ hz := (h.wide _ _ hz).hol_difZ_const (.disc ..) _
  reach := h.reach

namespace Filament
variable {r : ℝ} (c : Chance)

theorem dx {U : Set (P × Cyl)} {f : P → Cyl → B}
    (h : Filament U r f) (i : Fin 4) :
    Filament U r (fun p => Spool.dx c i (f p)) := h.dif _

theorem lift_jet {U : Set (P × Cyl)} {f : P → Cyl → KM}
    (h : Filament U r f) :
    LiftsOn (fun z => c.jet (f z.1) z.2) U :=
  .pair h.lifts (.pair (.pi fun i => (h.dx c i).lifts)
    (.pi fun i => .pi fun j => ((h.dx c j).dx c i).lifts))

variable {U : Set (P × Place)} {m : P → Chance.Covector}

theorem dp {f : P → Place → B} (h : Filament U r f) (i : Fin 4) :
    Filament U r (fun p => c.dp i (f p)) := h.dif _

variable {f : P → Place → KM}

theorem der (h : Filament U r f) (k : Filament U r m) (i : Fin 4) :
    Filament U r (fun p => c.der (m p) i (f p)) where
  lifts := (h.dp c i).lifts.add (.smul (.mul (.const _) (k.lifts.apply i).ofK) h.lifts)
  wide _ _ hz := c.hol_der (h.wide _ _ hz) (k.wide _ _ hz) (.disc ..) i
  reach := h.reach

theorem pack (h : Filament U r f) (k : Filament U r m) :
    Filament U r (fun p => c.pack (m p) (f p)) where
  lifts := .pair h.lifts (.pair (.pi fun i => (h.der c k i).lifts)
    (.pi fun i => .pi fun j => ((h.der c k j).der c k i).lifts))
  reach := h.reach
  wide _ _ hz := c.hol_pack (h.wide _ _ hz) (k.wide _ _ hz) (.disc ..)

end Filament
end Spool

theorem Chance.Rock.lift_spot [TransferTheory] [FilterTheory] [ArcTheory]
    {c : Chance} (r : c.Rock) : LiftsOn c.spot c.rock := by
  have f : Filament (Set.univ ×ˢ c.rock) c.flagFee (fun _ : Place => c.met) := {
    lifts := r.met.lifts.comp (f := Prod.snd) (.snd .id) (fun _ hz => hz.2)
    wide := fun _ _ hz => (r.met.wide hz.2).mono (disc_floorBox ..)
    reach := fun _ _ hz _ hw =>
      ⟨trivial, c.floorBox_rock hz.2 (disc_floorBox _ _ hw)⟩
  }
  have m : Filament (Set.univ ×ˢ c.rock) c.flagFee (fun _ : Place => (0 : Covector)) :=
    ⟨.const _, fun _ _ _ => .const _, f.reach⟩
  exact (f.pack c m).lifts.comp (f := fun z => (z,z)) (.pair .id .id)
    (fun _ hz => ⟨trivial, hz⟩)

namespace Gateway

variable [FourierTheory] {f : Gateway}
variable {V S : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V S] [AddCommGroup S] [Module ℝ S] [RepsCart V S]
  [Module KC V] [IsScalarTower K KC V]

section Lifts
variable [SMul ℂ S] [RepsSMul KC ℂ V S]
variable {P Q : Type} [Reps P Q] {U : Set P} {ℓ : P → f.register.Label}

theorem Benched.lift_band (b : f.Benched) (hℓ : LiftsOn ℓ U)
    {p : P → Place} (hp : LiftsOn p U) {v : P → Cyl → V}
    (hv : LiftsOn (fun z : P × K × K => v z.1 (z.2.1, z.2.2, p z.1))
      (U ×ˢ Set.univ)) :
    LiftsOn (fun x => f.road.band (ℓ x) (v x) (p x)) U := by
  have ha : LiftsOn (fun x => f.road.arg (ℓ x) (origin (p x))) U :=
    b.arg.comp (f := fun x => (ℓ x, origin (p x)))
      (hℓ.pair (.pair (.const _) (.pair (.const _) hp))) (fun _ _ => trivial)
  unfold Road.band
  refine ha.neg.phase.smul ?_
  refine liftsOn_fourierCoeffZ (f := fun x t => v x (f.road.spin (origin (p x)) t))
    ?_ (b.pairs.comp (f := ℓ) hℓ (fun _ _ => trivial))
  refine hv.comp (f := fun z : P × Pair =>
    (z.1, 0 + f.key.period * z.2.2, 0 + (2 * K.pi) * z.2.1))
    ?_ (fun _ hz => ⟨hz.1, trivial⟩)
  exact .pair (.fst .id) (.pair (.add (.const _) (.mul (.const _) (.snd (.snd .id))))
    (.add (.const _) (.mul (.const _) (.fst (.snd .id)))))

theorem Voices.lift_band {v : Cyl → V} {w n}
    (h : f.Voices w n v) (b : f.Benched)
    (hℓ : LiftsOn ℓ U) {p : P → Place} (hp : LiftsOn p U)
    (hb : Set.MapsTo p U f.bench) :
    LiftsOn (fun x => f.road.band (ℓ x) v (p x)) U := by
  refine b.lift_band (v := fun _ => v) hℓ hp ?_
  exact h.lift.comp (f := fun z : P × K × K => (z.2.1, z.2.2, p z.1))
    (.pair (.fst (.snd .id)) (.pair (.snd (.snd .id))
      (hp.comp (f := Prod.fst) (.fst .id) (fun _ hz => hz.1)))) (fun _ hz => hb hz.1)

theorem Voices.lift_lane {v : Cyl → V} {w n}
    (h : f.Voices w n v) (b : f.Benched) (l : f.register.Label) :
    LiftsOn (f.road.band l v) f.bench :=
  h.lift_band b (.const l) .id (Set.mapsTo_id _)

end Lifts

/-! ## Vertices -/
end Gateway

namespace Chance
variable (c : Chance)

def vertex (Λp : KC) {n : ℕ} (p : Place) (h : Fin n → Bare.Jet) : KM :=
  Bare.vertex Λp (c.volume p) (c.spot p) h

abbrev voice (Λp : KC) {n : ℕ} (h : Fin n → Cyl → Bare.Jet) : Cyl → KM :=
  fun z => c.vertex Λp z.2.2 (fun i => h i z)

namespace Rock
variable [Bare.Theory] {c} (r : c.Rock) (Λp : KC) {n : ℕ}
include r

theorem multilinear {p} (hp : p ∈ c.rock) :
    ∃ B : MultilinearMap KC (fun _ : Fin n => Bare.Jet) KM, c.vertex Λp p = B :=
  ⟨Bare.vertexMap _ _ (g := c.spot p) (r.metric hp) n, rfl⟩

variable [ArcTheory]

theorem hol_vertex {S : Set Place} {p} (hp : p ∈ c.rock) (hs : S ⊆ c.floorBox p)
    {g : Fin n → Place → Bare.Jet} (hg : ∀ i, Hol (g i) S) :
    Hol (fun q => c.vertex Λp q (fun i => g i q)) S :=
  fun _ ha he =>
    Bare.vertex_arc (.const _) (((r.vol.wide hp).mono hs) ha he)
      (((r.spot hp).mono hs) ha he) (((r.wide_di hp).mono hs) ha he)
      (fun i => hg i ha he)

theorem lift_vertex [TransferTheory] [FilterTheory] :
    LiftsOn (Function.uncurry (c.vertex Λp (n := n))) (c.rock ×ˢ Set.univ) :=
  Bare.vertex_liftsOn (.const Λp)
    (r.vol.lifts.comp (f := Prod.fst) (.fst .id) (fun _ hz => hz.1))
    (r.lift_spot.comp (f := Prod.fst) (.fst .id) (fun _ hz => hz.1))
    (r.lift_di.comp (f := Prod.fst) (.fst .id) (fun _ hz => hz.1)) (.snd .id)

end Rock

theorem Rock.deck_vertex {c : Chance} (r : c.Rock) (Λp : KC) {n : ℕ}
    {p y} (hp : p ∈ c.rock) (hy : c.DeckY y) :
    c.vertex Λp (n := n) (p + (0, 0, y)) = c.vertex Λp p := by
  unfold vertex
  rw [r.vol.deck hp hy, r.deck hp hy]

theorem vertex_eq (Λp : KC) {n : ℕ} {p q : Place} (e : p.2 = q.2) :
    c.vertex Λp (n := n) p = c.vertex Λp q := by
  have h : c.volume p = c.volume q := by simp [volume, gp, mid, e]
  unfold vertex
  rw [c.spot_eq e, h]

end Chance

namespace Gateway

open Road
variable {f : Gateway} (r : f.c.Rock) (b : f.Benched) (Λp : KC)
variable [FourierTheory] [Bare.Theory]
  {w : GaugeWidth} {n : ℕ} {m : Fin n → ℕ}
  {h : Fin n → Cyl → Bare.Jet} (hh : ∀ i, f.Voices w (m i) (h i))
  (hm : ∑ i, m i ≤ f.c.wall)
include r b hh hm

theorem voice [TransferTheory] [FilterTheory] [ArcTheory] :
    f.Voices w (∑ i, m i) (f.c.voice Λp h) :=
  Voices.multilinear b (f.c.vertex Λp)
    (fun _ hp => r.multilinear _ (b.rock hp))
    (fun _ hp _ hg => r.hol_vertex _ (b.rock hp) (b.shoe w _ hp) hg)
    ((r.lift_vertex Λp).mono (Set.prod_mono_left b.rock))
    (fun _ hp _ hy => r.deck_vertex _ (b.rock hp) hy)
    (fun _ _ _ _ e => f.c.vertex_eq Λp e)
    hh hm

open Classical in
theorem band_voice {p} (hp : p ∈ f.bench) {ℓ} (ht : f.road.Tickets ℓ) :
    f.road.band ℓ (f.c.voice Λp h) p =
      ∑ a ∈ f.road.broad m p,
        if f.road.total a = ℓ then
          f.road.flicker a p • f.c.vertex Λp p (fun i => f.road.band (a i) (h i) p)
        else 0 :=
  band_multilinear (f.c.vertex Λp) (r.multilinear Λp (b.rock hp))
    (fun i => (hh i).wheels.hums p hp) (b.chamber hp) hm ht

theorem band_voice_ne {p} (hp : p ∈ f.bench) {ℓ} (ht : f.road.Tickets ℓ)
    (hne : f.road.band ℓ (f.c.voice Λp h) p ≠ 0) :
    ∃ a ∈ f.road.broad m p, f.road.total a = ℓ ∧
      ∀ i, f.road.band (a i) (h i) p ≠ 0 := by
  classical
  rw [band_voice r b Λp hh hm hp ht] at hne
  obtain ⟨a, ha, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split at hx
  · refine ⟨a, ha, by assumption, fun i he => hx ?_⟩
    obtain ⟨B, e⟩ := r.multilinear Λp (n := n) (b.rock hp)
    rw [e, B.map_coord_zero _ he, smul_zero]
  · exact (hx rfl).elim

end Gateway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
