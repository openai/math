module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.RestoreSymbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Divergence gain on a single Fourier slot

For recovering in emission (ADS demit, bchirp), transfer the divergence
estimate from all settings of the sky/control angles to each Fourier
slot.

In Cartesian coordinates the divergence operator at the venue commutes
with taking slots, on the patch where the venue stays fixed as we vary
these angles. The projector has no price loss. This applies on either
observation region in `House.Gain`. After solving on each slot we can
sum without price loss again, due to the finite local catalogue.

Use this to recover:
* soft slot: evolve in depth;
* hard slot: use the lever of `Symbol`. Divergence in Cartesian
  coordinates is cheap to convert to the pocket chart. Removing
  the carrier wave then leaves small errors compared with the principal
  frequency (the slow derivative uses lane widths).
* Iterate after summing, so we can reuse the divergence gain.

The price argument works also on top regions (near one aperture,
restricted y, above a depth threshold). Here it matters that we can take
a radial derivative price from one-sided data.

This file does the recovery from fields satisfying the geometric
setup `Locate.Setup`. See `recovery_of`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool Pict
open scoped Matrix ComplexConjugate FastAdd

variable [Request] [Design] [Forecast] [Zoom]

namespace Locate
open Shuttle

/-! ## Fourier in the spectators -/

section
omit [Request] [Design] [Forecast]

/-- Liftability of the waves, including in parameters. -/
theorem lift_wave {A R : Type} [Reps A R] {s : Set A}
    {g h : A → K × K} (hg : LiftsOn g s) (hh : LiftsOn h s) :
    LiftsOn (fun a => waveZ (g a) (h a)) s := by
  simp only [waveZ, pairZ_prod, pairZ_k]
  exact ((hg.fst.mul hh.fst).add (hg.snd.mul hh.snd)).wave

variable [IntegrationTheory]

theorem hol_coeff {A : Type} [Arcs A] {s : Set A}
    {g : K × K → A → KC} (hh : ∀ x, Hol (g x) s)
    (hl : ∀ a ∈ s, Lifts (fun x => g x a)) (k : K × K) :
    Hol (fun a => fourierCoeffZ (fun x => g x a) k) s := by
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  exact hol_integralZ
    (fun x _ => (Hol.const _).mul (hh x))
    (fun a ha => ((lift_wave (.const _) .id).mul
      ((hl a ha).mono (Set.subset_univ _))).integrableZ)

theorem lift_coeff [GenericAPI.FubiniTheory] {A R : Type} [Reps A R] {s : Set A}
    {g : A → K × K → KC} (h : LiftsOn (Function.uncurry g) (s ×ˢ Set.univ))
    {k : A → K × K} (hk : LiftsOn k s) :
    LiftsOn (fun a => fourierCoeffZ (g a) (k a)) s := by
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  exact LiftsOn.integralZ_finite <|
    (lift_wave (hk.neg.comp (.fst .id) (fun _ ha => ha.1)) (.snd .id)).mul
      (h.mono (Set.prod_mono_right (Set.subset_univ _)))

variable [ArcTheory]

theorem dif_coeff {s : Set K4} {X : K4}
    {g : K × K → K4 → KC} (hh : ∀ x, Hol (g x) s)
    (hl : ∀ Y ∈ s, Lifts (fun x => g x Y)) (k : K × K)
    (hx : NearZ X s) (v : K4) :
    difZ (fun Y => fourierCoeffZ (fun x => g x Y) k) X v =
      fourierCoeffZ (fun x => difZ (g x) X v) k := by
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  have evidence := hasDifZ_integralZ_finite_hol (μ := unitZ)
    (fun x _ => (Hol.const (waveZ (-k) x)).mul (hh x))
    (fun Y hy => (lift_wave (.const _) .id).mul
      ((hl Y hy).mono (Set.subset_univ _))) hx v
  exact evidence.difZ.trans <| integralZ_congr fun x _ =>
    ((hh x).atZ hx).difZ_linear (LinearMap.mul K KC (waveZ (-k) x)) v

omit [ArcTheory] in
theorem dif_lifts {s : Set K4} {X : K4}
    {g : K × K → K4 → KC} (hh : ∀ x, Hol (g x) s)
    (hl : ∀ Y ∈ s, Lifts (fun x => g x Y)) (hx : NearZ X s) (v : K4) :
    LiftsOn (fun x => difZ (g x) X v) unitZ.set :=
  (integrableZ_difZ_hol (fun x _ => hh x)
    (fun Y hy => ((hl Y hy).mono (Set.subset_univ _)).integrableZ) hx v).lifts

omit [ArcTheory] [IntegrationTheory] in
theorem coeff_sum {I : Type} [Fintype I] (g : I → K × K → KC) (k : K × K) :
    fourierCoeffZ (fun x => ∑ i, g i x) k = ∑ i, fourierCoeffZ (g i) k := by
  rw [← show ∑ i, g i = fun x => ∑ i, g i x from funext fun _ => Finset.sum_apply _ _ _]
  change fourierCoeffZLinear _ k = _
  rw [map_sum]; exact Finset.sum_apply _ _ _

/-- Fixed control frequencies. -/
def freq (F : K × K → MF) (k : K × K) : MF :=
  fun X => Matrix.of fun i j => fourierCoeffZ (fun x => F x X i j) k

variable {w : ℝ} {F : K × K → MF}

structure Reel (w : ℝ) (F : K × K → MF) : Prop where
  lifts : Lifts (Function.uncurry F)
  hol (x X) : Hol (F x) (disc w X)

namespace Reel

variable (h : Reel w F)
include h

section
omit [IntegrationTheory] [ArcTheory]

theorem lifts_entry (X : K4) (i j) : Lifts (fun x => F x X i j) :=
  (h.lifts.comp (.pair .id (.const X)) (fun _ _ => trivial)).entry i j

theorem hol_entry (x X i j) : Hol (fun Y => F x Y i j) (disc w X) :=
  fun _ ha hm => h.hol x X ha hm i j

theorem price [FourierTheory] {X : K4} {p} (hp : ∀ x, Price p (F x X)) (k) :
    Price p (freq F k X) :=
  fun i j => price_fourierCoeffZ ((h.lifts_entry X i j).mono (Set.subset_univ _))
    (fun x _ => hp x i j) k

end

omit [ArcTheory] in
theorem uniform [GenericAPI.FubiniTheory] (k) : UniformZ w (freq F k) where
  lifts := .matrix fun i j => lift_coeff
    ((h.lifts.comp (.pair (.snd .id) (.fst .id)) (fun _ _ => trivial)).entry i j)
    (.const _)
  hol X := fun _ ha hm i j => hol_coeff (fun x => h.hol_entry x X i j)
    (fun Y _ => h.lifts_entry Y i j) k ha hm

private theorem dm_freq (k X a i j) :
    EE.Spot.dm (freq F k) X a i j =
      fourierCoeffZ (fun x => EE.Spot.dm (F x) X a i j) k :=
  dif_coeff (fun x => h.hol_entry x X i j) (fun Y _ => h.lifts_entry Y i j) k
    (.disc ..) (Pi.single a 1)

theorem div_freq (g : MF) (k X i) :
    Raw.div g (freq F k) X i = fourierCoeffZ (fun x => Raw.div g (F x) X i) k := by
  simp only [Raw.div, EE.Spot.divDen, EE.divDen, h.dm_freq, fourierCoeffZ_add, coeff_sum]
  rw [add_right_inj]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact (fourierCoeffZ_smul _ (fun x => F x X a b) k).symm

omit [ArcTheory] in
private theorem lifts_div (g : MF) (X i) :
    LiftsOn (fun x => Raw.div g (F x) X i) unitZ.set := by
  simp only [Raw.div, EE.Spot.divDen, EE.divDen]
  exact LiftsOn.add (.sum fun a _ =>
    dif_lifts (fun x => h.hol_entry x X a i) (fun Y _ => h.lifts_entry Y a i)
      (.disc ..) (Pi.single a 1)) (.sum fun a _ => .sum fun b _ =>
        .mul (.const _) ((h.lifts_entry X a b).mono (Set.subset_univ _)))

theorem price_div [FourierTheory] {g : MF} {X : K4} {p}
    (hp : ∀ x, Price p (Raw.div g (F x) X)) (k) :
    Price p (Raw.div g (freq F k) X) := by
  intro i
  rw [h.div_freq]
  exact price_fourierCoeffZ (h.lifts_div g X i) (fun x _ => hp x i) k

end Reel
end

/-! ## The Cartesian projector -/

variable (f : Gateway) (t θ : K) (a : Sky)

/-- Circulate the spectators. -/
def spin (x : K × K) : Key (Fin 2) :=
  pack t (θ + f.road.key.period * x.2) (a + Pi.single 1 (2 * K.pi * x.1))

theorem lift_spin : Lifts (spin f t θ a) := by
  refine .pi ?_
  intro i
  rcases i with i|i
  · change Lifts (fun x : K × K => a i + (Pi.single 1 (2 * K.pi * x.1) : Sky) i)
    refine .add (.const _) ?_
    simp only [Pi.single_apply]
    split
    · exact .mul (.const _) (.fst .id)
    · exact .const _
  · fin_cases i
    · change Lifts (fun x : K × K => θ + f.road.key.period * x.2)
      exact .add (.const _) (.mul (.const _) (.snd .id))
    · exact .const t

theorem proj_freq (F : TLine) (ℓ) :
    Shuttle.proj f F ℓ t θ a = freq (F ∘ spin f t θ a) (f.road.pairFreq ℓ) := rfl

variable {w : ℝ} {F : TLine}

theorem reel (h : Width w F) : Reel w (F ∘ spin f t θ a) where
  lifts := h.lifts.comp
    (.pair ((lift_spin f t θ a).comp (.fst .id) (fun _ _ => trivial)) (.snd .id))
    (fun _ _ => trivial)
  hol _ X := (h.hol (_, X)).comp (.pair (.const _) .id)
    (fun _ hy => by rw [disc_prod]; exact ⟨mem_disc_self, hy⟩)

variable (ℓ : f.register.Label)

theorem proj_uniform [IntegrationTheory] [GenericAPI.FubiniTheory] (h : Width w F) :
    UniformZ w (Shuttle.proj f F ℓ t θ a) := (reel f t θ a h).uniform _

theorem proj_price [FourierTheory] (h : Width w F) {X : K4} {p} (hp : ∀ k, Price p (F k X)) :
    Price p (Shuttle.proj f F ℓ t θ a X) :=
  (reel f t θ a h).price (fun _ => hp _) _

theorem proj_price_div [IntegrationTheory] [ArcTheory] [FourierTheory] (h : Width w F)
    {g : MF} {X : K4} {p} (hp : ∀ k, Price p (Raw.div g (F k) X)) :
    Price p (Raw.div g (Shuttle.proj f F ℓ t θ a) X) :=
  (reel f t θ a h).price_div (fun _ => hp _) _

theorem proj_symm (h : Symm F) (X) : (Shuttle.proj f F ℓ t θ a X).IsSymm := by
  rw [proj_freq]
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [freq, Matrix.of_apply, Function.comp_apply]
  exact congrArg (fun g => fourierCoeffZ g (f.road.pairFreq ℓ)) (funext fun _ => (h _ X).apply _ _)

theorem proj_supp (h : Fresh f.c.emit F) :
    Function.support (Shuttle.proj f F ℓ t θ a) ⊆ f.c.emit.work := by
  intro X hx
  by_contra ho
  have z : ∀ k, F k X = 0 := fun k => by_contra fun ne => ho (h k ne)
  apply hx
  rw [proj_freq]
  refine Matrix.ext fun i j => ?_
  simp only [freq, Matrix.of_apply, Function.comp_apply, z, Matrix.zero_apply, fourierCoeffZ_zero]

theorem spin_zero : spin f t θ a 0 = pack t θ a := by
  simp [spin]

variable {f} {n : ℕ}

theorem from_proj [FourierTheory]
    (h : Packet f n F) (hn : n ≤ f.c.wall)
    {u : K4} (hu : u ∈ f.c.box) (hc : f.road.Chamber (f.c.place a u))
    {p} (hp : ∀ ℓ, f.road.Tickets ℓ →
      Price p (Shuttle.proj f F ℓ t θ a (f.c.b.pocketChart u))) :
    Price p (F (pack t θ a) (f.c.b.pocketChart u)) := by
  intro i j
  let φ (x : K × K) := F (spin f t θ a x) (f.c.b.pocketChart u) i j
  rw [← spin_zero f t θ a]
  suffices hum : f.road.Hums n (f.c.place a u) φ from
    hum.price hc hn (fun ℓ hℓ => hp ℓ (hc.tickets hℓ) i j) 0
  refine ⟨?_, ?_, fun _ hk hn => (h.patch i j).sings t |>.spectrum hu hk hn⟩
  · exact (h.patch i j).lifts.comp (.pair (lift_spin ..) (.const _)) (fun _ _ => trivial)
  · intro x y hy
    dsimp only [φ]
    have e : spin f t θ a (x+y) =
        spin f t (θ + f.road.key.period * x.2) (a + Pi.single 1 (2 * K.pi * x.1)) y := by
      simp [spin, mul_add, add_assoc, Pi.single_add]
    rw [e]
    exact ((h.patch i j).sings t).period hu (θ + f.road.key.period * x.2)
      (a + Pi.single 1 (2 * K.pi * x.1)) y hy

/-! ## Soft radial recovery -/

structure World (f : Gateway) : Prop where
  omega : 0 < f.c.ω
  chamber {p : Place} : f.c.Bed p.2.1 → f.road.Chamber p
  bed {x} : f.c.emit.workX x → 0 ≤ x → f.c.Bed x
  wake {x y} : 0 ≤ x → f.c.emit.wake x y
  window {u : K4} : f.c.emit.workX (u 2) → f.c.emit.wake (u 2) (u 3) → u ∈ f.c.box
  angle {u} : u ∈ f.c.box →
    box (fun i => if i = 2 then Soft.cap f.c.emit else f.c.emit.tang) u ⊆
      (f.road.width .regular u).cart u

theorem World.inside (W : World f) {u : K4}
    (hw : f.c.emit.workX (u 2)) (hp : 0 ≤ u 2) : u ∈ f.c.box :=
  W.window hw (W.wake hp)

theorem proj_point (F : TLine) (u) (ℓ : f.register.Label) (i j) :
    Shuttle.proj f F ℓ t θ a (f.c.b.pocketChart u) i j =
      f.road.proj (Sweep.slice (component F i j) t) ℓ (f.road.point θ a u) := by
  simp only [Shuttle.proj, Matrix.of_apply, Road.point]

theorem proj_zero_wide (h : Packet f n F) {u} (hu : u ∈ f.c.box) :
    Hol (Shuttle.proj f F 0 t θ a ∘ f.c.b.pocketChart) ((f.road.width .regular u).cart u) := by
  intro γ hγ hv
  refine arc_matrix_iff.mpr fun i j => ?_
  have he := (((h.patch i j).sings t).hol (.zero _) hu θ a)
    ((Arc.const a).pair hγ) (fun _ hy => ⟨mem_disc_self, hv hy⟩)
  refine he.congr ?_
  intro r hr
  simp only [Function.comp_apply, Road.env, Road.phase_zero, neg_zero, KC.phase_zero, one_mul,
    proj_point]

section

variable [ArcTheory] [IntegrationTheory] [GenericAPI.FubiniTheory] [FourierTheory]

omit [ArcTheory] in
theorem proj_zero_fits (W : World f)
    (h : Packet f n F) (hw : Width w F) (hp : ∃ p, Price p F) :
    Soft.Fits f.c.emit (Shuttle.proj f F 0 t θ a) where
  symm := proj_symm f t θ a 0 h.symm
  supp := proj_supp f t θ a 0 h.fresh
  bounded := hp.imp fun _ hp X => proj_price f t θ a 0 hw (fun k => hp k X)
  lifts := (proj_uniform f t θ a 0 hw).lifts
  wide _ uh up := (proj_zero_wide t θ a h (W.window uh up)).mono
    (W.angle (W.window uh up))

end

variable (f)

/-- Local data for one improvement, at current price s. -/
structure Tally (n : ℕ) (F : TLine) (w : ℝ) (U : Set K4) (s : ℝ) : Prop where
  whole : Shuttle.Whole f
  world : World f
  packet : Packet f n F
  n_le : n ≤ f.c.wall
  width : Width w F
  bound : ∃ q, Price q F
  top : Soft.Top f.c.emit U
  price : ∀ u ∈ U, ∀ k, Price s (F k (f.c.b.pocketChart u))
  test : Cheap f (s + f.c.ω) F
  div : ∀ u ∈ U, ∀ k, Price s
    (Raw.div (Soft.venue f.c.emit) (F k) (f.c.b.pocketChart u))

variable {f} {U : Set K4} {s : ℝ}

namespace Tally
variable (h : Tally f n F w U s)
include h

theorem bed {u} (hu : u ∈ U) : f.c.Bed (u 2) :=
  h.world.bed (h.top.work hu) (h.top.pos hu)

theorem box {u} (hu : u ∈ U) : u ∈ f.c.box :=
  h.world.inside (h.top.work hu) (h.top.pos hu)

theorem band (ℓ) {u} (hu : u ∈ f.c.box) :
    Pouch.pullDen f.c.b (Shuttle.proj f F ℓ t θ a) u =
      KC.phase (f.road.arg ℓ (eval f.c θ a u)) •
        f.road.band ℓ (den f F t) (f.c.place a u) :=
  h.whole.band h.packet.sync (fun i j => (h.packet.patch i j).toWeft) .den t θ a u hu ℓ

omit h [Request] [Design] [Forecast] in
private theorem tt_smul (x : KC) (m : KM) : Soft.tt (x • m) = x • Soft.tt m := by
  apply Matrix.ext; intro i j
  simp only [Soft.tt, Matrix.of_apply, Matrix.smul_apply]
  split
  · rw [smul_zero]
  · rfl

theorem soft_test {u} (hu : u ∈ U) :
    Price (s + f.c.ω) (Soft.test f.c.emit (Shuttle.proj f F 0 t θ a) u) := by
  have hq := h.test 0 (.zero _) t (f.c.place a u) (h.bed hu) (h.top.pos hu)
  rw [sound, listen, ite_eq_left rfl] at hq
  rw [Soft.test, show f.c.emit.b = f.c.b from rfl, h.band t θ a 0 (h.box hu), tt_smul]
  simpa only [zero_add] using (Price.phase _).smul hq

variable [FourierTheory]

theorem proj (ℓ) {u} (hu : u ∈ U) :
    Price s (Shuttle.proj f F ℓ t θ a (f.c.b.pocketChart u)) :=
  proj_price f t θ a ℓ h.width (h.price u hu)

variable [IntegrationTheory] [ArcTheory]

theorem proj_div (ℓ) {u} (hu : u ∈ U) : Price s
    (Raw.div (Soft.venue f.c.emit) (Shuttle.proj f F ℓ t θ a) (f.c.b.pocketChart u)) :=
  proj_price_div f t θ a ℓ h.width (h.div u hu)

variable [GenericAPI.FubiniTheory]

theorem soft (recover : Soft.Recover f.c.emit) {u} (hu : u ∈ U) :
    Price (s + f.c.ω * 1e-4) (Shuttle.proj f F 0 t θ a (f.c.b.pocketChart u)) := by
  have g : Soft.gain f.c.emit = f.c.ω * 1e-4 := by
    change (f.c.ω * 0.270 - f.c.ω * 0.269) / 10 = _
    ring
  have z : s + 2 * Soft.gain f.c.emit ≤ s + f.c.ω := by
    rw [g]; linarith only [h.world.omega]
  rw [← g]
  exact recover (proj_zero_fits t θ a h.world h.packet h.width h.bound) h.top
    (fun _ hx => h.proj t θ a 0 hx)
    (fun _ hx => (h.soft_test t θ a hx).mono z)
    (fun _ hx => h.proj_div t θ a 0 hx) _ hu

end Tally

/-- Hard-slot estimate for one improvement. -/
def Hard (f : Gateway) : Prop :=
  ∀ {n F w U s}, Tally f n F w U s →
    ∀ t θ a, ∀ ℓ ∈ Shuttle.slots f, ∀ u ∈ U,
      Price (s + f.c.ω * 1e-4) (Shuttle.proj f F ℓ t θ a (f.c.b.pocketChart u))

section
variable [FourierTheory] [IntegrationTheory] [ArcTheory] [GenericAPI.FubiniTheory]

theorem Tally.step (h : Tally f n F w U s)
    (recover : Soft.Recover f.c.emit) (hard : Hard f)
    {u} (hu : u ∈ U) (k) :
    Price (s + f.c.ω * 1e-4) (F k (f.c.b.pocketChart u)) := by
  rw [← unpack k]
  refine from_proj _ _ _ h.packet h.n_le (h.box hu) (h.world.chamber (h.bed hu)) ?_
  intro ℓ hℓ
  by_cases e : ℓ = 0
  · subst ℓ; exact h.soft _ _ _ recover hu
  · exact hard h _ _ _ ℓ ⟨hℓ, e⟩ _ hu

/-- Localize the region of interest to a pocket top. -/
structure Seat (f : Gateway) (U V : Set K4) : Prop where
  top : Soft.Top f.c.emit V
  cart {u} : u ∈ V → f.c.b.pocketChart u ∈ U
  cover : U ∩ f.c.emit.work ⊆ f.c.b.pocketChart '' V

omit [Request] [Design] [Forecast] [Zoom] [FourierTheory] [IntegrationTheory]
  [ArcTheory] [GenericAPI.FubiniTheory] in
/-- Iterate a price improvement up to threshold. -/
private theorem iterate {Earn : ℝ → Prop} {p δ : ℝ} (init : ∃ s, Earn s)
    (mono : ∀ {s s'}, Earn s → s' ≤ s → Earn s') (pos : 0 < δ)
    (step : ∀ {s}, Earn s → s ≤ p → Earn (s + δ)) : Earn p := by
  by_contra miss
  obtain ⟨s, e⟩ := init
  have low {r} (h : Earn r) : r < p := lt_of_not_ge fun h' => miss (mono h h')
  have grow (n : ℕ) : Earn (s + n * δ) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact step ih (low ih).le
  obtain ⟨n, hn⟩ := exists_nat_gt ((p-s)/δ)
  exact (low (grow n)).not_ge (by linarith only [(div_lt_iff₀ pos).mp hn])

theorem boost {p q} {V : Set K4}
    (whole : Shuttle.Whole f) (world : World f) (soft : Soft.Recover f.c.emit)
    (hard : Hard f) (hs : Seat f U V)
    (hn : n ≤ f.c.wall) (h : Packet f n F) (hw : Width w F) (hb : ∃ s, Price s F)
    (gain : ∀ k r, r ≤ p → Raw.PriceOn U r (F k) →
      ∀ u ∈ V, Price r
        (Raw.div (Soft.venue f.c.emit) (F k) (f.c.b.pocketChart u)))
    (test : Cheap f q F) :
    ∀ k, Raw.PriceOn U (min p (q - f.c.ω)) (F k) := by
  refine iterate (Earn := fun s => ∀ k, Raw.PriceOn U s (F k))
    (hb.imp fun _ hb k _ _ => hb k _) (fun he lo k _ hx => (he k _ hx).mono lo)
    (show 0 < f.c.ω * 1e-4 from mul_pos world.omega (by norm_num)) ?_
  intro s e lo
  have t : Tally f n F w V s :=
    ⟨whole, world, h, hn, hw, hb, hs.top,
      fun _ hu k => e k _ (hs.cart hu), test.mono (le_sub_iff_add_le.mp (le_min_iff.mp lo).2),
      fun _ hu k => gain k s (le_min_iff.mp lo).1 (e k) _ hu⟩
  intro k X hx
  by_cases e : F k X = 0
  · rw [e]; exact .zero
  obtain ⟨u, hu, rfl⟩ := hs.cover ⟨hx, h.fresh k e⟩
  exact t.step soft hard hu k

end

/-! ## A one-sided derivative estimate -/

section
omit [Request] [Design] [Forecast]
variable [ArcTheory] {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {p : ℝ}

private theorem right_price {h : K → B} (ha : Arc h)
    (hp : ∀ t ∈ delta, 0 ≤ t → Price p (h t)) :
    Price p (difZ h 0 1) := by
  let g (t : K) := shiftZ h (t * t)
  have m : Set.MapsTo (fun t => t*t) delta delta := by
    intro t ht
    have ht := mem_delta.mp ht
    apply mem_delta.mpr; simpa using ht.mul ht
  have hg : Arc g := ha.shift.comp (Arc.id.mul .id) m
  have hv (t) (ht : t ∈ delta) : Price p (t • t • g t) := by
    dsimp only [g]
    rw [← mul_smul, smul_shiftZ]
    exact (hp _ (m ht) (mul_self_nonneg t)).sub (hp _ zero_mem_delta le_rfl)
  have hu (t) (ht : t ∈ delta) : Price p (t • g t) := by
    by_cases ht0 : t = 0
    · subst t; rw [zero_smul]; exact .zero
    have e : t • g t = shiftZ (fun r => r • r • g r) t := by
      apply smul_right_injective _ ht0
      dsimp only
      rw [smul_shiftZ, zero_smul, sub_zero]
    rw [e]
    exact (Arc.id.smul (Arc.id.smul hg)).price_shift hv _ ht
  have d := (Arc.id.smul hg).price_coeffZ hu 1
  rw [coeffZ_one, (HasDifZ.id.smul (hg.hasDifZ zero_mem_delta 1)).difZ] at d
  rw [← coeffZ_one, ← zero_add 1, ← ha.coeffZ_shift, coeffZ_zero]
  simpa [g] using d

/-- The price on a right-hand ray suffices, e.g., in recovering
at the radial floor. -/
theorem ray_price {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {h : A → B} {S : Set A} {r} {x v : A} (hf : Hol h S)
    (line : ∀ t : K, High r t → x + t • v ∈ S)
    (hp : ∀ t : K, High r t → 0 ≤ t → Price p (h (x + t • v))) :
    Price (p - r) (difZ h x v) := by
  have hr (t : K) (ht : t ∈ delta) : High r (t * mon r) := by
    simpa using (mem_delta.mp ht).mul_price (.mon r)
  have ha : Arc (fun t => h (x + t • mon r • v)) :=
    hf ((Arc.const _).add (Arc.id.smul (.const _)))
      fun t ht => by rw [← mul_smul]; exact line _ (hr t ht)
  have q := right_price ha (p := p) fun t ht ht0 => by
    rw [← mul_smul]; exact hp _ (hr t ht) (mul_nonneg ht0 (mon_pos _).le)
  rw [difZ_line] at q
  have e := ((hasDifZ_of_arc ha).dir_smul (mon (-r))).difZ
  rw [mon_neg, inv_smul_smul₀ (mon_pos r).ne', ← mon_neg] at e
  rw [e, sub_eq_add_neg, add_comm]
  exact (Price.mon _).smul q

end

/-! ## Transporting prices through the chart -/

open Filter

/-- Estimates for changing coords to the cylinder working units. -/
structure Taxi (c : Chance) (u : K4) : Prop where
  omega : 0 < c.ω
  sound : Pouch.Sound c.b u
  metric : EE.Spot.IsMetricAt (Soft.venue c.emit) (c.b.pocketChart u)
  met (a : Sky) : Pouch.pull c.b (Soft.venue c.emit) =ᶠ[nhdsZ u] c.met ∘ c.place a
  matrix : Price (-(c.ω / 3000)) (Pouch.matrix c.b u)
  minv : Price (-(c.ω / 3000)) (Pouch.matrix c.b u)⁻¹
  vol : Price (-(c.ω / 3000)) (Pouch.volJac c.b u)
  vinv : Price (-(c.ω / 3000)) (Pouch.volJac c.b u)⁻¹

namespace Taxi

variable {c : Chance} {u : K4} (h : Taxi c u) {m : KM} {p : ℝ}
omit [Request] [Design] [Forecast] in
private theorem transpose (hm : Price p m) : Price p mᵀ := fun i j => hm j i

include h

theorem price_den (hm : Price p m) :
    Price (p - c.ω / 1000) (Pouch.den c.b u m) :=
  (h.vol.smul ((h.minv.mul hm).mul (transpose h.minv))).mono (by linarith only)

theorem price_den_inv (hm : Price p (Pouch.den c.b u m)) :
    Price (p - c.ω / 1000) m := by
  have d := h.vinv.smul hm
  rw [Pouch.den, inv_smul_smul₀ h.sound.volJac_ne] at d
  have d := (h.matrix.mul d).mul (transpose h.matrix)
  have e := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.sound.det_ne)
  rw [← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc,
    ← Matrix.transpose_mul, e, Matrix.transpose_one, mul_one] at d
  exact d.mono (by linarith only)

variable {Y : MF}

theorem div_eq (hol : HolAt Y (c.b.pocketChart u)) (sym : ∀ X, (Y X).IsSymm) :
    Raw.div (Pouch.pull c.b (Soft.venue c.emit)) (Pouch.pullDen c.b Y) u =
    Pouch.volJac c.b u • ((Pouch.matrix c.b u)⁻¹ *ᵥ
      Raw.div (Soft.venue c.emit) Y (c.b.pocketChart u)) :=
  h.sound.pull_div h.metric (fun i j => (hol.apply i).apply j)
    (Eventually.of_forall sym)

theorem price_div (hol : HolAt Y (c.b.pocketChart u)) (sym : ∀ X, (Y X).IsSymm)
    (hp : Price p (Raw.div (Soft.venue c.emit) Y (c.b.pocketChart u))) :
    Price (p - c.ω / 1000)
      (Raw.div (Pouch.pull c.b (Soft.venue c.emit)) (Pouch.pullDen c.b Y) u) := by
  rw [h.div_eq hol sym]
  exact (h.vol.smul (h.minv.mulVec hp)).mono (by linarith only [h.omega])

theorem price_div_inv (hol : HolAt Y (c.b.pocketChart u)) (sym : ∀ X, (Y X).IsSymm)
    (hp : Price p (Raw.div (Pouch.pull c.b (Soft.venue c.emit)) (Pouch.pullDen c.b Y) u)) :
    Price (p - c.ω / 1000) (Raw.div (Soft.venue c.emit) Y (c.b.pocketChart u)) := by
  have d := h.matrix.mulVec (h.vinv.smul hp)
  rw [h.div_eq hol sym, inv_smul_smul₀ h.sound.volJac_ne, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.sound.det_ne), Matrix.one_mulVec] at d
  exact d.mono (by linarith only [h.omega])

end Taxi

/-- Local hard-slot world. -/
structure Cabin (f : Gateway) : Prop where
  sea : Hem.Sea f
  rock : f.c.Rock
  taxi {u : K4} : f.c.Bed (u 2) → Taxi f.c u
  bedRock {z : Place} : f.c.Bed z.2.1 → z ∈ f.c.rock
  space {z} {ℓ} : f.c.Bed z.2.1 → f.RigStage ℓ z →
    HolAt (f.road.space ℓ) z.2
  work_near {x} : f.c.emit.workX x → ∀ t : K, High (Axle.drag f.c) t →
    f.c.emit.workX (x + t)
  clear {u : K4} : f.c.Bed (u 2) → 0 ≤ u 2 →
    ∀ᶠ v in nhdsZ u, v ∈ f.c.box ∧
      (∀ a : Sky, mid (f.c.place a v) ∈ f.c.box) ∧
      Frame.switch (-(f.c.emit.neg (v 3))) (-(f.c.emit.neg (v 3) / 2)) (v 2) = 1

omit [Request] [Design] [Forecast] in
theorem price_phase {V : Type} [Prices V] [AddCommGroup V] [Module KC V] [PriceSMul KC V]
    {p : ℝ} {t : K} {v : V} : Price p (KC.phase t • v) ↔ Price p v := by
  constructor
  · intro h
    simpa only [← mul_smul, ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_smul,
      zero_add] using (Price.phase (-t)).smul h
  · intro h
    simpa only [zero_add] using (Price.phase t).smul h

namespace Tally

open Axle

variable (h : Tally f n F w U s)
include h

-- Gather at all through-points.

theorem gathering : Gathered f n F := h.whole.gathered h.n_le h.packet

variable {ℓ} (ticket : ℓ ∈ slots f)
include ticket

theorem lane : Glider.OnLane f n ℓ (gather f F ℓ t) :=
  (h.gathering.fit ticket).lane t

theorem stage {u} (hu : u ∈ U) :
    Pouch.pullDen f.c.b (Shuttle.proj f F ℓ t θ a) u =
      KC.phase (f.road.arg ℓ (eval f.c θ a u)) • gather f F ℓ t (f.c.place a u) := by
  rw [h.band t θ a ℓ (h.box hu), h.gathering.band ticket _ _ (h.bed hu) (h.top.pos hu)]

theorem listen_price {u} (hu : u ∈ U) :
    Price (s + f.c.ω) (listen f ℓ (f.c.place a u) (gather f F ℓ t (f.c.place a u))) := by
  rw [h.gathering.band ticket _ _ (h.bed hu) (h.top.pos hu)]
  exact h.test ℓ ticket.1 t (f.c.place a u) (h.bed hu) (h.top.pos hu)

variable (C : Cabin f)
include C

omit ticket in
theorem stage_near {u} (hu : u ∈ U) :
    Pouch.pullDen f.c.b (Shuttle.proj f F ℓ t θ a) =ᶠ[nhdsZ u]
      f.road.stage ℓ (gather f F ℓ t) ∘ eval f.c θ a := by
  filter_upwards [C.clear (h.bed hu) (h.top.pos hu)] with v hv
  change _ = KC.phase (f.road.arg ℓ (eval f.c θ a v)) • gather f F ℓ t (f.c.place a v)
  rw [h.band t θ a ℓ hv.1, gather, ite_eq_left (hv.2.1 a)]
  have eq :
      Frame.switch (-(f.c.emit.neg (f.c.place a v).2.2))
        (-(f.c.emit.neg (f.c.place a v).2.2 / 2)) (f.c.place a v).2.1 = 1 := hv.2.2
  simp only [eq, one_smul]

theorem rig {u} (hu : u ∈ U) (ne : gather f F ℓ t (f.c.place a u) ≠ 0) :
    f.RigStage ℓ (f.c.place a u) :=
  ⟨by rw [mul_comm]; exact (h.box hu).2,
    ((h.lane t ticket).lane.live ne).mono (C.sea.good.won.braided ..) le_rfl h.n_le⟩

-- Differentiated slots stay inexpensive on the tops.

omit ticket in
private theorem nudged {u} (hu : u ∈ U) (i : Fin 4) {r : K}
    (hr : High (drag f.c) r) (r0 : 0 ≤ r) : u + r • Pi.single i 1 ∈ U := by
  by_cases e : i = 2
  · subst i
    have step := h.top.up hu (le_add_of_nonneg_right r0)
      (C.work_near (h.top.work hu) r hr)
    rwa [show Function.update u 2 (u 2 + r) = u + r • Pi.single 2 1 by
      funext j
      by_cases e : j = 2
      · subst j; simp
      · simp [e]] at step
  · refine h.top.thick hu (by simp [Ne.symm e]) ?_
    rw [add_sub_cancel_left]
    have d : f.c.emit.tang ≤ drag f.c := by
      change f.c.ω * 0.269 ≤ 0.8 * f.c.ω
      linarith only [h.world.omega]
    refine high_pi_iff.mpr fun j => ?_
    by_cases b : j = i
    · subst j
      simpa using hr.mono d
    · simp [b]

variable [FourierTheory]

theorem price_gather {u} (hu : u ∈ U) :
    Price (s - f.c.ω / 1000) (gather f F ℓ t (f.c.place a u)) := by
  have d : Price _ (Pouch.pullDen f.c.b (Shuttle.proj f F ℓ t 0 a) u) :=
    (C.taxi (h.bed hu)).price_den (h.proj t 0 a ℓ hu)
  rwa [h.stage t 0 a ticket hu, price_phase] at d

variable [ArcTheory]

theorem price_slow {u} (hu : u ∈ U) :
    Price (s - f.c.ω / 1000 - drag f.c)
      (slow f.c (gather f F ℓ t) (f.c.place a u)) := by
  have bed : f.c.Bed (f.c.place a u).2.1 := h.bed hu
  refine slow_price C.rock (C.bedRock bed) (h.price_gather t a ticket C hu) ?_
  intro i
  refine ray_price ((h.lane t ticket).lane.hol bed) (C.sea.line _ bed i) ?_
  intro r hr r0
  have e : f.c.place a (u + r • Pi.single i 1) =
      f.c.place a u + r • f.c.velocity i :=
    congrArg (·.2.2) (eval_step f.c 0 a u i r)
  rw [← e]
  exact h.price_gather t a ticket C (h.nudged C hu i hr r0)

variable [IntegrationTheory] [GenericAPI.FubiniTheory] [ElemTheory]

theorem price_flux {u} (hu : u ∈ U) (stage : f.RigStage ℓ (f.c.place a u)) :
    Price (s - f.c.ω / 1000) (flux f ℓ (gather f F ℓ t) (f.c.place a u)) := by
  have bed : f.c.Bed (f.c.place a u).2.1 := h.bed hu
  have lane := h.lane t ticket
  have taxi := C.taxi (h.bed hu)
  have d := taxi.price_div
    (((proj_uniform f t 0 a ℓ h.width).hol _).atZ (.disc ..))
    (proj_symm f t 0 a ℓ h.packet.symm) (h.proj_div t 0 a ℓ hu)
  rw [div_stage C.rock (taxi.met a) (C.bedRock bed) (h.stage_near t 0 a C hu)
    ((lane.lane.hol bed).atZ Road.Stage.hood_near) (C.space bed stage) (lane.symm _)] at d
  exact (price_phase (t := f.road.arg ℓ (eval f.c 0 a u))).mp d

theorem recovered [Geo.MeridianTheory] {u} (hu : u ∈ U) :
    Price (s + 0.01 * f.c.ω) (gather f F ℓ t (f.c.place a u)) := by
  by_cases eq : gather f F ℓ t (f.c.place a u) = 0
  · rw [eq]; exact .zero
  have rig := h.rig t a ticket C hu eq
  have safe := Jumper.safe C.sea.good C.sea.clear rig ticket.2
  have pos := h.world.omega
  refine safe.recover ((h.lane t ticket).symm _)
    ((h.listen_price t a ticket hu).mono (by linarith only [pos])) ?_
  have d := h.price_flux t a ticket C hu rig
  rw [flux] at d
  have d := (d.mono (show s + 0.01 * f.c.ω - 0.9 * f.c.ω ≤ _ by linarith only [pos])).sub
    ((h.price_slow t a ticket C hu).mono (by unfold drag; linarith only [pos]))
  rwa [add_sub_cancel_right] at d

end Tally

section
variable [FourierTheory] [IntegrationTheory] [ArcTheory] [GenericAPI.FubiniTheory]
  [ElemTheory] [Geo.MeridianTheory]

theorem hard (C : Cabin f) : Hard f := by
  intro n F w U s h t θ a ℓ ticket u hu
  have d : Price (s + 0.01 * f.c.ω) (Pouch.pullDen f.c.b (Shuttle.proj f F ℓ t θ a) u) := by
    rw [h.stage t θ a ticket hu, price_phase]
    exact h.recovered t a ticket C hu
  exact ((C.taxi (h.bed hu)).price_den_inv d).mono (by linarith only [h.world.omega])

end

/-! ## Tests on a general field -/

/-- Circulate in axial and passive frequencies. -/
theorem wheel_den (F : TLine) (p : Place) :
    f.road.wheel (den f F t) p =
      fun x => Pouch.den f.c.b (mid p)
        (F (spin f t 0 (Spool.sky (origin p)) x) (f.c.b.pocketChart (mid p))) := by
  funext x
  have e : Spool.sky (f.road.spin (origin p) x) =
      Spool.sky (origin p) + Pi.single 1 (2 * K.pi * x.1) := by
    funext i
    fin_cases i <;> simp [Spool.sky, Road.spin, origin]
  rw [Road.wheel, den, e]; rfl

theorem lift_wheel_den (h : Lifts (Function.uncurry F)) (p : Place) :
    Lifts (f.road.wheel (den f F t) p) := by
  rw [wheel_den]
  unfold Pouch.den
  exact .smul (.const _) (.mul (.mul (.const _) (h.comp
    (.pair (lift_spin ..) (.const _)) (fun _ _ => trivial))) (.const _))

section
variable [FourierTheory]

theorem price_band_den (ℓ) (p : Place)
    (taxi : Taxi f.c (mid p)) (h : Lifts (Function.uncurry F)) {s}
    (hp : ∀ k, Price s (F k (f.c.b.pocketChart (mid p)))) :
    Price (s - f.c.ω / 1000) (f.road.band ℓ (den f F t) p) := by
  have hl : Lifts (f.road.wheel (den f F t) p) := lift_wheel_den t h p
  rw [Road.band_sound, Road.sound, price_phase]
  refine price_fourierCoeffZ (hl.mono (Set.subset_univ _)) (fun x _ => ?_) _
  rw [wheel_den]
  exact taxi.price_den (hp _)

theorem cheap (C : Cabin f) (h : Lifts (Function.uncurry F))
    {s} (hp : Price s F) : Cheap f (s - f.c.ω) F := by
  intro ℓ _ t p bed _
  have taxi : Taxi f.c (mid p) := C.taxi bed
  exact (Jumper.listen_price C.sea.good (C.bedRock bed) ℓ
    (price_band_den t ℓ p taxi h (fun k => hp k _))).mono (by linarith only [taxi.omega])

end

/-! ## Recovery statement -/

structure Setup (f : Gateway) : Prop where
  world : World f
  cabin : Cabin f
  soft : Soft.Recover f.c.emit
  door {b : House} {U} :
    b.Lawful → f.c = b.c → U = b.roi ∨ U = b.outside →
    0 ≤ b.tax ∧ ∃ V, Seat f U V ∧
      ∀ u ∈ V, ∀ a : Sky,
        Soft.venue f.c.emit =ᶠ[nhdsZ (f.c.b.pocketChart u)] (b.studio .emit).venue a

omit [Request] [Design] [Forecast] in
theorem dm_eq {X} {g g' : MF} (e : g =ᶠ[nhdsZ X] g') :
    g X = g' X ∧ EE.Spot.dm g X = EE.Spot.dm g' X := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, he⟩ := e
    exact he mem_disc_self
  · funext i
    refine Matrix.ext fun j k => ?_
    have t : (fun Y => g Y j k) =ᶠ[nhdsZ X] fun Y => g' Y j k :=
      e.mono fun _ h => congrArg (· j k) h
    exact difZ_congr t (Pi.single i 1)

omit [Request] [Design] [Forecast] in
theorem div_eq {X} {g g' F F' : MF} (e : g =ᶠ[nhdsZ X] g') (d : F =ᶠ[nhdsZ X] F') :
    Raw.div g F X = Raw.div g' F' X := by
  unfold Raw.div EE.Spot.divDen EE.Spot.christ
  rw [(dm_eq e).1, (dm_eq e).2, (dm_eq d).1, (dm_eq d).2]

theorem recovery_of [FourierTheory] [IntegrationTheory] [ArcTheory]
    [GenericAPI.FubiniTheory] [ElemTheory] [Geo.MeridianTheory]
    (a : Setup f) (whole : Shuttle.Whole f) : Recovery f where
  cheap h p := cheap a.cabin h p
  boost := by
    intro b F U p w q n law c u hn h hw hb gain test
    obtain ⟨pos, V, hs, e⟩ := a.door law c u
    refine boost whole a.world a.soft (hard a.cabin) hs hn h hw hb ?_ test
    intro k r lo base u hu
    rw [div_eq (e u hu (Pict.sky k)) .rfl]
    exact (gain k lo base _ (hs.cart hu)).mono (by linarith only [pos])

end Locate

/-!
# Making individual hard rescue demands

The activation-side counterpart to slot recovery (ADS demit, final
rescue). Take a remaining band-limited density, the "seal", supported
inside a suitable radial and angular patch. We want to activate it via
the drive. Break it up under masks to pose demands in smaller patches.
Complete the demands to high-price divergence without affecting the
target tests. The completion, **at fixed word budget**, happens in
hard lane coordinates (see `Hem`). After reassembly the Cartesian
divergence is good too, using the finiteness of the local dictionary.

The demands in this file are prepared for staging, not yet posed on
a particular drive. The assumptions include that all the solutions
are needed only in regions with margins; no hard cutoff of an arbitrary
density is asserted.
-/

namespace Restore
open Shuttle Locate Axle Hem Filter Classical

/-! ## Local chamber assumptions -/

structure Floor (f : Gateway) : Prop where
  cabin : Cabin f
  whole : Shuttle.Whole f
  runs {z x} : x ∈ hood f z → f.c.Bed z.2.1 →
    ∀ n ≤ f.c.wall, ∀ ℓ, (f.road.Plays n x ℓ ↔ f.road.Plays n z ℓ) ∧
      (f.road.Dorm ℓ x.2.1 ↔ f.road.Dorm ℓ z.2.1)
  steady {z : Place} : f.c.Bed z.2.1 → ∀ᶠ w in nhdsZ z,
    f.road.roll w = f.road.roll z
  rig {z} : f.c.Bed z.2.1 → ∀ ℓ ∈ f.road.roll z, f.RigStage ℓ z
  beds {u : K4} : f.c.Bed (u 2) → f.c.b.pocketBand ∈ nhdsZ u
  box : f.c.box ⊆ f.c.b.pocketBand
  sun {u : K4} : f.c.Bed (u 2) → 0 ≤ u 2 → u ∈ f.c.box
  mid_band {u : K4} : u ∈ f.c.box → ∀ a, mid (f.c.place a u) ∈ f.c.b.pocketBand
  sound {u} : u ∈ f.c.b.pocketBand → Pouch.Sound f.c.b u
  cover : f.c.emit.work ⊆ f.c.b.pocketChart '' f.c.b.pocketBand

/-! ## Cartesian reassembly -/

section
omit [Request] [Design] [Forecast]

theorem div_sum [ArcTheory] {I : Type} {S : Finset I} {F : I → MF} {X : K4}
    (hol : ∀ i ∈ S, HolAt (F i) X) (g : MF) :
    Raw.div g (fun Y => ∑ i ∈ S, F i Y) X = ∑ i ∈ S, Raw.div g (F i) X := by
  have dm (k j l) :
      EE.Spot.dm (fun Y => ∑ i ∈ S, F i Y) X k j l =
        ∑ i ∈ S, EE.Spot.dm (F i) X k j l := by
    simp only [EE.Spot.dm, Matrix.of_apply, Matrix.sum_apply]
    exact (HasDifZ.sum fun i hi => (((hol i hi).apply j).apply l).hasDifZ
      (Pi.single k 1)).difZ
  funext j
  simp only [Raw.div, EE.Spot.divDen, EE.divDen, dm, Matrix.sum_apply, Finset.mul_sum,
    Finset.sum_apply, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
  · symm
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem div_void {F : MF} {X} (e : F =ᶠ[nhdsZ X] 0) (g : MF) :
    Raw.div g F X = 0 := by
  rw [Locate.div_eq (EventuallyEq.refl _ g) e]
  funext i
  have d (j) : EE.Spot.dm (0 : MF) X j j i = 0 :=
    difZ_const (c := (0 : KC)) (x := X) (v := Pi.single j 1)
  simp [Raw.div, EE.Spot.divDen, EE.divDen, d]

theorem den_zero {b : Ann K} {u : K4} (ok : Pouch.Sound b u) {m : KM} :
    Pouch.den b u m = 0 ↔ m = 0 := by
  have e := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ok.det_ne)
  rw [Pouch.den, smul_eq_zero, or_iff_right ok.volJac_ne]
  constructor
  · intro h
    have g := congrArg (fun y => Pouch.matrix b u * y * (Pouch.matrix b u)ᵀ) h
    rwa [← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, ← Matrix.transpose_mul, e,
      Matrix.transpose_one, mul_one, mul_zero, zero_mul] at g
  · rintro rfl; rw [mul_zero, zero_mul]

end

variable {f : Gateway} {n : ℕ} {G : Fleet f}

theorem chamber (h : f.Won) (z) : f.road.Chamber z :=
  ⟨h.keyed, h.braided .., Road.finite_live h.bound (h.braided ..) (h.sparse _ _ _ le_rfl)⟩

namespace Floor

variable (r : Floor f)
include r

theorem chamber (z) : f.road.Chamber z := Restore.chamber r.cabin.sea.good.won z

theorem in_slots {z ℓ} (h : ℓ ∈ (f.road.roll z).erase 0) : ℓ ∈ slots f :=
  ⟨(r.chamber _).tickets (Finset.mem_of_mem_erase h), (Finset.mem_erase.mp h).1⟩

variable (hn : n ≤ f.c.wall) (g : Stock f n G)
include hn g

theorem played : Played f n .den G := r.whole.played hn g _

theorem play_supp {u} (hu : u ∈ f.c.b.pocketBand) {k}
    (ne : play f .den G k (f.c.b.pocketChart u) ≠ 0) :
    ∃ ℓ ∈ slots f, G ℓ (ctrl k) (f.c.place (Pict.sky k) u) ≠ 0 := by
  have e := (r.played hn g).pull_eq (ctrl k) (headKey k) (Pict.sky k) _ hu
  rw [unpack] at e
  have nz : convoy f G (ctrl k) (eval f.c (headKey k) (Pict.sky k) u) ≠ 0 := by
    rw [← e]
    exact mt (den_zero (r.sound hu)).mp ne
  unfold convoy at nz
  obtain ⟨ℓ, hl, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  refine ⟨ℓ, r.in_slots hl, fun h => nz ?_⟩
  rw [Road.stage_def, show (eval f.c (headKey k) (Pict.sky k) u).2.2 = _ from
    (rfl : _ = f.c.place (Pict.sky k) u), h, smul_zero]

variable [ArcTheory] (t θ : K) (a : Sky) {u : K4}

theorem pull_near (hu : f.c.Bed (u 2)) :
    Pouch.pullDen f.c.b (play f .den G (pack t θ a)) =ᶠ[nhdsZ u] fun v =>
      ∑ ℓ ∈ (f.road.roll (f.c.place a u)).erase 0, f.road.stage ℓ (G ℓ t) (eval f.c θ a v) := by
  have h : HolAt (f.c.place a) u := (holAt_eval f.c θ a u).snd.snd
  filter_upwards [r.beds hu, h.contAtZ.tendsto.eventually (r.steady hu)] with v hv hx
  rw [← hx]
  exact (r.played hn g).pull_eq _ _ _ v hv

variable [ElemTheory]

theorem price_div {q}
    (cost : CheapAt (q + f.c.ω / 1000) G) (hu : f.c.Bed (u 2)) :
    Price q (Raw.div (Soft.venue f.c.emit) (play f .den G (pack t θ a))
      (f.c.b.pocketChart u)) := by
  have played := r.played hn g
  have hw := played.width.hol (pack t θ a, f.c.b.pocketChart u)
  have hol : HolAt (play f .den G (pack t θ a)) (f.c.b.pocketChart u) :=
    (hw.atZ (.disc ..)).comp (.pair (.const _) .id)
  have taxi := r.cabin.taxi hu
  rw [← add_sub_cancel_right q (f.c.ω / 1000)]
  refine taxi.price_div_inv hol (played.packet.symm _) ?_
  let z := f.c.place a u
  let s := (f.road.roll z).erase 0
  have bed : f.c.Bed z.2.1 := hu
  have hb ℓ (hl : ℓ ∈ s) : HolAt (G ℓ t) z :=
    (((g.fit (r.in_slots hl)).lane t).lane.hol bed).atZ Road.Stage.hood_near
  have hs ℓ (hl : ℓ ∈ s) : HolAt (f.road.space ℓ) z.2 :=
    r.cabin.space bed (r.rig bed ℓ (Finset.mem_of_mem_erase hl))
  rw [Locate.div_eq .rfl (r.pull_near hn g t θ a hu), div_sum]
  · refine Price.sum fun ℓ hl => ?_
    change Price _ (Raw.div _ (f.road.stage ℓ (G ℓ t) ∘ eval f.c θ a) u)
    rw [div_stage r.cabin.rock (taxi.met a) (r.cabin.bedRock bed)
      (EventuallyEq.refl _ (f.road.stage ℓ (G ℓ t) ∘ eval f.c θ a))
      (hb ℓ hl) (hs ℓ hl) (((g.fit (r.in_slots hl)).lane t).symm _), Road.stage_def, price_phase]
    exact cost ℓ (r.in_slots hl) _ _
  · intro ℓ hl
    exact ((f.road.chirp ℓ).holAt_wave (z := eval f.c θ a u) (f.road.stamp ℓ)
      (hs ℓ hl) (hb ℓ hl)).comp (holAt_eval ..)

end Floor

/-! ## Tight densities -/

/-- Missing the soft array (including in Cartesian box). -/
def Tight (f : Gateway) (F : TLine) : Prop :=
  ∀ t θ a u, u ∈ f.c.box → Shuttle.proj f F 0 t θ a (f.c.b.pocketChart u) = 0

variable {F : TLine}

namespace Floor
variable (r : Floor f)
include r

theorem band_zero_iff (h : Packet f n F) (t θ a) {u} (hu : u ∈ f.c.box) :
    f.road.band 0 (den f F t) (f.c.place a u) = 0 ↔
      Shuttle.proj f F 0 t θ a (f.c.b.pocketChart u) = 0 := by
  have e := r.whole.band h.sync (fun i j => (h.patch i j).toWeft) .den t θ a u hu 0
  conv_rhs => rw [← den_zero (r.sound (r.box hu))]
  change _ ↔ Shuttle.pull .den f.c.b (Shuttle.proj f F 0 t θ a) u = 0
  rw [e, Road.stage_def, smul_eq_zero, or_iff_right (KC.phase_ne_zero _)]
  rfl

theorem empty (h : Packet f n F) (tight : Tight f F) (t p) (hp : mid p ∈ f.c.box) :
    f.road.band 0 (den f F t) p = 0 := by
  have e := congrArg (·.2.2) (eval_sky f.c (origin p))
  change f.c.place (Spool.sky (origin p)) (mid p) = p at e
  exact e ▸ (r.band_zero_iff h t 0 _ hp).mpr (tight t 0 (Spool.sky (origin p)) (mid p) hp)

theorem tight_play (hn : n ≤ f.c.wall) (g : Stock f n G) :
    Tight f (play f .den G) := by
  have p := r.played hn g
  intro t θ a u hu
  exact (r.band_zero_iff p.packet _ _ _ hu).mp (p.empty _ _ (r.mid_band hu a))

end Floor

/-! ## Source and masks -/

/-- Through support patch in radial and angular coordinates. -/
structure Print (f : Gateway) (n : ℕ) (A : Set (K × K)) (F : TLine) : Prop where
  packet : Packet f n F
  real : Pict.Pair F F
  tight : Tight f F
  support (k u) : u ∈ f.c.b.pocketBand → F k (f.c.b.pocketChart u) ≠ 0 → (u 2, u 3) ∈ A

/-- A mask applied after slotting; depends only on angle. Each part of
the source set selected by the mask is safely inside a smaller
working patch (B), with a Cartesian destination U. -/
structure Color (f : Gateway) (A B : Set (K × K)) (μ : K → K) (U : Set K4) : Prop where
  select {p} : p ∈ A → μ p.2 ≠ 0 → p ∈ B
  lifts : Lifts μ
  deck (y) {d} : f.c.DeckY d → μ (y + d) = μ y
  price : Price 0 μ
  hol {z : Place} : z.2 ∈ B → Hol (fun w : Place => μ w.2.2) (hood f z)
  bed {p} : p ∈ B → f.c.Bed p.1
  stable {z w} : w ∈ hood f z → (w.2 ∈ B ↔ z.2 ∈ B)
  send {u} : u ∈ f.c.b.pocketBand → (u 2, u 3) ∈ B → f.c.b.pocketChart u ∈ U
  cover : U ⊆ f.c.b.pocketChart '' {u | f.c.Bed (u 2)}
  closed {X} : X ∉ U → Uᶜ ∈ nhdsZ X

variable {A B : Set (K × K)} {μ : K → K} {U : Set K4}

namespace Print

variable (P : Print f n A F)
include P

theorem band {p : Place} (t) (ℓ) (hp : mid p ∈ f.c.b.pocketBand)
    (ne : f.road.band ℓ (den f F t) p ≠ 0) : p.2 ∈ A := by
  by_contra h
  have e (k) : F k (f.c.b.pocketChart (mid p)) = 0 := by
    by_contra n
    have d := P.support k _ hp n
    exact h d
  apply ne
  have d : f.road.wheel (den f F t) p = fun _ => 0 := by
    rw [wheel_den]
    funext x
    rw [e, Pouch.den, mul_zero, zero_mul, smul_zero]
  rw [Road.band_sound, d, Road.sound, Road.chime_zero, smul_zero]

theorem gather_supp (r : Floor f) {p : Place} (t ℓ)
    (ne : gather f F ℓ t p ≠ 0) : p.2 ∈ A := by
  unfold gather at ne
  split at ne
  next hp => exact P.band t ℓ (r.box hp) fun e => ne (by rw [e]; exact smul_zero _)
  · contradiction

end Print

/-- Masked lanes. -/
def paint (f : Gateway) (F : TLine) (μ : K → K) : Fleet f :=
  fun ℓ t z => μ z.2.2 • gather f F ℓ t z

namespace Color
variable (c : Color f A B μ U)

def patch (c : Color f A B μ U) (r : Floor f) (hn : n ≤ f.c.wall) : Hem.Field f n where
  permits ℓ z := z.2 ∈ B ∧ f.road.Plays n z ℓ ∧ f.road.Dorm ℓ z.2.1
  stage h := r.rig (c.bed h.1) _ ((r.chamber _).mem_of h.2.1 hn)
  lane h := ⟨c.bed h.1, h.2⟩
  moves {z x} h ℓ := by
    by_cases hz : z.2 ∈ B
    · obtain ⟨p, q⟩ := r.runs h (c.bed hz) n hn ℓ
      simp only [c.stable h, p, q]
    · simp [c.stable h, hz]

theorem paint_holds (r : Floor f) (hn : n ≤ f.c.wall) (P : Print f n A F) :
    Holds (c.patch r hn) (paint f F μ) := by
  have gathered := r.whole.gathered hn P.packet
  refine Holds.build ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ℓ h t z ne
    obtain ⟨ny, nz⟩ := smul_ne_zero_iff.mp ne
    exact ⟨c.select (P.gather_supp r _ _ nz) ny,
      ((gathered.fit h).lane t).lane.live nz,
      (gathered.fit h).dorm t z nz⟩
  · exact fun _ h t z => (((gathered.fit h).lane t).symm z).smul _
  · intro ℓ h t
    funext z
    rw [paint, r.whole.gather_mates hn P.packet P.packet P.real ℓ h]
    apply Matrix.ext
    intro i j
    simp [ED.barLane, paint, KC.smul_def]
  · exact fun ℓ h t z p => (c.hol p.1).smul (((gathered.fit h).lane t).lane.hol (c.bed p.1))
  · exact fun _ h t z => (Hol.const _).smul ((gathered.fit h).ctrl t z)
  · intro ℓ h t _ _ l d z
    rw [paint, paint, ((gathered.fit h).lane t).lane.period l d]
    simp only [Prod.snd_add, c.deck _ d]
  · exact (c.lifts.comp LiftsOn.id.snd.snd.snd.snd (fun _ _ => trivial)).smul gathered.lifts

include c in
theorem paint_fee (r : Floor f) (hn : n ≤ f.c.wall) (P : Print f n A F)
    {p} (hp : Price p F) : Fee (p - f.c.ω) (paint f F μ) := by
  have hf := (r.whole.gathered hn P.packet).price hp
  intro ℓ h t z
  simpa only [zero_add, paint] using (show Price 0 (μ z.2.2) from c.price _).smul (hf ℓ h t z)

end Color

/-! ## Staging the individual demands -/

/-- Price assured. `p` is the guaranteed price of the demand, and `q`
the target price for the divergence (compatibility). -/
structure Ask (f : Gateway) (n : ℕ) (U : Set K4) (p q : ℝ) (D : TLine) : Prop where
  packet : Packet f n D
  width : Width f.c.F75 D
  real : Pict.Pair D D
  tight : Tight f D
  support (k) : Function.support (D k) ⊆ U
  price : Price p D
  compatible (k) : ∀ g : MF, (∀ X ∈ U, g =ᶠ[nhdsZ X] Soft.venue f.c.emit) →
    Price q (Raw.div g (D k))

abbrev earned (f : Gateway) (p : ℝ) : ℝ := p - f.c.ω - f.c.Hfreq - f.c.ω

/-- The effect that remains after completion. -/
def Displays (f : Gateway) (F : TLine) (μ : K → K) (D : TLine) : Prop :=
  ∀ ℓ, f.road.Tickets ℓ → ∀ t z, f.c.Bed z.2.1 → 0 ≤ z.2.1 →
    sound f D ℓ t z =
      listen f ℓ z (μ z.2.2 • f.road.band ℓ (den f F t) z)

variable [ArcTheory] [ElemTheory]

theorem Color.ask (c : Color f A B μ U)
    (r : Floor f) (hn : n ≤ f.c.wall) (g : Holds (c.patch r hn) G)
    {p q} (fee : Fee p G) (cost : CheapAt (q + f.c.ω / 1000) G) :
    Ask f n U (p - f.c.ω) q (play f .den G) := by
  have played := r.played hn g.stock
  have supp (k) : Function.support (play f .den G k) ⊆ U := by
    intro X hx
    obtain ⟨u, hu, rfl⟩ := r.cover (played.packet.fresh k hx)
    obtain ⟨_, h, ne⟩ := r.play_supp hn g.stock hu hx
    exact c.send hu (g.supp h _ _ ne).1
  refine ⟨played.packet, played.width, r.whole.play_pair hn g.stock g.stock g.real _,
    r.tight_play hn g.stock, supp, played.price fee, ?_⟩
  intro k m e X
  by_cases hx : X ∈ U
  · rw [Locate.div_eq (e X hx) .rfl]
    obtain ⟨u, hu, rfl⟩ := c.cover hx
    rw [← unpack k]
    exact r.price_div hn g.stock _ _ _ cost hu
  · have d : play f .den G k =ᶠ[nhdsZ X] 0 := by
      filter_upwards [c.closed hx] with x hx
      exact by_contra fun ne => hx (supp k ne)
    rw [div_void d]
    exact .zero

variable [TransferTheory] [FilterTheory] [Geo.MeridianTheory]

/-- Prepare one demand of the partition. -/
theorem Color.complete (c : Color f A B μ U)
    (r : Floor f) (hn : n ≤ f.c.wall) (P : Print f n A F)
    {p} (hp : Price p F) (q : ℝ) :
    ∃ D, Ask f n U (earned f p) q D ∧ Displays f F μ D := by
  obtain ⟨J, j, fee, see, cost⟩ := r.cabin.sea.complete
    (c.paint_holds r hn P) (c.paint_fee r hn P hp) (q + f.c.ω / 1000)
  refine ⟨_, c.ask r hn j fee cost, ?_⟩
  intro ℓ h t z bed pos
  have pm : mid z ∈ f.c.box := r.sun bed pos
  have played := r.played hn j.stock
  change listen f ℓ z (f.road.band ℓ (Shuttle.read .den f _ t) z) = _
  by_cases e : ℓ = 0
  · subst ℓ
    rw [r.empty P.packet P.tight _ _ pm, smul_zero, played.empty _ _ (r.box pm)]
  · have hl : ℓ ∈ slots f := ⟨h, e⟩
    rw [played.band hl _ _ (r.box pm), see ℓ hl, paint,
      (r.whole.gathered hn P.packet).band hl _ _ bed pos]

/-- Complete the partition. The sum restores all slot tests. -/
theorem ready {I : Type} {S : Finset I} {b : I → Set (K × K)}
    {μ : I → K → K} {u : I → Set K4}
    (color : ∀ i ∈ S, Color f A (b i) (μ i) (u i))
    (partition : ∀ z ∈ A, ∑ i ∈ S, μ i z.2 = 1)
    (r : Floor f) (hn : n ≤ f.c.wall) (P : Print f n A F)
    {p} (hp : Price p F) (q : ℝ) :
    ∃ D : I → TLine, (∀ i ∈ S, Ask f n (u i) (earned f p) q (D i)) ∧
      Mute f (F - ∑ i ∈ S, D i) := by
  choose! D h see using fun i hi => (color i hi).complete r hn P hp q
  refine ⟨D, h, ?_⟩
  intro ℓ hl t z bed pos
  rw [sound_sub, sound_sum,
    Finset.sum_congr rfl (fun i hi => see i hi ℓ hl t z bed pos),
    ← listen_sum, ← Finset.sum_smul, sound]
  by_cases e : f.road.band ℓ (den f F t) z = 0
  · rw [e, smul_zero, sub_self]
  · rw [partition _ (P.band t ℓ (r.box (r.sun bed pos)) e), one_smul, sub_self]

end Restore

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
