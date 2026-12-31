module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt.LocalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Exchange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.March

/-!
# The weak price, via probes

In the tilt estimate we need prices with a weight that may depend on
time and the adaptive parameter, square-integrable in time. A convenient
calculus is to define our weak price not by the existence of such a weight,
but by testing a conclusion: what happens after the time integration. This
also makes it easier to take large convex combinations; no need to select
weights simultaneously.

* Time integration here uses a fine mesh of a fixed step `dt`.
* The weak price means that the integral, tested against **probes**
  acting on each slice separately, always has good ordinary price.
* A probe can be any real-linear operator, fiberwise in the adaptive
  parameter, carrying ordinary sliced prices to ordinary sliced prices.
  It can also change the label set and fiber.
* Allowing this change makes it easy to act on a weak estimate by a
  probe, yielding another weak estimate. In particular this lets us do
  strong × weak interactions at spatial vertices.
* Unary operations: to act on a weak estimate by a time shift we allow
  grid offset in the test. To take subpower mixtures, exchange sums.
* To insert an actual time weight we use 2-convexity of masked prices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Ultra Stat Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

variable [Freq]

theorem roof_scale : Scale (N ^ 10) :=
  ⟨Freq.huge.pos.mono fun h => pow_pos h _, by fgrow [Freq.large], .rfl⟩

/-! ## Grid -/

def steps : Hy ℕ := ⌈2 * N ^ ⌈N⌉₊⌉₊ + 1

def dt : Hy ℝ := 2 / steps

def ticks : Hy (Finset ℕ) := Finset.range steps

theorem card_ticks [UIdx] : ticks.card = steps := Finset.card_range _

theorem steps_pos [UIdx] : (0 : ℝ) < steps := by
  unfold steps
  positivity

theorem dt_pos [UIdx] : 0 < dt := div_pos (by norm_num) steps_pos

theorem abs_dt [UIdx] : |dt| = dt := abs_of_pos dt_pos

private theorem sq_root [UIdx] : Real.sqrt dt ^ 2 = dt := Real.sq_sqrt dt_pos.le

theorem steps_dt [UIdx] : steps * dt = 2 := mul_div_cancel₀ _ steps_pos.ne'

theorem dt_tiny : Tiny dt := by
  rw [tiny_iff]
  intro m
  filter_upwards [Freq.huge m (by ustd []), Freq.huge.one_lt] with i hm ho
  rw [abs_dt, dt, ← mul_div_assoc, mul_comm, div_lt_one steps_pos]
  calc
    _ ≤ 2 * N ^ ⌈N⌉₊ :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ho.le (by exact_mod_cast hm.le.trans (Nat.le_ceil _))) (by norm_num)
    _ ≤ (⌈_⌉₊ : ℝ) := Nat.le_ceil _
    _ < _ := by simp [steps]

attribute [irreducible] steps dt

/-! ## Probes -/

section

variable {P I J K X Y Z : Hy Type}
variable {m : Family (Mask I)} {n : Family (Mask J)} {r : Family (Mask K)}
variable {x y z : Bool} {A B C : Hy ℝ}

abbrev TestMap (P I J X Y : Type) :=
  (P × I → Arr X) →ₗ[ℝ] (P × J → Arr Y)

/-- A probe: a linear map that carries one strong price into another
and commutes with real adaptive scalars. -/
structure Probe
    (m : Family (Mask I)) (x : Bool) (A : Hy ℝ)
    (n : Family (Mask J)) (y : Bool) (B : Hy ℝ)
    (L : Family (TestMap P I J X Y)) : Prop where
  cost {f : Family (P × I → Arr X)} :
    (masked subpow m x).Cost f A → (masked subpow n y).Cost (L f) B
  adaptive : Ev (∀ (w : P → ℝ) f, L (fun k => w k.1 • f k) = fun k => w k.1 • L f k)

theorem Probe.comp
    {L : Family (TestMap P I J X Y)} {M : Family (TestMap P J K Y Z)}
    (hM : Probe n y B r z C M) (hL : Probe m x A n y B L) :
    Probe m x A r z C (M ∘ₗ L) where
  cost h := hM.cost (hL.cost h)
  adaptive := by
    filter_upwards [hM.adaptive, hL.adaptive] with i a b
    intro w f
    rw [LinearMap.comp_apply, b, a]
    rfl

/-- The price used throughout. -/
structure Weak (m : Family (Mask I)) (x : Bool)
    (f : Family (P × I → ℝ → Arr X)) (A : Hy ℝ) : Prop where
  tame : Tame A

  average {J Y : Hy Type} {n : Family (Mask J)} {y : Bool} {B : Hy ℝ}
    {L : Family (ℕ → TestMap P I J X Y)} (a : Hy ℝ)
    (hB : Tame B)
    (h : ∀ j : Hy ℕ, Ev (j ∈ ticks) → Probe m x A n y B (L j)) :
    (masked subpow n y).Cost (dt • ∑ j ∈ ticks, L j (fun i => f i (a + j * dt))) B

namespace Weak

variable {f g : Family (P × I → ℝ → Arr X)}

theorem probe (hf : Weak m x f A)
    {L : Family (ℝ → TestMap P I J X Y)}
    (hB : Tame B)
    (h : ∀ s : Hy ℝ, Probe m x A n y B (L s)) :
    Weak n y (fun k s => L s (fun i => f i s) k) B where
  tame := hB
  average {K Z r z C M} a hC hM := by
    exact hf.average (L := fun j => M j ∘ₗ L (a + j * dt)) a hC
      (fun j hj => (hM j hj).comp (h (a + j * dt)))

theorem translate (hf : Weak m x f A) (t : Hy ℝ) :
    Weak m x (fun k s => f k (t + s)) A where
  tame := hf.tame
  average a hB h := by simpa only [add_assoc] using hf.average (t + a) hB h

theorem mono (hf : Weak m x f A) (hB : Tame B) (hle : A ≲ₛ B) : Weak m x f B :=
  probe hf (L := fun _ => LinearMap.id) hB
    (fun _ => ⟨fun h => h.trans hle, .of_forall fun _ _ => rfl⟩)

theorem congr (hf : Weak m x f A) (he : Ev (f = g)) : Weak m x g A where
  tame := hf.tame
  average a hB h :=
    (hf.average a hB h).congr (he.mono fun h => by rw [h])

theorem add (hf : Weak m x f A) (hg : Weak m x g A) : Weak m x (f + g) A where
  tame := hf.tame
  average {J Y n y B L} a hB h := by
    refine ((hf.average a hB h).add (hg.average a hB h)).congr (.of_forall ?_)
    intro
    rw [← smul_add, ← Finset.sum_add_distrib]
    simp only [← map_add]
    rfl

theorem smul (hf : Weak m x f A) {c : Hy ℂ} (hB : Tame B) (hc : ‖c‖ ≲ₛ B) :
    Weak m x (c • f) (B * A) :=
  probe hf (L := fun _ => c • LinearMap.id) (hB.mul hf.tame) (fun _ => by
    refine ⟨fun h => h.smul hc hB.nz, .of_forall fun w g => funext fun k => ?_⟩
    exact smul_comm c (w k.1) (g k))

/-- Strong is stronger. -/
theorem of_strong (hA : Tame A)
    (hf : ∀ s : Hy ℝ, (masked subpow m x).Cost (fun i => f i s) A) :
    Weak m x f A where
  tame := hA
  average {J Y n y B L} a hB h := by
    have hd : Ev (dt ≠ 0) := .of_forall dt_pos.ne'
    simp only [Finset.smul_sum]
    apply Tariff.Cost.hsum (w := fun _ => dt * B) hB.nz _
      (fun j hj => ((h j hj).cost (hf (a + j * dt))).rsmul .rfl hd)
    simp only [Finset.sum_const, nsmul_eq_mul, card_ticks, abs_mul, abs_dt,
      ← mul_assoc, steps_dt]
    fgrow []

theorem tiny (hA : Tame A) (hf : ∀ (i : Family (P × I)) (s : Hy ℝ), Dust (f i s)) :
    Weak m x f A :=
  of_strong hA fun s => .free hA (fun i => hf i s)

end Weak

theorem Probe.change
    {L : Family (TestMap P I J X Y)} (h : Probe m x A n y B L)
    (ha : Tame A) (hc : Tame C) :
    Probe m x C n y (C * (B / A)) L where
  adaptive := h.adaptive
  cost {f} hf := by
    have hb : (masked subpow n y).Cost ((A / C) • L f) B := by
      simp only [← map_smul]
      exact h.cost ((hf.rsmul .rfl (ha.div hc).nz).trans (by fgrow []))
    refine ((hb.rsmul .rfl (ha.div hc).inv.nz).trans (by fgrow [])).congr ?_
    exact (ha.div hc).nz.mono fun hn => inv_smul_smul₀ hn _

namespace Weak

theorem hsum [Testable K] {f : Family (K → P × I → ℝ → Arr X)}
    {s : Family (Finset K)} {w : Family (K → ℝ)}
    (ha : Tame A) (hs : ∑ k ∈ s, |w k| ≲ₛ A)
    (hf : ∀ k : Family K, Ev (k ∈ s) → Weak m x (f k) (w k)) :
    Weak m x (∑ k ∈ s, f k) A where
  tame := ha
  average {J Y n y B L} a hb h := by
    let entry : Family (K → ℕ → P × I → Arr X) :=
      fun k j i => f k i (a + j * dt)
    refine (Tariff.Cost.hsum (s := s) (f := fun k => dt • ∑ j ∈ ticks, L j (entry k j))
      (w := fun k => w k * (B / A)) hb.nz ?_ ?_).congr ?_
    · simp only [abs_mul, ← Finset.sum_mul]
      fgrow [hs]
    · intro k hk
      have g := hf k hk
      exact g.average a (g.tame.mul (hb.div ha))
        (fun j hj => (h j hj).change ha g.tame)
    · apply Ev.of_forall
      intro
      rw [← Finset.smul_sum, Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [← map_sum]
      apply congrArg (L j)
      funext i
      simp only [Finset.sum_apply, entry]

theorem hsum₁ [Testable K] {f : Family (K → P × I → ℝ → Arr X)}
    {s : Family (Finset K)}
    (ha : Tame A) (hs : ↑s.card ≲ₛ 1)
    (hf : ∀ k : Family K, Ev (k ∈ s) → Weak m x (f k) A) :
    Weak m x (∑ k ∈ s, f k) A := by
  refine hsum (w := fun _ => A) ha ?_ hf
  simp only [Finset.sum_const, nsmul_eq_mul]
  fgrow [hs]

/-- Enter with an actual time weight. This is where we need
two-weight convexity of masked estimates. -/
theorem of_weight [MaskTheory] {f : Family (P × I → ℝ → Arr X)}
    (ha : Tame A) (w : Family (ℝ → P → ℝ))
    (ne : Ev (∀ s p, w s p ≠ 0))
    (hw : ∀ (a : Hy ℝ) (p : Family P), dt * ∑ j ∈ ticks, w (a + j * dt) p ^ 2 ≲ₛ 1)
    (hf : ∀ s : Hy ℝ, (masked subpow m x).Cost (fun i => (w s i.1)⁻¹ • f i s) A) :
    Weak m x f A where
  tame := ha
  average {J Y n y B L} a hb h := by
    let v : Family (ℕ → P × J → Arr Y) :=
      fun j i => (w (a + j * dt) i.1)⁻¹ • L j (fun k => f k (a + j * dt)) i
    refine (masked.cost_convex₂_real (f := v) le_rfl ticks (fun _ => Real.sqrt dt)
      (fun p j => Real.sqrt dt * w (a + j * dt) p) ?_ ?_ hb.nz ?_).congr ?_
    · simp only [Finset.sum_const, nsmul_eq_mul, card_ticks]
      have e : Ev ((steps : ℝ) * dt = 2) := .of_forall steps_dt
      fgrow [e]
    · intro p
      simpa only [mul_pow, ← Finset.mul_sum, sq_root] using hw a p
    · intro j hj
      refine ((h j hj).cost (hf (a + j * dt))).congr ?_
      exact (h j hj).adaptive.mono fun e =>
        e (fun p => (w (a + j * dt) p)⁻¹) (fun i => f i (a + j * dt))
    · filter_upwards [ne] with _ ne
      funext k
      rw [Finset.smul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, v, ← mul_assoc, Real.mul_self_sqrt dt_pos.le, smul_smul,
        mul_inv_cancel_right₀ (ne _ _)]

end Weak

/-! ## Applying probes -/

def through {P I J X Y : Type} (f : P × J → I)
    (L : P × J → Arr X →ₗ[ℝ] Arr Y) : TestMap P I J X Y :=
  LinearMap.pi fun j => L j ∘ₗ LinearMap.proj (j.1, f j)

theorem Probe.through (f : Family (P × J → I)) (L : Family (P × J → Arr X →ₗ[ℝ] Arr Y))
    (h : ∀ g : Family (P × I → Arr X),
      (masked subpow m x).Cost g A →
        (masked subpow n y).Cost (fun j => L j (g (j.1, f j))) B) :
    Probe m x A n y B (Tilt.through f L) :=
  ⟨fun hg => h _ hg, .of_forall fun w _ => funext fun j => map_smul (L j) (w j.1) _⟩

theorem Weak.map
    {g : Family (P × I → ℝ → Arr X)} (hg : Weak m x g A)
    (hb : Tame B)
    {f : Family (P × J → I)} (L : Family (ℝ → P × J → Arr X →ₗ[ℝ] Arr Y))
    (h : ∀ (s : Hy ℝ) (u : Family (P × I → Arr X)),
      (masked subpow m x).Cost u A →
        (masked subpow n y).Cost (fun j => L s j (u (j.1, f j))) B) :
    Weak n y (fun j s => L s j (g (j.1, f j) s)) B :=
  hg.probe (L := fun s => through f (L s)) hb (fun s => Probe.through f (L s) (h s))

theorem Weak.integrate
    {g : Family (P × I → ℝ → Arr X)} (hg : Weak m x g A)
    (L : Family (ℕ → Op X Y)) (a : Hy ℝ)
    (h : ∀ j : Hy ℕ, Ev (j ∈ ticks) → OBd subpow 1 1 (L j) 1) :
    (masked subpow m x).Cost (dt • ∑ j ∈ ticks, fun i => L j (g i (a + j * dt))) A :=
  hg.average (L := fun j => through Prod.snd (fun _ => (L j).restrictScalars ℝ)) a hg.tame
    (fun j hj => Probe.through _ _ fun _ hu => hu.map₁ (h j hj))

/-! ## Rates and vertices -/

abbrev StrongRate (m : Family (Mask I)) (x : Bool) : Rate (P × I) :=
  (masked subpow m x).sliced

def weakRate (m : Family (Mask I)) (x : Bool) : Rate (P × I) where
  Cost := Weak m x

theorem relax (m : Family (Mask I)) (x : Bool) :
    Rate.Relax (I := P × I) (StrongRate m x) (weakRate m x) :=
  fun h => Weak.of_strong h.1 (fun s => (h.2 s).1)

variable {l : Family (P × K → I)} {d : Family (P × K → J)} {p q k : Hy ℝ}

theorem Weak.map'
    {g : Family (P × I → ℝ → Arr X)} (hg : Weak m x g A)
    (hb : Tame B)
    {f : Family (P × J → I)} (l : Family (ℝ → P × J → Arr X → Arr Y))
    (lin : ∀ [UIdx] s j, ∃ L : Arr X →ₗ[ℝ] Arr Y, ∀ v, L v = l s j v)
    (h : ∀ (s : Hy ℝ) (u : Family (P × I → Arr X)),
      (masked subpow m x).Cost u A →
        (masked subpow n y).Cost (fun j => l s j (u (j.1, f j))) B) :
    Weak n y (fun j s => l s j (g (j.1, f j) s)) B := by
  let L : Family (ℝ → P × J → Arr X →ₗ[ℝ] Arr Y) := fun s j =>
    (lin s j).choose.copy (l s j) (funext (lin s j).choose_spec).symm
  exact hg.map (f := f) hb L h

omit [Freq] in
private theorem lin_left {X Y Z : Type}
    (T : Arr X →ₗ[ℂ] Arr Y →ₗ[ℂ] Arr Z) (v : Arr Y) :
    ∃ L : Arr X →ₗ[ℝ] Arr Z, ∀ u, L u = T u v :=
  ⟨(T.flip v).restrictScalars ℝ, fun _ => by rw [LinearMap.restrictScalars_apply,
    LinearMap.flip_apply]⟩

omit [Freq] in
private theorem lin_right {X Y Z : Type}
    (T : Arr X →ₗ[ℂ] Arr Y →ₗ[ℂ] Arr Z) (v : Arr X) :
    ∃ L : Arr Y →ₗ[ℝ] Arr Z, ∀ u, L u = T v u :=
  ⟨(T v).restrictScalars ℝ, LinearMap.restrictScalars_apply _ _⟩

theorem pairs_left
    (h : Tariff.Pairs p q k (masked subpow m x) (masked subpow n y) (masked subpow r z)
      (fun i => (i.1, l i)) (fun i => (i.1, d i)) C) :
    Rate.Pairs p q k (weakRate m x) (StrongRate n y) (weakRate r z)
      (fun i => (i.1, l i)) (fun i => (i.1, d i)) C where
  tame := h.tame
  cost := by
    intro _ _ _ _ _ _ f g T _ _ _ hD hf hg _ fee
    change Weak m x f _ at hf
    exact hf.map' (n := r) (y := z) (f := l) (((h.tame.mul hD).mul hf.tame).mul hg.1)
      (fun s i v => fire (T s) v (g (i.1, d i) s))
      (fun s i => lin_left (fire (T s)) (g (i.1, d i) s))
      (fun s u hu => h.cost (T := T s) (x := u) (y := fun i => g i s) hf.tame hg.1 hD hu
        (hg.2 s).1 (fee s))

theorem pairs_right
    (h : Tariff.Pairs p q k (masked subpow m x) (masked subpow n y) (masked subpow r z)
      (fun i => (i.1, l i)) (fun i => (i.1, d i)) C) :
    Rate.Pairs p q k (StrongRate m x) (weakRate n y) (weakRate r z)
      (fun i => (i.1, l i)) (fun i => (i.1, d i)) C where
  tame := h.tame
  cost := by
    intro _ _ _ _ _ _ f g T _ _ _ hD hf hg _ fee
    change Weak n y g _ at hg
    exact hg.map' (n := r) (y := z) (f := d) (((h.tame.mul hD).mul hf.1).mul hg.tame)
      (fun s i v => fire (T s) (f (i.1, l i) s) v)
      (fun s i => lin_right (fire (T s)) (f (i.1, l i) s))
      (fun s u hu => h.cost (T := T s) (x := fun i => f i s) (y := u) hf.1 hg.tame hD
        (hf.2 s).1 hu (fee s))

end

/-! ## Spatial operations

We turn a weak estimate on a field into one on the field after applying
an arbitrary linear map which works slice by slice (and possibly changes
the time by a translation).
-/

abbrev Space (ι : Type) := V 3 → ι → ℂ
abbrev Film4 (ι : Type) := V 4 → ι → ℂ

variable {ι κ : Type}

def snap (s : ℝ) : Film4 ι →ₗ[ℂ] Space ι :=
  LinearMap.pi fun x => LinearMap.proj (tx s x)

def render (K : ℝ) : FSeq 3 ι →ₗ[ℂ] Space ι :=
  vsynth ∘ₗ projOp (portBox K)

variable [Fintype ι]

omit [Freq] in
theorem vanalyze_render (K : ℝ) (u : FSeq 3 ι) :
    vanalyze (render K u) = projOp (portBox K) u :=
  vanalyze_vsynth_finite (Supported.finSupp (fun _ h => projOp_notMem _ h) (portBox_finite _))

theorem reg_render [PacketAPI] {u : Hy (FSeq 3 ι)} (h : OBall poly 1 u 1) :
    TReg (render capFreq u) :=
  (VSoft.of_cap (.of_forall fun _ h => projOp_notMem _ h) (h.proj _)).reg_vsynth

theorem render_approx [PacketAPI] {f : Hy (Space ι)} (h : Safe f) :
    render capFreq (vanalyze f) ≋ f ∧ TReg (render capFreq (vanalyze f)) := by
  have b := h.fuzz_hard
  have c := h.reg.realize_proj (portBox capFreq)
  simp only [hard_eq, realize_apply] at b c
  exact ⟨b, c⟩

attribute [irreducible] render

variable {P I : Hy Type} {m : Family (Mask I)} {x : Bool}

def WeakField (m : Family (Mask I)) (x : Bool) (f : Family (P × I → Film4 ι))
    (A : Hy ℝ) : Prop :=
  Weak m x (fun i s => vanalyze (snap s (f i))) A

namespace WeakField

variable {A B : Hy ℝ} {f g : Family (P × I → Film4 ι)}

theorem iff_rate :
    WeakField m x f A ↔ (weakRate m x).Field f A := by
  unfold Rate.Field
  simp only [show ∀ f : Film4 ι, snapshots ι f = fun s => vanalyze (snap s f) from
    fun _ => funext fun s => snapshots_apply _ s]
  rfl

omit [Fintype ι] in
theorem array (hf : WeakField m x f A) :
    Weak m x (fun i s => vanalyze (snap s (f i))) A := hf

omit [Fintype ι] in
theorem tame (hf : WeakField m x f A) : Tame A := hf.array.tame

omit [Fintype ι] in
theorem congr (hf : WeakField m x f A) (he : Ev (f = g)) :
    WeakField m x g A :=
  hf.array.congr (he.mono fun e => by rw [e])

omit [Fintype ι] in
theorem mono (hf : WeakField m x f A) (hb : Tame B) (hle : A ≲ₛ B) :
    WeakField m x f B :=
  hf.array.mono hb hle

omit [Fintype ι] in
theorem add (hf : WeakField m x f A) (hg : WeakField m x g A) :
    WeakField m x (f + g) A :=
  (hf.array.add hg.array).congr (.of_forall <| funext fun i => funext fun s => by
    simp only [Pi.add_apply, map_add])

omit [Fintype ι] in
theorem hsum {K : Hy Type} [Testable K] {f : Family (K → P × I → Film4 ι)}
    {s : Family (Finset K)} {w : Family (K → ℝ)}
    (ha : Tame A) (hs : ∑ k ∈ s, |w k| ≲ₛ A)
    (hf : ∀ k : Family K, Ev (k ∈ s) → WeakField m x (f k) (w k)) :
    WeakField m x (∑ k ∈ s, f k) A :=
  (Weak.hsum (f := fun k i s => vanalyze (snap s (f k i))) ha hs
    (fun k hk => (hf k hk).array)).congr
    (.of_forall (funext fun i => funext fun t => by simp only [Finset.sum_apply, map_sum]))

omit [Fintype ι] in
theorem strong (ha : Tame A) (hf : (masked subpow m x).SliceCost f A) :
    WeakField m x f A :=
  Weak.of_strong ha hf

omit [Fintype ι] in
theorem of_weight [MaskTheory] (ha : Tame A) (w : Family (ℝ → P → ℝ))
    (ne : Ev (∀ s p, w s p ≠ 0))
    (hw : ∀ (a : Hy ℝ) (p : Family P), dt * ∑ j ∈ ticks, w (a + j * dt) p ^ 2 ≲ₛ 1)
    (hf : ∀ s : Hy ℝ,
      (masked subpow m x).FieldCost (fun i => (w s i.1)⁻¹ • snap s (f i)) A) :
    WeakField m x f A := by
  apply Weak.of_weight ha w ne hw
  intro s
  refine (hf s).cost.congr (.of_forall <| funext fun i => ?_)
  exact vanalyze.map_smul_of_tower _ _

variable [PacketAPI]

theorem fuzz (hf : WeakField m x f A)
    (rf : ∀ i : Family (P × I), TReg (f i)) (rg : ∀ i : Family (P × I), TReg (g i))
    (he : ∀ i : Family (P × I), f i ≋ g i) :
    WeakField m x g A := by
  have : WeakField m x (g - f) A := by
    apply Weak.tiny hf.tame
    simp only [Pi.sub_apply, map_sub]
    intro i s
    exact (((rg i).slice s).fuzz_dist ((rf i).slice s)).mp (fun x => (he i).symm (tx s x))
  simpa only [sub_add_cancel] using this.add hf

variable [MaskTheory]

theorem spatial {g : Family (P × I → Film4 κ)} (hf : WeakField m x f A)
    (lo : ∀ i : Family (P × I), Low (N ^ 10) (f i))
    (L : Hy (ℝ → Space ι →ₗ[ℝ] Space κ))
    (hb : Tame B)
    (h : ∀ (s : Hy ℝ) (u : Family (P × I → Space ι)),
      (∀ i : Family (P × I), TReg (u i)) →
      (masked subpow m x).FieldCost u A →
        (masked subpow m x).FieldCost (fun i => L s (u i)) B)
    (t : Hy ℝ)
    (e : Ev (∀ i s, L s (snap (t + s) (f i)) = snap s (g i))) :
    WeakField m x g B := by
  let v : Family (P × I → ℝ → Space ι) := fun i s => snap (t + s) (f i)
  let c : Family (P × I → ℝ → Space ι) := fun i s => render capFreq (vanalyze (v i s))
  have hc : Weak m x (fun i s => vanalyze (L s (c i s))) B := by
    refine (hf.array.translate t).map (f := Prod.snd) hb
      (fun s _ => (vanalyze.restrictScalars ℝ) ∘ₗ L s ∘ₗ (render capFreq).restrictScalars ℝ) ?_
    intro s u hu
    apply h s (fun i => render capFreq (u i))
    · intro i
      exact reg_render (((hu.masked_ball i).mono subpow_le_poly).trans hf.tame.1)
    · unfold Tariff.FieldCost
      simp only [vanalyze_render]
      exact hu.map₁ (.of_ball (.of_forall (bd_projOp _ _)))

  have hd : Weak m x (fun i s => vanalyze (L s (v i s - c i s))) B := by
    refine Weak.of_strong hb fun s => ?_
    have rv (i : Family (P × I)) : Safe (v i s) :=
      ((lo i).slice _).safe roof_scale
    apply h s (fun i => v i s - c i s)
    · exact fun i => (rv i).reg.sub (render_approx (rv i)).2
    · refine Tariff.Cost.free hf.tame fun i => ?_
      simp only [map_sub]
      exact ((rv i).reg.fuzz_dist (render_approx (rv i)).2).mp (render_approx (rv i)).1.symm
  refine (hd.add hc).congr ?_
  filter_upwards [e] with _ e
  funext i s
  simp only [Pi.add_apply, ← map_add, sub_add_cancel, v, e]

protected theorem star (hf : WeakField m x f A)
    (lo : ∀ i : Family (P × I), Low (N ^ 10) (f i)) :
    WeakField m x (star f) A := by
  exact hf.spatial lo (fun _ => (starLinearEquiv ℝ).toLinearMap) hf.tame
    (fun _ _ _ h => h.star masked.isReal) 0 (.of_forall fun i s => by rw [zero_add]; rfl)

variable [Testable (P × I)]

theorem shift (hf : WeakField m x f A)
    (lo : ∀ i : Family (P × I), Low (N ^ 10) (f i)) (a : Hy (V 4)) :
    WeakField m x (fun i y => f i (a + y)) A := by
  refine hf.spatial lo (fun _ => LinearMap.pi fun x => LinearMap.proj (sp a + x)) hf.tame
    (fun _ _ r h => h.shift r (sp a)) (a 0) (.of_forall ?_)
  intro _ i s
  funext x
  change f i (tx _ _) = f i (a + tx s x)
  rw [txPlus]
  simp

variable [Fintype κ]

theorem rclm (hf : WeakField m x f A)
    (lo : ∀ i : Family (P × I), Low (N ^ 10) (f i)) (hb : Tame B)
    {M : Hy (V 4 → (ι → ℂ) →L[ℝ] κ → ℂ)} (hc : Ev (Continuous M))
    (hm : ∀ y : Hy (V 4), ‖M y‖ ≲ₛ B) :
    WeakField m x (fun i y => M y (f i y)) (B * A) := by
  refine hf.spatial lo
    (fun s => LinearMap.pi fun x => (M (tx s x)).toLinearMap ∘ₗ LinearMap.proj x)
    (hb.mul hf.tame) ?_ 0 (.of_forall fun i s => by rw [zero_add]; rfl)
  intro s u r h
  exact h.rclm (m := fun x => M (tx s x)) masked.isReal hb.nz
    (fun i => (r i).cont)
    (hc.mono fun h => h.comp ((txCLE _).continuous.comp
      (continuous_const.prodMk continuous_id))) (fun x => hm (tx s x))

end WeakField

/-! ## Unary preservation at either price

A small interface shared by horizontally billed and weakly billed
fields. The algebra applies at all regularity. To act by a left PDO
at scale `p` we combine it with the hypothesis that a short shift of
size up to `1/p` preserves price on fields of bandwidth `q`, a scale.
-/

structure Desk (J : Hy Type) where
  cost {ι : Type} [Fintype ι] (f : Family (J → Film4 ι)) (A : Hy ℝ) : Prop

namespace Desk

variable {J : Hy Type}

structure Valid (d : Desk J) : Prop where
  tame {ι : Type} [Fintype ι] {f : Family (J → Film4 ι)} {A : Hy ℝ} :
    d.cost f A → Tame A
  congr {ι : Type} [Fintype ι] {f g : Family (J → Film4 ι)} {A : Hy ℝ} :
    d.cost f A → Ev (f = g) → d.cost g A
  fuzz {ι : Type} [Fintype ι] {f g : Family (J → Film4 ι)} {A : Hy ℝ} :
    d.cost f A → (∀ i : Family J, TReg (f i)) → (∀ i : Family J, TReg (g i)) →
      (∀ i : Family J, f i ≋ g i) → d.cost g A
  mono {ι : Type} [Fintype ι] {f : Family (J → Film4 ι)} {A B : Hy ℝ} :
    d.cost f A → Tame B → A ≲ₛ B → d.cost f B
  add {ι : Type} [Fintype ι] {f g : Family (J → Film4 ι)} {A : Hy ℝ} :
    d.cost f A → d.cost g A → d.cost (f + g) A

  neg {ι : Type} [Fintype ι] {f : Family (J → Film4 ι)} {A : Hy ℝ} :
    d.cost f A → d.cost (-f) A
  zero {ι : Type} [Fintype ι] {A : Hy ℝ} :
    Tame A → d.cost (ι := ι) 0 A
  hsum {ι : Type} [Fintype ι] {K : Hy Type} [Testable K]
      {s : Family (Finset K)} {f : Family (K → J → Film4 ι)}
      {A : Hy ℝ} {w : Family (K → ℝ)} :
    Tame A → ∑ k ∈ s, |w k| ≲ₛ A →
    (∀ k : Family K, Ev (k ∈ s) → d.cost (f k) (w k)) →
      d.cost (∑ k ∈ s, f k) A
  rclm {ι κ : Type} [Fintype ι] [Fintype κ]
      {f : Family (J → Film4 ι)} {A B : Hy ℝ}
      {L : Hy (V 4 → (ι → ℂ) →L[ℝ] κ → ℂ)} :
    d.cost f A → (∀ i : Family J, Low (N ^ 10) (f i)) →
    Tame B → Ev (Continuous L) → (∀ y : Hy (V 4), ‖L y‖ ≲ₛ B) →
      d.cost (fun i y => L y (f i y)) (B * A)

def Moves (d : Desk J) (p q : Hy ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {f : Family (J → Film4 ι)}
    {A : Hy ℝ} {h : Hy (V 4)},
  d.cost f A → (∀ i : Family J, Low q (f i)) → ‖h‖*p ≲ₛ 1 →
    d.cost (fun i y => f i (h + y)) A

variable [Fintype κ]

def vmul : Matrix κ ι ℂ →L[ℝ] (ι → ℂ) →L[ℝ] κ → ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun M := (M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap
    map_add' M M' := ContinuousLinearMap.ext fun v => Matrix.add_mulVec M M' v
    map_smul' c M := ContinuousLinearMap.ext fun v => Matrix.smul_mulVec c M v
  }

omit [Freq] in
theorem vmul_apply (M : Matrix κ ι ℂ) (v : ι → ℂ) : vmul M v = M *ᵥ v := rfl

attribute [irreducible] vmul

variable {d : Desk J} {p q A B : Hy ℝ} {f : Family (J → Film4 ι)}

theorem Valid.matrix (v : d.Valid) (hf : d.cost f A)
    (lo : ∀ i : Family J, Low (N ^ 10) (f i))
    (hb : Tame B)
    {M : Hy (V 4 → Matrix κ ι ℂ)} (hm : Nice subpow 1 B M) :
    d.cost (fun i y => M y *ᵥ f i y) (B * A) := by
  have h := hm.map vmul
  simp only [← vmul_apply]
  exact v.rclm hf lo hb
    ((h.cd (.of_forall one_ne_zero) 0).mono fun h => h.continuous)
    h.val

variable [SymbolAPI]

private theorem atom_mass
    {R D : Hy ℝ} (hr : Ev (0 < p ∧ p ≤ R ∧ 4 * R ≤ D))
    (hR : R ≐ₛ p) (s : Hy (Finset (Λ 4))) :
    ∑ k ∈ s, |atomWeight p R D (4 + 1) k| ≲ₛ 1 := by
  have h := subpow.of_bound (sum_atomWeight hr s)
  refine (Budget.Bound.of_ev_eq ?_).trans (h.trans ?_)
  · filter_upwards [hr] with _ hr
    refine Finset.sum_congr rfl fun k _ => abs_of_nonneg ?_
    obtain ⟨hp, hR', hD⟩ := hr
    have hr : 0 < R := hp.trans_le hR'
    have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
    unfold atomWeight
    positivity
  · fgrow [hR]

omit [SymbolAPI] in
private theorem atom_step {R D S : Hy ℝ} (h : Ev (0 < p ∧ 0 < D))
    (hR : Tame R) (hD : Tame D)
    (hs : S ≐ₛ D / p) (k : Hy (Λ 4)) (hk : Ev (k ∈ freqBall 4 S)) :
    Tame (atomWeight p R D (4 + 1) k) ∧ ‖D⁻¹ • freq k‖ * p ≲ₛ 1 := by
  have hle : ‖freq k‖ ≲ₛ S := .of_le (.of_forall (norm_nonneg _))
    (hk.mono fun h => mem_freqBall.mp h)
  have hn : Ev (0 ≤ ‖freq k‖ * (p / D)) :=
    h.mono fun ⟨a, b⟩ => by positivity

  have hv : ‖freq k‖ * (p / D) ≲ₛ 1 := by fgrow [hle, hs]
  have hv' := hv.mono subpow_le_poly
  refine ⟨((hR.div hD).pow 4).div ((show Tame (1 + ‖freq k‖ * (p / D)) by
    fgrow [hn, hv']).pow _), ?_⟩
  simp only [norm_smul, Real.norm_eq_abs]
  fgrow [hle, hs]

variable [PacketAPI]

private theorem Valid.mix (v : d.Valid) (moves : d.Moves p q)
    (hf : d.cost f A) (lo : ∀ i : Family J, Low q (f i))
    (hq : Scale q) (hb : Tame B)
    {a : Hy (MSym 4 ι κ)} (ha : BallSym subpow p 1 B a)
    {R D S : Hy ℝ} (hr : Ev (0 < p ∧ p ≤ R ∧ 4 * R ≤ D))
    (hsupp : Ev (∀ x ξ, a (x, ξ) ≠ 0 → ‖ξ‖ ≤ R))
    (hR : R ≐ₛ p) (Rt : Tame R) (hD : Tame D)
    (hs : S ≐ₛ D / p) :
    d.cost (fun i x => ∑ k ∈ freqBall 4 S, atom D a k x *ᵥ f i (x + D⁻¹ • freq k)) (B * A) := by
  refine v.congr (v.hsum (s := freqBall 4 S)
    (f := fun k i x => atom D a k x *ᵥ f i (D⁻¹ • freq k + x))
    (w := fun k => atomWeight p R D (4 + 1) k * B * A)
    (hb.mul (v.tame hf)) ?_ ?_) ?_
  · simp only [abs_mul, ← Finset.sum_mul]
    fgrow [atom_mass hr hR (freqBall 4 S)]
  · intro k hk
    obtain ⟨hw, hh⟩ := atom_step (hr.mono fun ⟨a, b, c⟩ => ⟨a, by linarith⟩) Rt hD hs k hk
    exact v.matrix (moves hf lo hh) (fun i => ((lo i).shift _).mono hq.upper)
      (hw.mul hb) (atom_nice ha.good hsupp hr (.of_forall one_ne_zero) _ k)
  · apply Ev.of_forall
    intro
    funext i x
    simp only [Finset.sum_apply, add_comm x]

/-- Unary preservation for a symbol supported in a ball of radius
subpower times `p`. Applies also in the horizontal slicing, though
the PDO is taken in the tilted coordinates. -/
theorem Valid.act_ball [HardAPI] (v : d.Valid) (moves : d.Moves p q)
    (hf : d.cost f A) (lo : ∀ i : Family J, Low q (f i))
    (hp : Scale p) (hq : Scale q) (hb : Tame B)
    {a : Hy (MSym 4 ι κ)} (ha : BallSym subpow p 1 B a) :
    d.cost (fun i => act capFreq 0 a (f i)) (B * A) := by
  obtain ⟨R, hR, hR', hsupp⟩ := ha.radius hp.pos
  have Rt : Tame R :=
    ⟨(hR.1.mono subpow_le_poly).trans hp.tame.1, hp.tame.2.trans (hR.2.mono subpow_le_poly)⟩
  have hlt : 4 * R ≺ₛ 2 * capFreq := by fgrow [hp.cap, hR]
  have hr : Ev (0 < p ∧ p ≤ R ∧ 4 * R ≤ 2 * capFreq) := by
    filter_upwards [hp.pos, hR', hlt.strict.lt, capFreq_pos] with _ hp hR hl hc
    rw [abs_of_pos (by positivity : 0 < 2 * capFreq)] at hl
    exact ⟨hp, hR, (le_abs_self _).trans hl.le⟩
  have hD : Tame (2 * capFreq) := by fgrow [capFreq_tame]
  obtain ⟨S, -, hs, h⟩ := act_left_expand_short ha.good ha.per hsupp hr hp .one Rt hb

  refine v.fuzz (v.mix moves hf lo hq hb ha hr hsupp hR Rt hD hs) ?_ ?_ ?_
  · exact fun i => atom_sum_reg ha.good ha.per hsupp hr hp .one Rt hb (lo i).reg _
  · exact fun i => (ha.reg hp .one hb).act_reg .one 0 (lo i).reg
  · intro i
    have sf := (lo i).safe hq
    exact (h (f i) (lo i).reg (.inr sf)
      (fun _ hk => (sf.le_cap hk).mono fun h => by linarith)).symm

end Desk

def weakDesk (m : Family (Mask I)) (x : Bool) : Desk (P × I) where
  cost := WeakField m x

variable [Testable (P × I)] [PacketAPI] [MaskTheory]

theorem weakDesk_valid : (weakDesk (P := P) m x).Valid where
  tame := WeakField.tame
  congr := WeakField.congr
  fuzz := WeakField.fuzz
  mono := WeakField.mono
  add := WeakField.add
  neg := by
    intro _ _ _ _ h
    have h' := (WeakField.array h).smul (c := -(1 : ℂ)) .one (by simp; exact .rfl)
    simp only [one_mul, neg_smul, one_smul] at h'
    exact h'.congr (.of_forall (funext fun i => funext fun s => by
      simp only [Pi.neg_apply, map_neg]))
  zero ha := WeakField.strong ha (.zero ha.nz)
  hsum := WeakField.hsum
  rclm hf lo hb := WeakField.rclm hf lo hb

theorem weakDesk_moves {p q : Hy ℝ} (hq : q ≲ₛ N ^ 10) :
    (weakDesk (P := P) m x).Moves p q :=
  fun h lo _ => WeakField.shift h (fun i => (lo i).mono hq) _

omit [Testable (P × I)] in
theorem weakRate_real : (weakRate (P := P) m x).IsReal :=
  fun lo hf => WeakField.iff_rate.mp ((WeakField.iff_rate.mpr hf).star lo)

theorem weakRate_valid [SymbolAPI] [HardAPI] : (weakRate (P := P) m x).Valid where
  tame := Weak.tame
  congr := Weak.congr
  tiny := Weak.tiny
  mono := Weak.mono
  smul h := Weak.smul h
  add := Weak.add
  sum := Weak.hsum₁
  act_left lo hf hp hb ha :=
    WeakField.iff_rate.mp (weakDesk_valid.act_ball (weakDesk_moves .rfl)
      (WeakField.iff_rate.mpr hf) lo hp.scale roof_scale hb ha.ballSym)

end

/-!
# Shearing

In the tilted coordinates, a second way of costing a spacetime field
is a strong horizontal price. This file proves it is a valid `Desk`:
it admits the unary calculus. The symbol acts in the tilted coordinates,
so we must prove a short *tilted* shift preserves the horizontal price.

* The spatial shift and a constant time shift are easy.
* There remains sampling on a graph at horizontal time offsets
  depending on spatial position. All offsets lie within an interval
  of size the reciprocal bandwidth. We integrate a time derivative,
  using a very fine sum.

We also use the same argument for a crude direct passage between horizontal
and tilted, losing a factor of the bandwidth.
-/

open scoped FilterAll

open Ultra Stat Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

variable [Freq]

section

/-! ## Pointwise estimates -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (V 4 → E)} {s t : Hy ℝ}

open Ultra.March

private theorem route (hf : TReg f) (x : Hy (V 3)) :
    Route s t (fun s => f (tx s x)) (fun s => pd 0 f (tx s x)) :=
  fun _ _ => (hf.cd 1).mono fun h =>
    hasDerivAt_tx_left (h.differentiable (by simp) _)

theorem time_lip (hf : TReg f) (s t : Hy ℝ) (x : Hy (V 3)) :
    ‖f (tx t x) - f (tx s x)‖ ≲[poly] t - s := by
  obtain ⟨r, _, h⟩ := (route (s := s) (t := t) hf x).speed
  exact (poly.of_bound h).trans (by fgrow [(hf.pd 0).val (tx r x)])

private theorem time_linearize (hf : TReg f) (s t : Hy ℝ) (x : Hy (V 3)) :
    ‖f (tx t x) - f (tx s x) - (t - s) • pd 0 f (tx s x)‖ ≲[poly] (t - s) ^ 2 := by
  have line : Route s t (fun r => (r - s) • pd 0 f (tx s x)) (fun _ => pd 0 f (tx s x)) := by
    intro r _
    exact .of_forall (by
      intro
      simpa using ((hasDerivAt_id' r).sub_const s).smul_const (pd 0 f (tx s x)))
  obtain ⟨r, hr, h⟩ := ((route hf x).sub line).speed
  simp only [sub_self, zero_smul, sub_zero] at h
  conv => lhs; enter [i]; rw [sub_right_comm]
  have e := (time_lip (hf.pd 0) s r x).trans (poly.of_bound (length hr))
  exact (poly.of_bound h).trans (by fgrow [e])

private theorem cell (hf : TReg f) {d : Hy ℝ} (pos : Ev (0 < d)) (small : Tiny d)
    (a r : Hy ℝ) (x : Hy (V 3)) :
    Tiny ‖d⁻¹ • (f (tx (min r (a + d)) x) - f (tx (min r a) x)) -
      ((min r (a + d) - min r a) / d) • pd 0 f (tx a x)‖ := by
  by_cases h : Ev (r ≤ a)
  · apply Tiny.of_zero
    filter_upwards [pos, h] with _ pos h
    rw [min_eq_left h, min_eq_left (h.trans (by linarith))]
    simp
  have e := (ev_not.mpr h).mono fun h => (not_le.mp h).le
  have he : min r (a + d) - a ≲[poly] d := by
    exact poly.of_bound (.of_le
      (filter_all _ => sub_nonneg.mpr (le_min ¡e (by linarith [¡pos])))
      (.of_forall (sub_le_iff_le_add'.mpr (min_le_right ..))))
  have l := (time_linearize hf a (min r (a + d)) x).trans (he.pow 2)
  apply small.of_bound
  refine (Budget.Bound.of_ev_eq (y :=
    |d|⁻¹ * ‖f (tx (min r (a + d)) x) - f (tx a x) -
      (min r (a + d) - a) • pd 0 f (tx a x)‖) ?_).trans (by fgrow [l])
  filter_upwards [e] with _ e
  rw [min_eq_right e, div_eq_inv_mul, mul_smul, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_inv]

end

variable {ι : Type} [Fintype ι]

theorem tiny_uniform {E : Type*} [Nonempty E] (f : Hy (E → ℝ))
    (h : ∀ x : Hy E, Tiny (f x)) :
    ∃ C : Hy ℝ, Tiny C ∧ Ev (0 < C) ∧ Ev (∀ x, |f x| ≤ C) := by
  obtain ⟨C, c, pos, b⟩ := GRel.uniform (R := poly.Little) (fun _ => True) f (fun _ => 1)
    (fun x _ => Or.inr (h x))
  exact ⟨C, c.elim Tiny.of_zero id, pos, by simpa using b⟩

theorem dust_cont {n : ℕ} {f : Hy (V n → ι → ℂ)} (c : Ev (Continuous f))
    (tiny : ∀ x : Hy (V n), Tiny ‖f x‖) :
    Dust (vanalyze f) := by
  obtain ⟨b, t, _, h⟩ := tiny_uniform (fun x => ‖f x‖) tiny
  simp only [abs_norm] at h
  apply RBall.of_pr (w := 1)
  intro i
  refine ⟨b, ?_, Or.inr t⟩
  filter_upwards [c, h] with _ c h
  exact ball_analyze_of_bound ((continuous_apply i).comp c).aestronglyMeasurable
    (.of_forall fun x => (norm_le_pi_norm (f x) i).trans (h x))

variable {J : Hy Type} {p A B : Hy ℝ} {t : Tariff subpow J}

/-- Perturbation through uniformly tiny error, no bandwidth needed. -/
theorem field_fuzz {n : ℕ} {f g : Family (J → V n → ι → ℂ)}
    (h : t.FieldCost f A) (ha : Tame A)
    (cf : ∀ i : Family J, Ev (Continuous (f i)))
    (cg : ∀ i : Family J, Ev (Continuous (g i)))
    (e : ∀ (i : Family J) (x : Hy (V n)), Tiny ‖g i x - f i x‖) :
    t.FieldCost g A :=
  h.cost.of_dust ha (fun i => by
    simp only [← map_sub]
    exact dust_cont (filter_all _ => ¡(cg i) |>.sub ¡(cf i)) (e i))

omit [Freq] in
theorem cont_tx {n : ℕ} {E : Type} [TopologicalSpace E] {s : E → ℝ} {x : E → V n}
    (cs : Continuous s) (cx : Continuous x) :
    Continuous (fun y => tx (s y) (x y)) :=
  (txCLE n).continuous.comp (cs.prodMk cx)

/-! ## Sampling on a graph -/

variable [PacketAPI]

section

variable [Testable J] {f : Family (J → Film4 ι)}

private theorem scalar {w : Hy (V 3 → ℝ)} (cw : Ev (Continuous w))
    (hw : Ev (∀ x, |w x| ≤ 1)) {g : Family (J → Space ι)}
    (h : t.FieldCost g A) (cg : ∀ i : Family J, Ev (Continuous (g i))) :
    t.FieldCost (fun i x => w x • g i x) A := by
  classical
  let L : Hy (V 3 → Matrix ι ι ℂ) := fun x => w x • 1
  suffices h : t.FieldCost (fun i x => L x *ᵥ g i x) (1 * A) by
    simpa only [one_mul, L, Matrix.smul_mulVec, Matrix.one_mulVec] using h
  refine h.vmul (m := L) (.of_forall one_ne_zero) cg (cw.mono fun c => c.smul continuous_const)
    (fun x j i => ?_)
  have : w x ≲ₛ 1 := subpow.of_bound (.of_abs_le (hw.mono fun e => by simpa using e x))
  simp only [L, Matrix.smul_apply, norm_smul, Real.norm_eq_abs]
  exact (this.abs.mul (.const _)).trans (by simp only [mul_one]; exact .rfl)

private theorem one_cell
    (hf : ∀ i : Family J, TReg (f i)) (ha : Tame A)
    (dh : t.SliceCost (fun i => pd 0 (f i)) A)
    {d : Hy ℝ} (pos : Ev (0 < d)) (small : Tiny d)
    {r : Hy (V 3 → ℝ)} (cr : Ev (Continuous r)) (a : Hy ℝ) :
    t.FieldCost (fun i x => f i (tx (min (r x) (a + d)) x) - f i (tx (min (r x) a) x)) (d * A) := by
  let w : Hy (V 3 → ℝ) := fun x => (min (r x) (a + d) - min (r x) a) / d
  have cw : Ev (Continuous w) :=
    cr.mono fun h => ((h.min continuous_const).sub (h.min continuous_const)).div_const _
  have hw : Ev (∀ x, |w x| ≤ 1) := by
    filter_upwards [pos] with _ pos x
    unfold w
    rw [abs_div, abs_of_pos pos, div_le_one pos]
    simp only [min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  let g : Family (J → Space ι) := fun i x => pd 0 (f i) (tx a x)
  have cg (i : Family J) : Ev (Continuous (g i)) := ((hf i).pd 0).cont.mono
    fun c => c.comp (cont_tx continuous_const continuous_id)
  have h0 := scalar cw hw (dh a) cg
  have h : t.FieldCost (fun i x => d⁻¹ •
      (f i (tx (min (r x) (a + d)) x) - f i (tx (min (r x) a) x))) A := by
    refine field_fuzz h0 ha
      (fun i => filter_all _ => ¡cw |>.smul ¡(cg i)) (fun i => ?_)

      (fun i x => cell (hf i) pos small a (r x) x)
    filter_upwards [cr, (hf i).cont] with _ c cf
    exact (continuous_const (y := d⁻¹)).smul
      ((cf.comp (cont_tx (c.min continuous_const) continuous_id)).sub
        (cf.comp (cont_tx (c.min continuous_const) continuous_id)))
  refine (h.rsmul .rfl (pos.mono fun h => h.ne')).congr ?_
  exact pos.mono fun h => funext fun _ => funext fun _ => smul_inv_smul₀ h.ne' _

private theorem increment
    (hf : ∀ i : Family J, TReg (f i)) (ha : Tame A)
    (dh : t.SliceCost (fun i => pd 0 (f i)) A)
    {r : Hy (V 3 → ℝ)} (cr : Ev (Continuous r))
    {s D : Hy ℝ} (pos : Ev (0 < D)) (size : D ≲[poly] 1)
    (hr : Ev (∀ x, |r x - s| ≤ D)) :
    t.FieldCost (fun i x => f i (tx (r x) x) - f i (tx (s - D) x)) (D * A) := by
  let d : Hy ℝ := dt * D
  have pd' : Ev (0 < d) := pos.mono fun h => mul_pos dt_pos h
  let g : Family (ℕ → J → Space ι) :=
    fun j i x => f i (tx (min (r x) (s - D + j * d)) x)
  refine (Tariff.FieldCost.hsum (s := ticks) (f := fun j => g (j + 1) - g j)
    (w := fun _ => d * A) (filter_all _ => mul_ne_zero (¡pos).ne' ¡(ha.nz)) ?_ ?_).congr ?_
  · simp only [d, Finset.sum_const, nsmul_eq_mul, card_ticks, abs_mul, abs_dt, ← mul_assoc,
      steps_dt]
    fgrow []
  · intro j _
    refine (one_cell hf ha dh pd' (dt_tiny.mul_right size) cr (s - D + j * d)).congr
      (.of_forall ?_)
    intro
    simp only [g, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    rfl
  · filter_upwards [hr] with _ hr
    rw [ticks, Finset.sum_range_sub]
    funext i x

    simp only [g, Pi.sub_apply, Nat.cast_zero, zero_mul, add_zero, d, ← mul_assoc, steps_dt]
    have := abs_le.mp (hr x)
    rw [min_eq_left (by linarith : r x ≤ s - D + 2 * D), min_eq_right (by linarith : s - D ≤ r x)]

theorem graph [SliceFeeAPI]
    (h : t.SliceCost f A) (ha : Tame A) (hp : Scale p)
    (lo : ∀ i : Family J, Low p (f i))
    (hb : Tame B) (hb' : 1 ≲ₛ B)
    {r : Hy (V 3 → ℝ)} (cr : Ev (Continuous r)) (s : Hy ℝ)
    (hr : ∀ x : Hy (V 3), r x - s ≲ₛ B / p) :
    t.FieldCost (fun i x => f i (tx (r x) x)) (B * A) := by
  obtain ⟨C, b, pos, hC⟩ := GRel.uniform (fun _ => True) (fun x => r x - s) (fun _ => B / p)
    (fun x _ => hr x)
  let D : Hy ℝ := C * |B / p|
  have pos' : Ev (0 < D) := filter_all _ => mul_pos ¡pos (abs_pos.mpr ¡((hb.div hp.tame).nz))
  have bD : D ≲ₛ B / p := b.mul_left (.abs .rfl)
  have size := (bD.mono subpow_le_poly).trans (hb.div hp.tame).1
  have diff := increment (fun i => (lo i).reg) (hp.tame.mul ha) (h.pd ha hp lo 0) cr pos'
    size (by simpa only [true_implies] using hC)
  refine ((diff.trans (by fgrow [bD])).add ((h (s - D)).trans (by fgrow [hb']))).congr ?_
  exact .of_forall (funext fun i => funext fun x => sub_add_cancel _ _)

end

/-! ## Shear geometry -/

variable {φ : Hy (V 3 → ℝ)}

omit [Freq] [PacketAPI] in
theorem level_eq (φ : V 3 → ℝ) : fromLevel φ = shear (-φ) := rfl

namespace Slope

section
open scoped Ultra.Grow
omit [Freq] [PacketAPI]

theorem zero : Slope 0 :=
  ⟨.of_forall .zero, .zero, .of_forall fun _ => by simp⟩

theorem neg (h : Slope φ) : Slope (-φ) :=
  ⟨h.per.mono fun e => e.neg, h.nice.neg, h.small.mono fun e x => by simpa using e x⟩

theorem cd (h : Slope φ) (k : ℕ) : Ev (ContDiff ℝ k φ) :=
  h.nice.cd (.of_forall one_ne_zero) k

theorem cont (h : Slope φ) : Ev (Continuous φ) :=
  (h.cd 0).mono fun h => h.continuous

theorem level_cont (h : Slope φ) : Ev (Continuous (fromLevel φ)) :=
  h.neg.cont.mono continuous_shear

theorem lip (h : Slope φ) (x y : Hy (V 3)) :
    φ y - φ x ≲[sharp] ‖y - x‖ := by
  obtain ⟨z, _, e⟩ := March.segment_bound (G := φ) (x := x) (y := y)
    (fun _ _ => (h.cd 1).mono fun c => c.differentiable (by simp) _)
  have b := (h.nice.fderiv (.of_forall one_ne_zero)).val z
  have c := sharp.of_bound e
  simp only [Real.norm_eq_abs] at c
  ugrow [b, c]

end

variable [Later] [BridgeAPI] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}

omit [PacketAPI] in
theorem bundle (h : Slope φ) (hp : Scale p) {α : Prop} :
    Bundle α p (f ∘ fromLevel φ) ↔ Bundle α p f := by
  simp only [level_eq]
  constructor
  · intro hf
    simpa only [Function.comp_def, shear_neg_shear] using
      hf.comp_shear hp (h.nice.mono_budget sharp_le) h.per
  · exact fun hf => hf.comp_shear hp (h.neg.nice.mono_budget sharp_le) h.neg.per

omit [PacketAPI] in
theorem low (h : Slope φ) (hp : Scale p) (hf : Low p f) :
    Low p (f ∘ fromLevel φ) :=
  ((h.bundle hp).mpr hf.bundle).low

end Slope

/-! ## The horizontal price -/

def levelDesk (φ : Hy (V 3 → ℝ)) (t : Tariff subpow J) : Desk J where
  cost f A := Tame A ∧ t.SliceCost (fun i => f i ∘ fromLevel φ) A

omit [PacketAPI] in
theorem level_zero {f : Family (J → Film4 ι)} :
    (levelDesk 0 t).cost f A ↔ Tame A ∧ t.SliceCost f A := by
  simp only [levelDesk, level_eq, Function.comp_def, neg_zero, shear_zero]

variable [Testable J]

theorem level_valid (h : Slope φ) (ht : t.IsReal) : (levelDesk φ t).Valid where
  tame hf := hf.1
  congr hf e := ⟨hf.1, hf.2.congr (e.mono fun e => by simp only [e])⟩
  mono hf hb hl := ⟨hb, hf.2.trans hl⟩
  add hf hg := ⟨hf.1, hf.2.add hg.2⟩

  neg hf := ⟨hf.1, hf.2.neg⟩
  zero ha := ⟨ha, .zero ha.nz⟩
  fuzz hf rf rg he := by
    refine ⟨hf.1, fun s => field_fuzz (hf.2 s) hf.1 (fun i => ?_) (fun i => ?_)
      (fun i x => (he i).symm.norm_sub (fromLevel φ (tx s x)))⟩
    · filter_upwards [(rf i).cont, h.level_cont] with _ c cl
      exact c.comp (cl.comp (cont_tx continuous_const continuous_id))
    · filter_upwards [(rg i).cont, h.level_cont] with _ c cl
      exact c.comp (cl.comp (cont_tx continuous_const continuous_id))
  hsum := by
    intro _ _ _ _ _ f _ _ ha hs hf
    refine ⟨ha, (Tariff.SliceCost.hsum (f := fun k i => f k i ∘ fromLevel φ)
      ha.nz hs (fun k hk => (hf k hk).2)).congr ?_⟩
    exact .of_forall (funext fun i => funext fun y => by simp only
      [Function.comp_apply, Finset.sum_apply])
  rclm := by
    intro _ _ _ _ _ _ _ L hf lo hb hc hm
    refine ⟨hb.mul hf.1, hf.2.rclm (m := L ∘ fromLevel φ) ht hb.nz (fun i => ?_) ?_
      (fun y => hm (fromLevel φ y))⟩
    · exact filter_all _ => ¡((lo i).reg.cont) |>.comp ¡(h.level_cont)
    · exact filter_all _ => ¡hc |>.comp ¡(h.level_cont)

omit [Freq] [PacketAPI] in
private theorem enter (φ : V 3 → ℝ) (s : ℝ) (a : V 4) (x : V 3) :
    fromLevel φ (a + tx (s + (φ (sp a + x) - φ x)) x) = a + fromLevel φ (tx s x) := by
  have plus (s : ℝ) : a + tx s x = tx (a 0 + s) (sp a + x) := by rw [txPlus]; simp
  rw [level_eq, plus, shear_tx, shear_tx, plus]
  congr 1
  simp only [Pi.neg_apply]
  ring

variable [SliceFeeAPI] [Later] [BridgeAPI]

theorem level_moves (h : Slope φ) (hp : Scale p) : (levelDesk φ t).Moves p p := by
  intro ι _ f A a hf lo ha
  let g : Family (J → Film4 ι) := fun i y => f i (fromLevel φ (a + y))
  have gl (i : Family J) : Low p (g i) := (h.low hp (lo i)).shift a
  have gh : t.SliceCost g A := hf.2.shift (fun i => (h.low hp (lo i)).reg) a
  refine ⟨hf.1, fun s => ?_⟩
  let r : Hy (V 3 → ℝ) := fun x => s + (φ (sp a + x) - φ x)
  have cr : Ev (Continuous r) := h.cont.mono fun c =>
    continuous_const.add ((c.comp (continuous_const.add continuous_id)).sub c)
  have hr (x : Hy (V 3)) : r x - s ≲ₛ 1 / p := by
    simp only [r, add_sub_cancel_left]
    refine ((h.lip x (sp a + x)).mono sharp_le).trans ?_
    simp only [add_sub_cancel_right]
    exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le a))).trans
      (by fgrow [ha, hp.tame.nz])
  have e := graph gh hf.1 hp gl .one .rfl cr s hr
  simpa only [one_mul, r, g, Function.comp_apply, enter] using e

theorem crude (h : Slope φ) (hp : Scale p) {f : Family (J → Film4 ι)}
    (hf : (levelDesk φ t).cost f A) (lo : ∀ i : Family J, Low p (f i)) :
    t.SliceCost f (p * A) := by
  intro s
  let r : Hy (V 3 → ℝ) := fun x => s + φ x
  have cr : Ev (Continuous r) := h.cont.mono fun c => continuous_const.add c
  refine (graph hf.2 hf.1 hp (fun i => h.low hp (lo i)) hp.tame hp.lower cr s ?_).congr ?_
  · intro x
    simp only [r, add_sub_cancel_left]
    have b := (h.nice.val x).mono sharp_le
    simp only [Real.norm_eq_abs] at b
    fgrow [hp.tame.nz, b]
  · apply Ev.of_forall
    intro
    funext i x
    simp only [Function.comp_apply, level_eq, shear_tx, r, Pi.neg_apply, add_neg_cancel_right]

end

/-! ## An actual time weight

A horizontal square-mean estimate on each slice yields, in tilted
coordinates, the same slice estimate after dividing by a time weight
of bounded grid mean square.
-/

open MeasureTheory

variable {ι : Type} [Fintype ι]

/-- `wnorm` is spatial Fourier ℓ² (for continuous fields). -/
def timeLoad (f : Film4 ι) (A s : ℝ) : ℝ :=
  Real.sqrt (1 + wnorm 1 (vanalyze (snap s f)) ^ 2 / A ^ 2)

omit [Freq] [Fintype ι] in
theorem timeLoad_lower (f : Film4 ι) (A s : ℝ) : 1 ≤ timeLoad f A s :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

omit [Freq] [Fintype ι] in
private theorem timeLoad_sq (f : Film4 ι) (A s : ℝ) :
    timeLoad f A s ^ 2 = 1 + wnorm 1 (vanalyze (snap s f)) ^ 2 / A ^ 2 :=
  Real.sq_sqrt (by positivity)

omit [Freq] in
private theorem timeLoad_ball {f : Film4 ι} (cf : Continuous f) {A : ℝ}
    (ha : A ≠ 0) (s : ℝ) :
    Ball 1 ((timeLoad f A s)⁻¹ • vanalyze (snap s f)) |A| := by
  have cs : Continuous (snap s f) := cf.comp (cont_tx continuous_const continuous_id)
  refine ((fits_vanalyze (memLp_tvol cs _)).self.rsmul _).mono ?_
  have pos := lt_of_lt_of_le zero_lt_one (timeLoad_lower f A s)
  rw [abs_inv, abs_of_pos pos, inv_mul_le_iff₀ pos]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, timeLoad_sq, sq_abs, add_mul, div_mul_cancel₀ _ (pow_ne_zero _ ha)]
  exact le_add_of_nonneg_left (by positivity)

variable {f : Hy (Film4 ι)} {A : Hy ℝ}

theorem timeLoad_cost (cf : Ev (Continuous f)) (ha : Tame A) (s : Hy ℝ) :
    OBall subpow 1 ((timeLoad f A s)⁻¹ • vanalyze (snap s f)) A :=
  ⟨|A|, filter_all _ => timeLoad_ball ¡cf ¡(ha.nz) s, .abs .rfl⟩

private def sqv (u : ι → ℂ) : ℝ := ∑ i, ‖u i‖^2

omit [Freq] in
private theorem sqv_nonneg (u : ι → ℂ) : 0 ≤ sqv u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Freq] in
private theorem sqv_cont : Continuous (sqv (ι := ι)) := by unfold sqv; fun_prop

omit [Freq] in
private theorem sqv_le {u v : ι → ℂ} {b : ℝ} (h : ‖u - v‖ ≤ |b|) :
    sqv u ≤ 2 * sqv v + (2 * Fintype.card ι) * b ^ 2 := by
  have e : ∑ i, ‖u i‖^2 ≤ ∑ i, (2 * ‖v i‖^2 + 2 * b ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    have l : ‖u i‖ ≤ |b| + ‖v i‖ := by
      rw [← sub_add_cancel (u i) (v i)]
      exact (norm_add_le ..).trans (by gcongr; exact (norm_le_pi_norm (u - v) i).trans h)
    rw [← sq_abs b]
    exact (pow_le_pow_left₀ (norm_nonneg _) l 2).trans
      (by nlinarith [sq_nonneg (|b| - ‖v i‖)])
  simpa only [sqv, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc] using e

private theorem offset [UIdx] {r : ℝ} (hr : |r| ≤ 1 / 100) :
    ∃ k : ℕ, k < steps ∧ |(1 + r) - k * dt| ≤ dt := by
  obtain ⟨lo, hi⟩ := abs_le.mp hr
  let k := ⌊(1 + r) / dt⌋₊
  have hk : k * dt ≤ 1 + r :=
    (le_div_iff₀ dt_pos).mp (Nat.floor_le (div_nonneg (by linarith) dt_pos.le))
  refine ⟨k, ?_, ?_⟩
  · have : (k : ℝ) < steps := (mul_lt_mul_iff_left₀ dt_pos).mp (by rw [steps_dt]; linarith)
    exact_mod_cast this
  · rw [abs_of_nonneg (by linarith)]
    have : 1 + r < (k + 1 : ℝ) * dt := (div_lt_iff₀ dt_pos).mp (Nat.lt_floor_add_one _)
    linarith

private def wide : Hy (Finset ℕ) := Finset.range (2 * steps)

private theorem shift_ticks [UIdx] {w : ℕ → ℝ} (p : ∀ j, 0 ≤ w j)
    {k : ℕ} (hk : k < steps) : ∑ j ∈ ticks, w (j + k) ≤ ∑ j ∈ wide, w j := by
  rw [← Finset.sum_image (f := w)]
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => p _)
    intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
    rw [ticks, Finset.mem_range] at hl
    rw [wide, Finset.mem_range]
    omega
  · exact fun _ _ _ _ e => Nat.add_right_cancel e

omit [Freq] in
private theorem parse {f : Film4 ι} (cf : Continuous f) (s : ℝ) :
    wnorm 1 (vanalyze (snap s f)) ^ 2 = ∫ x, sqv (f (tx s x)) ∂tvol :=
  wnorm_vanalyze_sq (memLp_tvol (cf.comp (cont_tx continuous_const continuous_id)) _)

omit [Freq] in
private theorem int_snap {f : Film4 ι} (cf : Continuous f) (s : ℝ) :
    Integrable (fun x => sqv (f (tx s x))) tvol :=
  integrable_tvol (sqv_cont.comp (cf.comp (cont_tx continuous_const continuous_id)))

private theorem comparison [UIdx] {f : Film4 ι} {φ : V 3 → ℝ} {b : ℝ}
    (cf : Continuous f)
    (cs : Continuous (f ∘ fromLevel φ))
    (hφ : ∀ x, |φ x| ≤ 1 / 100)
    (h : ∀ (x : V 3) (s t : ℝ), |s - t| ≤ dt → ‖f (tx s x) - f (tx t x)‖ ≤ |b|)
    (a : ℝ) :
    ∑ j ∈ ticks, wnorm 1 (vanalyze (snap (a + j * dt) f)) ^ 2 ≤
      (∑ j ∈ wide, 2 * wnorm 1 (vanalyze (snap (a - 1 + j * dt) (f ∘ fromLevel φ))) ^ 2) +
        steps * ((2 * Fintype.card ι) * b ^ 2) := by
  let u (j : ℕ) (x : V 3) := f (tx (a + j * dt) x)
  let v (j : ℕ) (x : V 3) := (f ∘ fromLevel φ) (tx (a - 1 + j * dt) x)

  have hu j : Integrable (fun x => sqv (u j x)) tvol := int_snap cf _
  have hv j : Integrable (fun x => 2 * sqv (v j x)) tvol := (int_snap cs _).const_mul _
  let e := (2 * Fintype.card ι) * b ^ 2
  have hpt x :
      ∑ j ∈ ticks, sqv (u j x) ≤ (∑ j ∈ wide, 2 * sqv (v j x)) + steps * e := by
    obtain ⟨k, hk, close⟩ := offset (hφ x)
    calc
      _ ≤ ∑ j ∈ ticks, (2 * sqv (v (j + k) x) + e) := by
        apply Finset.sum_le_sum
        intro j _
        refine sqv_le (b := b) ?_
        simp only [v, Function.comp_apply, level_eq, shear_tx]
        apply h
        convert close using 2
        simp only [Nat.cast_add, Pi.neg_apply]
        ring
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_ticks]
        gcongr
        exact shift_ticks (w := fun j => 2 * sqv (v j x))
          (fun _ => mul_nonneg (by norm_num) (sqv_nonneg _)) hk
  have iv := integrable_finsetSum wide (fun j _ => hv j)
  have le := integral_mono (integrable_finsetSum ticks (fun j _ => hu j))
    (iv.add (integrable_const (steps * e))) (fun x => hpt x)
  simp only [Pi.add_apply] at le
  rw [integral_finsetSum ticks (fun j _ => hu j), integral_add iv (integrable_const _),
    integral_finsetSum wide (fun j _ => hv j)] at le
  simpa only [parse cf, parse cs, integral_const_mul, integral_const,
    probReal_univ, one_smul] using le

private theorem wide_card [UIdx] : (wide.card : ℝ) = 2 * steps := by simp [wide]

theorem timeLoad_mean {φ : Hy (V 3 → ℝ)} (hf : TReg f) (hφ : Slope φ)
    (ha : Tame A)
    (hh : ∀ s : Hy ℝ, OBall subpow 1 (vanalyze (snap s (f ∘ fromLevel φ))) A)
    (a : Hy ℝ) :
    dt * ∑ j ∈ ticks, timeLoad f A (a + j * dt) ^ 2 ≲ₛ 1 := by
  let hpart : Hy (ℕ → ℝ) := fun j =>
    2 * wnorm 1 (vanalyze (snap (a - 1 + j * dt) (f ∘ fromLevel φ))) ^ 2
  have hw : ∑ j ∈ wide, hpart j ≲ₛ wide.card * A ^ 2 := by
    apply GRel.hsum_const
    intro j _
    exact (Budget.Bound.const 2).mul_left ((hh _).norm.pow 2)
  have short : Ev (∀ x s t, |s - t| ≤ dt → ‖f (tx s x) - f (tx t x)‖ ≤ |A|) := by
    refine ev_forall.mpr fun x => ev_forall.mpr fun s => ev_forall.mpr fun t =>
      ev_imp.mpr fun e => ?_
    have hd : s - t ≲[poly] dt := poly.of_bound (.of_abs_le (by simpa only [abs_dt]))
    have ti := dt_tiny.of_bound ((time_lip hf t s x).trans hd)
    exact (ti.rel ha).strict.lt.mono fun h => by simpa using h.le
  have hs : ∑ j ∈ ticks, wnorm 1 (vanalyze (snap (a + j * dt) f)) ^ 2 ≲ₛ steps * A ^ 2 := by
    refine (Budget.Bound.of_le (y :=
      (∑ j ∈ wide, hpart j) + steps * (2 * Fintype.card ι * A ^ 2))
      (.of_forall (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_).trans ?_
    · exact filter_all _ =>
        comparison ¡(hf.cont) (¡(hf.cont) |>.comp ¡(hφ.level_cont)) ¡(hφ.small) ¡short a
    · simp only [wide_card] at hw
      fgrow [hw]
  have e : Ev ((steps : ℝ) * dt = 2) := .of_forall steps_dt
  simp only [timeLoad_sq, Finset.sum_add_distrib, Finset.sum_const, card_ticks,
    nsmul_eq_mul, mul_one, ← Finset.sum_div]
  fgrow [hs, e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt
