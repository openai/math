module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Vega
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat

/-!
# Pole reduction for the squarefree optical equations

Part of the axial jet prescription (ADS dann; cf F D7).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

/-! ## Mill: Local pole reduction of the squarefree optical equations -/

namespace Mill

open Avg Butterfly Transport

variable [Zoom]

variable {ι : Type}

/-- Local uniformity common to the waves used here. -/
structure Smooth (S : Set Z) (f : OP ι) : Prop where
  lift : LiftsOn f (Set.univ ×ˢ S)
  bound : ∃ q, Raw.Above S q f
  localHol {z} : z ∈ S →
    ∃ r, disc r z ⊆ S ∧ ∀ θ, Hol (freeze f θ) (disc r z)

variable {S : Set Z} {z : Z} {f g : OP ι}

theorem Smooth.atZ (h : Smooth S f) (hz : z ∈ S) (θ) :
    HolAt (freeze f θ) z := by
  obtain ⟨_, -, hol⟩ := h.localHol hz
  exact ⟨_, hol θ⟩

theorem Smooth.lifts (h : Smooth S f) (hz : z ∈ S) :
    Lifts (fun θ => f (θ, z)) :=
  h.lift.comp (.pair .id (.const _)) (fun _ _ => ⟨trivial, hz⟩)

theorem Smooth.lifts_dif [ArcTheory] (h : Smooth S f) (hz : z ∈ S) (v : Z) :
    Lifts (fun θ => difZ (freeze f θ) z v) := by
  obtain ⟨q, sub, hf⟩ := h.localHol hz
  obtain ⟨p, hp⟩ := h.bound
  obtain ⟨b, hb⟩ := exists_price v
  let a := mon (q - b)
  let w := a • v
  have hw : Price q w := ((Price.mon _).smul hb).mono (by rw [sub_add_cancel])
  have small : Lifts (fun θ => difZ (freeze f θ) z w) := by
    apply LiftsOn.limit
    intro r
    obtain ⟨n, u, c, hu, -, e⟩ := arc_interp_coeffZ (fun θ => (hf θ).line hw)
      (fun _ ht => ⟨p, fun _ => hp _ (sub (mapsTo_line_disc _ hw ht))⟩) one_pos r 1
    simp only [coeffZ_one, difZ_line] at e
    refine ⟨_, .sum ?_, fun θ _ => (e θ).sub_symm⟩
    exact fun j _ => .smul (.const _)
      (h.lifts (sub (mapsTo_line_disc _ hw (mem_delta.mpr ((hu j).high one_pos)))))
  refine (LiftsOn.smul (.const a⁻¹) small).congr fun θ _ => ?_
  dsimp only
  rw [show w = a • v from rfl, (h.atZ hz _).difZ_dir_smul, inv_smul_smul₀ (mon_pos _).ne']

theorem Smooth.lifts_br [ArcTheory] (h : Smooth S f) (k : Smooth S g)
    (hz : z ∈ S) : Lifts (fun θ => br f g (θ, z)) := by
  simp only [Avg.br, OpticK.brC, OpticK.dp, OpticK.dx]
  exact .sum fun _ _ => .sub (.mul (h.lifts_dif hz _) (k.lifts_dif hz _))
    (.mul (h.lifts_dif hz _) (k.lifts_dif hz _))

/-! ### Local bracket facts -/
open Filter
open OpticK (brC)

theorem br_eq {f f' g g' : Row}
    (h : f =ᶠ[nhdsZ z] f') (k : g =ᶠ[nhdsZ z] g') :
    brC f g z = brC f' g' z := by
  simp only [OpticK.brC, OpticK.dp, OpticK.dx, difZ_congr h, difZ_congr k]

theorem zero_left {f g : Row} (h : f =ᶠ[nhdsZ z] fun _ => 0) :
    brC f g z = 0 := by
  rw [br_eq h (EventuallyEq.refl _ g)]
  simp [OpticK.brC, OpticK.dp, OpticK.dx]

theorem zero_right {f g : Row} (h : g =ᶠ[nhdsZ z] fun _ => 0) :
    brC f g z = 0 := by
  rw [OpticK.brC_skew, zero_left h, neg_zero]

theorem br_diff [ArcTheory] {f : Row} {g : ℕ → Row} (h : ∀ j, HolAt (g j) z) (ℓ) :
    brC f (diff g ℓ) z = back (fun j => brC f (g j) z) ℓ := by
  cases ℓ with
  | zero => rfl
  | succ n =>
    rw [back]
    unfold OpticK.brC
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    unfold OpticK.dp OpticK.dx
    rw [show diff g (n + 1) = fun w => g (n + 1) w - g n w from rfl]
    rw [(h _).difZ_sub (h _), (h _).difZ_sub (h _), mul_sub, mul_sub]
    abel

theorem trace_eq_zero {f : Row} (h : f =ᶠ[nhdsZ z] fun _ => 0) (M) :
    Avg.trace M f z = 0 := by
  unfold Avg.trace
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  refine Finset.sum_eq_zero fun j _ => ?_
  have h' : (fun y => OpticK.dp f y j) =ᶠ[nhdsZ z] fun _ => 0 := by
    obtain ⟨q, hq⟩ := h
    refine ⟨q, fun y hy => ?_⟩
    have e : f =ᶠ[nhdsZ y] fun _ => 0 := ⟨_, (disc_subset hy).trans hq⟩
    exact (difZ_congr e _).trans (difZ_const ..)
  rw [OpticK.dp, difZ_congr h', difZ_const, mul_zero]

/-! ### The mill -/

variable [Finite ι] {σ : Type}

variable (o : Finset σ → Output ι) (a : Air)

/-- Freezing the clock at θ gives the raw waves in phase space. -/
def raw (θ : Clock ι) : Transport.Series σ where
  H I := freeze ((o I).H a) θ
  G I ℓ := freeze ((o I).G ℓ a) θ

variable [Fintype σ] (Ω : Port) (d : Device ι)

/-- Squarefree optical equations in a region S with unit cutoff
and no proper mean (proper = nonempty strict subset). -/
structure Turns (S : Set Z) : Prop where
  wide : WideZ S
  sub : S ⊆ Ω
  cutoff {z : Z} : z ∈ S → d.χ z = 1
  gleam (I) : Gleam Ω d o I a
  smoothH (I) : Smooth S ((o I).H a)
  smoothG (I ℓ) : Smooth S ((o I).G ℓ a)
  calm (θ) {z : Z} : z ∈ S → (o ∅).H a (θ, z) = (o ∅).H a (0, z)
  silent {I} : Proper I → Set.EqOn (Clock.mean ((o I).H a)) 0 S
  vanishes {I} : Proper I → ∀ ℓ, Set.EqOn ((o I).V ℓ a) 0 S

local notation "H" => HSeries o a
local notation "G" => GSeries o a

omit [Fintype σ] in
theorem mean_mark (I) : meanS H (MI.mark I) = Clock.mean ((o I).H a) := by
  rw [meanS, Series.map_apply, HSeries, Series.squarefree_mark]

omit [Fintype σ] in
theorem osc_mark (I) : oscS H (MI.mark I) = Clock.osc ((o I).H a) := by
  rw [oscS, Series.map_apply, HSeries, Series.squarefree_mark]

omit [Finite ι] [Fintype σ] in
theorem diff_mark (I ℓ θ) :
    freeze (diff G ℓ (MI.mark I)) θ = diff ((raw o a θ).G I) ℓ := by
  cases ℓ with
  | zero =>
    rw [diff, GSeries, Series.squarefree_mark]; rfl
  | succ n =>
    rw [diff, Series.sub_apply, GSeries, GSeries,
      Series.squarefree_mark, Series.squarefree_mark]; rfl

def load_impulse (I : Finset σ) (ℓ : ℕ) : OP ι :=
  brS (oscS H) (diff G ℓ) (MI.mark I)

theorem flux_impulse (I ℓ z) :
    flux H G ℓ (MI.mark I) z =
    ((ℓ : KC) + 1)⁻¹ * Clock.mean (load_impulse o a I ℓ) z := rfl

variable {o a Ω d}
namespace Turns
variable (h : Turns o a Ω d S) {I U : Finset σ}
include h

theorem mean_empty (hz : z ∈ S) (θ) :
    meanS H (MI.mark ∅) z = (o ∅).H a (θ, z) := by
  rw [mean_mark]
  exact (integralZ_congr' (g := fun _ => (o ∅).H a (θ, z))
    (fun _ _ => (h.calm _ hz).trans (h.calm θ hz).symm)).trans (unitZ_const ..)

theorem osc_empty (hz : z ∈ S) (θ) :
    oscS H (MI.mark ∅) (θ, z) = 0 := by
  have e := h.mean_empty hz θ
  rw [mean_mark] at e
  rw [osc_mark]
  exact sub_eq_zero.mpr e.symm

theorem osc_eq (i : Proper I) (hz : z ∈ S) (θ) :
    oscS H (MI.mark I) (θ, z) = (o I).H a (θ, z) := by
  rw [osc_mark]
  exact sub_eq_self.mpr (h.silent i hz)

theorem diff_empty (ℓ θ) (hz : z ∈ S) :
    freeze (diff G ℓ (MI.mark ∅)) θ z = 0 := by
  have g (j) : (raw o a θ).G ∅ j z = 0 :=
    (h.gleam ∅).lateG j (by simp)
      (show (θ, z) ∈ over Ω from h.sub hz)
  rw [diff_mark]
  cases ℓ
  · exact g 0
  · rw [diff, Pi.sub_apply, g, g, sub_self]

theorem flux_zero (n : I ≠ Finset.univ) (ℓ) (hz : z ∈ S) :
    flux H G ℓ (MI.mark I) z = 0 := by
  rw [← (h.gleam I).flux ℓ (h.sub hz)]
  rcases I.eq_empty_or_nonempty with rfl | ne
  · exact (h.gleam ∅).lateV ℓ (by simp) (h.sub hz)
  exact h.vanishes ⟨ne, n⟩ ℓ hz

theorem osc_impulse (n : I ≠ Finset.univ) (ℓ) (hz : z ∈ S) (θ) :
    Clock.osc (load_impulse o a I ℓ) (θ, z) = load_impulse o a I ℓ (θ, z) := by
  have ne : (ℓ : KC) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have e := h.flux_zero n ℓ hz
  rw [flux_impulse] at e
  exact sub_eq_self.mpr ((mul_eq_zero.mp e).resolve_left (inv_ne_zero ne))

variable [DecidableEq σ]

/-- The impulse (oscillatory brS term before taking its osc)
is the bracket source for raw transport. Proper splits only: empty
osc H vanishes, empty G vanishes; proper H purely oscillatory here. -/
theorem impulse [ArcTheory] (I ℓ) (hz : z ∈ S) (θ) :
    load_impulse o a I ℓ (θ, z) = (raw o a θ).mix I z ℓ := by
  have near := h.wide.near hz
  unfold load_impulse brS
  simp only [MI.split_mark_sum, Finset.sum_apply]
  rw [← Finset.sum_subset (s₁ := Child I)
    (fun _ u => Finset.mem_powerset.mpr (mem_child.mp u).2.1)]
  · refine Finset.sum_congr rfl fun U hu => ?_
    simp only [Avg.br]
    rw [diff_mark,
      ← br_diff (g := (raw o a θ).G (I \ U)) (fun j => (h.smoothG (I \ U) j).atZ hz θ)]
    exact br_eq (mem_of_superset near (fun _ hw => h.osc_eq (proper_child hu) hw θ))
      (EventuallyEq.refl ..)
  · intro U u bad
    by_cases e : U = ∅
    · subst U
      exact zero_left (mem_of_superset near (fun _ hw => h.osc_empty hw θ))
    have eq : U = I := by
      by_contra n
      exact bad (Finset.mem_erase.mpr ⟨n, Finset.mem_erase.mpr ⟨e, u⟩⟩)
    rw [eq, Finset.sdiff_self]
    exact zero_right (mem_of_superset near (fun _ hw => h.diff_empty ℓ θ hw))

/-- Bracket with a family with only DC (through I). -/
theorem dc (A : SmoothBranching.ADS.Ext.Series σ OH)
    (hf : ∀ U ⊆ I, U ≠ ∅ → Set.EqOn (A (MI.mark U)) 0 S)
    (ℓ) (hz : z ∈ S) (θ) :
    brS (A.map inert) (G ℓ) (MI.mark I) (θ, z) =
      brC (A (MI.mark ∅)) ((raw o a θ).G I ℓ) z := by
  unfold brS
  simp only [MI.split_mark_sum, Finset.sum_apply, Series.map_apply]
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
  · rw [Finset.sdiff_empty, GSeries, Series.squarefree_mark]
    rfl
  intro U u n
  exact zero_left (mem_of_superset (h.wide.near hz) (fun _ hw =>
    hf U (Finset.mem_powerset.mp u) n hw))

omit h [Finite ι] [DecidableEq σ] [Zoom] in
private theorem ne_of_subset (hn : I ≠ Finset.univ) (u : U ⊆ I) :
    U ≠ Finset.univ := by
  rintro rfl
  exact hn (Finset.Subset.antisymm (Finset.subset_univ I) u)

theorem dc_flux (hn : I ≠ Finset.univ) (ℓ j) (hz : z ∈ S) (θ) :
    brS ((flux H G j).map inert) (G ℓ) (MI.mark I) (θ, z) = 0 := by
  have hf (U) (u : U ⊆ I) : Set.EqOn (flux H G j (MI.mark U)) 0 S :=
    fun _ hw => h.flux_zero (ne_of_subset hn u) j hw
  rw [h.dc _ (fun U u _ => hf U u) _ hz]
  exact zero_left (mem_of_superset (h.wide.near hz)
    (fun _ hw => hf ∅ (Finset.empty_subset _) hw))

theorem dc_mean (hn : I ≠ Finset.univ) (ℓ) (hz : z ∈ S) (θ) :
    brS ((meanS H).map inert) (G ℓ) (MI.mark I) (θ, z) =
      brC ((raw o a θ).H ∅) ((raw o a θ).G I ℓ) z := by
  rw [h.dc _ _ _ hz]
  · exact br_eq (mem_of_superset (h.wide.near hz) (fun _ hw => h.mean_empty hw θ))
      (EventuallyEq.refl ..)
  intro U u n
  rw [mean_mark]
  exact h.silent ⟨Finset.nonempty_iff_ne_empty.mpr n, ne_of_subset hn u⟩

/-- Reduced fault is precisely the transport equation. -/
theorem carries [ArcTheory] (hz : z ∈ S) (θ) : (raw o a θ).Carries z := by
  intro I i ℓ
  have src :
      ((if ℓ = 0 then oscS H else 0) (MI.mark I)) (θ, z)
        = Transport.unit ℓ * (raw o a θ).H I z := by
    rw [Transport.unit]
    split
    · rw [one_mul]; exact h.osc_eq i hz θ
    · rw [zero_mul]; rfl
  have osc :
      oscS (brS (oscS H) (diff G ℓ)) (MI.mark I) (θ, z)
        = (raw o a θ).mix I z ℓ :=
    (h.osc_impulse i.2 ℓ hz θ).trans (h.impulse _ _ hz θ)
  have fault := (h.gleam I).fault ℓ (show (θ, z) ∈ over Ω from h.sub hz)
  simp only [Device.fault, Series.add_apply, Series.sum_apply, Series.map_apply,
    Pi.add_apply, Pi.mul_apply, Finset.sum_apply] at fault
  rw [h.dc_mean i.2 _ hz, Finset.sum_eq_zero (fun _ _ => h.dc_flux i.2 _ _ hz _),
    add_zero, src, osc, show inert d.χ (θ, z) = 1 from h.cutoff hz, one_mul, ← add_assoc] at fault
  exact fault

omit h [DecidableEq σ] in
private theorem gain_empty :
    gain H G (MI.mark ∅) = 0 := by
  unfold gain
  simp only [MI.size_mark, Finset.card_empty, Finset.range_zero, Finset.sum_empty]

omit [DecidableEq σ] in
theorem trace_zero (n : I ≠ Finset.univ) (hz : z ∈ S) :
    ((gain H G).map (Avg.trace d.M)) (MI.mark I) z = 0 := by
  rw [Series.map_apply]
  refine trace_eq_zero (mem_of_superset (h.wide.near hz) (fun _ hw => ?_)) _
  simp only [Set.mem_ofPred_eq, gain]
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ _ => h.flux_zero n _ hw

/-- On-shell trace correction vanishes: proper trace terms vanish
since gain does on proper coefficients; full trace multiplied by zero. -/
theorem result_free (hz : z ∈ S) (hq : (o ∅).H a (0, z) = 0) :
    (o Finset.univ).J a z =
      meanS H (MI.mark Finset.univ) z + gain H G (MI.mark Finset.univ) z := by
  rw [(h.gleam _).result (h.sub hz), Device.result, sub_mul, one_mul,
    Series.sub_apply, Series.mul_mark, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_zero]
  · rw [sub_zero]; rfl
  intro U _
  rw [Pi.mul_apply]
  by_cases e : U = Finset.univ
  · rw [e, Finset.sdiff_self, Series.add_apply, gain_empty, add_zero,
      h.mean_empty hz 0, hq, mul_zero]
  rw [h.trace_zero e hz, zero_mul]

theorem flux_integral [ArcTheory] (I ℓ) (hz : z ∈ S) :
    flux H G ℓ (MI.mark I) z =
      ∫ᶻ θ, ((ℓ : KC) + 1)⁻¹ * (raw o a θ).mix I z ℓ ∂unitZ := by
  rw [flux_impulse]
  simp_rw [Clock.mean, h.impulse I ℓ hz]
  exact map_integralZ unitZ (fun θ => (raw o a θ).mix I z ℓ) (C := KC)
    (LinearMap.mulLeft K (((ℓ : KC) + 1)⁻¹))

/-- On shell, the result is the raw load averaged over clocks. -/
theorem result [ArcTheory] (hz : z ∈ S) (hq : (o ∅).H a (0, z) = 0) :
    (o Finset.univ).J a z =
      ∫ᶻ θ, (raw o a θ).load z ∂unitZ := by
  rw [h.result_free hz hq, mean_mark]
  simp only [gain, Finset.sum_apply, MI.size_mark, Finset.card_univ,
    Transport.Series.load, Transport.integrate, integralZ_add, integralZ_sum,
    h.flux_integral _ _ hz]
  rfl

theorem lifts_mix [ArcTheory] (I ℓ) (hz : z ∈ S) :
    Lifts (fun θ => (raw o a θ).mix I z ℓ) := by
  unfold Transport.Series.mix
  refine LiftsOn.sum fun U _ => ?_
  have br (j) : Lifts (fun θ => brC ((raw o a θ).H U) ((raw o a θ).G (I \ U) j) z) :=
    (h.smoothH U).lifts_br (h.smoothG _ _) hz
  cases ℓ
  · exact br 0
  · exact (br _).sub (br _)

theorem lifts_load [ArcTheory] (hz : z ∈ S) :
    Lifts (fun θ => (raw o a θ).load z) := by
  unfold Transport.Series.load Transport.integrate
  exact .add ((h.smoothH _).lifts hz) (.sum fun _ _ => .mul (.const _) (h.lifts_mix _ _ hz))

end Turns

end Mill

/-! ## Chiffon: Reading proper waves through the optical grammar -/

namespace Chiffon

open Transport
open Kiln.Ore Place
open scoped ArrayFast

variable [Zoom]

/-! ### Arc tests on hulls and shades -/
section

variable {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup R] [Module ℝ R] [Reps X R] [RepsCart X R]

/-- Shade specialization with no external parameter. -/
abbrev Mist (U : Set X) (P : (Unit → X → KC) → Prop) (f : X → KC) : Prop :=
  Lucid.Shade (fun _ => U) (Hull P) (fun _ => f)

open Filter

private theorem arc_of_price [ArcTheory] {f : K → KC}
    (h : ∀ p, ∃ g, Arc g ∧ ∀ t ∈ delta, Price p (g t - f t)) :
    Arc f := by
  choose g a e using h
  refine arc_of_convs (fun n => a n) (fun t ht p => ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p)] with n hn
  exact (e _ _ ht).mono hn

variable [HullTheory]
variable {U : Set X} {P : (Unit → X → KC) → Prop} {f : X → KC}

theorem lifts_mist (h : Mist U P f) : LiftsOn f U := by
  refine LiftsOn.limit fun p => ?_
  obtain ⟨g, hg, e⟩ := h.approx p
  exact ⟨_, (hg.good ()).mono (Set.subset_univ U), fun _ hx => (e () _ hx).sub_symm⟩

theorem eq_mist (h : Mist U P f) {x y} (hx : x ∈ U) (hy : y ∈ U)
    (e : ∀ g, P g → g () x = g () y) :
    f x = f y := by
  have high (p) : Price p (f x - f y) := by
    obtain ⟨g, hg, r⟩ := h.approx p
    have same := (hg.elim (Hull.stable_eqAt () x () y) (fun _ a b => ⟨b, e _ a⟩)).2
    have u : Price p (f x - g () x) := r () _ hx
    rw [same] at u
    have v : Price p (f y - g () y) := r () _ hy
    simpa using u.sub v
  by_contra n
  obtain ⟨p, lo⟩ := exists_low (sub_ne_zero.mpr n)
  exact lo ((high _).high (lt_add_one p))

variable [ArcTheory]

theorem arc_mist (h : Mist U P f) {x} (hx : Arc x) (hm : Set.MapsTo x delta U)
    (e : ∀ g, P g → Arc (fun t => g () (x t))) :
    Arc (fun t => f (x t)) := by
  refine arc_of_price fun p => ?_
  obtain ⟨g, hg, r⟩ := h.approx p
  have a := (hg.elim (Hull.stable_arc () hx) (fun _ d b => ⟨b, e _ d⟩)).2
  exact ⟨_, a, fun _ ht => (r () _ (hm ht)).sub_symm⟩

/-- Similarly stable, with no regularity required for the path, and
with arbitrary twist of the values themselves. -/
theorem stable_twirl [IntegrationTheory] (x : K → X) (c : K → KC) :
    Hull.Stable (fun f : Unit → X → KC =>
      Hull.Good f ∧ Arc (fun t => c t * f () (x t))) where
  good h := h.1
  zero := ⟨Hull.stable_good.zero, by simpa using (Arc.const (0 : KC))⟩
  add h k := ⟨Hull.stable_good.add h.1 k.1, (h.2.add k.2).congr fun _ _ => (mul_add ..).symm⟩
  smul v h := ⟨Hull.stable_good.smul v h.1,
    ((Arc.const v).mul h.2).congr fun _ _ => mul_left_comm ..⟩
  limNet := by
    intro I l _ F f e u
    refine ⟨Hull.stable_good.limNet e (fun i => (u i).1), ?_⟩
    choose i pi using fun n : ℕ => (e () n (-n)).exists
    refine arc_of_convs (fun n => (u (i n)).2) (fun t _ p => ?_)
    obtain ⟨q, hq⟩ := exists_price (x t)
    obtain ⟨r, hr⟩ := exists_price (c t)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max (-q) (p - r)))] with n hn
    rw [← mul_sub]
    exact (hr.mul (pi n _ (hq.mono (neg_le.mp (max_le_iff.mp hn).1)))).mono
      (sub_le_iff_le_add'.mp (max_le_iff.mp hn).2)
  integral := by
    intro I J _ μ _ F joint h
    refine ⟨Hull.stable_good.integral joint (fun _ hi => (h _ hi).1), ?_⟩
    have lift (t) : LiftsOn (fun i => c t * F i () (x t)) μ.set :=
      .mul (.const _) ((joint ()).comp (.pair .id (.const _)) fun _ hi => ⟨hi, trivial⟩)
    refine (arc_integralZ_finite (fun _ hi => (h _ hi).2) (fun t _ => lift t)).congr
      (fun t _ => ?_)
    exact (map_integralZ (C := KC) μ (fun i => F i () (x t)) (LinearMap.mulLeft K (c t))).symm

end

/-! ### Isolating a label in a slot -/

variable [Request] [Design] [Forecast] [E.Size] [Socket] {m : Menu}

section
variable {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Module KC B] [IsScalarTower K KC B] [AddCommGroup R] [Module ℝ R] [Reps B R] [RepsCart B R]

/-- Seat on a fixed pulse, with only the spool variable. -/
def seatOf (f : Spool m → B) (θ : K) :=
  fourierCoeffZ (fun l : Label m => f (pack (l, θ)))

variable [FourierTheory]

theorem isolate {f : Spool m → B} (hf : Lifts f) (hp : PeriodicZ f)
    {l : Label m} (hl : CartInt l) (θ : K)
    (mono : ∀ l', CartInt l' → seatOf f θ l' ≠ 0 → l' = l) (r : Label m) :
    f (pack (r, θ)) = waveZ l r • seatOf f θ l := by
  refine congrFun (fourierCoeffZ_inj (f := fun r => f (pack (r, θ)))
    (g := fun r => waveZ l r • seatOf f θ l) ?_ ?_ ?_ ?_ ?_) r
  · exact (LiftsOn.id.pair (.const θ)).post (lifts_pack.post hf)
  · intro x y hy
    dsimp only
    rw [show (x + y, θ) = (x, θ) + (y, 0) from Prod.ext rfl (add_zero θ).symm, LinearEquiv.map_add]
    exact hp _ _ (pack_reindex.cartInt_iff.mpr (cartInt_prod.mpr ⟨hy, .zero⟩))
  · have h : Lifts (waveZ l) :=
      LiftsOn.wave ((LiftsOn.const l).pairZ .id)
    exact h.linear (((LinearMap.id : KC →ₗ[KC] KC).smulRight (seatOf f θ l)).restrictScalars K)
  · intro x y hy
    dsimp only
    rw [periodicZ_waveZ hl _ _ hy]
  · intro k hk
    rw [fourierCoeffZ_waveZ_smul _ hl hk]
    split
    · rename_i e; rw [e]; rfl
    rename_i ne
    exact not_ne_iff.mp fun n => ne (mono k hk n)

theorem mean_seat [IntegrationTheory] {f : Spool m → B} (hf : Lifts f) :
    (∫ᶻ w, f w ∂unitZ) = ∫ᶻ θ, seatOf f θ 0 ∂unitZ := by
  rw [← unitZ_reindex pack_reindex (hf.restrict _)]
  have h := fourierCoeffZ_prod' ((lifts_pack.post hf).restrict _) 0
  simpa only [seatOf, fourierCoeffZ_apply, Prod.fst_zero, Prod.snd_zero, neg_zero,
    waveZ_zero_left, one_smul] using h

end

/-! ### A grammar on a phase tube -/

/-!
Regularity of the H and G terms will come from a closure grammar
('Tint' in the engine). We need:

* Some local holomorphy on tiny discs, lifts through clocks,
  vanishing of means if confined to a single nonzero seat label.
* On testing with the right carrier e for stripping, large-disc
  holomorphy. To see this, test that one seat coefficient
  (a normal projection) on Ether × canvas atoms; extend the
  twisted arc property stably to the hull, then to shade.
  Fourier isolation then gives it for the full reading
  (`Test.stripped`).
-/

abbrev RayProfile (m : Menu) := Air → OP (Fin (G.dim m))
abbrev Frame (m : Menu) := View (Fin (G.dim m))

structure Run (m : Menu) where
  canvas : Canvas m
  ether : Ether
  Ω : Avg.Port
  a : Air
  S : Set Z
  wide : WideZ S
  sub : S ⊆ Ω
  clear : ∀ ⦃c⦄, ether c → Hol (c a) S

namespace Run
variable (r : Run m)

abbrev domain : Set (Frame m) := {x | x.2.2 ∈ r.Ω}
abbrev base : (Unit → Frame m → KC) → Prop :=
  Space.unit (color View.site View.angle r.ether r.canvas.Holds)

/-- Membership in the grammar. -/
abbrev Clear (f : RayProfile m) := Mist r.domain r.base (fun x => f x.1 x.2)

/-- Monochromatic on S. -/
structure Mono (l : Label m) (f : RayProfile m) : Prop where
  clear : r.Clear f
  integer : CartInt l
  unique {z} : z ∈ r.S → ∀ θ k, CartInt k →
    Vega.beam f z.2 (r.a, θ, z.1) k ≠ 0 → k = l

theorem of_tint {f : RayProfile m} {P : Space (Site (Fin (G.dim m)))}
    (smaller : ∀ g, P g → r.canvas.Holds g)
    (h : Tint r.Ω r.ether P (fun x => f x.1 x.2)) :
    r.Clear f :=
  h.mono fun _ h' => h'.mono fun _ ⟨c, g, b, p, e⟩ => ⟨c, g, b, smaller _ p, e⟩

variable {r} [HullTheory] {f : RayProfile m} {l : Label m} {z : Z}

theorem Clear.lifts (hf : r.Clear f) (hz : z ∈ r.S) :
    Lifts (fun w => f r.a (w, z)) :=
  (lifts_mist hf).comp (.pair (.const _) (.pair .id (.const _))) (fun _ _ => r.sub hz)

theorem Clear.loop (hf : r.Clear f) (hz : z ∈ r.S) :
    PeriodicZ (fun w => f r.a (w, z)) := by
  intro w u hu
  refine eq_mist hf (x := (r.a, w + u, z)) (y := (r.a, w, z)) (r.sub hz) (r.sub hz) ?_
  rintro _ ⟨c, g, -, hg, e⟩
  rw [e]
  exact congrArg (c r.a z * ·) (hg.regular.loop _ _ _ _ hu)

theorem Clear.smooth [ArcTheory] (hf : r.Clear f) : Mill.Smooth r.S (f r.a) where
  lift := (lifts_mist hf).comp (.pair (.const _) .id) (fun _ hx => r.sub hx.2)
  bound := by
    obtain ⟨q, b⟩ := hf.bound
    exact ⟨q, fun x hx => b () (r.a, x) (r.sub hx)⟩
  localHol {z} hz := by
    obtain ⟨q, b⟩ := r.wide
    have sub := (disc_anti (le_max_left q r.canvas.w)).trans (b _ hz)
    refine ⟨_, sub, fun w path arc hm => ?_⟩
    refine arc_mist hf (x := fun t => (r.a, w, path t))
      (.pair (.const _) (.pair (.const _) arc)) (fun _ ht => r.sub (sub (hm ht))) ?_
    rintro _ ⟨c, g, hc, hg, e⟩
    rw [e]
    have cpath := r.clear hc arc (fun _ ht => sub (hm ht))
    have gpath : Arc (fun t => g (r.a, w, (path t).1)) := by
      refine hg.regular.width.hol (r.a, w, z.1)
        (.pair (.const _) (.pair (.const _) arc.fst)) (fun t ht => ?_)
      rw [disc_prod, disc_prod]
      have h := disc_anti (le_max_right ..) (hm ht)
      rw [disc_prod] at h
      exact ⟨mem_disc_self, mem_disc_self, h.1⟩
    exact cpath.mul gpath

theorem Mono.formula [FourierTheory] (hf : r.Mono l f) (hz : z ∈ r.S) (θ j) :
    f r.a (pack (j, θ), z) =
      waveZ l j * Vega.beam f z.2 (r.a, θ, z.1) l :=
  isolate (hf.clear.lifts hz) (hf.clear.loop hz) hf.integer θ (hf.unique hz θ) j

theorem Mono.silent [FourierTheory] [IntegrationTheory]
    (hf : r.Mono l f) (hn : l ≠ 0) (hz : z ∈ r.S) :
    Clock.mean (f r.a) z = 0 := by
  refine (mean_seat (hf.clear.lifts hz)).trans ?_
  refine (integralZ_congr' (g := fun _ => 0) (fun θ _ => ?_)).trans (integralZ_zero _)
  exact not_ne_iff.mp fun n => hn (hf.unique hz θ 0 .zero n).symm

end Run

namespace Run

/-- Seat projection along z is a normal test before taking shade closure. -/
def sample (a : Air) (θ : K) (l : Label m) (f : Frame m → KC) (z : Z) :=
  fourierCoeffZ (fun i => f (a, pack (i, θ), z)) l

variable (r : Run m) (θ : K) (l : Label m)
variable [HullTheory]

theorem normal_sample [IntegrationTheory] :
    Hull.IsNormal (fun f b => sample r.a θ l (f (b : Unit))) := by
  have eq (f : Frame m → KC) : sample r.a θ l f = _ :=
    funext fun _ => fourierCoeffZ_apply _ _
  simp only [eq]
  exact Hull.normal_kernel
    (k := fun _ _ => waveZ (-l))
    (u := fun _ (z : Z) i => (r.a, pack (i, θ), z))
    unitZ id
    (fun _ => LiftsOn.wave ((LiftsOn.const (-l)).pairZ LiftsOn.id.snd))
    (fun _ => (LiftsOn.const _).pair ((((LiftsOn.id.snd).pair (.const _)).post lifts_pack).pair
      LiftsOn.id.fst))

variable {r θ l}

/-- It suffices to see through every movie on this particular label
at this particular pulse. -/
structure Test (r : Run m) (θ : K) (l : Label m) (e : Row) : Prop where
  weight {z} : z ∈ r.S → Price 0 (e z)
  seat {g} : r.canvas.Holds g → Hol (fun z => e z * seat g (r.a, θ, z.1) l) r.S

variable {e : Row}

omit [HullTheory] in
theorem Test.atom (h : Test r θ l e) {f} (hf : r.base f) :
    Hol (fun z => e z * sample r.a θ l (f ()) z) r.S := by
  obtain ⟨c, g, hc, hg, eq⟩ := hf
  refine ((r.clear hc).mul (h.seat hg)).congr fun z _ => ?_
  simp only
  rw [eq, mul_left_comm]
  congr 1
  let G (i : Label m) := g (r.a, pack (i, θ), z.1)
  change c r.a z * fourierCoeffZ G l = fourierCoeffZ (fun i => c r.a z * G i) l
  exact (fourierCoeffZ_smul _ _ _).symm

variable [ArcTheory] [IntegrationTheory]

theorem Test.hull (h : Test r θ l e) {f} (hf : Hull r.base f) :
    Hol (fun z => e z * sample r.a θ l (f ()) z) r.S := by
  intro x hx hm
  exact (hf.elim (Hull.stable_good.comap (stable_twirl x (fun t => e (x t)))
      (normal_sample r θ l))
    (fun _ atom good => ⟨good, (normal_sample r θ l).good good, h.atom atom hx hm⟩)).2.2

variable [FourierTheory]

theorem Test.sample_hol (h : Test r θ l e) {f} (hf : Mist r.domain r.base f) :
    Hol (fun z => e z * sample r.a θ l f z) r.S := by
  intro x hx hm
  refine arc_of_price fun p => ?_
  obtain ⟨g, hg, b⟩ := hf.approx p
  refine ⟨_, h.hull hg hx hm, fun t ht => ?_⟩
  rw [← mul_sub]
  suffices paid : Price p (sample r.a θ l (g ()) (x t) - sample r.a θ l f (x t)) by
    simpa only [zero_add] using (h.weight (hm ht)).mul paid
  unfold sample
  rw [← fourierCoeffZ_sub]
  let u (i : Label m) := (r.a, pack (i, θ), x t)
  have lu : Lifts u :=
    .pair (.const _) (.pair ((LiftsOn.id.pair (.const θ)).post lifts_pack) (.const _))
  have good (i) : u i ∈ r.domain := r.sub (hm ht)
  have lift := (lu.post (hg.good ())).sub ((lifts_mist hf).comp lu (fun _ _ => good _))
  exact price_fourierCoeffZ (lift.restrict _) (fun _ _ => (b () _ (good _)).sub_symm) l

theorem Test.stripped (h : Test r θ l e) {f} (hf : r.Mono l f) (j) :
    Hol (fun z => e z * f r.a (pack (j, θ), z)) r.S :=
  ((Hol.const (waveZ l j)).mul (h.sample_hol hf.clear)).congr fun z hz => by
    dsimp only
    rw [hf.formula hz, mul_left_comm]
    rfl

end Run
end Chiffon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
