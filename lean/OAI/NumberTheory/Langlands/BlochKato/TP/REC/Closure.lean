module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.View
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Notch
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Caliper
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sharp
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.PaletteOK

/-!
# Reconstruction and observed width law
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX RR Function Filter Crown
open Gaze (duo)
open scoped ENNReal NNReal _root_.Topology

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

local instance flow : Flowing (Pole K) where
  money := Pole.width_nonneg
  split {p} hp r hr h := by
    rcases hr.eq_or_lt with rfl|hr
    · exact ⟨0,le_rfl,hp,map_zero _⟩
    change _ ≤ Pole.width p at h
    have wp := hr.trans_le h
    exact ⟨(r / Pole.width p) • p, smul_nonneg (by positivity) hp,
      smul_le_of_le_one_left hp ((div_le_one wp).mpr h),
      by change Pole.width _ = _; rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ wp.ne']⟩
  fresh hp _ hr := by
    obtain ⟨t,h⟩ := fresh_bar hp
    have r := h t le_rfl _ hr
    exact ⟨_,(inf_comm ..).trans r.2.1,r.2.2⟩

end

lemma Meter.lim {P : Type} [AddCommGroup P] [Fuel P] [Lattice P]
    {b : ℝ} {f : P → ℝ≥0∞} (c : P → ℝ≥0 → ℝ≥0∞)
    (h : ∀ x, Tendsto (c x) atTop (𝓝 (f x)))
    (ev : ∀ᶠ d in atTop, Meter b (fun x => c x d)) : Meter b f where
  split s := tendsto_nhds_unique_of_eventuallyEq (h _) ((h _).add (h _))
    (ev.mono fun _ w => w.split s)
  cancel s t := tendsto_nhds_unique_of_eventuallyEq (h _) (h _)
    (ev.mono fun _ w => w.cancel s t)

lemma pull_mass {E : Point}
    {X : Type} [AddCommGroup X] [Module E.R X]
    {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (g : Gaze E X) (f : Y ≃ₗ[E.R] X) : (g.pull f.toLinearMap).mass = g.mass := by
  exact Gaze.mass_pull f.surjective

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {E : Point} {J : Type}
  {F : Fabric E.R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] {η : ℝ} {A : Set ℕ} {M : Roll F J} {spin : F.Spin}

public lemma duo_self {X : Type} [AddCommGroup X] [Module E.R X] (g : Gaze E X) :
    duo g g = g := by
  cases g
  simp [duo]

abbrev pairGaze (x y : ℕ) : Gaze E (Volume S η A M spin d) :=
  duo (gaze x) (gaze y)

lemma pairGaze_ker (x y : ℕ) (δ) :
    (pairGaze x y : Gaze E (Volume S η A M spin d)).ker δ =
      ((view x δ).prod (view y δ)).ker := by
  rw [LinearMap.ker_prod]
  rfl

def amount (E : Point) {F : Fabric E.R (HD I K)}
    (S : Finset (Place ℚ)) (M : Roll F J) (spin : F.Spin) (x y : ℕ)
    (η : ℝ) (A : Set ℕ) (d : Shift (HD I K)) : ℝ≥0∞ :=
  (pairGaze x y : Gaze E (Volume S η A M spin d)).mass

lemma amount_congr {η'} (eq : volume S η A M spin d = volume S η' A M spin d) (x y) :
    amount E S M spin x y η A d = amount E S M spin x y η' A d := by
  exact pull_mass (pairGaze x y) (LinearEquiv.ofEq _ _ eq)

lemma Recovers.amount (r : Recovers S η M spin d)
    (ha : A.Nontrivial) {x y} (hx : x ∈ A) (hy : y ∈ A) :
    amount E S M spin x y η A d = amount E S M spin x y η Set.univ d := by
  rw [REC.amount, pairGaze, ← r.observe_here ha hx, ← r.observe_here ha hy]
  exact pull_mass (pairGaze x y) (r.extend ha)

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {E : Point} {J : Type}
  {F : Fabric E.R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] [DecidableEq J] {p : Panel K} {M : Roll F J} {spin : F.Spin}

namespace Rig

variable (r : Rig p S M spin)
  {v : Poles K} (w : Warm p.b v) {z : ℕ}

include r w

variable [PaletteAPI K] [Fabric.ForestTheorem]
  {η : ℝ} (hη : 0 < η) {A : Set ℕ}

include hη

local notation "V " axes:arg val:arg => Volume S η axes M spin (offset I val)
local notation "allAxes" => (Set.univ : Set ℕ)

private theorem raw_active (spare : z ∉ A) :
    Meter (p.b z) (fun a => E.length (V A (v.update z a))) :=
  meter_length _ _ _ (fun ac => r.enlarge (update_mono v z ac) hη)
    (fun q => r.split hη (r.notch w q) spare)

private theorem measure_active (spare : z ∉ A) {x y} (xz : x ≠ z) (yz : y ≠ z) :
    Meter (p.b z) (fun a => amount E S M spin x y η A (offset I (v.update z a))) := by
  refine Meter.lim (fun a => (pairGaze x y : Gaze E (V A (v.update z a))).cost)
    (fun _ => Gaze.tendsto _) ?_
  filter_upwards [eventually_ge_atTop (width p.b v x).toNNReal,
    eventually_ge_atTop (width p.b v y).toNNReal] with δ hδ kδ
  simp_rw [Gaze.cost_eq_length_range _ (pairGaze_ker _ _ δ)]
  refine meter_length _ _ _ (fun ac => rangeArrow
    (i := (taller x δ (update_mono v z ac)).prodMap (taller y δ (update_mono v z ac)))
    (f := r.enlarge (update_mono v z ac) hη)
    (fun u => Prod.ext (r.view_enlarge _ hη u x δ) (r.view_enlarge _ hη u y δ))) (fun q => ?_)
  refine split_ranges _ _ (r.split hη (r.notch w q) spare).2 (fun a b h => ?_)
  have l := r.tall (r.notch w q) xz (δ := δ) (by
    rw [other _ _ _ xz]
    exact Real.toNNReal_le_iff_le_coe.mp hδ)
    (view x δ a) (view x δ b) (congrArg Prod.fst h)
  have t := r.tall (r.notch w q) yz (δ := δ) (by
    rw [other _ _ _ yz]
    exact Real.toNNReal_le_iff_le_coe.mp kδ)
    (view y δ a) (view y δ b) (congrArg Prod.snd h)
  exact ⟨Prod.ext l.1 t.1, Prod.ext l.2 t.2⟩

attribute [local instance] flow

lemma raw_meter (z) :
    Meter (p.b z) (fun a => E.length (V allAxes (v.update z a))) := by
  have ht : ({z}ᶜ : Set ℕ).Nontrivial := ⟨z+1,by simp,z+2,by simp,by simp⟩
  exact (r.raw_active w hη (A:={z}ᶜ) (by simp)).congr
    (fun _ _ => E.length_equiv ((r.recovers hη).extend ht))

lemma measure_meter {x y} (xz : x ≠ z) (yz : y ≠ z) :
    Meter (p.b z) (fun a => amount E S M spin x y η allAxes (offset I (v.update z a))) := by
  have ht : ({z}ᶜ : Set ℕ).Nontrivial := ⟨z+1,by simp,z+2,by simp,by simp⟩
  exact (r.measure_active w hη (A:={z}ᶜ) (by simp) xz yz).congr
    (fun _ _ => (r.recovers hη).amount ht xz yz)

lemma raw_width :
    E.length (V allAxes v) = ratio p.b v * E.length (V allAxes 0) :=
  Meter.baseline _ r.positive (fun v => E.length (V allAxes v)) Set.univ
    (fun i _ _ w => r.raw_meter w hη i) _ w (fun _ _ => trivial)

lemma measure_width {x y} (hx : v x = 0) (hy : v y = 0) :
    amount E S M spin x y η allAxes (offset I v) =
      ratio p.b v * amount E S M spin x y η allAxes (offset I 0) :=
  Meter.baseline _ r.positive (fun v => amount E S M spin x y η allAxes (offset I v))
    {z | x ≠ z ∧ y ≠ z} (fun _ ne _ w => r.measure_meter w hη ne.1 ne.2) _ w
    (fun _ hi => ⟨fun eq => Finsupp.mem_support_iff.mp hi (eq ▸ hx),
      fun eq => Finsupp.mem_support_iff.mp hi (eq ▸ hy)⟩)

omit w hη

private lemma base : Recovers S 0.06 M spin 0 := by
  simpa using r.recovers (c:=0) (show 0 < 0.06 by norm_num)

include w hη in
public lemma duo_width {A B : Set ℕ} (ha : A.Nontrivial) (hb : B.Nontrivial)
    (recov : Recovers S η M spin (offset I v))
    {x y} (hx : x ∈ B) (hy : y ∈ B) (hx' : v x = 0) (hy' : v y = 0) :
    (duo (recov.observe ha x) (recov.observe ha y)).mass =
      (duo (gaze x : Gaze E (Volume S 0.06 B M spin 0)) (gaze y)).mass * ratio p.b v := by
  refine (pull_mass (pairGaze x y) (recov.extend ha)).trans
    ((r.measure_width w hη hx' hy').trans ?_)
  rw [offset_zero, amount_congr (r.eta hη), ← r.base.amount hb hx hy, mul_comm]
  rfl

public lemma book : Book E p.b S M spin where
  positive := r.positive
  eta _ _ {_} h := r.eta h
  recovers _ := r.recovers
  raw {v} w {η} hη {_ _} ha hb := by
    rw [E.length_equiv ((r.recovers hη).extend ha), r.raw_width w hη,
      E.length_equiv (r.base.extend hb), offset_zero, mul_comm]
    unfold Volume
    rw [r.eta hη]
  observe {v} w {η} hη {_ B} ha hb {x} hx hx' := by
    simpa only [duo_self] using r.duo_width w hη ha hb (r.recovers hη) hx hx hx' hx'

end Rig

variable (K) in
/-- Reconstruction API on any panel with the stated inputs. -/
public theorem api [PaletteAPI K] [Fabric.ForestTheorem] : API K :=
  ⟨fun r => r.book⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
