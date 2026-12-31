module

public import OAI.Analysis.AsymptoticField.Hyperfinite.TraversalWords
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Visit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.EvalDefinition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory

/-!
# Playing excursion schedules in a family of scenes

A `Screen` represents all the (also synthetic: masked and turned) scenery
at one instance of tail evaluation. A `Reader` fixes the mask and the
phase shifts from what is written on the schedule.

The basic assumptions, independent of rates, are in `Screen.OK`.
We show a screen induces readers also in nearly internal families;
in particular this applies to the actual readers with arbitrary
longitudinal shifts. We include helpers on ripple offsets.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Asymptotic.Wind.Single

variable [Scale]
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {S : Set I}

lemma ripple_zero (s : Single) (l r) : s.ripple l r 0 = 0 := by
  funext t
  simp [ripple]

lemma niOn_ripple (s : Single) {l r : I → Hyper ℕ}
    (hl : NearlyInternalOn l S) (hr : NearlyInternalOn r S)
    (fit : ∀ i ∈ S, s.fits (r i)) {θ : I → 𝓡} (hθ : NearlyInternalOn θ S)
    {t} (ht : NearlyInternalOn t S) :
    NearlyInternalOn (fun i => s.ripple (l i) (r i) (θ i) (t i)) S := by
  have h := (NearlyInternalOn.cut_le hl ht).and (NearlyInternalOn.cut_lt ht hr)
  have hm : NearlyInternalOn (fun i => t i - l i) S := by ni_hyper <;> assumption
  unfold ripple
  refine h.ni_ite .mv ((s.ni_len.comp (hm.mono fun _ h => h.1) ?_).mul
    (hθ.mono fun _ h => h.1)) (NearlyInternalOn.const _)
  intro i hi
  apply (fit i hi.1).mono
  exact le_trans (by transfer j; exact Nat.sub_le ..) hi.2.2.le

lemma ni_ripple (s : Single) (l) {r} (hr : s.fits r) (θ) :
    NearlyInternal (s.ripple l r θ) :=
  niOn_ripple s (NearlyInternalOn.const l) (NearlyInternalOn.const r)
    (fun _ _ => hr) (NearlyInternalOn.const θ) NearlyInternalOn.id

end VorticityPreparation.Asymptotic.Wind.Single

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set

variable [Scale]

/-- Validity of the visits for a given winding depth cap. -/
structure Visit.Valid (cap : Hyper ℕ) (v : Visit) : Prop where
  depth : v.depth < cap
  angle : NearlyInternal v.angle
  time : v.time ∈ collar

/-- A scene at each masked visit. Think of a masked visit as the
instantaneous way to query a whole deep excursion (including phase
offsets, suppression choices, etc.). -/
structure Screen where
  atVisit : Mask → Visit → Scene

namespace Screen

instance : CoeFun Screen (fun _ => Mask → Visit → Scene) := ⟨atVisit⟩

/-- Basic rules. In particular:
* specify the non-hidden angles (and final one), modulo integers,
  to determine the scene;
* suppressing the current level makes this scene passive (`gate`);
* varying phase offsets through discs gives plot regularity. -/
structure OK (e : EvalParams) (cap : Hyper ℕ) (K : Screen) : Prop where
  scene (μ) {v : Visit} : v.Valid cap → (K μ v).OK e

  congr {μ} {v w : Visit} : v.Valid cap → w.Valid cap →
    v.Same μ w → K μ v = K μ w

  gate {μ} {v : Visit} : v.Valid cap → (Asymptotic.Hyper.hides μ) v.depth → (K μ v).gate = 0

  ni {I : Type} {I₀ : ℕ → Type} [Model I I₀] {μ : I → Mask} {v : I → Visit} {S : Set I} :
    NearlyInternalOn μ S → Visit.Family v S → (∀ i ∈ S, (v i).Valid cap) →
    Scene.NIFam e (fun i => K (μ i) (v i)) S

  plot (μ) {v : 𝓡 → Visit} (hv : ∀ z, ‖z‖ < 1 → (v z).Valid cap)
    (hd : ∀ z, ‖z‖ < 1 → (v z).depth = (v 0).depth)
    (ht : ∀ z, ‖z‖ < 1 → (v z).time = (v 0).time)
    (ha : ∀ t, t ≤ (v 0).depth → BDisc (fun z => (v z).angle t - (v 0).angle t) 1) :
    Scene.Plot e (fun z => K μ (v z))

open Classical in
/-- Address and time seen during an event. -/
def visit (s : Excursion.HSpot) (t : 𝓡) : Visit where
  depth := s.depth
  angle j := if j < s.depth then (Asymptotic.Hyper.colAng
    (s.anc.get j)) else (Asymptotic.Hyper.colAng s.angle)
  time := Excursion.Screen.time s t

/-- Read a schedule with fixed mask and offsets. -/
def reader (K : Screen) (cap : Hyper ℕ) (μ : Mask) (δ : Hyper ℕ → 𝓡) :
    Reader Excursion.Spot where
  allowed s := s.depth < cap
  scene s t := K μ ((visit s t).turn δ)

/-- Reader for physical longitude shift `δ`. -/
def actual (K : Screen) (s : Single) (cap : Hyper ℕ) (δ : 𝓡) : Reader Excursion.Spot :=
  K.reader cap Mask.clear (s.ripple 0 cap δ)

end Screen

/-! ## Address bookkeeping -/

/-- Address angle of a spot by depth index. -/
def Spot.bearing (s : Excursion.Spot) (t : ℕ) : Ang :=
  if h : t < s.depth then s.anc[t] else s.angle

omit [Scale] in
lemma Spot.bearing_alter (s : Excursion.Spot) (f : ℕ → Ang → Ang) (t : ℕ) (h : t ≤ s.depth) :
    (Spot.bearing (s.alter f)) t = f t (Spot.bearing s t) := by
  rcases h.lt_or_eq with h | rfl
  · rw [bearing, dite_eq_left (by rwa [Excursion.Spot.depth_alter]), bearing, dite_eq_left h]
    simp
  · rw [bearing, dite_eq_right (by simp), bearing, dite_eq_right (by simp)]
    rfl

def _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Hyper.bearing
    (s : Excursion.HSpot) (t : Hyper ℕ) : Hyper Ang :=
  ⌜(Spot.bearing (↧s)) ↧t⌝

lemma Screen.visit_angle (s : Excursion.HSpot) (u : 𝓡) (t) :
    (visit s u).angle t = (Asymptotic.Hyper.colAng (Asymptotic.Hyper.bearing s t)) := by
  dsimp only [visit]
  split
  · next h =>
    refine congrArg Asymptotic.Hyper.colAng ?_
    transfer i [h]
    simp [Spot.bearing, h]
  · next h =>
    refine congrArg Asymptotic.Hyper.colAng ?_
    transfer i [h]
    rw [Spot.bearing, dite_eq_right h]

/-! ## Regularity of the induced readers -/

variable {cap : Hyper ℕ} {I : Type} {I₀ : ℕ → Type} [Model I I₀] {S : Set I}

namespace Visit

lemma Valid.turn {v : Visit} (h : v.Valid cap) {δ : Hyper ℕ → 𝓡} (hδ : NearlyInternal δ) :
    (v.turn δ).Valid cap :=
  ⟨h.depth, h.angle.add hδ, h.time⟩

lemma Family.turn {v : I → Visit} (h : Family v S) {δ : I → Hyper ℕ → 𝓡}
    (hδ : NearlyInternalOn (Function.uncurry δ) (S ×ˢ univ)) :
    Family (fun i => (v i).turn (δ i)) S :=
  ⟨h.depth, h.angle.add hδ, h.time⟩

lemma Family.angle_at {v : I → Visit} (h : Family v S) {i : I} (hi : i ∈ S) :
    NearlyInternal (v i).angle :=
  h.angle.comp ((NearlyInternalOn.const i).prod NearlyInternalOn.id) (fun _ _ => ⟨hi, trivial⟩)

end Visit
namespace Screen

lemma time_mem (s : Excursion.HSpot) {t} (ht : t ∈ collar) : Excursion.Screen.time s t ∈ collar := by
  unfold Excursion.Screen.time
  split
  · exact ht
  · exact collar_sub ht

lemma ni_time {s : I → Excursion.HSpot} {t} (hs : NearlyInternalOn s S) (ht : NearlyInternalOn t S) :
    NearlyInternalOn (fun i => Excursion.Screen.time (s i) (t i)) S := by
  have : NearlyInternalOn (fun i => (s i).down) S := by ni_hyper; exact hs
  unfold Excursion.Screen.time
  exact (NearlyInternalOn.cut_eq this (NearlyInternalOn.const _)).ni_ite .mv (ht.mono fun _ h => h.1)
    ((NearlyInternalOn.const _).sub (ht.mono fun _ h => h.1))

lemma ni_angle {s : I → Excursion.HSpot} {j} (hs : NearlyInternalOn s S)
    (hj : NearlyInternalOn j S) (t : I → 𝓡) :
    NearlyInternalOn (fun i => (visit (s i) (t i)).angle (j i)) S := by
  simp only [visit_angle]
  exact Asymptotic.Hyper.ni_colAng.after (by ni_hyper <;> assumption)

lemma visit_family {s : I → Excursion.HSpot} {t}
    (hs : NearlyInternalOn s S) (ht : NearlyInternalOn t S) :
    Visit.Family (fun i => visit (s i) (t i)) S where
  depth := by ni_hyper; exact hs
  angle := ni_angle (hs.comp NearlyInternalOn.id.fst (fun _ h => h.1)) NearlyInternalOn.id.snd _
  time := ni_time hs ht

lemma visit_valid {s : Excursion.HSpot} (hs : s.depth < cap) {t} (ht : t ∈ collar) :
    (visit s t).Valid cap :=
  ⟨hs, ni_angle (NearlyInternalOn.const s) NearlyInternalOn.id (fun _ => t), time_mem s ht⟩

variable {e : EvalParams} {K : Screen} {s : Single}

lemma OK.ni_scene (h : K.OK e cap) {μ : I → Mask} (hμ : NearlyInternalOn μ S)
    {δ : I → Hyper ℕ → 𝓡} (hδ : NearlyInternalOn (Function.uncurry δ) (S ×ˢ univ))
    {s : I → Excursion.HSpot} {t} (hs : NearlyInternalOn s S) (ht : NearlyInternalOn t S)
    (hv : ∀ i ∈ S, (s i).depth < cap ∧ t i ∈ collar) :
    Scene.NIFam e (fun i => (K.reader cap (μ i) (δ i)).scene (s i) (t i)) S := by
  have hf := (visit_family hs ht).turn hδ
  refine h.ni hμ hf (fun i hi => ?_)
  obtain ⟨hs', ht'⟩ := hv i hi
  exact ⟨hs', hf.angle_at hi, time_mem _ ht'⟩

/-- Scheduling masks and NI offsets yields a sound reader. -/
lemma OK.reader (h : K.OK e cap) (μ : Mask) {δ : Hyper ℕ → 𝓡} (hδ : NearlyInternal δ) :
    (K.reader cap μ δ).OK e where
  ok hs _ ht := h.scene μ ((visit_valid hs ht).turn hδ)
  ni := h.ni_scene (NearlyInternalOn.const μ) (hδ.after NearlyInternalOn.id.snd)
    NearlyInternalOn.id.fst NearlyInternalOn.id.snd (fun _ h => h)

lemma OK.ni_reader (h : K.OK e cap) {μ : I → Mask} (hμ : NearlyInternalOn μ S)
    {δ : I → Hyper ℕ → 𝓡} (hδ : NearlyInternalOn (Function.uncurry δ) (S ×ˢ univ)) :
    Reader.NIFam e (fun i => K.reader cap (μ i) (δ i)) S :=
  h.ni_scene (hμ.comp NearlyInternalOn.id.fst (fun _ h => h.1))
    (hδ.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd) (fun _ h => ⟨h.1.1, trivial⟩))
    NearlyInternalOn.id.snd.fst NearlyInternalOn.id.snd.snd (fun _ h => h.2)

lemma OK.actual (h : K.OK e cap) (hs : s.fits cap) (δ : 𝓡) :
    (K.actual s cap δ).OK e :=
  h.reader _ (s.ni_ripple 0 hs δ)

lemma OK.ni_actual (h : K.OK e cap) (hs : s.fits cap) :
    Reader.NIFam e (K.actual s cap) univ :=
  h.ni_reader (NearlyInternalOn.const _)
    (s.niOn_ripple (NearlyInternalOn.const 0) (NearlyInternalOn.const cap)
      (fun _ _ => hs) NearlyInternalOn.id.fst NearlyInternalOn.id.snd)

lemma visit_actual_valid (hs : s.fits cap) (δ : 𝓡) {a : Excursion.HSpot} (ha : a.depth < cap)
    {t} (ht : t ∈ collar) :
    ((visit a t).turn (s.ripple 0 cap δ)).Valid cap :=
  (visit_valid ha ht).turn (s.ni_ripple 0 hs δ)

/-- The visit on the actual reader has the `Sighting` angles. -/
lemma sighting (s : Single) (δ : 𝓡) {a : Excursion.HSpot} (ha : a.depth < cap) (t) :
    ((visit a t).turn (s.ripple 0 cap δ)).Sighting s a.anc (Asymptotic.Hyper.colAng a.angle) δ := by
  have ripple_eq {j} (hj : j < cap) : s.ripple 0 cap δ j = s.len j * δ := by
    rw [Single.ripple, ite_eq_left ⟨by transfer i; omega, hj⟩, show j - 0 = j by transfer i; omega]
  have e : a.anc.length = a.depth := by transfer i; rfl
  constructor
  · exact e.symm
  · intro j hj
    rw [e] at hj
    simp only [Visit.turn_angle, visit, ite_eq_left hj, ripple_eq (hj.trans ha), sub_self]
    exact cInt.zero_mem
  · rw [e]
    simp only [Visit.turn_angle, visit, lt_self_iff_false, ↓reduceIte, ripple_eq ha, sub_self]
    exact cInt.zero_mem

end Screen
end VorticityPreparation.LaunchDepth

namespace VorticityPreparation.LaunchDepth.Hole

open Analysis.AsymptoticField Asymptotic.Wind

variable [Scale]
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]
variable {J : Type} {J₀ : ℕ → Type} [Model J J₀] {S : Set J}

lemma niOn_offset (h : Hole I) (s : Single) (hg : NearlyInternal h.gap)
    (hs : s.fits h.s) {cap} (hc : s.fits cap) {i : J → I} (hi : NearlyInternalOn i S)
    {θ φ : J → 𝓡} (hθ : NearlyInternalOn θ S)
      (hφ : NearlyInternalOn φ S) {t} (ht : NearlyInternalOn t S) :
    NearlyInternalOn (fun j => h.offset s cap (i j) (θ j) (φ j) (t j)) S := by
  have hm : NearlyInternalOn (fun j => h.stop (i j)) S := by
    ni_hyper
    exact hg.after hi
  exact (s.niOn_ripple (NearlyInternalOn.const _)
    (NearlyInternalOn.const _) (fun _ _ => hs) hθ ht).add
    (s.niOn_ripple hm (NearlyInternalOn.const _) (fun _ _ => hc) hφ ht)

omit [Model I I₀] in
lemma ni_offset (h : Hole I) (s : Single) (hs : s.fits h.s) {cap}
    (hc : s.fits cap) (i) (θ φ) :
    NearlyInternal (h.offset s cap i θ φ) :=
  (s.ni_ripple _ hs _).add (s.ni_ripple _ hc _)

end VorticityPreparation.LaunchDepth.Hole

end

end OAI.MathematicalPhysics.NavierStokes
