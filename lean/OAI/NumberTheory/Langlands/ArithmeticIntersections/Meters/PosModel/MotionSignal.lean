module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.Digit.RowAPI
import OAI.NumberTheory.Langlands.Digit.MovesGraph

/-! # Signal bounds -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel

open Digit Set BLine Filter Topology
variable {p : Nat.Primes} {D : ALab finiteKit}
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
local notation "Gr" => Tilt p (Cp p)

namespace SensorRow

variable (r : SensorRow D S V)

lemma bounded : ∃ b, ∀ u, r.depth u ≤ b := by
  obtain ⟨s,hs,_,h⟩ := r.support
  obtain ⟨b,hb⟩ := (hs.image r.lip.choose_spec.continuous).bddAbove
  refine ⟨max b 0, fun u => ?_⟩
  by_cases hz : r.depth u = 0
  · exact le_max_of_le_right hz.le
  · exact le_max_of_le_left (hb ⟨u,h hz,rfl⟩)

variable [API] [PPower p D]

lemma presented : PresentedOn S V (fun z => (r.atPoint z).lat) := by
  obtain ⟨b,hb⟩ := r.bounded
  have hY : IsShell (fun u => Digit.shift (r.depth u) (std p (DA p (ZMod (p.val^r.k))))) :=
    ShellFacts.shift_var isShellOn_std r.lip.choose_spec.continuous.measurable.aemeasurable
      (fun u _ => (abs_of_nonneg (r.nonneg u)).le.trans (hb u))
  exact .rows _ _ (fun _ => r.f) isShellOn_std hY (.const _) (fun _ _ => r.reg) (by intros; rfl)

lemma shell (z : Gr) : IsShell (r.atPoint z).lat := by
  obtain ⟨b,hb⟩ := r.bounded
  exact (r.atPoint z).shell r.lip.choose_spec.continuous.measurable.aemeasurable
    (fun u _ => (abs_of_nonneg (r.nonneg u)).le.trans (hb u))

end SensorRow

lemma signal_bDepth (rs : List (SensorRow D S V)) :
    ∃ b, ∀ z, BDepth 0 b (signal rs z) (-logP p) 0 := by
  induction rs with
  | nil =>
    exact ⟨0, by intro z u _; simp only [signal, List.map_nil, rows_nil]; exact between_std le_rfl le_rfl⟩
  | cons r rs ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := r.bounded
    refine ⟨max b c, ?_⟩
    intro z u hu
    have hb' := (hb z hu).mono le_rfl (le_max_left b c)
    simp only [signal, List.map_cons, rows_cons, Pi.inf_apply]
    exact ((r.atPoint z).between (le_max_of_le_right ((r.nonneg u).trans (hc u)))
      (le_max_of_le_right (hc u))).inf hb'

lemma signal_bounded (rs : List (SensorRow D S V)) :
    ∃ k, ∀ z, BetweenOn 0 k (signal rs z) (-logP p) 0 := by
  obtain ⟨b,hb⟩ := signal_bDepth rs
  refine ⟨max b 0, fun z => ?_⟩
  simpa using ((hb z).mono le_rfl (le_max_left ..)).betweenOn le_rfl (le_max_right ..)

variable [API] [PPower p D]

lemma signal_positive (rs : List (SensorRow D S V)) (z) : Positive (signal rs z) := by
  obtain ⟨k,hk⟩ := signal_bounded rs
  refine ⟨rows_shell ?_, fun _ hu => (betweenOn_zero.mp (hk z) hu).2⟩
  intro r hr
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
  exact r.shell z

lemma signal_locallyConstant (rs : List (SensorRow D S V))
    (h : V ⊆ S.region) (hV : IsOpen V) {z} (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, EqOn (signal rs y) (signal rs z) (slit p) := by
  induction rs with
  | nil => exact Eventually.of_forall fun _ => eqOn_refl _ _
  | cons r rs ih =>
    filter_upwards [r.presented.locallyConstant h hV hz, ih] with y hr h' u hu
    simp only [signal, List.map_cons, rows_cons, Pi.inf_apply]
    exact congrArg₂ _ (hr hu) (h' hu)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel
