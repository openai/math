module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Poster
public import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Screen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Ticket

/-!
# Paired posters as a screen
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology MeasureTheory UpperHalfPlane

variable {W : Type} {X Y : Cast}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {L : Sweep.Grid}
variable [NormedAddCommGroup W] [NormedSpace ℝ W]
variable [Probe.PricingAPI]

structure Plays (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (L : Sweep.Grid) where
  x : Bool → Cast
  poster (i) : Poster W L.d (x i)
  good (i) : (poster i).OK L
  last (i) : Option (Partnering (x i))
  final (i) : i = true → ∃ p, last i = some p ∧ (poster i).Finale p

namespace Plays

variable (s : Plays W L)
abbrev C (i) := (s.x i).C
abbrev H (i) := (s.x i).H
abbrev left (i) : (s.H i).Act ⥤ (s.C i).Act := (s.x i).left

def screen : Orbit.Screen W (Query s.C) where
  m y := ((s.C y.1).P I).mass y.2
  perm σ y := ⟨y.1, ((s.x y.1).shift σ).obj y.2⟩
  base := {
    toFun := fun w y => (s.poster y.1).chalk 1 w y.2
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  nonneg y := Price.mass_nonneg ..
  m_perm σ y := ((s.good y.1).bright.shift σ).mass _
  one w y := by simpa using (s.good y.1).paid.shift 1 1 w y.2
  mul w σ τ y := by
    have h := (s.good y.1).paid
    simp [h.shift]
  bound := by
    choose c p using fun i => (s.good i).paid.bound
    obtain ⟨C,g⟩ := Finite.exists_le c
    refine ⟨max 1 C, by positivity, fun w y => le_trans (p y.1 1 w y.2) ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((g y.1).trans (le_max_right ..)) (norm_nonneg _)) (Price.mass_nonneg ..)

lemma pin (i) (σ w) (v) :
    s.screen.pin σ w ⟨i,v⟩ = (s.poster i).chalk σ w v := by
  change (s.poster i).chalk 1 w (((s.x i).shift σ).obj v) = _
  simpa using (s.good i).paid.shift 1 σ w v

lemma economy : Economy s.screen := by
  refine ⟨fun _ _ => rfl, fun σ w i => ?_⟩
  simp_rw [s.pin]
  exact (s.good i).paid.charge σ w

lemma mem_chalk {r : Orbit.Reading W (Query s.C)} (hr : r ∈ s.screen.span)
    (w i) :
    (fun v => r w ⟨i,v⟩) ∈ Submodule.span ℝ (Set.range
      (fun p : Bill.Index × W => (s.poster i).chalk p.1 p.2)) := by
  induction hr using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨σ,rfl⟩ := e
    exact Submodule.subset_span ⟨(σ,w), funext (fun v => (s.pin i σ w v).symm)⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ x y => exact Submodule.add_mem _ x y
  | smul c _ _ x => exact Submodule.smul_mem _ c x

end Plays

def permit : License := fun _ _ P => P.Armed ∧ P.duo.Pairable

structure Final (Y : Cast) (last : Option (Partnering Y)) (f : ℝ) where
  p : Partnering Y
  used : p ∈ last
  hf : Floor f
  c : ℝ
  pos : 0 < c

abbrev Final.trailer {last f} (e : Final Y last f) : Trailer Y.C f :=
  ⟨e.p f e.hf, Y.colors, e.c, e.pos⟩

lemma Plays.chosen (s : Plays W L) (i) (hi : i = true) (f) (hf : Floor f) :
    ∃ e : Final (s.x i) (s.last i) f, permit _ _ e.trailer.P ∧
      Colorful s.screen (i := i) e.trailer := by
  obtain ⟨p,l,r⟩ := s.final i hi
  obtain ⟨q,a,d,c,hc,z⟩ := r f hf
  refine ⟨⟨p,l,hf,c,hc⟩, ⟨a,d⟩, q, (s.good i).bright.shift, ?_, ?_⟩
  · intro u hu w k hk g
    exact z _ (s.economy.charge hu w i) (s.mem_chalk hu w i) k hk
      fun V => ((s.screen.finite hu w).abs_le ⟨i,V⟩).trans
        (mul_le_mul_of_nonneg_right g (s.screen.nonneg _))
  · intro σ
    refine ⟨(σ⁻¹ : Equiv.Perm ℕ),?_⟩
    intro V w τ
    rw [s.pin,s.pin]
    simpa [Cast.colors] using (s.good i).paid.shift (τ*σ) (σ⁻¹) w V

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
