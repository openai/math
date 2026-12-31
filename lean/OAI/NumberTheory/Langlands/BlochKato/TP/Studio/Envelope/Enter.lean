module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.Port
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Bite
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Dye
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Generate

/-!
# Bites inherit the presentation

A compatibility for ambient submodules (Prism) suffices to present the bite
as the paint on the interval. At null twists we use that the score is loud,
and at other twists we also use the generation theorem for paint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope

open Filter Lens Bar

variable {P S B : Type}
  [AddCommGroup P] [AddCommGroup S] [AddCommGroup B]
  [Lattice P] [PartialOrder S] [Turn S] [Lattice B]
  [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B]
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

local notation "D" => Twist P S

variable {t : Bar P S B} {X : Twist P S → Submodule R V} {s : Score (Twist P S)}
variable {p q : Submodule R V} {g : t.Wind}

theorem late_high (hs : s.Loud t.bed) (ok : t.OK) {d : D} (hd : t.Null d) :
    ∀ᶠ u in s.late, t.High (d + u) := by
  filter_upwards [s.late_can,hs.late_wide ok.bed d] with u hu hw
  obtain ⟨σ,pay,le⟩ := hw
  refine ⟨hd.add (fun r ↦ ?_), fun i ↦ le_trans ?_ (le i trivial)⟩
  · rw [(hs.cost hu).2]
    exact t.null.zero_mem
  · exact add_nonneg (ok.bed.rug_nonneg i) (Bills.total_nonneg pay.1 i)

omit [IsOrderedAddMonoid B] in
theorem ramp_sat (hs : s.Loud t.bed) (X : D → Submodule R V) (d : D) :
    s.Ramp (fun u ↦ t.sat X (d+u)) :=
  fun _ _ _ h ↦ sat_mono (add_le_add le_rfl (le_add_of_nonneg_right (hs.cost h).1))

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
theorem onInterval_sat (d : D) :
    onInterval p q (t.sat X d) ≤ t.sat (high X p q) d :=
  fun _ hx ↦ mem_sat.mpr fun e he hde ↦
    (onInterval p q).monotone (fun _ hy ↦ mem_sat.mp hy e he hde) hx

/-- The generation property of a loud score. -/
structure Woven (t : Bar P S B) (s : Score D) : Prop where
  loud : s.Loud t.bed
  generate {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
    {X : D → Submodule R V} {g : t.Wind} :
    t.Fueled X g → ∀ d, t.Generated (fun e ↦ ((t.paint X s).w e).space) d

namespace Woven

omit [IsOrderedAddMonoid B] in
theorem generate_lift (w : Woven t s) (h : t.Fueled X g) (d : D)
    (N : (Lens.T R V).Sub)
    (step : ∀ e, t.Null e → e ≤ d → s.lift (fun u ↦ t.sat X (e+u)) ≤ N) :
    s.lift (fun u ↦ t.sat X (d+u)) ≤ N :=
  w.generate h d N.space step

/-- Transfer from high to low using generation. -/
theorem compare (w : Woven t s) (h : t.Fueled X g) (d : D)
    (target : D → Submodule R V) (mono : Monotone target)
    (high : ∀ e, t.High e → X e ≤ target e) :
    s.lift (fun u ↦ t.sat X (d+u)) ≤ s.lift (fun u ↦ target (d+u)) := by
  refine w.generate_lift h d _ ?_
  intro e he hed
  refine s.late_mono (ramp_sat w.loud X e)
    (q := fun u ↦ target (d+u)) ?_
  filter_upwards [late_high w.loud h.ok he] with u hu
  simp only [h.toSeed.sat_eq hu]
  exact (high _ hu).trans (mono (add_le_add hed le_rfl))

theorem lift_onInterval (w : Woven t s) (h : t.Fueled X g)
    (hb : t.Fueled (high X p q) g) (d : D) :
    s.lift (fun u ↦ onInterval p q (t.sat X (d+u))) =
      s.lift (fun u ↦ t.sat (high X p q) (d+u)) := by
  refine le_antisymm (s.lift_mono fun _ _ ↦ onInterval_sat _) ?_
  exact w.compare hb d (fun e ↦ onInterval p q (t.sat X e))
    (fun _ _ he ↦ (onInterval p q).monotone (sat_mono he))
    (fun e he ↦ (congrArg (onInterval p q) (h.toSeed.sat_eq he)).ge)

local notation "F" => Fabric.bite (t.paint X s) (warp p) (warp q)

theorem dye (w : Woven t s) (h : t.Fueled X g)
    (hp : Prism t X p) (hq : Prism t X q) (pq : p ≤ q) :
    t.Dye (high X p q) F s (port p q) where
  loud := w.loud
  pos := DC.Nonneg.of_surj (fun _ hi x ↦ p_neg x hi)
    (port p q) (port_bijective p q).2
  inj := (port_bijective p q).1
  w d := by
    rw [← w.lift_onInterval h (high_fueled hp hq pq h)]
    exact (port_lift p q (ramp_sat w.loud X d)).symm

end Woven

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope
