module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.Enter

/-!
# Intersection after lift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope

open Function Lens Bar

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

theorem project_inj_bot (q : Submodule R V) : Injective (project ⊥ q) :=
  (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext ((project_zero ⊥ q x).mp hx)

/-- Test after restricting to a tube. -/
theorem reflect {D : Type} [AddCommMonoid D] {s : Score D}
    {q : Submodule R V} {A C : D → Submodule R V} (ha : s.Ramp A) (hc : s.Ramp C)
    (h : s.lift (fun d ↦ onInterval ⊥ q (A d)) ≤ s.lift (fun d ↦ onInterval ⊥ q (C d))) :
    s.lift A ⊓ warp q ≤ s.lift C := by
  change s.lift (fun d ↦ ((A d).comap q.subtype).map (project ⊥ q)) ≤
    s.lift (fun d ↦ ((C d).comap q.subtype).map (project ⊥ q)) at h
  rw [s.lift_map,s.lift_map,s.lift_comap _ ha,s.lift_comap _ hc] at h
  rw [← warp_range]
  rintro _ ⟨hx,y,-,rfl⟩
  obtain ⟨z,hz,e⟩ := h ⟨y,hx,rfl⟩
  rw [← Lens.map_inj (project_inj_bot q) e]
  exact hz

variable {P S B : Type}
  [AddCommGroup P] [AddCommGroup S] [AddCommGroup B]
  [Lattice P] [PartialOrder S] [Turn S] [Lattice B]
  [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B]
local notation "D" => Twist P S

variable {t : Bar P S B} {X : Twist P S → Submodule R V} {s : Score (Twist P S)}
variable {p q : Submodule R V} {g : t.Wind}

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
theorem prism_bot (h : t.Source X) : Prism t X ⊥ where
  unary i _ _ ha hb ab d hd := by simpa only [sup_bot_eq] using h.unary i ha hb ab d hd
  arms r _ _ ab d hd := by simpa only [sup_bot_eq] using h.arms r ab d hd
  cross r _ _ ha hb nb d hd := by simpa only [sup_bot_eq] using h.cross r ha hb nb d hd

namespace Woven

theorem compare_inter (w : Woven t s) (h : t.Fueled X g) (hq : Prism t X q) (d : D)
    (target : D → Submodule R V) (mono : Monotone target)
    (step : ∀ e, t.High e → X e ⊓ q ≤ target e) :
    s.lift (fun u ↦ t.sat X (d+u)) ⊓ warp q ≤ s.lift (fun u ↦ target (d+u)) := by
  have hb := high_fueled (prism_bot h.toSource) hq bot_le h
  refine reflect (ramp_sat w.loud X d) (fun _ _ _ he ↦ mono ?_) ?_
  · exact add_le_add le_rfl (le_add_of_nonneg_right (w.loud.cost he).1)
  rw [w.lift_onInterval h hb]
  apply w.compare hb d (fun e ↦ onInterval ⊥ q (target e))
    (fun _ _ le ↦ (onInterval ⊥ q).monotone (mono le))
  rintro e he _ ⟨x,hx,rfl⟩
  exact ⟨x,step e he ⟨hx,x.2⟩,rfl⟩

/-- Cover transfer. -/
theorem cover (w : Woven t s) (h : t.Fueled X g)
    (hq : ∀ e, t.High e → X e ≤ q) (d : D) :
    (t.paint X s).w d ≤ warp q :=
  w.compare h d (fun _ ↦ q) monotone_const hq

/-- Splitting transfer. -/
theorem split (w : Woven t s) (h : t.Fueled X g) (hp : Prism t X (p ⊔ q))
    (step : ∀ e, t.High e → X e ⊓ (p ⊔ q) = X e ⊓ p ⊔ X e ⊓ q)
    (d : D) :
    (t.paint X s).w d ⊓ (warp p ⊔ warp q) =
      (t.paint X s).w d ⊓ warp p ⊔ (t.paint X s).w d ⊓ warp q := by
  refine le_antisymm ?_ (sup_le (inf_le_inf le_rfl le_sup_left)
    (inf_le_inf le_rfl le_sup_right))
  have h' := w.compare_inter h hp d (fun e ↦ t.sat X e ⊓ p ⊔ t.sat X e ⊓ q)
    (fun _ _ le ↦ sup_le_sup (inf_le_inf (sat_mono le) le_rfl)
        (inf_le_inf (sat_mono le) le_rfl))
    (fun e he ↦ by rw [h.toSeed.sat_eq he, step e he])
  rw [warp_sup, s.lift_sup, s.lift_inf (ramp_sat w.loud X d) (s.ramp_const p),
    s.lift_inf (ramp_sat w.loud X d) (s.ramp_const q)] at h'
  exact h'

/-- Strictness transfer. -/
theorem strict (w : Woven t s) (h : t.Fueled X g) (f : V →ₗ[R] V)
    (hf : ∀ e, t.High e → X e ≤ (X e).comap f) (hp : Prism t X (p.map f))
    (step : ∀ e, t.High e → X e ⊓ p.map f = (X e ⊓ p).map f) (d : D) :
    (t.paint X s).w d ⊓ (warp p).map (Lens.map f) =
      ((t.paint X s).w d ⊓ warp p).map (Lens.map f) := by
  apply le_antisymm
  · have h' := w.compare_inter h hp d (fun e ↦ (t.sat X e ⊓ p).map f)
      (fun _ _ le ↦ Submodule.map_mono (inf_le_inf (sat_mono le) le_rfl))
      (fun e he ↦ by rw [h.toSeed.sat_eq he, step e he])
    rw [warp_map, s.lift_map, s.lift_inf (ramp_sat w.loud X d) (s.ramp_const p)] at h'
    exact h'
  · rintro _ ⟨x,⟨hx,hp⟩,rfl⟩
    exact ⟨goes_paint s f hf d hx, x, hp, rfl⟩

/-- Epimorphism test. -/
theorem surj (w : Woven t s) {W : Type} [AddCommGroup W] [Module R W]
    {Y : D → Submodule R W} (h : t.Fueled Y g)
    (src : t.Seed X) (f : V →ₗ[R] W)
    (step : ∀ e, t.High e → (X e).map f = Y e) (d : D) :
    ((t.paint X s).w d).map (Lens.map f) = (t.paint Y s).w d := by
  apply le_antisymm
  · rw [DC.Sub.map_le_iff_le_comap]
    exact goes_paint s f (fun e he ↦ Submodule.map_le_iff_le_comap.mp (step e he).le) d
  · have h' := w.compare h d (fun e ↦ (t.sat X e).map f)
      (fun _ _ le ↦ Submodule.map_mono (sat_mono le))
      (fun e he ↦ by rw [src.sat_eq he, step e he])
    rw [s.lift_map] at h'
    exact h'

end Woven

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope
