module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Exhibit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score.Loud
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Sat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vertical

/-!
# Painting by a seed
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar

open Lens DC

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B]
variable (t : Bar P S B) (X : Twist P S → Submodule R M)

variable (s : Score (Twist P S))

/-- The canonical Fabric from high-null input and a chosen score. -/
@[instance_reducible] def paint : Fabric R (Twist P S) where
  A := T R M
  w d := s.lift (fun u => t.sat X (d+u))
  mono _ _ h := s.lift_mono (fun _ _ => sat_mono (add_le_add_left h _))

lemma paint_pos : (t.paint X s).Pos := fun _ hi x => p_neg x hi

lemma paint_exhibits : (t.paint X s).Exhibits s (t.sat X) (T R M).id where
  inj := fun _ _ h => h
  w d := by
    apply DC.Sub.space_injective
    rw [DC.Sub.map_space,id_f,Submodule.map_id]
    rfl

variable {t X s}

/-- A presentation from this seed, allowing ambient replacement by embedding. -/
structure Dye (t : Bar P S B) (X : Twist P S → Submodule R M)
    (F : Fabric R (Twist P S)) (s : Score (Twist P S))
    (f : T R M ⟶d F.A) : Prop extends F.Exhibits s (t.sat X) f where
  pos : F.Pos
  loud : s.Loud t.bed

lemma dye_paint (X : Twist P S → Submodule R M) (hs : s.Loud t.bed) :
    t.Dye X (t.paint X s) s (T R M).id :=
  ⟨t.paint_exhibits X s,t.paint_pos X s,hs⟩

lemma Dye.reveals [IsOrderedAddMonoid B] {F : Fabric R (Twist P S)} {f}
    (h : t.Dye X F s f) (hx : t.Seed X) : F.Reveals s (t.sat X) f where
  toExhibits := h.toExhibits
  recurs := h.loud.recurs
  ramp _ _ _ _ he := sat_mono
    (add_le_add le_rfl (le_add_of_nonneg_right (h.loud.cost he).1))
  tight d e n _ := by
    obtain ⟨i,p,q,hpq,hl,hr⟩ := h.loud.labels n
    dsimp only
    rw [hl,hr,←add_assoc,←add_assoc]
    exact hx.sat_mark_meet i (hpq ▸ inf_le_left) (hpq ▸ inf_le_right) hpq _

variable {N : Type} [AddCommGroup N] [Module R N] {Y : Twist P S → Submodule R N}

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
lemma sat_maps (g : M →ₗ[R] N) (h : ∀ d, t.High d → X d ≤ (Y d).comap g) (d) :
    t.sat X d ≤ (t.sat Y d).comap g := by
  intro x hx
  exact mem_sat.mpr fun e he hd => h e he (mem_sat.mp hx e he hd)

lemma goes_paint (s) (g : M →ₗ[R] N) (h : ∀ d, t.High d → X d ≤ (Y d).comap g) :
    (t.paint X s).Goes (t.paint Y s) (Lens.map g) :=
  fun d => s.maps_lift (p := fun u => t.sat X (d+u)) (q := fun u => t.sat Y (d+u)) g fun _ _ => sat_maps g h _

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar
