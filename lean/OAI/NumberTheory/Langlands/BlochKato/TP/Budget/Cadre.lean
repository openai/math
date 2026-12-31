module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Generated

/-!
# The pulse-generated Cadre

Take the arithmetic slice, leaving all marker axes unchanged.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open Studio Pad

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [CommRing R] (B : Budget R (Cost (Pole K))) (E : Point) [Module E.R R]
  [B.toSpectrum.Resonates E] [B.FiniteLength E] (w : Widths)

/-- The pulse-generated Cadre. -/
@[instance_reducible] def cadre : Cadre K where
  b := w.b
  pos := w.b_pos
  E := E
  M G := Ob.of E.R (B.generated E G)
  X G d := (B.slot E G (d, 0)).comap (B.generated E G).subtype
  map f := B.genMap E f
  map_id _ := B.genMap_id E
  map_comp g f := B.genMap_comp E f g
  map_add {U V} f g := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext <| DFunLike.congr_fun (map_add (Color.mapHom B.quiet) f g) x.val
  goes f _ _ hx := Shape.map_mem_slot f hx

open Function

/-- Ambient inclusion. -/
def includeCadre (G : Coef) :
    (B.cadre E w).M G →ₗ[E.R] Pulse B G := (B.generated E G).subtype

theorem includeCadre_image (G : Coef) (d) :
    ((B.cadre E w).X G d).map (B.includeCadre E w G) = B.slot E G (d, 0) := by
  exact (Submodule.map_comap_subtype _ _).trans (inf_of_le_right (B.slot_le_generated E _))

theorem includeCadre_injective (G : Coef) : Injective (B.includeCadre E w G) :=
  Subtype.val_injective

theorem includeCadre_map {U V : Coef} (f : U →+ V) (x) :
    B.includeCadre E w V ((B.cadre E w).map f x) =
      Color.mapLinear E B.quiet f (B.includeCadre E w U x) := rfl

theorem exists_mem_cadre_X (hc : B.Closed) (G : Coef) (x : (B.cadre E w).M G) :
    ∃ d, x ∈ (B.cadre E w).X G d :=
  (B.mem_generated E hc).mp x.prop

theorem cadre_exact (hc : B.Closed) {U V W : Coef} {f : U →+ V} {g : V →+ W}
    (he : Exact f g) (d) : Exact ((B.cadre E w).xmap f d) ((B.cadre E w).xmap g d) := by
  intro y
  constructor
  · intro h
    have hy : y.val.val ∈ B.slot E V (d, 0) := y.prop
    have h' : Color.map B.quiet g y.val.val = 0 :=
      congrArg Subtype.val (congrArg Subtype.val h)
    obtain ⟨x, hx, hx'⟩ := Color.lift_part f g (fun z => (he z).mp) ((B.mem_slot hc).mp hy) h'
    have hx'' : x ∈ B.slot E U (d, 0) := (B.mem_slot hc).mpr hx
    exact ⟨⟨⟨x, B.slot_le_generated E d hx''⟩, hx''⟩, Subtype.ext (Subtype.ext hx')⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((B.genMap_exact E hc he).apply_apply_eq_zero x.val)

theorem cadre_vertical (hc : B.Closed) : (B.cadre E w).Vertical := by
  intro U V W f g i e s d
  refine ⟨?_, B.cadre_exact E w hc e d, ?_⟩
  · exact fun _ _ h => Subtype.ext (B.genMap_injective E i (congrArg Subtype.val h))
  · intro y
    have he : Exact g (0 : W →+ W) := fun z => ⟨fun _ => s z, fun _ => rfl⟩
    apply (B.cadre_exact E w hc he d y).mp
    apply Subtype.ext
    apply Subtype.ext
    change Color.mapHom B.quiet (0 : W →+ W) y.val.val = 0
    rw [map_zero]
    rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
