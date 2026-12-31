module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RadTransfer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Mass

/-!
# From high slices to pulse parts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]

namespace Budget

variable (B : Budget R U) (E : Point) [Module E.R R] [B.Resonates E]
variable {G : Type} [AddCommGroup G]

/-- A subgroup on high and its counterpart on the pulse. -/
def Sync (x : AddSubgroup R) (y : AddSubgroup (Pulse B G)) : Prop :=
  ∃ a, B.SensorPair E x a ∧ Color.part B.quiet a G = y

variable {B E} {x x' : AddSubgroup R} {y y' : AddSubgroup (Pulse B G)}

theorem Sync.le (h : B.Sync E x y) (k : B.Sync E x' y') (le : x ≤ x') : y ≤ y' := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := k
  exact a.part_le b le G

theorem Sync.eq (h : B.Sync E x y) (k : B.Sync E x' y') (e : x = x') : y = y' :=
  le_antisymm (h.le k e.le) (k.le h e.ge)

variable [B.FiniteLength E]

theorem Sync.iInf {ι : Type*} [Nonempty ι] {f : ι → AddSubgroup R}
    {g : ι → AddSubgroup (Pulse B G)} (h : ∀ i, B.Sync E (f i) (g i)) :
    B.Sync E (⨅ i, f i) (⨅ i, g i) := by
  choose a p q using h
  refine ⟨_,SensorPair.iInf p,?_⟩
  rw [Color.part_iInf (fun i => (p i).quiet_le)]
  exact iInf_congr q

theorem Sync.inf (h : B.Sync E x y) (k : B.Sync E x' y') :
    B.Sync E (x ⊓ x') (y ⊓ y') := by
  simpa [iInf_bool_eq] using iInf (f := fun i : Bool => if i then x else x')
    (g := fun i => if i then y else y') (by rintro (_|_) <;> assumption')

variable [RadAPI] [IsReduced R] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

theorem Sync.dime [Finite G] (h : B.Sync E x y) (hr : B.Radial E) (hs : B.Shimmers) :
    E.dime y = Label.factor G * E.dime x := by
  obtain ⟨_,a,rfl⟩ := h
  exact a.part_dime hr hs G

variable (G)

theorem Radial.sync (hr : B.Radial E) (p : U) :
    B.Sync E (B.ray .high p) (B.pulse G p) := ⟨_,hr.sensor_pair p,rfl⟩

theorem Radial.sync_shape {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
    [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
    (hr : B.Radial E) {X : Shape B S} (h : X.Sound E) (p : U) (s : S) :
    B.Sync E (X.cone .high p s) (X.pulse G p s) :=
  ⟨_,h.sensor_pair hr p s,rfl⟩

end Budget

theorem Label.factor_mass (G : Type) :
    Label.factor G * Band.high.mass 0 = Real.log (Nat.card G) := by
  rw [Label.factor,Band.mass_high_zero,div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

end OAI.NumberTheory.Langlands.BlochKato.TP
