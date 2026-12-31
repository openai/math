module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Ordered.Order
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo

/-!
# Oriented axes for the vertical case

Take two copies X,Y of the same ordinary system on a short spark. Use
consecutive slots and the unit (all ones) ray of label changes. Need
both orientations (who is the satellite?). Color geometry and rebate
thresholds in the compact short chamber can be used simultaneously.

See Paper 5, Vertical (contact setting).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Clearance Stereo Supply Latitude Mountain

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  (b : Spark g) (ι : Bool)


/-- `false` = original, `true` = twin. -/
abbrev side : Spark g := { b with slot := cond ι b.twin.slot b.slot }

lemma side_short (h : b.Short) : (side b ι).Short := ⟨h.short, h.rat⟩

/-- X position = given side, Y position = the other. -/
abbrev xy : Twin where
  x := (side b ι).slot
  y := (side b (!ι)).slot
  fx := (side b ι).face
  fy := (side b (!ι)).face

lemma xy_good : (xy b ι).Good where
  ne := by cases ι <;> simp
  left := (side b ι).slots
  right := (side b (!ι)).slots

lemma xy_union : (xy b ι).face = b.union := by
  cases ι
  · rfl
  · exact Finset.union_comm b.twin.face b.face

lemma sub_union : (side b ι).face ⊆ b.union := by
  rw [← xy_union b ι]
  exact Finset.subset_union_left


abbrev beam : Beam b.face where
  ray := 1
  hub := ⟨b.hub, b.hub_mem⟩

abbrev sequence (g : Config F) : ℕ → ℕ := fun _ => g.clock.totalDim

lemma beam_pos : (beam b).Positive := fun _ => zero_lt_one

lemma light : b.face.light (sequence g) = g.clock.totalDim := by
  rw [Face.light, b.slots, Finset.sum_singleton]

/-- Hypotheses on a chosen domain. Independent of donors. -/
structure Zone (D : Domain g.clock) : Prop where
  short : b.Short
  good : D.Good
  strict : ∀ p : Nat.Primes, D.Strict p g.d.order
  mild : Mild D b.union b.colors
  lush : ∀ ι : Bool, Lush D (side b ι).face b.colors (beam (side b ι)).ray

theorem zone (h : b.Short) : ∃ D : Domain g.clock, Zone b D := by
  obtain ⟨D, good, strict, mild, x, y⟩ := spark h (beam_pos b) (beam_pos b.twin)
  exact ⟨D, h, good, strict, mild, fun | false => x | true => y⟩

/-- Using any card ordered above the domain, see `Zone.ready`. -/
abbrev thermo (t : TariffCard) : Thermo (xy b ι) where
  X := beam (side b ι)
  Y := beam (side b (!ι))
  d := g.clock.totalDim
  card := t

namespace Zone

variable {b} {D : Domain g.clock} (z : Zone b D)
include z

lemma ready {t} (o : Ordered D t) : (thermo b ι t).Ready (sequence g) where
  twin := xy_good b ι
  x := beam_pos _
  y := beam_pos _
  dx := light _
  dy := light _
  g := o.g_pos
  C := o.C_pos
  cash := o.wide_rat ((z.lush (!ι)).now.base _)

lemma xy_mild : Mild D (xy b ι).face b.colors :=
  xy_union b ι ▸ z.mild

lemma left (t) : Lush D (xy b ι).fx b.colors (thermo b ι t).X.ray := z.lush ι

lemma right (t) : Lush D (xy b ι).fy b.colors (thermo b ι t).Y.ray := z.lush (!ι)

end Zone

/-- Twin coordinates carry matching colors. -/
def swap : ((xy b ι).fx : Type) ≃ (xy b ι).fy where
  toFun a := ⟨((xy b ι).y, a.val.2), b.star.mem_face.mpr ⟨rfl, (b.star.mem_face.mp a.2).2⟩⟩
  invFun a := ⟨((xy b ι).x, a.val.2), b.star.mem_face.mpr ⟨rfl, (b.star.mem_face.mp a.2).2⟩⟩
  left_inv a := Subtype.ext (Prod.ext (b.star.mem_face.mp a.2).1.symm rfl)
  right_inv a := Subtype.ext (Prod.ext (b.star.mem_face.mp a.2).1.symm rfl)

lemma swap_colors (a) : b.colors (swap b ι a) = b.colors a := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
