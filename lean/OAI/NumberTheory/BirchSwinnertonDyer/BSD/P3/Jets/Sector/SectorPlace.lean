module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Theatre

/-! # Sectors over places, and partitions into places -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Sector
open BSD.P2 TopologicalSpace
variable (F : Level) (z : Place F) (v : Place ℚ)

@[instance_reducible] def ofPlace : Sector where
  v := v
  U := ⟨{x | x.val.res F = z},
    (isClopen_discrete ({z} : Set (Place F))).preimage
      ((AbsPlace.continuous_res F).comp continuous_subtype_val)⟩

@[simp] theorem ofPlace_v : (ofPlace F z v).v = v := rfl

theorem ofPlace_mem (x : PlaceOver v) :
    x ∈ (ofPlace F z v).U ↔ x.val.res F = z := Iff.rfl

variable {F z v}

theorem ofPlace_nonempty (h : z.below ℚ = v) : (ofPlace F z v).U ≠ ⊥ := by
  let x : PlaceOver v := ⟨F.above z, by simp [h]⟩
  have hx : x ∈ (ofPlace F z v).U := F.res_above z
  exact fun e => (show x ∈ (⊥ : Clopens (PlaceOver v)) from e ▸ hx)

theorem ofPlace_at (z : Place F) (v) {p : Pole} (hp : p.AtLevel F) :
    (ofPlace F z v).At p (p.down F z) :=
  fun x hx => ((congrArg (p.down F) ((ofPlace_mem ..).mp hx).symm).trans (hp.down_res x.val)).symm

theorem ofPlace_pole (h : z.below ℚ = v) :
    (ofPlace F z v).pole = (Cell.place F z).pole := by
  classical
  ext x
  change Pole.sector v (ofPlace F z v).U x = _
  induction x using PlaceOver.lab_cases v with
  | onLab x =>
    rw [Pole.sector_lab, PlaceOver.lab, Cell.place_pole_inl]
    simp only [ofPlace_mem]
  | off x hx =>
    rw [Pole.sector_off _ _ hx]
    cases x with
    | inl x =>
      rw [Cell.place_pole_inl, _root_.ite_eq_right]
      intro e
      exact hx ⟨x, by simpa [← e] using h, rfl⟩
    | inr _ => simp

theorem ofPlace_width (h : z.below ℚ = v) :
    (ofPlace F z v).width = F.mass z := by rw [width, ofPlace_pole h]; simp

theorem ofPlace_apart {z' : Place F} {v' : Place ℚ}
    (h : z.below ℚ = v) (h' : z'.below ℚ = v') (hne : z ≠ z') :
    apart (ofPlace F z v).pole (ofPlace F z' v').pole := by
  rw [ofPlace_pole h, ofPlace_pole h']
  rintro (x|x)
  · rw [Cell.place_pole_inl, Cell.place_pole_inl]
    split
    · next e => exact .inr (_root_.ite_eq_right (e ▸ hne))
    · exact .inl rfl
  · simp

variable (S : Sector)

/-- Places obtained by restriction from the sector. -/
def places (F : Level) : Set (Place F) :=
  {z | ∃ x ∈ S.U, x.val.res F = z}

theorem places_below (h : z ∈ S.places F) : z.below ℚ = S.v := by
  obtain ⟨x,_,rfl⟩ := h
  simpa using x.property

theorem res_mem_places (F : Level) {x : PlaceOver S.v} (hx : x ∈ S.U) :
    x.val.res F ∈ S.places F := ⟨x,hx,rfl⟩

theorem finite_places (F : Level) : (S.places F).Finite :=
  (F.finite_base S.v).subset (fun _ => S.places_below)

instance (F : Level) : Fintype (S.places F) := (S.finite_places F).fintype

/-- Component sector at a given level. -/
abbrev piece (F) (z : S.places F) := ofPlace F z S.v

theorem piece_pole (z : S.places F) :
    (S.piece F z).pole = (Cell.place F z).pole := ofPlace_pole (S.places_below z.property)

theorem piece_width (z : S.places F) :
    (S.piece F z).width = F.mass z := ofPlace_width (S.places_below z.property)

theorem piece_nonempty (z : S.places F) :
    (S.piece F z).U ≠ ⊥ := ofPlace_nonempty (S.places_below z.property)

theorem piece_apart (F) :
    Pairwise fun z w => apart (S.piece F z).pole (S.piece F w).pole :=
  fun z w h => ofPlace_apart (S.places_below z.property) (S.places_below w.property)
    (fun e => h (Subtype.ext e))

variable (hs : S.pole.AtLevel F)
include hs

theorem piece_sub (z : S.places F) : (S.piece F z).U ≤ S.U := by
  classical
  obtain ⟨x,hx,ex⟩ := z.property
  intro y hy
  have e : S.pole x.lab = S.pole y.lab :=
    hs.place (ex.trans ((ofPlace_mem ..).mp hy).symm)
  rw [pole, Pole.sector_lab, Pole.sector_lab, _root_.ite_eq_left hx] at e
  by_contra h
  exact one_ne_zero (e.trans (_root_.ite_eq_right h))

theorem sum_piece : ∑ z, (S.piece F z).pole = S.pole := by
  classical
  ext x
  rw [Pole.sum_apply]
  change ∑ z, Pole.sector S.v (S.piece F z).U x = Pole.sector S.v S.U x
  induction x using PlaceOver.lab_cases S.v with
  | onLab x =>
    simp only [Pole.sector_lab]
    by_cases hx : x ∈ S.U
    · let z : S.places F := ⟨_, S.res_mem_places F hx⟩
      rw [_root_.ite_eq_left hx, Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
      · exact _root_.ite_eq_left rfl
      · intro w _ h
        exact _root_.ite_eq_right (fun hw => h (Subtype.ext ((ofPlace_mem ..).mp hw).symm))
    · rw [_root_.ite_eq_right hx]
      exact Finset.sum_eq_zero fun z _ => _root_.ite_eq_right (fun hz => hx (S.piece_sub hs z hz))
  | off x hx => simp [Pole.sector_off _ _ hx]

theorem sum_piece_width : ∑ z, (S.piece F z).width = S.width := by
  simp only [width, ← Pole.width_sum, S.sum_piece hs]

theorem sum_mass_places : ∑ z : S.places F, F.mass z = S.width := by
  simpa only [piece_width] using S.sum_piece_width hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Sector
