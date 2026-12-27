module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.System

/-!
Formulas with full seats.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw


open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {n m : Node}

section
variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q}

/-- Mark seat as definitionally full. -/
abbrev Seat.force (s : Seat n ι) (e : s.full = true) : Seat n ι :=
  { s with full := true, full_top := fun _ => s.full_top e }

lemma Seat.force_eq (s : Seat n ι) (e : s.full = true) : s.force e = s := by
  cases s
  dsimp at e
  cases e
  rfl

end

/-- Reset seat flag to true.

For use in formulas where the types depend on the flag.
When `X.seat.full` is definitionally true, `X.force rfl` is
definitionally `X`. -/
abbrev Station.force (X : Station n) (e : X.seat.full = true) : Station n :=
  { X with seat := X.seat.force e }

lemma Station.force_eq (X : Station n) (e : X.seat.full = true) : X.force e = X := by
  unfold force
  rw [Seat.force_eq]

variable {X : Station n} {Y : Station m}
  (r : Route X Y) (hx : X.seat.full = true) (hy : Y.seat.full = true)

abbrev Route.force : Route (X.force hx) (Y.force hy) where
  change := ⟨r.change.le, r.change.φ, r.change.ψ, r.change.comm, r.change.tags⟩
  u := r.u

lemma Route.turn_force : (r.force hx hy).turn = r.turn := rfl

variable {C : Type*} [Category* C] [Abelian C]
  {live : Set ℝ}
  (P : Venue live C n) {Q : Venue live C m}

lemma Station.map_force {a b} (f : a ⟶ b) :
    ((X.force hx).transport.system P).map f = X.transport.arrow P (leOfHom f) := by
  change 𝟙 _ ≫ X.transport.arrow P (leOfHom f) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

lemma Station.map_fixed_force {a b} (f : a ⟶ b) (hr : a.val.root = b.val.root) :
    ((X.force hx).transport.system P).map f = P.res (leOfHom f) X.A := by
  rw [Station.map_force, X.transport.arrow_fixed _ _ hr,
    X.transport.projector_full _ _ hx, Category.comp_id]

variable {P}

lemma Route.app_force (p : P.Flow Q) (a) :
    (r.force hx hy).transport.app p a = r.transport.entry p a := by
  change 𝟙 _ ≫ r.transport.entry p a ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

variable {r}

lemma Route.Matched.app_force (hr : r.Matched) (p : P.Flow Q) (a) :
    (r.force hx hy).transport.app p a =
      p.push a X.A ≫ (Q.V (upSite p.le a)).map r.ab := by
  rw [Route.app_force, hr.entry, Y.transport.projector_full _ _ hy, Category.comp_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
