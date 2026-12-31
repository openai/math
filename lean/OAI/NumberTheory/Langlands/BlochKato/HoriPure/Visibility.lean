module

public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Frame
public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Room

/-!
# Visibility and constants in a square evaluation

An integral sublattice of horizontal families gives a sublattice of cuts
seen at a post. It contains amplifications of any passive cut apart from
the post: a constant family gives a witness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open Section Square ArithmeticIntersections.Packet

/-! A few support helpers. -/

section

variable {D : DivSys} {F : Fam D} [Scene F] {x y : F} {α : Type*} [MulAction Sym α] {z : α}

theorem d_inf (hx : Apart z x) (hy : Apart z y) : Apart z (x ⊓ y) :=
  (hx.prod hy).map (fun p => p.1 ⊓ p.2) (fun g => (map_inf (F.ren g).iso x y).symm)

theorem d_sup (hx : Apart z x) (hy : Apart z y) : Apart z (x ⊔ y) :=
  (hx.prod hy).map (fun p => p.1 ⊔ p.2) (fun g => (map_sup (F.ren g).iso x y).symm)

theorem d_free (hz : Supported z) : Apart z (F.scalar 0) :=
  hz.apart (fun _ _ => smul_scalar ..)

theorem d_bot (hz : Supported z) : Apart z (⊥ : F) :=
  hz.apart (fun g _ => map_bot (F.ren g).iso)

end

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  {S : Space} {B : Surface G} {F : Fam B.D} [Scene F] {A : Slots G ι S}

variable (V : Viewer A F) {P : Post G ι} {x : F} {u : Cut S}
  {α : Type*} [MulAction Sym α] {z : α}

theorem d_eval (p : Apart z P) (d : Apart z x) :
    Apart z (V.eval P x) :=
  (p.prod d).map (fun t => V.eval t.1 t.2) (fun _ => V.eval_smul ..)

theorem d_slot (hz : Supported z) (j X) : Apart z (V.slot j X) :=
  hz.apart (fun _ _ => V.smul_slot ..)

/-! Constant from unit cut. -/

def coeff (u : Cut S) : (S.pred Mat.one)ᵒᵈ :=
  OrderDual.toDual (Cut.shadow (.single 0) u)

/-- Constant predicate family. -/
def constant (u : Cut S) : F :=
  F.scalar 0 ⊓ V.ext.inc (coeff u)

theorem constant_place (c : (S.pred Mat.one)ᵒᵈ) :
    constant V (Cut.place (.single 0) (OrderDual.ofDual c)) = F.scalar 0 ⊓ V.ext.inc c := by
  rw [constant, coeff, Cut.shadow_place]
  rfl

private theorem d_coeff (d : Apart z u) : Apart z (coeff u) :=
  d.mono fun _ h su => show Supports _ (Cut.shadow ..) from su.shadow h _

private theorem d_inc (d : Apart z u) : Apart z (V.ext.inc (coeff u)) :=
  (d_coeff d).map _ fun _ => V.ext.inc_smul ..

theorem d_constant (d : Apart z u) : Apart z (constant V u) :=
  d_inf (d_free d.supported_left) (d_inc V d)

theorem eval_constant (hu : Ivl.unit.Has u) (d : Apart P u) :
    V.eval P (constant V u) = amp (P.box A) u := by
  let c := Cut.shadow (.single 0) u
  have dc : Apart P c := d_coeff d
  rw [constant, V.eval_inf (d_free d.supported_left) (d_inc V d), V.eval_free]
  rw [sup_eq_right.mpr (V.has ..).1]
  refine (V.eval_ext dc).trans ?_
  dsimp only [c]
  rw [Cut.place_shadow (Cut.le_place_top.mp hu.2), amp_eq]

variable {V} {i : Bool} {J : Set F}

theorem Horizontal.mem_constant (hs : Horizontal V i J) (u) : constant V u ∈ J :=
  hs.ext _

/-! Seen cuts. -/

/-- An evaluation of a member apart from the post. -/
def Seen (V : Viewer A F) (J : Set F) (P : Post G ι) (X : Cut S) : Prop :=
  ∃ x ∈ J, Apart P x ∧ X = V.eval P x

namespace Seen

variable {X Y : Cut S}

theorem intro (hx : x ∈ J) (d : Apart P x) : Seen V J P (V.eval P x) :=
  ⟨_, hx, d, rfl⟩

theorem has (hx : Seen V J P X) : (P.box A).Has X := by
  obtain ⟨_, _, _, rfl⟩ := hx
  exact V.has ..

theorem sup (H : Straight V i J) (hx : Seen V J P X) (hy : Seen V J P Y) :
    Seen V J P (X ⊔ Y) := by
  obtain ⟨x, hx, dx, rfl⟩ := hx
  obtain ⟨y, hy, dy, rfl⟩ := hy
  exact ⟨_, H.toHorizontal.inf hx hy, d_inf dx dy, (V.eval_inf dx dy).symm⟩

theorem inf (H : Straight V i J) (hx : Seen V J P X) (hy : Seen V J P Y) :
    Seen V J P (X ⊓ Y) := by
  obtain ⟨x, hx, dx, rfl⟩ := hx
  obtain ⟨y, hy, dy, rfl⟩ := hy
  exact ⟨_, H.toHorizontal.sup hx hy, d_sup dx dy,
    (V.eval_sup dx dy (H.int hx) (H.int hy)).symm⟩

theorem of_amp (H : Straight V i J) (hu : Ivl.unit.Has u) (d : Apart P u) :
    Seen V J P (amp (P.box A) u) :=
  ⟨_, H.toHorizontal.mem_constant _, d_constant V d, (eval_constant V hu d).symm⟩

end Seen

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
