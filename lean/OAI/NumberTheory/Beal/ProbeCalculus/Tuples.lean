module

public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
import OAI.NumberTheory.Beal.Cone.Geometry

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

section Prod

variable {X Y : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {z : W.Val (fun i => X i × Y i)}

theorem World.sees_left {R : Read L A} :
    W.Sees (R.left B) z ↔
      W.Assigns (fun i => (A i).prod (B i)) z ∧ W.Sees R (fun i w => (z i w).1) :=
  sees_comap (.of_forall fun _ => Env.local_fst)

theorem World.sees_right {S : Read L B} :
    W.Sees (S.right A) z ↔
      W.Assigns (fun i => (A i).prod (B i)) z ∧ W.Sees S (fun i w => (z i w).2) :=
  sees_comap (.of_forall fun _ => Env.local_snd)

@[expose] def Read.prod (R : Read L A) (S : Read L B) :
    Read L (fun i => (A i).prod (B i)) :=
  R.left B ⊔ S.right A

theorem World.sees_prod {R : Read L A} {S : Read L B} :
    W.Sees (R.prod S) z ↔ W.Sees R (fun i w => (z i w).1) ∧ W.Sees S (fun i w => (z i w).2) := by
  rw [Read.prod, sees_sup, sees_left, sees_right]
  constructor
  · exact fun h => ⟨h.1.2, h.2.2⟩
  · rintro ⟨h, k⟩
    have hz := assigns_prod (z := z) |>.mpr ⟨h.assigns, k.assigns⟩
    exact ⟨⟨hz, h⟩, ⟨hz, k⟩⟩

theorem Read.prod_cost (R : Read L A) (S : Read L B) :
    (R.prod S).cost = R.cost + S.cost :=
  cost_prod R S

theorem Read.prod_tap_id (a : Plane) :
    (tap a (fun _ => id) : Read L A).prod (tap a (fun _ => id) : Read L B) =
      tap a (fun _ => id) := by
  refine Read.ext fun W z hz => ?_
  rw [World.sees_prod, World.sees_tap, World.sees_tap, World.sees_tap]
  constructor
  · exact fun h => ⟨hz, h.1.2.pair h.2.2⟩
  · intro h
    obtain ⟨h₁, h₂⟩ := World.assigns_prod.mp hz
    exact ⟨⟨h₁, h.2.map (fun _ => Prod.fst)⟩, ⟨h₂, h.2.map (fun _ => Prod.snd)⟩⟩

theorem Read.cost_tap_id_prod (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => (A i).prod (B i))).cost =
      (tap a (fun _ => id) : Read L A).cost + (tap a (fun _ => id) : Read L B).cost := by
  rw [← prod_tap_id, prod_cost]

end Prod
section Pi

variable {κ : Type} [Fintype κ] {X : κ → ι → Type}
variable [∀ j i, Finite (X j i)] [∀ j i, Nonempty (X j i)]
variable {A : ∀ j i, Env (X j i)}

@[expose] def Read.pi (R : ∀ j, Read L (A j)) :
    Read L (fun i => Env.pi (fun j => A j i)) :=
  Finset.univ.sup (fun j => (R j).comap (fun _ x => x j))

theorem World.sees_pi {R : ∀ j, Read L (A j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Sees (Read.pi R) x ↔ ∀ j, W.Sees (R j) (fun i w => x i w j) := by
  have hloc (j) : ∀ᶠ i in u, (Env.pi (fun j => A j i)).Local (A j i) (fun x => x j) :=
    .of_forall fun _ _ _ _ h => h j
  rw [Read.pi, sees_finset_sup]
  constructor
  · exact fun h j => ((sees_comap (hloc j)).mp (h.2 j (Finset.mem_univ j))).2
  · intro h
    have hx := assigns_pi (x := x) |>.mpr fun j => (h j).assigns
    exact ⟨hx, fun j _ => (sees_comap (hloc j)).mpr ⟨hx, h j⟩⟩

theorem Read.pi_cost (R : ∀ j, Read L (A j)) :
    (pi R).cost = ∑ j, (R j).cost :=
  cost_pi R

theorem Read.pi_tap_id (a : Plane) :
    pi (fun j => (tap a (fun _ => id) : Read L (A j))) = tap a (fun _ => id) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_pi, World.sees_tap, World.at_pi]
  constructor
  · exact fun h => ⟨hx, fun j => (World.sees_tap.mp (h j)).2⟩
  · exact fun h j => World.sees_tap.mpr ⟨World.assigns_pi.mp hx j, h.2 j⟩

theorem Read.cost_tap_id_pi (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => Env.pi (fun j => A j i))).cost =
      ∑ j, (tap a (fun _ => id) : Read L (A j)).cost := by
  rw [← pi_tap_id, pi_cost]

end Pi

theorem Read.cost_tap_id_atom_up {I : Sector} {X : Type} [Finite X] [Nonempty X]
    {h : ℝ} (hh : 0 ≤ h) :
    (tap (up h) (fun _ => id) : Read L (fun _ => Env.atom I X)).cost =
      Asymptotic.const u (I.mass * h * Real.log (Nat.card X)) := by
  simp [cost_tap_atom, Asymptotic.mk_const, hh]

end OAI.NumberTheory.Beal.ProbeCalculus
