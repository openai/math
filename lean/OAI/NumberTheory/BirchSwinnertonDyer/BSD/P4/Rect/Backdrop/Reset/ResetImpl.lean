module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gear.Wheel.Ratchet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Cog

/-!
# The reset maps

This is a wheel undo, at the distinguished axis supplied with a leg of
multiplicity one; the witness of sufficient length is exactly the width
condition of the span. So this fits in every thickness at least one,
including after admissible narrowings.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Reset

open _root_.CategoryTheory CategoryTheory Log Gear
variable {C : Context}

section
variable {D : Backdrop C} {P Q : Pool C} {i : ℝ} {I : Slab} {a b : Seat} {j : ℕ}

private theorem erase (d : Drop i I a b) :
    ((D.cog b j).rest i).Warp ((D.cog a j).rest i) := by
  have mem {x} (hx : x ∈ ((D.cog b j).rest i).face) : x ∈ a.face ∧ x ∈ ({i} : Set ℝ)ᶜ := by
    obtain ⟨xb, ne⟩ := (Wheel.mem_face_trim ..).mp hx
    have h : x ∈ insert i a.face := d.face ▸ xb
    exact ⟨(Finset.mem_insert.mp h).resolve_left ne, ne⟩
  refine ⟨fun x hx => (Wheel.mem_face_trim ..).mpr (mem hx), fun x hx => ?_, le_rfl, fun _ _ => rfl⟩
  change (a.slab x).pack j ≤ (b.slab x).pack j
  rw [d.fixed x (mem hx).1]

private theorem ratchet (d : Drop i I a b) (ok : D.Span P Q i I b) (hj : 0 < j) :
    Wheel.Ratchet (D.cog a j) (D.cog b j) i (D.base i) (I.pack 1) Q.active where
  roll := ⟨D.warp d.le le_rfl, D.cog_valid (ok.of_le d.le).here j, D.cog_valid ok.here j⟩
  rev := erase d
  fresh := d.fresh
  mem := d.mem
  base := rfl
  long := Slab.long ok.pos ok.long
  cut := Slab.pack_le d.cover hj
  axes := Q.active_subset
  apart := ok.spare.symm
  infinite := supply Q

end

private abbrev back (D : Backdrop C) (Q : Pool C) (i : ℝ) (I : Slab) (a b : Seat) (j : ℕ) :=
  Wheel.undo (D.cog a j) (D.cog b j) i (D.base i) (I.pack 1) Q.active

private structure Copy where
  arrow {C : Context} (D : Backdrop C) (Q : Pool C) (i : ℝ) (I : Slab)
    (a b : Seat) (j : ℕ) : D.tabQ b j ⟶ D.tabQ a j
  eqn {C : Context} (D : Backdrop C) (Q i I a b j) :
    arrow D Q i I a b j = (payQ C).map ((D.tab b j).res _ ≫
      back D Q i I a b j ≫ (D.cog a j).gear.res (D.tab a j))

private noncomputable opaque load : Copy := {
  arrow D Q i I a b j := (payQ _).map ((D.tab b j).res (D.cog b j).gear ≫
    back D Q i I a b j ≫ (D.cog a j).gear.res (D.tab a j))
  eqn _ _ _ _ _ _ _ := rfl
}

public noncomputable def arrow (D : Backdrop C) (Q : Pool C) (i : ℝ) (I : Slab)
    (a b : Seat) (j : ℕ) : D.tabQ b j ⟶ D.tabQ a j := load.arrow D Q i I a b j

section
variable {D : Backdrop C} {P Q : Pool C} {i : ℝ} {I : Slab} {a b a' b' : Seat} {j j' : ℕ}

public theorem over (d : Drop i I a b) (ok : D.Span P Q i I b) (hj : 0 < j) :
    (arrow D Q i I a b j).over (C.inBlockQ (D.foot b.face ∪ Q.active)) := by
  have h := ratchet d ok hj
  rw [arrow, load.eqn]
  unfold tabQ
  rw [tab_formula, tab_formula, h.roll.right.gear.res_id, h.roll.left.gear.res_id,
    Category.id_comp, Category.comp_id]
  exact fun _ _ => (C.mem_inBlockQ _).mpr (h.over ..)

public theorem retract (d : Drop i I a b) (ok : D.Span P Q i I b) (hj : 0 < j) :
    D.dial a j D b j ≫ arrow D Q i I a b j = 𝟙 _ := by
  have h := ratchet d ok hj
  rw [arrow, load.eqn, dial]
  unfold tabQ
  rw [tab_formula, tab_formula, h.roll.right.gear.res_id, h.roll.left.gear.res_id,
    Category.id_comp, Category.comp_id]
  exact ((payQ C).map_comp ..).symm.trans
    ((congrArg _ h.retract).trans ((payQ C).map_id _))

public theorem natural (d : Drop i I a b) (e : Drop i I a' b') (h : a ≤ a') (k : b ≤ b')
    (ok : D.Span P Q i I b') (hj : 0 < j') (le : j' ≤ j) :
    arrow D Q i I a b j ≫ D.dial a j D a' j' =
    D.dial b j D b' j' ≫ arrow D Q i I a' b' j' := by
  have x := ratchet d (ok.of_le k) (hj.trans_le le)
  have y := ratchet e ok hj
  unfold arrow dial
  rw [load.eqn, load.eqn]
  unfold tabQ
  rw [tab_formula, tab_formula, tab_formula, tab_formula]
  simp only [x.roll.right.gear.res_id, x.roll.left.gear.res_id,
    y.roll.right.gear.res_id, y.roll.left.gear.res_id, Category.id_comp, Category.comp_id]
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (x.natural y (D.warp h le) (D.warp k le))

end

variable {ι : Type} {u : ι → ℝ} {D : ι → Backdrop C} {a b : ι → Seat}
variable {P Q : ι → Pool C} {x : ι → ℝ} {I : ι → Slab} {j : ℕ}

public theorem fare (h : Frozen u D) (g : Seat.Frozen C u b)
    (d : ∀ i, Drop (x i) (I i) (a i) (b i)) (finite : (Set.range I).Finite)
    (ok : ∀ i, (D i).Span (P i) (Q i) (x i) (I i) (b i)) (hj : 0 < j) :
    (cold C).Good (.basic u)
      (VP.matrices fun i => arrow (D i) (Q i) (x i) (I i) (a i) (b i) j) := by
  have r (i) := ratchet (d i) (ok i) hj
  simp_rw [arrow, load.eqn]
  unfold tabQ
  rw [show @tab C = fun d s n => (d.cog s n).gear from
    funext fun _ => funext fun _ => funext fun _ => tab_formula ..]
  simp_rw [(r _).roll.right.gear.res_id, (r _).roll.left.gear.res_id,
    Category.id_comp, Category.comp_id]
  exact (aCold C).map_good (Wheel.good_undo (h.cog (g.drop d) _) (h.cog g _) r
    ((finite.image (Slab.pack · 1)).subset (Set.range_subset_iff.mpr fun i =>
      ⟨_, Set.mem_range_self i, rfl⟩)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Reset
