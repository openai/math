module

public import OAI.NumberTheory.BSD.C05.Initial.Kit

/-!
# Layout and shading

The shading side of the kit: on a layout, shards matched to pair walls
give a screen. The tangent calculation uses that face supports are
exactly the positive pair walls.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.C05.Initial

open Paints MRP Term

/-- An assignment of left/right axes to each position in each block. -/
structure Layout (P : Type) where
  s : Scope
  e (b : Bool) : P ⊕ P ≃ idx s b

namespace Layout

variable {P : Type} (L : Layout P)

theorem exists_layout [Finite P] : Nonempty (Layout P) := by
  classical
  let := Fintype.ofFinite (P ⊕ P)
  let n := Fintype.card (P ⊕ P)
  let s : Scope := fun _ => (Finset.range n).map
    ⟨fun i => (i,0), fun _ _ h => congrArg Prod.fst h⟩
  exact ⟨s, fun b => Fintype.equivOfCardEq (by simp [idx,s,n])⟩

def left (b : Bool) (i : P) := L.e b (.inl i)
def right (b : Bool) (i : P) := L.e b (.inr i)

theorem distinct (b i j) : L.left b i ≠ L.right b j :=
  fun h => by cases (L.e b).injective h

variable (t : Rec P)

def tint (b : Bool) : Tint P (idx L.s b) :=
  ⟨L.e b, fun i => t.left (b,i), fun i => t.right (b,i)⟩

theorem compat {π} (h : t.Compat (duplicate π)) (b) :
    (L.tint t b).Compat π := fun i => h (b,i)

variable (π : Equiv.Perm P)

def col (b : Bool) (i : P) := Col.pair (L.left b i) (L.right b (π i))

def fence (b : Bool) (i : P) : DWall (idx L.s) := ⟨b, (L.col π b i).wall 0⟩

theorem vec_col (b i) :
    (L.col π b i).vec ℝ = (L.tint t b).p π i := by
  rw [col, Col.vec_pair (L.distinct b i _), Col.vec_axis, Col.vec_axis]
  unfold Tint.p
  congr 2 <;> exact Subsingleton.elim ..

theorem vec_wall (b i) :
    (((L.col π b i).wall 0).col.vec ℝ = (L.tint t b).p π i) ∨
    (((L.col π b i).wall 0).col.vec ℝ = -(L.tint t b).p π i) := by
  rw [← L.vec_col]
  rcases Wall.col_parallel (L.col π b i) 0 with h|h <;> simp [h, Col.vec_neg]

variable [Fintype P]

structure Matched (z : Shard (idx L.s)) : Prop where
  neg : z.neg = ∑ i : Bool × P, if t.left i then 0 else (L.fence π i.1 i.2).single 1
  face (b w) : w ∈ (z.face b).support ↔ ∃ i, t.left (b,i) = true ∧ (L.col π b i).wall 0 = w

def border : Border (idx L.s) (probe P) := fun b => (L.tint t b).cell

theorem center : (L.border t).A = backdrop _ 4 := rfl

theorem ray : (L.border t).C.push (1 : (tone P).Swatch) = backdrop _ (tintSq P) :=
  funext fun b => (L.tint t b).push_C

theorem tr (h : t.Compat (duplicate π)) :
    (1 : (tone P).Swatch) ⬝ₘ (L.border t).D = diagonal t := by
  rw [Paint.dot_one_left, diagonal, temp]
  change ∑ b : Bool, (L.tint t b).cell.D.trace = _
  simp_rw [fun b => Tint.trace_D _ (L.compat t h b)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Fintype.sum_prod_type]
  congr 1
  simp [axesCount]
  ring

namespace Matched

private theorem weight_sum {ι : Bool → Type} {I : Type} [Fintype I]
    (p : I → DWallPos ι) :
    (∑ i, p i).weight = ∑ i, (p i).weight :=
  map_sum (⟨⟨DWallPos.weight,DWallPos.weight_zero⟩,DWallPos.weight_add⟩ :
    DWallPos ι →+ DWidth ι) p Finset.univ

variable {L t π} {z : Shard (idx L.s)} (hz : L.Matched t π z)
include hz

private theorem neg_weight (b) :
    z.neg.weight b = ∑ i ∈ Finset.univ.filter (fun i => (L.tint t b).left i = false),
      Herm.outer ((L.tint t b).p π i) := by
  rw [hz.neg, weight_sum, Finset.sum_apply]
  simp only [apply_ite DWallPos.weight, DWallPos.weight_zero, DWall.weight_single _ one_pos.le,
    one_smul, ite_apply, Pi.zero_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fence, DWall.cost_mk, DWidth.single, Pi.single_eq_same, Wall.sq_wall,
      Col.sq_eq, L.vec_col t]
    rw [show (L.tint t b).left i = t.left (b,i) from rfl]
    cases t.left (b,i) <;> rfl
  · intro b' _ h
    exact Finset.sum_eq_zero fun _ _ => by split; rfl; exact DWall.cost_ne _ h.symm
  · simp

theorem slope (h : t.Compat (duplicate π))
    (hp : z.leaf.face.val.PD ((L.border t).A + z.leaf.width)) (b) :
    (L.border t).slope z.leaf b = Sep.permForm π := by
  let f := z.face b
  let x := L.tint t b
  have eq : x.cell.A + z.leaf.width b = x.width π := by
    change _ + -z.neg.weight b = _
    rw [hz.neg_weight]
    rfl
  have pd : f.PD (x.cell.A + z.leaf.width b) := hp b
  change x.cell.faceSlope f (z.leaf.width b) = _
  rw [Cell.faceSlope, eq]
  rw [eq] at pd
  refine x.slope π _ (L.compat _ h b) ?_ ?_ pd
  · intro i hi
    have u := (f.isTangent_tangent ℝ).orth _ ((hz.face b _).mpr ⟨i,hi,rfl⟩)
    rcases L.vec_wall t π b i with hv|hv <;> simpa only [hv, Matrix.mulVec_neg, neg_eq_zero] using u
  · intro v hv
    apply (f.isTangent_tangent ℝ).exists_mulVec_transpose_of_orth
    intro w hw
    obtain ⟨i,hi,rfl⟩ := (hz.face b _).mp hw
    rw [dotProduct_comm]
    rcases L.vec_wall t π b i with e|e
    · rw [e]; exact hv i hi
    · rw [e, neg_dotProduct, neg_eq_zero]; exact hv i hi

end Matched

theorem shade {S : Type} (π : S → Equiv.Perm P) (p : Patch (idx L.s) (Reel.CompatWith π))
    (h : ∀ i, L.Matched t (π i.val) (p.shard t i)) :
    Nonempty {a // Reel.CompatWith π t a} → Nonempty (Shading p t) := by
  rintro ⟨i⟩
  exact ⟨L.border t, L.center _, L.ray _, L.tr t _ i.property,
    fun j => (h j).slope j.property⟩

end Layout
end OAI.NumberTheory.BSD.C05.Initial
