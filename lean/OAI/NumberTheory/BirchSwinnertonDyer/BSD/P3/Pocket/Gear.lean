module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Arena
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sheet

/-!
# Parameters, and interpreting shapes

Fix the active axis list and spectator widths. Our shapes give actual
(uncoloured) stars; the path criterion guarantees mask inclusion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket

open Stars Raw Common

structure Gear where
  C : P4.Context
  S : Finset Nat.Primes
  M : FRep (GalS ℚ S)
  V : Finset ℝ
  D : Sheet C
  axes : (V : Set ℝ) ⊆ C.model.axes
  b : ℝ
  bp : 0 < b
  width : ∀ i ∈ V, D.width i = b
  L : ℝ
  lp : 1 ≤ L
  reach : L ≤ Node.reach S

namespace Gear
variable (g : Gear)

abbrev node := Node.glob g.S
abbrev slot := Wheel g.C g.node
abbrev station := (rational g.S).M g.M

def field (fee : ℝ) (pool : Set Window) : Fielding := ⟨g.V,g.b,g.L,fee,pool⟩

structure Live (T : Shape) : Prop where
  sub : T.face ⊆ g.V
  root : T.root ∈ T.face

structure Sharp (T : Shape) : Prop extends g.Live T where
  short : T.Short g.L

end Gear

variable {T U : Shape} {g : Gear} {fee : ℝ} {pool : Set Window}

theorem Fielding.Live.works (h : (g.field fee pool).Live T) :
    g.Live T :=
  ⟨h.sub,h.root⟩

theorem Fielding.Ok.sharp {d : ℝ} (h : (g.field fee pool).Ok T d) :
    g.Sharp T :=
  ⟨h.toLive.works,h.short WithTop.coe_ne_top⟩

namespace Shape

abbrev star (T : Shape) (r : T.root ∈ T.face) : Spokes :=
  ⟨T.face,T.root,r,fun i _ => T.w i⟩

variable {r : T.root ∈ T.face} {s : U.root ∈ U.face}
  {x : Box ℝ Raw.G} {i : ℝ}

theorem star_leaf : (T.star r).Leaf i ↔ i ∈ T.leaves := and_comm.trans mem_leaves.symm

theorem star_set (r : T.root ∈ T.face) (i : ℝ) (v : Window) :
    (T.set i v).star r = (T.star r).setWind i (fun _ => v) := by
  refine Aster.ext rfl rfl ?_
  funext j
  obtain rfl|n := eq_or_ne j i
  · rw [Aster.setWind_wind_self]
    simp
  · rw [Aster.setWind_wind_of_ne _ n]
    simp [n]

open Real

private def cost (x : Box ℝ Raw.G) (i : ℝ) := exp (x.t i) * x.a i

private theorem mask :
    x ∈ (T.star r).mask ↔
      (∀ i ∈ T.face, 0 < cost x i) ∧
      (∀ i ∈ T.leaves, cost x i + cost x T.root < T.height x.t i) := by
  refine and_congr (forall₂_congr fun i _ => ?_) (forall_congr' fun i => ?_)
  · exact (mul_pos_iff_of_pos_left (exp_pos _)).symm
  · rw [star_leaf]
    refine imp_congr_right fun _ => ?_
    simp only [cost,height,lag]
    rw [← mul_lt_mul_iff_right₀ (exp_pos (x.t i)), mul_add, ← mul_assoc,
      ← exp_add, add_sub_cancel]

theorem pos_mask (h : x ∈ (T.star r).mask) : T.Pos x.t := by
  obtain ⟨p,a⟩ := mask.mp h
  exact fun i hi => (mul_pos_iff_of_pos_left (exp_pos _)).mp
    ((add_pos (p _ (leaf_mem hi)) (p _ r)).trans (a i hi))

/-- Path domination is sufficient (including if the new root is also
an old leaf). -/
theorem Path.le (p : T.Path U) : T.star r ≤ U.star s := by
  refine ⟨p.sub, fun x hx => mask.mpr ?_⟩
  obtain ⟨c,a⟩ := mask.mp hx
  have rr := p.sub r
  refine ⟨fun i hi => c i (p.sub hi), fun i hi => lt_of_lt_of_le ?_ (p.pays _ (pos_mask hx) i hi)⟩
  have mi := p.sub (leaf_mem hi)
  by_cases cr : T.root = U.root
  · have n := cr ▸ leaf_ne hi
    rw [cr, high_root, high_eq n, zero_add]
    exact a i (mem_leaves.mpr ⟨n,mi⟩)
  rw [high_eq cr]
  have ar := a _ (mem_leaves.mpr ⟨cr,rr⟩)
  obtain rfl|n := eq_or_ne i U.root
  · rw [high_root, add_zero, add_comm]
    exact ar
  · rw [high_eq n]
    linarith only [ar, c _ s, a i (mem_leaves.mpr ⟨n,mi⟩)]

end Shape

namespace Gear

theorem Live.valid (h : g.Live T) :
    (g.node.base g.C.model.axes).Valid (T.star h.root) :=
  ⟨fun _ m => g.axes (h.sub m), fun _ => Palette.const ..⟩

theorem Sharp.ok (h : g.Sharp T) :
    g.node.Ok g.C.model.axes (T.star h.root) := by
  refine ⟨h.toLive.valid, fun i hi => ?_⟩
  obtain ⟨a,b,f,k⟩ := h.short i (Shape.star_leaf.mp hi)
  exact ⟨a,b,f.trans_le g.reach,fun _ => k⟩

abbrev Sharp.slot (h : g.Sharp T) : g.slot := ⟨_,h.ok⟩

end Gear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
