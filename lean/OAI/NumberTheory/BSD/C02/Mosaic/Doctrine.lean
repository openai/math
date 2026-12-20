module

public import OAI.NumberTheory.BSD.C02.Mosaic.Projection
public import OAI.NumberTheory.BSD.Cat.Cyl.API

/-!
# Tensor doctrine on mixed points

We verify the cylinder axioms of tensor reconstruction. The key
observation is that distributing the tensor product of the partial
graph of an arrow with a mixed point gives the partial graph of the
corresponding arrow tensored with identity. This was reduced in
`Shear` to the row law that tensor respects rational mixes. Both
naturality conditions then follow by elementary lattice constructions
with partial graphs.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open HeckeWeil.AR Shape

namespace Tiles
variable {F : Frame} (T : Tiles F) {x y z : Shape F}

section
variable [T.Bounds] [T.Projective] [T.Mixing]

theorem pull_id (p : T.Pt x) : T.pull (identity x) p = p := by
  apply T.enc_injective
  ext
  simp [T.enc_pull]

theorem pull_seq (f : Hom x y) (g : Hom y z) (r : T.Pt z) :
    T.pull (seq f g) r = T.pull f (T.pull g r) := by
  apply T.enc_injective
  ext
  simp [T.enc_pull, Assign.run_seq]

theorem pull_zero (q : T.Pt y) : T.pull (0 : Hom x y) q = ⊤ := by
  apply T.enc_injective
  ext
  simp [T.enc_pull]

theorem pull_sub (f g : Hom x y) (q : T.Pt y) :
    T.pull f q ⊓ T.pull g q ≤ T.pull (f-g) q := by
  rw [← T.enc_le, T.enc_inf, T.enc_pull, T.enc_pull, T.enc_pull]
  rintro s ⟨a,b⟩
  rw [Submodule.mem_comap, map_sub, LinearMap.sub_apply]
  exact Submodule.sub_mem _ a b

theorem push_move {e : Inc x y} (he : e.Onto) (p : T.Pt x) :
    T.push e.hom p = T.move he p := by
  rw [← T.enc_eq, T.enc_push, T.enc_move]

theorem push_seq (f : Hom x y) (g : Hom y z) (p : T.Pt x) :
    T.push (seq f g) p = T.push g (T.push f p) :=
  eq_of_forall_ge_iff fun r => by rw [T.gc, T.gc, T.gc, T.pull_seq]

variable [T.Volume] [T.Standard] [T.MixVol]

@[implicit_reducible]
def doctrine : ShaFiniteness.Doctrine (seed F) where
  Cut := T.Pt
  le_inf := le_inf_iff
  pull := T.pull
  push := T.push
  gc := T.gc
  pull_id _ q := by
    change _ ≤ T.pull (identity _) q ↔ _
    rw [T.pull_id]
  pull_comp g f _ q := by
    change _ ≤ T.pull (seq f g) q ↔ _
    rw [T.pull_seq]
  pull_zero _ q := by
    rw [T.pull_zero]; exact le_top
  pull_sub := T.pull_sub
  wt := len
  wt_mono := fun h => len_mono h
  wt_bot _ := T.len_bot
  wt_push := T.len_push

theorem strict : T.doctrine.Strict := by
  intro x p q h e
  change T.Pt x at p q
  by_contra hn
  exact (strictMono_len (lt_of_le_not_ge h hn)).ne e

theorem small : T.doctrine.Small := fun _ => inferInstance

end

/-- Laws required of tensor on the generic lattice. -/
class Rectangle (T : Tiles F) [T.Volume] [T.Tensor] : Prop where
  meet {a b I J} (p p' : T.row a I) (q q' : T.row b J) :
    Tensor.op (p ⊓ p') (q ⊓ q') = Tensor.op p q ⊓ Tensor.op p' q'
  rate {a b I J} (p : T.row a I) (q : T.row b J) :
    T.rateRow (Tensor.op p q) = T.rateRow p * T.rateRow q

variable [T.Tensor] [T.Volume] [T.Rectangle]

theorem box_inf (p p' : T.Pt x) (q q' : T.Pt y) :
    T.box (p ⊓ p') (q ⊓ q') = T.box p q ⊓ T.box p' q' := by
  rw [box, box, box, ← T.join_inf]
  exact congrArg _ (funext fun _ => Rectangle.meet ..)

theorem box_mono {p p' : T.Pt x} {q q' : T.Pt y} (hp : p ≤ p') (hq : q ≤ q') :
    T.box p q ≤ T.box p' q' := by
  have h := T.box_inf p p' q q'
  rwa [inf_eq_left.mpr hp, inf_eq_left.mpr hq, eq_comm, inf_eq_left] at h

theorem len_box (p : T.Pt x) (q : T.Pt y) :
    len (T.box p q) = len p * len q := by
  rw [box,T.len_join,T.len_view,T.len_view]
  simp only [product,Rectangle.rate]
  erw [Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]


theorem distribute_inf (p p' : T.Pt (x.sum y)) (q q' : T.Pt z) :
    T.distribute (p ⊓ p') (q ⊓ q') = T.distribute p q ⊓ T.distribute p' q' := by
  unfold distribute
  rw [T.box_inf]
  exact (T.moveIso _).map_inf _ _

theorem distribute_mono {p p' : T.Pt (x.sum y)} {q q' : T.Pt z} (hp : p ≤ p') (hq : q ≤ q') :
    T.distribute p q ≤ T.distribute p' q' :=
  T.move_mono _ (T.box_mono hp hq)

variable [T.Bounds]

theorem intersection (p : T.Pt x) (q : T.Pt y) :
    T.box p ⊤ ⊓ T.box ⊤ q = T.box p q := by
  rw [← T.box_inf, inf_top_eq, top_inf_eq]

theorem eq_of_len {L : Type*} [ValLat L] [Strict L] {p q : L} (h : p ≤ q) (e : len p = len q) :
    p = q := by
  by_contra hn
  exact (strictMono_len (lt_of_le_of_ne h hn)).ne e

variable [T.Standard]

theorem box_bot (q : T.Pt y) : T.box (⊥ : T.Pt x) q = ⊥ :=
  (eq_of_len bot_le (by rw [T.len_bot,T.len_box,T.len_bot,zero_mul])).symm

theorem box_top : T.box (⊤ : T.Pt x) (⊤ : T.Pt y) = ⊤ :=
  eq_of_len le_top (by simp [T.len_box,T.len_top])

theorem unit_top : T.unit = ⊤ := by
  have h := congrArg len (T.move_rightUnit (⊤ : T.Pt (Shape.unit F)))
  rw [T.len_move,T.len_box] at h
  exact eq_of_len le_top (by simpa only [T.len_top,Shape.mass_unit,one_mul] using h)

variable [T.Mixing] [T.MixTensor]

theorem distribute_graph (f : Hom x y) (p : T.Pt x) (q : T.Pt z) :
    T.distribute (T.graph f p) q = T.graph (cross f (identity z)) (T.box p q) := by
  rw [graph,T.distribute_shear,T.distribute_pair,T.box_bot]
  rfl

variable [T.Projective]

theorem box_pull (f : Hom x y) (q : T.Pt y) :
    T.box (T.pull f q) ⊤ = T.pull (cross f (identity z)) (T.box q ⊤) := by
  apply T.graph_injective (cross f (identity z))
  have h := T.distribute_inf (T.graph f ⊤) (T.pair ⊤ q) (⊤ : T.Pt z) ⊤
  rw [← T.graph_pull, inf_idem, T.distribute_graph, T.distribute_graph,
    T.distribute_pair, T.box_top, ← T.graph_pull] at h
  exact h

theorem box_push_le (f : Hom x y) (p : T.Pt x) (q : T.Pt y) (r : T.Pt z)
    (h : T.push f p ≤ q) :
    T.push (cross f (identity z)) (T.box p r) ≤ T.box q r := by
  rw [T.push_le] at h ⊢
  rw [← T.distribute_graph, ← T.distribute_pair]
  exact T.distribute_mono h le_rfl

omit [T.Volume] [T.Rectangle] [T.Standard] [T.MixTensor] in
theorem push_braid (p : T.Pt x) (q : T.Pt y) :
    T.push (Inc.braid x y).hom (T.box p q) = T.box q p :=
  (T.push_move (.braid x y) _).trans (T.move_braid p q)

theorem box_push_le' (f : Hom x y) (p : T.Pt x) (q : T.Pt y) (r : T.Pt z)
    (h : T.push f p ≤ q) :
    T.push (cross (identity z) f) (T.box r p) ≤ T.box r q := by
  rw [← T.push_braid p r, ← T.push_seq, ← Inc.braid_nat, T.push_seq, ← T.push_braid q r]
  exact (T.gc _).monotone_l (T.box_push_le _ _ _ _ h)

omit [T.MixTensor] in
theorem right_assoc (p : T.Pt x) :
    T.push (Inc.assoc x y z).hom (T.box (T.box p ⊤) ⊤) = T.box p ⊤ := by
  rw [T.push_move (.assoc x y z), T.move_assoc, T.box_top]

omit [T.MixTensor] in
theorem right_unit (p : T.Pt x) :
    T.push (Inc.rightUnit x).hom (T.box p ⊤) = p := by
  rw [T.push_move (.rightUnit _), ← T.unit_top, T.move_rightUnit]

omit [T.Standard] [T.MixTensor] in
theorem rectangle (p : T.Pt x) (q : T.Pt y) :
    len (T.box p ⊤ ⊓ T.push (Inc.braid y x).hom (T.box q ⊤)) = len p * len q := by
  rw [T.push_braid,T.intersection,T.len_box]

omit [T.Standard] [T.Mixing] [T.MixTensor] [T.Projective] in
theorem box_inf_top (p p' : T.Pt x) :
    T.box (p ⊓ p') (⊤ : T.Pt y) = T.box p ⊤ ⊓ T.box p' ⊤ := by
  rw [← T.box_inf, inf_idem]

variable [T.MixVol]

theorem two {L : Type*} [Preorder L] {p q : L} (h : p=q) : p ≤ q ∧ q ≤ p := ⟨h.le,h.ge⟩

@[implicit_reducible]
def cylinders : T.doctrine.Cyl where
  right _ _ p := T.box p ⊤
  mono _ := fun h => T.box_mono h le_rfl
  bot _ _ := (T.box_bot _).le
  top _ _ := T.box_top.ge
  inf _ _ p q := two (T.box_inf_top p q)
  pre _ _ _ f q := two (T.box_pull f q)
  natural g _ p := T.box_push_le' g _ _ p le_top
  assoc _ _ _ p := two (T.right_assoc p)
  right_unit p := two (T.right_unit p)
  vol_unit := T.len_top.trans Shape.mass_unit
  rectangle p q := T.rectangle p q

end Tiles
end OAI.NumberTheory.BSD.C02.Mosaic
