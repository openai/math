module

public import OAI.NumberTheory.Langlands.TensorPP.ArrayPortPP
public import OAI.NumberTheory.Langlands.PacketArray
import OAI.NumberTheory.Langlands.PP.IsoMore

/-!
# Rectangles on array products

Tensoring two array predicates, then identifying the two tensor axes to the product array,
is the same as extending each predicate by its base-axis cylinder port then taking rectangle
in the intrinsic array sense.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace ArithmeticIntersections.Packet.Mat

variable {C : Ac} (F G H : AF Mat C) {a b : Mat}

/-- Collect a family of maps into array coordinates. -/
def gather {X : C} (f : Idx a → Mor X (F one)) : Mor X (F a) :=
  ∑ i, f i ≫ₐ F.map (iota i)

@[simp] theorem gather_pr {X : C} (f : Idx a → Mor X (F one)) (i : Idx a) :
    gather F f ≫ₐ F.map (pr i) = f i := by
  simp [gather, Mor.sum_seq, ← F.map_seq, apply_ite]

variable [Tensor C] (e : IsoA (F one ⊗ₒ G one) (H one))

def packHom : Mor (F a ⊗ₒ G b) (H (prod a b)) :=
  gather H (prodCases fun i j => F.map (pr i) ⊗ₐ G.map (pr j) ≫ₐ e.hom)

def packInv : Mor (H (prod a b)) (F a ⊗ₒ G b) :=
  gather (F.seq (tRight (G b))) (fun i =>
    gather (G.seq (tLeft (F one))) (fun j =>
      H.map (pr (pair i j)) ≫ₐ e.inv))

theorem packHom_pr (i : Idx a) (j : Idx b) :
    packHom F G H e ≫ₐ H.map (pr (pair i j)) =
      F.map (pr i) ⊗ₐ G.map (pr j) ≫ₐ e.hom := by
  rw [packHom, gather_pr]; rfl

theorem packInv_pr (i : Idx a) (j : Idx b) :
    packInv F G H e ≫ₐ F.map (pr i) ⊗ₐ G.map (pr j) =
      H.map (pr (pair i j)) ≫ₐ e.inv := by
  rw [← wr_seq_wl, ← Mor.seq_assoc]
  change (packInv .. ≫ₐ (F.seq (tRight (G b))).map _) ≫ₐ (G.seq (tLeft (F one))).map _ = _
  rw [packInv, gather_pr, gather_pr]

theorem ext_tpr {X} {f g : Mor X (F a ⊗ₒ G b)}
    (h : ∀ i j, f ≫ₐ F.map (pr i) ⊗ₐ G.map (pr j) =
      g ≫ₐ F.map (pr i) ⊗ₐ G.map (pr j)) : f = g := by
  refine ext_pr (F.seq (tRight (G b))) ?_
  intro i
  refine ext_pr (G.seq (tLeft (F one))) ?_
  intro j
  specialize h i j
  rw [← wr_seq_wl] at h
  rw [Mor.seq_assoc, Mor.seq_assoc]
  exact h

/-- Identification of tensor array axes to the product array. -/
def packIso (a b : Mat) : IsoA (F a ⊗ₒ G b) (H (prod a b)) where
  hom := packHom F G H e
  inv := packInv F G H e
  hom_inv := by
    refine ext_tpr F G fun i j => ?_
    rw [Mor.seq_assoc, packInv_pr, ← Mor.seq_assoc, packHom_pr]; simp
  inv_hom := by
    refine ext_pr H (prodCases fun i j => ?_)
    rw [Mor.seq_assoc, packHom_pr, ← Mor.seq_assoc, packInv_pr]; simp

theorem packIso_pr (i : Idx a) (j : Idx b) :
    (packIso F G H e a b).hom ≫ₐ H.map (pr (pair i j)) =
      F.map (pr i) ⊗ₐ G.map (pr j) ≫ₐ e.hom :=
  packHom_pr ..

end ArithmeticIntersections.Packet.Mat

namespace TensorPP

open ArithmeticIntersections.Packet Mat

variable {C : Ac.{0}} [Tensor C] {S : PP C} (T : TensorPP S.toRawPP)
  (F G H : AF Mat C) {a b : Mat}

omit [Tensor C] in
private theorem sum_le {ι : Type*} {X : C} {q p : S.pred X}
    (f : ι → Mor X X) (h : ∀ i, S.map (f i) q ≤ p) (s : Finset ι) :
    S.map (∑ i ∈ s, f i) q ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]; exact (S.map_add_le ..).trans (sup_le (h _) ih)

theorem le_array_cyl {X : C} (x : S.pred X) (q : S.pred (X ⊗ₒ G b)) :
    q ≤ T.cyl (G b) x ↔ ∀ j, S.map (X ◁ₐ G.map (pr j)) q ≤ T.cyl (G one) x := by
  constructor
  · exact fun h _ => (S.map_mono _ h).trans (T.cyl_nat ..)
  · intro h
    change S.pred (X ⊗ₒ G b) at q
    rw [← S.map_aid q]
    have htot : ∑ j, X ◁ₐ G.map (pr j) ≫ₐ X ◁ₐ G.map (iota j) = aid (X ⊗ₒ G b) :=
      total (G.seq (tLeft X)) b
    rw [← htot]
    refine sum_le _ (fun j => ?_) _
    rw [S.map_seq]
    exact (S.map_mono _ (h j)).trans (T.cyl_nat ..)

variable [QLinear C] (e : IsoA (F one ⊗ₒ G one) (H one))

private theorem along {d : Mat} (m : IsoA (F a ⊗ₒ G b) (H d))
    (c : Idx b → Mor d a) (hm : ∀ i j, m.hom ≫ₐ H.map (c j ≫ₐ pr i)
      = F.map (pr i) ⊗ₐ G.map (pr j) ≫ₐ e.hom)
    (x : S.pred (F a)) :
    (Finset.univ.inf fun j => S.pre (H.map (c j)) (T.arrayPort F H (.mk _ e) x))
      = S.map m.hom (T.cyl (G b) x) := by
  let l := liftRight F H e a
  have hl (j) : F a ◁ₐ G.map (pr j) ≫ₐ l.hom = m.hom ≫ₐ H.map (c j) := by
    refine ext_pr H fun i => ?_
    rw [Mor.seq_assoc, Mor.seq_assoc, ← H.map_seq, hm, liftRight_pr, ← Mor.seq_assoc,
      wl_seq_wr]
  apply eq_of_forall_le_iff
  intro z
  obtain ⟨q, rfl⟩ := (S.iso m).surjective z
  simp only [S.iso_apply, S.map_hom_le_iff, Finset.le_inf_iff, Finset.mem_univ, true_implies,
    ← S.map_le_iff]
  rw [T.le_array_cyl]
  refine forall_congr' fun j => ?_
  rw [← S.map_seq, ← hl, S.map_seq]
  change _ ≤ S.map l.hom _ ↔ _
  rw [S.map_hom_le_iff]

theorem arrayPort_cols (x : S.pred (F a)) :
    (S.pull H).cols b (T.arrayPort F H (.mk _ e) x)
      = S.map (packIso F G H e a b).hom (T.cyl (G b) x) :=
  T.along F G H e _ Mat.col (fun i j => by rw [col_pr, packIso_pr]) x

theorem arrayPort_rows (y : S.pred (G b)) :
    (S.pull H).rows a (T.arrayPort G H (.mk _ ((tBraid ..).trans e)) y)
      = S.map (packIso F G H e a b).hom (T.lcyl (F a) y) := by
  rw [lcyl, ← S.map_seq, ← IsoA.trans_hom]
  exact T.along G F H _ _ Mat.row (fun i j => by
    rw [row_pr, IsoA.trans_hom, IsoA.trans_hom, Mor.seq_assoc, packIso_pr, ← Mor.seq_assoc,
      ← tBraid_nat, Mor.seq_assoc]) y

theorem arrayPort_rect (x : S.pred (F a)) (y : S.pred (G b)) :
    (S.pull H).rect (T.arrayPort F H (.mk _ e) x)
        (T.arrayPort G H (.mk _ ((tBraid ..).trans e)) y)
      = S.map (packIso F G H e a b).hom (T.rect x y) := by
  rw [RawPP.rect, rect, S.map_hom_inf]
  exact congrArg₂ _ (T.arrayPort_cols F G H e x) (T.arrayPort_rows F G H e y)

end TensorPP

end OAI.NumberTheory.Langlands
