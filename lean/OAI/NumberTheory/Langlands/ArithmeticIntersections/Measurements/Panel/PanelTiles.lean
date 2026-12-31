module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Panel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Panel.PanelPlain
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Literal splitting by blocks

Suppose the center decomposes into a finite sum, and on each
summand our gate is a product on the wings. Then our panel splits.
We use the fact that preserving flags also preserves their sum; we
can move both expressions in the splitting identity back and forth
through each summand, where we know they are equal, before reassembling.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Panel

open CategoryTheory.Langlands

open scoped Ac

variable {K : Ac} [Tensor K] (W : WireSys K) [W.Complete]

section

variable {A B D : K}

/-- Respect flags along a morphism. -/
private def Cast (f : Mor A B) (x : W.Silk A) (y : W.Silk B) : Prop :=
  ∀ t, W.map f (x.ge t) ≤ y.ge t

variable {W} {f : Mor A B} {x : W.Silk A} {y : W.Silk B}

private theorem of_gt (h : ∀ t, W.map f (x.gt t) ≤ y.gt t) :
    Cast W f x y := by
  intro t
  rw [y.ge_eq_iInf_gt]
  exact le_iInf₂ fun _ r => (W.map_mono _ (x.ge_le_gt r)).trans (h _)

private theorem Cast.add (h : Cast W f x y) {x' y'} (h' : Cast W f x' y') :
    Cast W f (x+x') (y+y') := by
  refine of_gt (fun t => ?_)
  rw [Score2.toScore_add, Score2.toScore_add, Score.gt_add, Score.gt_add,
    W.map_le_iff]
  refine iSup₂_le fun p r => W.map_le_iff.mp (le_iSup₂_of_le p r (le_inf
    ((W.map_mono _ inf_le_left).trans (h _))
    ((W.map_mono _ inf_le_right).trans (h' _))))

set_option backward.isDefEq.respectTransparency.types false in
private theorem Cast.scale (h : Cast W f x y) (a : ℝ) :
    Cast W f (x.scale a) (y.scale a) := by
  refine of_gt (fun t => ?_)
  simp only [Score2.toScore_scale, Score.scale, Score.gt_map]
  exact W.map_le_iff.mpr (iSup₂_le fun s r =>
    W.map_le_iff.mp (le_iSup₂_of_le s r (h _)))

private theorem Cast.seq {g : Mor B D} {z} (h : Cast W f x y)
    (h' : Cast W g y z) : Cast W (f ≫ₐ g) x z :=
  fun t => by rw [W.map_seq]; exact (W.map_mono _ (h t)).trans (h' t)

private theorem Cast.sum {ι : Type} {f : ι → Mor A B}
    (h : ∀ i, Cast W (f i) x y) (s : Finset ι) :
    Cast W (∑ i ∈ s, f i) x y := by
  classical
  intro t
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, W.map_zero]; exact bot_le
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (W.map_add_le ..).trans (sup_le (h i t) ih)

private theorem glue {ι : Type} [Fintype ι] {D : ι → K}
    {x x' : W.Silk A} {y y' : ∀ i, W.Silk (D i)}
    {f : ∀ i, Mor A (D i)} {g : ∀ i, Mor (D i) A}
    (total : (∑ i, f i ≫ₐ g i) = aid A)
    (outgoing : ∀ i, Cast W (f i) x (y i) ∧ Cast W (f i) x' (y' i))
    (incoming : ∀ i, Cast W (g i) (y i) x ∧ Cast W (g i) (y' i) x')
    (eq : ∀ i, y i = y' i) : x = x' := by
  cases funext eq
  have h := Cast.sum (fun i => (outgoing i).1.seq (incoming i).2) Finset.univ
  have h' := Cast.sum (fun i => (outgoing i).2.seq (incoming i).1) Finset.univ
  rw [total] at h h'
  refine Score2.ext (funext fun t => ?_)
  exact le_antisymm (by simpa only [W.map_aid] using h t) (by simpa only [W.map_aid] using h' t)

end

variable {C X Y Z M D N : K}

private theorem beam_cast (p : Panel C X Y Z M) (q : Panel D X Y Z N)
    (f : Mor C D) (g : Mor M N)
    (roof : p.roof.hom ≫ₐ g = (f ▷ₐ Z) ≫ₐ q.roof.hom)
    (gate : p.gate.hom ≫ₐ g = g ≫ₐ q.gate.hom)
    {A : K} (z : W.Silk (A ⊗ₒ Z)) (a) :
    Cast W (A ◁ₐ g) (p.beam W z a) (q.beam W z a) := by
  have h : Cast W (A ◁ₐ g) ((p.up W _).mapScore2 z) ((q.up W _).mapScore2 z) := by
    intro t
    change W.map _ (W.map (A ◁ₐ p.roof.hom) _) ≤ W.map (A ◁ₐ q.roof.hom) _
    rw [← W.map_seq, ← wl_seq, roof, wl_seq, W.map_seq]
    exact W.map_mono _ ((W.ten.spectate A).lcyl_nat (P := W.toPP.pull (tLeft A)) f (z.ge t))
  refine (h.scale _).add (Cast.scale ?_ _)
  intro t
  change W.map _ (W.map (A ◁ₐ p.gate.hom) _) ≤ W.map (A ◁ₐ q.gate.hom) _
  rw [← W.map_seq, ← wl_seq, gate, wl_seq, W.map_seq]
  exact W.map_mono _ (h t)

variable (p : Panel C X Y Z M)

private def layer (D : K) (e : IsoA Z Z) : Panel D X Y Z (D ⊗ₒ Z) where
  pair := p.pair
  roof := .refl _
  gate := (IsoA.refl D).tensor e

-- Z-gate and product witness. Hypotheses only the block gate
-- square for inclusions and projections.
variable {ι : Type} [Fintype ι] {cells : ι → K}
  (inl : ∀ i, Mor (cells i) C)
  (pr : ∀ i, Mor C (cells i))
  (total : (∑ i, pr i ≫ₐ inl i) = aid C)
  (u : ι → IsoA X X) (v : ι → IsoA Y Y) (e : ι → IsoA Z Z)
  (prod : ∀ i, p.pair.hom ≫ₐ (e i).hom = ((u i).hom ⊗ₐ (v i).hom) ≫ₐ p.pair.hom)
  (enters : ∀ i, (inl i ▷ₐ Z) ≫ₐ p.roof.hom ≫ₐ p.gate.hom =
    (cells i ◁ₐ (e i).hom) ≫ₐ (inl i ▷ₐ Z) ≫ₐ p.roof.hom)
  (leaves : ∀ i, p.gate.hom ≫ₐ p.roof.inv ≫ₐ (pr i ▷ₐ Z) =
    p.roof.inv ≫ₐ (pr i ▷ₐ Z) ≫ₐ (cells i ◁ₐ (e i).hom))

omit [Fintype ι] in
include enters in
private theorem into (i : ι) {A : K} (z : W.Silk (A ⊗ₒ Z)) (a) :
    Cast W (A ◁ₐ ((inl i ▷ₐ Z) ≫ₐ p.roof.hom))
      ((p.layer (cells i) (e i)).beam W z a) (p.beam W z a) :=
  beam_cast W _ _ (inl i) _ (Mor.aid_seq _)
    ((enters i).symm.trans (Mor.seq_assoc ..).symm) z a

omit [Fintype ι] in
include leaves in
private theorem outward (i : ι) {A : K} (z : W.Silk (A ⊗ₒ Z)) (a) :
    Cast W (A ◁ₐ (p.roof.inv ≫ₐ (pr i ▷ₐ Z)))
      (p.beam W z a) ((p.layer (cells i) (e i)).beam W z a) :=
  beam_cast W _ _ (pr i) _
    ((p.roof.hom_inv_seq _).trans (Mor.seq_aid _).symm)
    ((leaves i).trans (Mor.seq_assoc ..).symm) z a

include total in
private theorem sumid (A : K) :
    (∑ i, (A ◁ₐ (p.roof.inv ≫ₐ (pr i ▷ₐ Z))) ≫ₐ
      (A ◁ₐ ((inl i ▷ₐ Z) ≫ₐ p.roof.hom))) = aid _ := by
  simp only [← wl_seq, Mor.seq_assoc, ← raₐ% wr_seq]
  rw [← tMap_sum, ← Mor.seq_sum, ← Mor.sum_seq, ← sum_tMap, total,
    tMap_aid, Mor.aid_seq, p.roof.inv_hom, tMap_aid]

include total enters leaves prod

public theorem tiles [W.Independent] (H : K) : p.Splits W H := by
  intro x x' y y' a a' b b'
  have cellsplit (i) : (p.layer (cells i) (e i)).Splits W H :=
    plain (p.layer (cells i) (e i)) W H (u i) (v i) (e i) (prod i)
      ((Mor.aid_seq _).trans (Mor.seq_aid _).symm)
  refine glue (sumid p inl pr total (H ⊗ₒ H)) ?_ ?_
    (fun i => cellsplit i x x' y y' a a' b b')
  · intro i
    have L := outward W p pr e leaves i ((p.lhs W H).mapScore2 x) a
    have L' := outward W p pr e leaves i ((p.lhs W H).mapScore2 x') a'
    have R := outward W p pr e leaves i ((p.rhs W H).mapScore2 y) b
    have R' := outward W p pr e leaves i ((p.rhs W H).mapScore2 y') b'
    exact ⟨(L.add R).add (L'.add R'), (L.add L').add (R.add R')⟩
  · intro i
    have L := into W p inl e enters i ((p.lhs W H).mapScore2 x) a
    have L' := into W p inl e enters i ((p.lhs W H).mapScore2 x') a'
    have R := into W p inl e enters i ((p.rhs W H).mapScore2 y) b
    have R' := into W p inl e enters i ((p.rhs W H).mapScore2 y') b'
    exact ⟨(L.add R).add (L'.add R'), (L.add L').add (R.add R')⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Panel
