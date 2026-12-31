module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Span
public import OAI.NumberTheory.Langlands.PP.CutsBasic
public import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.ArrayMaps
import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset

/-!
# Replicating unary predicates; errors o(scale)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open Filter
open scoped Ac Topology

variable {S T : RankPP Mat} {a b : Mat}

section
variable (a) (x y : S.pred Mat.one)

@[simp] theorem rep_sup : rep a (x ⊔ y) = rep a x ⊔ rep a y :=
  S.block_sup _ _ _

@[simp] theorem rep_inf : rep a (x ⊓ y) = rep a x ⊓ rep a y :=
  S.block_inf _ _ _

@[simp] theorem rep_top : rep a (⊤ : S.pred Mat.one) = ⊤ := S.block_top _

@[simp] theorem rep_bot : rep a (⊥ : S.pred Mat.one) = ⊥ := S.block_bot _

theorem le_rep {z : S.pred a} : z ≤ rep a x ↔ ∀ i, S.map (Mat.pr i) z ≤ x :=
  S.le_block (Mat.byCoord a) (fun _ => x) (q := z)

theorem rep_le {z : S.pred a} : rep a x ≤ z ↔ ∀ i, S.map (Mat.iota i) x ≤ z :=
  S.block_le _ _

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem rep_one : rep Mat.one x = x := by
  refine le_antisymm ((rep_le ..).mpr fun i => ?_) ((le_rep ..).mpr fun i => ?_)
  · have e : Mat.iota i = aid Mat.one := by
      cases i; apply Mat.ext; rintro ⟨⟩ ⟨⟩; simp
    rw [e, S.map_aid]
  · have e : Mat.pr i = aid Mat.one := by
      cases i; apply Mat.ext; rintro ⟨⟩ ⟨⟩; simp
    rw [e, S.map_aid]

theorem len_rep : S.len (rep a x) = Fintype.card (Idx a) * S.len x := by
  simpa using! S.len.block_sum (Mat.byCoord a) (fun _ => x)

theorem pdist {a : Mat} (p q : S.pred a) : dist p q = S.len (p ⊔ q) - S.len (p ⊓ q) := S.dist_eq _ _

theorem dist_rep :
    dist (rep a x) (rep a y) = Fintype.card (Idx a) * dist x y := by
  rw [pdist, pdist, ← rep_sup, ← rep_inf, len_rep, len_rep, mul_sub]

end

set_option backward.isDefEq.respectTransparency.types false in
theorem map_rep_le (f : Mor a b) (x : S.pred Mat.one) :
    S.map f (rep a x) ≤ rep b x := by
  apply (le_rep ..).mpr
  intro i
  rw [← S.map_seq, S.map_le_iff]
  apply (rep_le ..).mpr
  intro j
  rw [← S.map_le_iff, ← S.map_seq]
  suffices ∀ q, S.map q x ≤ x by apply this
  intro q
  have e : q = Mat.scalar _ (Mat.get q () ()) := by
    apply Mat.ext; rintro ⟨⟩ ⟨⟩; simp
  rw [e]; apply S.map_scalar_le

@[simp] theorem hom_rep (f : S.Hom T) (a : Mat) (x : S.pred Mat.one) :
    f (rep a x) = rep a (f x) := by
  change f (Finset.univ.inf fun i => S.pre (Mat.pr i) x) =
    Finset.univ.inf fun i : Idx a => T.pre (Mat.pr i) (f x)
  simp only [f.app_finset_inf, f.app_pre]

namespace Mill.Close

variable {M : Mill} {x y z u v : M.α → S.pred a}

section
variable {P Q : Type} [PseudoMetricSpace P] [PseudoMetricSpace Q]
variable {x y z : M.α → P} {u v : M.α → Q}

theorem of_ev (e : ∀ᶠ i in M.l, x i = y i) : M.Close x y := by
  apply M.pos.of_eventually
  filter_upwards [e] with i hi; simp [hi]

theorem of_eq (e : ∀ i, x i = y i) : M.Close x y := of_ev (.of_forall e)

theorem refl : M.Close x x := of_eq fun _ => rfl

theorem of_bound (h : M.Close x y)
    (b : ∀ᶠ i in M.l, dist (u i) (v i) ≤ dist (x i) (y i)) : M.Close u v := by
  apply h.transfer; simpa using b

theorem of_scale (h : M.Close x y) {c : ℝ} (hc : 0 ≤ c)
    (b : ∀ᶠ i in M.l, dist (u i) (v i) ≤ c * dist (x i) (y i)) : M.Close u v := by
  apply (h.const_mul hc).transfer; simpa using b

theorem symm (h : M.Close x y) : M.Close y x :=
  h.of_bound (.of_forall fun _ => (dist_comm ..).le)

theorem trans (h : M.Close x y) (k : M.Close y z) : M.Close x z := by
  refine (h.add k).transfer (.of_forall fun i => ?_)
  simpa using dist_triangle (x i) (y i) (z i)

end

theorem inf (h : M.Close x y) (k : M.Close u v) :
    M.Close (fun i => x i ⊓ u i) (fun i => y i ⊓ v i) := by
  refine (h.add k).transfer (.of_forall fun i => ?_)
  rw [add_zero, sub_zero, sub_zero, S.dist_eq, S.dist_eq, S.dist_eq]
  exact S.mono.dist_inf ..

theorem sup (h : M.Close x y) (k : M.Close u v) :
    M.Close (fun i => x i ⊔ u i) (fun i => y i ⊔ v i) := by
  refine (h.add k).transfer (.of_forall fun i => ?_)
  rw [add_zero, sub_zero, sub_zero, S.dist_eq, S.dist_eq, S.dist_eq]
  exact S.mono.dist_sup ..

theorem map (h : M.Close x y) (f : Mor a b) :
    M.Close (fun i => S.map f (x i)) (fun i => S.map f (y i)) := by
  refine h.of_bound (.of_forall fun i => ?_)
  rw [S.dist_eq, S.dist_eq]; exact S.mono.dist_map ..

theorem len (h : M.Close x y) : M.pos.Match (fun i => S.len (x i)) (fun i => S.len (y i)) := by
  have p (x y : M.α → S.pred a) (h : M.Close x y) :
      M.pos.Le (fun i => S.len (x i)) (fun i => S.len (y i)) := by
    refine h.transfer (.of_forall fun i => ?_)
    rw [sub_zero, S.dist_eq]
    exact (S.mono.sub_le_gap ..).trans (S.mono.gap_le_dist ..)
  exact ⟨p _ _ h, p _ _ h.symm⟩

theorem replicate {x y : M.α → S.pred Mat.one} (h : M.Close x y) (a : Mat) :
    M.Close (fun i => rep a (x i)) (fun i => rep a (y i)) :=
  h.of_scale (Nat.cast_nonneg _) (.of_forall fun _ => (dist_rep ..).le)

end Mill.Close

/-- If intersection with z preserves the valuation identity
for x and y, the triple distributes. -/
theorem distributes (x y z : S.pred a)
    (h : S.len (z ⊓ (x ⊔ y)) + S.len (z ⊓ (x ⊓ y)) =
      S.len (z ⊓ x) + S.len (z ⊓ y)) :
    x ⊓ (z ⊔ y) = (x ⊓ z) ⊔ (x ⊓ y) := by
  symm
  refine S.strict.eq_of_le (sup_le
    (inf_le_inf_left _ le_sup_left)
    (inf_le_inf_left _ le_sup_right)) ?_
  have p := S.len.sup_add_inf x (z ⊔ y)
  rw [sup_left_comm x z] at p
  have q := S.len.sup_add_inf (x ⊓ z) (x ⊓ y)
  rw [show (x ⊓ z) ⊓ (x ⊓ y) = z ⊓ (x ⊓ y) by
    rw [inf_comm x z, inf_assoc, inf_left_idem]] at q
  rw [inf_comm z x] at h
  linarith only [p, q, h, S.len.sup_add_inf z y,
    S.len.sup_add_inf z (x ⊔ y), S.len.sup_add_inf x y]

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
