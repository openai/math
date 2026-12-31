module

public import OAI.NumberTheory.Langlands.BlochKato.Section.ExternalFrame
public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Local.Locality

/-!
# Viewing a frame panel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet Square

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F]
  {J : Type} {S : Space} {A : Slots G J S} {s : Set Wire}


/-- Coefficient atom. -/
def atom (u : (S.pred Mat.one)ᵒᵈ) : Cut S :=
  Cut.place (.single 0) (OrderDual.ofDual u)

/-- Elementary absorption by a subcut (local lemma). -/
def Absorbs (S : Space) : Prop :=
  ∀ x y : Cut S, x ≤ y → ∀ u, x ⊓ (y ⊗ᵤ atom u) = x ⊗ᵤ atom u

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma post_apart {X : Type*} [SMul Sym X] {P : Post G J}
    (hs : Local s) (hd : Disjoint P.wires s)
    {x : X} (h : Supports s x) : Apart P x :=
  ⟨_, _, Local.of_finite (Set.finite_range _), hs, P.supports, h, hd⟩


private lemma sc (d) : Supports s (F.scalar d) :=
  fun _ _ => smul_scalar ..

private lemma inf {x y : F} (hx : Supports s x) (hy : Supports s y) :
    Supports s (x ⊓ y) := by
  intro g hg
  rw [smul_eq_ren, OrderIso.map_inf, ← smul_eq_ren, hx g hg, ← smul_eq_ren, hy g hg]

private lemma sup {x y : F} (hx : Supports s x) (hy : Supports s y) :
    Supports s (x ⊔ y) := by
  intro g hg
  rw [smul_eq_ren, OrderIso.map_sup, ← smul_eq_ren, hx g hg, ← smul_eq_ren, hy g hg]

variable (V : Viewer A F)
  (H : External.Standard (S.pred Mat.one)ᵒᵈ)
  {P : Post G J}

private lemma ext_supp {u : (S.pred Mat.one)ᵒᵈ} (hu : Supports s u) :
    Supports s (V.ext.inc u) := by
  intro g hg
  rw [← V.ext.inc_smul, hu g hg]

private lemma span_finite {ι : Type} [Fintype ι] (f : ι → Cut S) :
    Cut.span f = Finset.univ.sup f := by
  have h : IsLUB (Set.range f) (Finset.univ.sup f) :=
    ⟨by rintro _ ⟨i,rfl⟩; exact Finset.le_sup (Finset.mem_univ _),
     fun _ hx => Finset.sup_le fun i _ => hx (Set.mem_range_self _)⟩
  have e : ∃ x, IsLUB (Set.range f) x := ⟨_, h⟩
  rw [Cut.span, dite_eq_left e]
  exact e.choose_spec.unique h

variable {ι : Type} [Fintype ι]


lemma Viewer.eval_bigInf (hs : Local s) (hd : Disjoint P.wires s)
    {x : ι → F} (hx : ∀ i, Supports s (x i)) :
    V.eval P (F.scalar 0 ⊓ ⨅ i, x i) =
      (P.box A).lo ⊔ Finset.univ.sup fun i => V.eval P (x i) := by
  have e : Supports s (⨅ i, x i) := by
    intro g hg
    rw [smul_eq_ren, OrderIso.map_iInf]
    exact iInf_congr fun i => hx i g hg
  have d : Apart P x :=
    post_apart hs hd (fun g hg => funext fun i => hx i g hg)
  rw [V.eval_inf (post_apart hs hd (sc _)) (post_apart hs hd e),
    V.eval_free, V.eval_iInf d, span_finite, sup_left_idem]

lemma Viewer.eval_cylinder (ha : Absorbs S) (hs : Local s) (hd : Disjoint P.wires s)
    {x : F} (hx : Supports s x) (ix : x ≤ F.scalar 0) {u : (S.pred Mat.one)ᵒᵈ}
    (hu : Supports s u) :
    V.eval P (x ⊔ F.scalar 0 ⊓ V.ext.inc u) =
      (P.box A).lo ⊔ V.eval P x ⊗ᵤ atom u := by
  have hy := ext_supp V hu
  rw [V.eval_sup (post_apart hs hd hx)
      (post_apart hs hd (inf (sc _) hy)) ix inf_le_left,
    V.eval_inf (post_apart hs hd (sc _)) (post_apart hs hd hy),
    V.eval_free, show u = OrderDual.toDual (OrderDual.ofDual u) from rfl, V.eval_ext
      (post_apart hs hd (show Supports s (OrderDual.ofDual u) from hu))]

  rw [sup_comm _ (P.box A).lo, sup_left_idem,
    inf_comm _ (_ ⊔ _), sup_inf_assoc_of_le _ (V.has P x).1,
    inf_comm _ (V.eval P x)]
  exact congrArg _ (ha _ _ (V.has P x).2 u)

private lemma blend {L : Type} [CompleteLattice L] [IsModularLattice L]
    (C : CellFrame L ι) (x : ι → L) (y : L) (h : ∀ i, x i ≤ y)
    (hx : ∀ i, C.Framed (x i)) :
    C.blend x = y ⊓ ⨅ i, x i ⊔ y ⊓ C.other i := by
  refine le_antisymm (C.blend_le.mpr fun i => ?_) (C.le_blend.mpr fun i => ?_)
  · have le : x i ⊓ C.cell i ≤ y := inf_le_left.trans (h i)
    refine le_inf le (le_iInf fun j => ?_)
    by_cases hij : i = j
    · exact hij ▸ (inf_le_left.trans le_sup_left)
    · exact (le_inf le (inf_le_right.trans (C.cell_le_other hij))).trans le_sup_right
  · refine (C.proj_mono i (inf_le_right.trans (iInf_le _ i))).trans ?_
    rw [C.proj_sup, C.proj_zero inf_le_right, sup_bot_eq]
    exact (hx i).bound i

private lemma supEq {L : Type} [SemilatticeSup L] [OrderBot L]
    {x y : ι → L} {b : L} (h : ∀ i, x i = b ⊔ y i) :
    b ⊔ Finset.univ.sup x = b ⊔ Finset.univ.sup y := by
  refine le_antisymm (sup_le le_sup_left (Finset.sup_le ?_)) (sup_le le_sup_left (Finset.sup_le ?_))
  · intro i hi; rw [h]; exact sup_le_sup le_rfl (Finset.le_sup hi)
  · intro i hi
    exact le_sup_right.trans ((h i).symm.le.trans ((Finset.le_sup hi).trans le_sup_right))

/-- Panel of integral shifts. -/
lemma Viewer.eval_panel (ha : Absorbs S) (hs : Local s) (hd : Disjoint P.wires s)
    (C : CellFrame (S.pred Mat.one)ᵒᵈ ι)
    (hc : ∀ W, Supports s (C W))
    (d : ι → B.D) (hn : ∀ i, 0 ≤ d i) :
    V.eval P ((V.ext.framer C H).panel (-d)).val =
      (P.box A).lo ⊔ Finset.univ.sup fun i =>
        V.eval P (F.scalar (d i)) ⊗ᵤ atom (C.other i) := by
  let x i := F.scalar (d i)
  have h i : x i ≤ F.scalar 0 := F.scalar_anti (hn i)

  have e : ((V.ext.framer C H).panel (-d)).val = (V.ext.framer C H).blend x := by
    simp [Framer.val_panel, CellFrame.blend, x]
  rw [e, blend _ _ _ h (fun i => (V.ext.framer C H).scalar _)]
  let y i := x i ⊔ F.scalar 0 ⊓ V.ext.inc (C.other i)
  have sy i : Supports s (y i) := sup (sc _) (inf (sc _) (ext_supp _ (hc _)))
  change V.eval P (F.scalar 0 ⊓ ⨅ i, y i) = _
  rw [V.eval_bigInf hs hd sy]
  have ey i :
      V.eval P (y i) = (P.box A).lo ⊔ V.eval P (F.scalar (d i)) ⊗ᵤ atom (C.other i) :=
    V.eval_cylinder ha hs hd (sc _) (h i) (hc _)
  exact supEq ey

end OAI.NumberTheory.Langlands.BlochKato.Square
