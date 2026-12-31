module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Reflex

/-!
# Crossing script axes

Suppose an action is already extended to both axes. It fills second
variable scripts. To show that it fills first variable scripts too,
one may test solely at the raw second variable inputs: propagate
vanishing caps by precomposing with approximate covers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG Carousel DG.seq Filter Topology

variable {R K B X Y : DGCat.{0}}
    [Stable Y] {P : Price Y.triCat}
    {S : Diag seq R → Prop} {j : Enh R K}
    {T : Diag seq B → Prop} {i : Enh B X}

/-- Every object presented (up to iso). -/
def Arrive (T : Diag seq B → Prop) (i : Enh B X) : Prop :=
  ∀ x : X.Obj, ∃ W, T W ∧ ∃ V, ∃ u : i.comp W ⟶ V, IsColim u ∧ Nonempty (V.ob 0 ≅ x)

theorem arrive [Stable B] (h : Presents T i) : Arrive T i := by
  intro x
  obtain ⟨c,_,e⟩ := h.cone
  obtain ⟨w,v⟩ := e.mem_essImage x
  exact ⟨_,w.2,c.Y.ob w,_,c.colim w,v⟩

theorem Fill.cover {G : Enh X Y} (h : Fill P T i G) (a : Arrive T i)
    (x : X.Obj) (p : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ b, ∃ f : i.h.obj b ⟶ x, P.r p (G.h.obj x) - P.rk p (G.h.map f) < ε := by
  obtain ⟨W,w,V,u,c,⟨e⟩⟩ := a x
  obtain ⟨n,t⟩ := (((h W w V u c).target_defect p).eventually (gt_mem_nhds pos)).exists
  change P.r p (G.h.obj (V.ob n)) - P.rk p (atV ((G.post seq).h.map u) n) < ε at t
  rw [atV_post_enh] at t
  have := c.isConst.go (Nat.zero_le n)
  let b := (asIso (V.go (Nat.zero_le n))).symm ≪≫ e
  refine ⟨W.ob n, atV u n ≫ b.hom, ?_⟩
  rw [← P.r_iso p (G.h.mapIso b), Functor.map_comp, P.rk_comp_iso]
  exact t

omit [Stable Y] in
lemma col_map (F : Act K X Y) (x) {k l} (f : k ⟶ l) :
    (col F x).h.map f = atV (F.h.map f) x := by
  unfold col
  rw [DGCat.Obj.comp_h_map, Strict.enh_h_map]
  rfl

omit [Stable Y] in
lemma col_go (F : Act K X Y) (x) (L : Diag seq K)
    {n m : ℕ} (e : n ≤ m) :
    ((col F x).comp L).go e = atV (F.h.map (L.go e)) x := by
  rw [DGCat.Obj.comp_go, col_map]

private lemma cap_wave {G H : Enh X Y} (g : G ⟶ H) {x y : X.Obj} (f : x ⟶ y)
    (p w : ℝ) (d : P.r p (G.h.obj y) - P.rk p (G.h.map f) < w / 2)
    (l : P.rk p (atV g x) < w / 2) : P.rk p (atV g y) < w := by
  have t := P.rk_le_comp_add p (G.h.map f) (atV g y)
  rw [atV_nat] at t
  linarith only [d,l,t,P.rk_comp_le_left p (atV g x) (H.h.map f)]

lemma FullInc.wave {F : Act K X Y} (h : FullInc P T i F)
    (a : Arrive T i) (L : Diag seq K)
    (s : ∀ b, P.NullProfile ((col F (i.ob b)).comp L)) (x) :
    P.NullProfile ((col F x).comp L) := by
  intro p w pos n
  obtain ⟨b,f,d⟩ := (h (L.ob n)).cover a x p (half_pos pos)
  obtain ⟨m,e,l⟩ := s b p _ (half_pos pos) n
  rw [col_go] at l
  refine ⟨m,e,?_⟩
  rw [col_go]
  exact cap_wave _ f _ _ d l

omit [Stable Y] in
lemma col_pull (F : Act K X Y) (i : Enh B X) (b) :
    col (pull i F) b = col F (i.ob b) := by
  rw [← ob_turn, turn_pull, ← ob_turn]; rfl

theorem FullInc.surf [Stable K] {F : Act K X Y}
    (h : FullInc P T i F) (a : Arrive T i)
    (d : FullRun P S j (pull i F)) :
    FullRun P S j F := by
  intro x
  refine fill_iff.mpr (fun W w V u k => h.wave a _ (fun b => ?_) x)
  have t := fill_iff.mp (d b) W w V u k
  rw [col_pull] at t
  exact t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
