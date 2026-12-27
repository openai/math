module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme.Recital.Negative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Bell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme.Recital.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.PathOffset.Offset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Orchestra.Theorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Leaf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG

/-!
# The finite restriction theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

set_option maxHeartbeats 30000

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


namespace Theme

variable (T)

/-- Last vertices of joint list follow the L list. -/
lemma lb' : ∀ x ∈ T.L, ∀ y ∈ T.posLists, y ∉ T.L → x < y :=
  fun _ hx _ hy ny => T.trio.lb hx ((Finset.mem_union.mp hy).resolve_left ny)

/-- Predecessor twist for the final restriction kernel. -/
abbrev last (y : ℝ) : Form := (T.restore : Form) + -(T.scene.prev T.posLists y : Form)

lemma last_peel (hx : x ∈ T.L) (hy : y ∈ T.B) :
    ∃ d, Mute d x ∧ T.last y = d + -Twist.pair x y (T.clock (x,y)).seam := by
  have lt := T.trio.lb hx hy
  rw [last,Scene.prev,T.div_peel (Finset.mem_filter.mpr ⟨T.L_pos hx,lt⟩)
    ⟨T.L_all hx,T.B_all hy,lt⟩,neg_add,add_comm (-Twist.pair _ _ _),← add_assoc]
  exact ⟨_,(Mute.raise T (Finset.disjoint_left.mp T.trio.la.disjoint hx)).add
    (Mute.div T (Finset.notMem_erase _ _) lt.ne).neg,rfl⟩

lemma last_seam (hx : x ∈ T.L) (hy : y ∈ T.B) {z} (n : z ≠ y) :
    (T.last y).seam x z = 0 := by
  obtain ⟨d,m,e⟩ := T.last_peel hx hy
  simp [e,m.seam,SeamTuple.pair_apply,n,(T.trio.lb hx hy).ne]

lemma last_width (x : ↥T.all) (hx : x.val ∈ T.L) (hy : y ∈ T.B) :
    T.tilt x + ((T.last y).restrict (enter T.all)).width x ≤ 0 := by
  rw [Twist.width_def,SeamTuple.offset,finsum_eq_single _ ⟨y,T.B_all hy⟩]
  · change T.tilt x + (mass ((T.last y).pole x) + mass ((T.last y).seam x y)) ≤ 0
    obtain ⟨d,m,e⟩ := T.last_peel hx hy
    rw [tilt,ite_eq_right (Finset.disjoint_left.mp T.trio.la.disjoint hx),e]
    have lt := T.trio.lb hx hy
    simp [m.pole,m.seam,lt.ne,mass_clock,← sub_eq_add_neg,
      (T.good.pos_thick (T.L_pos hx) (T.B_pos hy) lt).le]
  · intro z ne
    change mass ((T.last y).seam x z) = _
    rw [last_seam T hx hy (fun h => ne (Subtype.ext h)),map_zero]

abbrev leftSet : Set T.all := {x | (x : ℝ) ∈ T.L}

lemma leftSet_card : T.leftSet.ncard = T.L.card := by
  rw [← Set.ncard_image_of_injective T.leftSet Subtype.val_injective]
  convert (Set.ncard_coe_finset T.L) using 2
  ext
  exact ⟨by rintro ⟨_,h,rfl⟩; exact h, fun h => ⟨⟨_,T.L_all h⟩,h,rfl⟩⟩

abbrev post (hy : y ∈ T.B) : State T T.all := .pos' (T.B_pos hy)

lemma post_off (hy : y ∈ T.B) (hx : x ∈ T.L) : (T.post hy).off x := (T.trio.lb hx hy).ne

end Theme

namespace Perf
variable (X : Perf C T v u)

abbrev last (hy : y ∈ T.B) := X.pitch (T.post hy) (T.last y)

private lemma last_margin (hy : y ∈ T.B) (x) (hx : x ∈ T.leftSet) :
    (X.W .joint).margins (X.valid_word .joint (T.post hy)) (X.last hy).leg x = 0 := by
  ext j
  simpa [WX.margins, show (X.last hy).leg = 0 from rfl] using
    WW.margin_of_notMem C.model.cost _ x (X.axes_off (T.post_off hy hx) j)

private lemma last_small (hy : y ∈ T.B) :
    (-(X.last hy).twist).BigOn T.leftSet
      ((X.W .joint).margins (X.valid_word .joint (T.post hy)) (X.last hy).leg) := by
  apply Twist.BigOn.of_null
  · intro x hx z hz
    rw [Twist.seam_neg,SeamTuple.neg_apply,last,seam_pitch,
      T.last_seam hx hy (T.trio.lb hz hy).ne,map_zero,map_zero,neg_zero]
    exact (nulls _).zero_mem
  · intro x hx
    rw [last_margin X hy x hx,Twist.width_neg,Pi.neg_apply,neg_nonneg,last,
      width_pitch X (T.post_off hy hx)]
    exact map_nonpos X.S.sc fun _ => T.last_width x hx hy

variable {X} (D : X.Player .joint)

lemma Player.post_low (hy : y ∈ T.B) :
    ((RΓ (D.model (T.post hy))).obj (X.last hy)).IsGE T.L.card := by
  rw [model,D.paint.pa_def,CochainComplex.isGE_iff]
  intro i hi
  have g := ((X.W .joint).flex_ord (.clear _) (X.valid_word .joint (T.post hy))).lower
    (X.last_small hy)
  rw [T.leftSet_card,CochainComplex.isGE_iff] at g
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (D.paint.obs.map_isZero (g i hi).isZero_homology).of_iso
    ((Sh.cohomPush D.paint.obs _ i).app (X.last hy)).symm

open Player

lemma Player.Listing.left_stable {Y} (p : D.Listing .joint T.restore Y)
    [HasFiniteBiproducts D.P] {A : Type*} [Category* A] [Abelian A]
    (F : D.P ⥤ A) [F.Additive] :
    Stable (↑T.L.card + -1) ((F.mapHomologicalComplex _).map ((subfan T.L_pos).res Y)) := by
  apply p.coeff_stable T.L_pos T.lb'
  intro y hy ny
  rw [neg_add_cancel_right]
  exact D.post_low ((Finset.mem_union.mp hy).resolve_left ny)

end Perf

open Log

lemma raw_forget_injective {R : Type*} [Ring R] {S : Subring R}
    {K : Type*} [Category* K] {F G : K ⥤ RawOver S}
    (h : F ⋙ RawOver.forget S = G ⋙ RawOver.forget S) : F = G := by
  change RawOver.liftFunctor (F ⋙ RawOver.forget S) (fun f => (F.map f).raw_over) =
    RawOver.liftFunctor (G ⋙ RawOver.forget S) (fun f => (G.map f).raw_over)
  congr 1

namespace Theme.Recital

variable {coeff : ℝ → Wrd Unit}
  {cap : ℝ → Wide.Pole (BSD.Place ℚ)}
  (h : T.Recital C coeff cap)

abbrev lyrics := h.folder.lyrics h h.back

abbrev imprint : h.M.Print h.lyrics where
  L := Staff.L.listing h
  B := Staff.B.listing h
  Y := Staff.Y.listing h
  U := h.vac .ba
  W := h.vac .al
  left i := (h.left i).symm
  right i := (h.right i).symm
  negative := h.negative

abbrev actual : Faces T.posLists ⥤ RawOver (C.inBlock ↑T.all) :=
  h.folder.Y.faces

lemma stable {A : Type*} [Category* A] [Abelian A]
    (F : RawOver (C.inBlock ↑T.all) ⥤ A) [a : F.Additive] :
    Stable (↑T.L.card + -1) ((F.mapHomologicalComplex _).map (restr (-1) T.L_pos h.actual)) := by
  have : HasFiniteBiproducts (h.player .joint).P :=
    inferInstanceAs (HasFiniteBiproducts (RawOver _))
  exact @Perf.Player.Listing.left_stable _ _ _ _ _ _ _ (h.player .joint) _
    (Staff.Y.listing h) _ _ _ _ F a

namespace FiniteImpl

variable (X : Faces T.posLists ⥤ RawOver (C.inBlock ↑T.all))
  (hx : X ⋙ RawOver.forget _ = h.positive.score)
include hx

lemma eq : X = h.actual :=
  raw_forget_injective (hx.trans h.folder.forget_Y.symm)

theorem quasiIsoAt
    (d : ℤ) {D : Type*} [Category* D] [Abelian D]
    (F : RawOver (C.inBlock ↑T.all) ⥤ D) [F.Additive] (i : ℤ)
    (hi : i < ↑T.L.card + d) :
    QuasiIsoAt ((F.mapHomologicalComplex _).map (restr d T.L_pos X)) i := by
  rw [eq h X hx]
  exact PathOffset.quasiIsoAt d (-1) _ _ F (h.stable F).quasi i hi

theorem factorization (d : ℤ) :
    Nonempty (Factorization d T.L_pos T.B_pos X (C.inBlock ↑T.AL) (C.inBlock ↑T.BA)) := by
  rw [eq h X hx]
  apply PathOffset.factorization d (-1)
  exact h.folder.of_finale h (back := h.back) h.imprint.finale

end FiniteImpl
end Theme.Recital
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
