module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Whisker
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Acts

/-!
# Tensoring arrows in a book
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel.Book
open Ob Arr

variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}
variable [C.Tensor] [C.Rectangle]
variable (w : Book j)

section
variable [C.FlatRects] [j.Embeds] [D.Reg]

private lemma whisker (hf : f :ₒ w.idx I ⟶ w.idx J) (K : Tile C) :
    ∃ g, ∀ T a b, w.Check I J f T a b →
      ∀ S c, Leg S K c → w.Check (I*K) (J*K) g (T*S) (a*c) (b*c) := by
  obtain ⟨R, u, v, h, cov, factor⟩ := universal_test (w.page I) (w.page J) hf
  obtain ⟨g,t⟩ := descend (w.page (I*K)) (w.page (J*K)) (j.dom_all _)
    (h.left.mul (.id K)) (h.right.mul (.id K))
    (h.left.mul_cover (.id K) cov K.cover_id)
    (whisker_compat h.left h.right cov h.compat K)
  refine ⟨g, ?_⟩
  intro T a b k S c hc
  obtain ⟨s,hs,rfl,rfl⟩ := factor _ _ _ k
  have t' := t.pre (j.dom_all _) (hs.mul hc)
  rw [← comp_mul_comp (hs.on.tgt.trans h.left.on.src.symm) hc.on.tgt,
      ← comp_mul_comp (hs.on.tgt.trans h.right.on.src.symm) hc.on.tgt, id_comp hc.on.tgt] at t'
  exact t'

private lemma whisker_left (hf : f :ₒ w.idx I ⟶ w.idx J) (K : Tile C) :
    ∃ g, ∀ T a b, w.Check I J f T a b →
      ∀ S c, Leg S K c → w.Check (K*I) (K*J) g (S*T) (c*a) (c*b) := by
  obtain ⟨g,hg⟩ := whisker w hf K
  obtain ⟨l,hl⟩ := w.has_act (.swap K I)
  obtain ⟨r,hr⟩ := w.has_act (.swap J K)
  refine ⟨r ⊚ g ⊚ l, ?_⟩
  intro T a b t S c hc
  have L := hl.test (hc.mul t.left)
  rw [swap_nat_on hc.on t.left.on] at L
  have M := (hg _ _ _ t _ _ hc).pre (j.dom_all _) (Carries.swap S T).toLeg
  have N := (hr.test M.right).comp (M.comp L)
  rw [← swap_nat_on hc.on t.right.on, ← comp_assoc (J.X.swap K.X), swap_swap,
      id_comp (hc.on.mul t.right.on).tgt] at N
  exact N

private lemma exists_product (hf : f :ₒ w.idx I ⟶ w.idx J)
    (hg : g :ₒ w.idx I' ⟶ w.idx J') :
    ∃ p, ∀ T a b, w.Check I J f T a b →
      ∀ S c d, w.Check I' J' g S c d → w.Check (I*I') (J*J') p (T*S) (a*c) (b*d) := by
  obtain ⟨r,hr⟩ := whisker w hf I'
  obtain ⟨s,hs⟩ := whisker_left w hg J
  exact ⟨s ⊚ r, fun _ _ _ t _ _ _ u =>
    (hs _ _ _ u _ _ t.right).comp (hr _ _ _ t _ _ u.left)⟩

end

structure Ops where
  mul : D.Arr → D.Arr → D.Arr
  checks {I J I' J' : Tile C} {f g : D.Arr} {T S : Tile C} {a b c d : C.Arr} :
    w.Check I J f T a b → w.Check I' J' g S c d →
      w.Check (I*I') (J*J') (mul f g) (T*S) (a*c) (b*d)
  braid : D.Ob → D.Ob → D.Arr
  swap (I J : Tile C) : w.Acts (I*J) (J*I) (braid (w.idx I) (w.idx J)) (I.X.swap J.X)

omit [C.Tensor] [C.Rectangle] in
lemma on_idx (f : D.Arr) :
    f :ₒ w.idx (w.idx.symm f.src) ⟶ w.idx (w.idx.symm f.tgt) :=
  ⟨(w.idx.apply_symm_apply _).symm, (w.idx.apply_symm_apply _).symm⟩

lemma has_ops [C.FlatRects] [j.Embeds] [D.Reg] : Nonempty (Ops w) := by
  choose mul hm using fun f g => exists_product w (w.on_idx f) (w.on_idx g)
  choose swap hs using fun X Y =>
    w.has_act (.swap (w.idx.symm X) (w.idx.symm Y))
  refine ⟨mul, ?_, swap, ?_⟩
  · intro I J I' J' f g T S a b c d h k
    have hf : f :ₒ w.idx I ⟶ w.idx J := h.on
    have hg : g :ₒ w.idx I' ⟶ w.idx J' := k.on
    have hp := hm f g
    simp only [hf.src, hf.tgt, hg.src, hg.tgt, Equiv.symm_apply_apply] at hp
    exact hp _ _ _ h _ _ _ k
  · intro I J
    simpa only [Equiv.symm_apply_apply] using hs (w.idx I) (w.idx J)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel.Book
