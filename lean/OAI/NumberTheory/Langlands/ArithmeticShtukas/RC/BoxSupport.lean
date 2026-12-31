module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Book
public import OAI.NumberTheory.Langlands.GenerationGraph
public import OAI.CategoryTheory.Langlands.BoxAc.AbelBox
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AFBasic

/-! # Countable support of boxed PP approximations -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open BoxAc Filter
open scoped Ac

variable {C D E : Ac.{0}} [Abel E] [Measured E]
  {X X' : C} {Y Y' : D} {F : BiAF C D E}
omit [Abel E] [Measured E] in

private theorem arrow (F : BiAF C D E)
    (a : Mor (box C D X Y) (box C D X' Y')) :
    ∀ᶠ c : Book C in Book.filter C, ∀ᶠ d : Book D in Book.filter D,
      ∀ (hx : c.Here X) (hy : d.Here Y) (hx' : c.Here X') (hy' : d.Here Y'),
        ∃ b : Mor (box c.ac d.ac ⟨X,hx⟩ ⟨Y,hy⟩) (box c.ac d.ac ⟨X',hx'⟩ ⟨Y',hy'⟩),
          (lift (F.pre c.incl d.incl)).map b = (lift F).map a := by
  induction a using BoxAc.induction with
  | pure f g =>
    filter_upwards [Book.has f] with c hc
    filter_upwards [Book.has g] with d hd
    exact fun _ _ _ _ => ⟨(box c.ac d.ac).map ⟨_,hc⟩ ⟨_,hd⟩,rfl⟩
  | add f g hf hg =>
    filter_upwards [hf,hg] with c cf cg
    filter_upwards [cf,cg] with d df dg
    intro h k h' k'
    obtain ⟨a,ha⟩ := df h k h' k'
    obtain ⟨b,hb⟩ := dg h k h' k'
    exact ⟨a+b, by rw [AF.map_add,AF.map_add,ha,hb]; rfl⟩

omit [Measured E] in
private theorem boxes (P : AF (cat C D) E) {S T : cat C D}
    (f : Mor (box C D X Y) T) (g : Mor S T) :
    ∃ (X₁ X₂ : C) (Y₁ Y₂ : D)
      (a : Mor (box C D X Y) (box C D X₁ Y₁))
      (b : Mor (box C D X₂ Y₂) (box C D X₁ Y₁)), P.preRange a b = P.preRange f g := by
  obtain ⟨_,_,i,r,h⟩ := retract T
  obtain ⟨_,_,j,s,k⟩ := retract S
  refine ⟨_,_,_,_,f ≫ₐ i,s ≫ₐ g ≫ₐ i,?_⟩
  have hi : (P.map i).Monic := Mor.Monic.of_seq (g := P.map r) (by rw [← AF.map_seq,h];simp;exact (IsoA.refl _).hom_monic)
  have hs : (P.map s).Epic := Mor.Epic.of_seq (f := P.map j) (by rw [← AF.map_seq,k];simp;exact (IsoA.refl _).hom_epic)
  rw [AF.preRange, AF.preRange, AF.map_seq, AF.map_seq, hs.range_seq, AF.map_seq,
      Mor.range_seq, Mor.seq_pull, hi.pull_push]


private theorem boxed_approximant (F : BiAF C D E)
    (p : Sb (F X Y)) (h : (lift F).Approximable (X := box C D X Y) p)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ c : Book C in Book.filter C, ∀ᶠ d : Book D in Book.filter D,
      ∀ (hx : c.Here X) (hy : d.Here Y),
        ∃ (S T : cat c.ac d.ac) (a : Mor (box c.ac d.ac ⟨X,hx⟩ ⟨Y,hy⟩) T) (b : Mor S T),
          (len E).sbDist ((lift (F.pre c.incl d.incl)).preRange a b) p < ε := by
  obtain ⟨S,T,f,g,h⟩ := h ε hε
  obtain ⟨x,u,y,v,a,b,k⟩ := boxes (lift F) f g
  filter_upwards [arrow F a, arrow F b, Book.here x, Book.here u] with c ha hb hx hu
  filter_upwards [ha,hb,Book.here y,Book.here v] with d ha hb hy hv
  intro hX hY
  obtain ⟨e,i⟩ := ha hX hY hx hy
  obtain ⟨t,j⟩ := hb hu hv hx hy
  refine ⟨_,_,e,t,?_⟩
  rw [AF.preRange,i,j]
  rw [← k] at h
  exact h


theorem box_support (F : BiAF C D E)
    (p : Sb (F X Y)) (h : (lift F).Approximable (X := box C D X Y) p) :
    ∀ᶠ c : Book C in Book.filter C, ∀ᶠ d : Book D in Book.filter D,
      ∀ (hx : c.Here X) (hy : d.Here Y),
        (lift (F.pre c.incl d.incl)).Approximable
          (X := box c.ac d.ac ⟨X,hx⟩ ⟨Y,hy⟩) p := by
  obtain ⟨ε,-,hε,hl⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  refine (eventually_countable_forall.mpr fun i => boxed_approximant F p h (ε i) (hε i)).mono ?_
  intro c hc
  refine (eventually_countable_forall.mpr hc).mono ?_
  intro d hd hX hY δ hδ
  obtain ⟨i,hi⟩ := (hl.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨S,T,a,b,h⟩ := hd i hX hY
  exact ⟨S,T,a,b,h.trans hi⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
