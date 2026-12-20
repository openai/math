module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.API
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Roof

/-!
# Eventual determination

A strong morphism is determined by its generic part and its object action
on bundles. Pointwise ae version, used for strictifying returns.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

open Sheet Arr Ob Filter

variable {W V : Coh} [W.Strict] [V.Strict]

structure Agreement {I : Type*} (l : Filter I) (F G : I → Strong W V) : Prop where
  g_arr (f) : ∀ᶠ i in l, (F i).g.arr f = (G i).g.arr f
  anchors (A) : W.Bundle A → ∃ B f, (f :ₒ B ⟶ A) ∧ f.Iso ∧
    ∀ᶠ i in l, (F i).c.ob B = (G i).c.ob B

namespace Agreement
variable {I : Type*} {l : Filter I} {F G : I → Strong W V} (h : Agreement l F G)
include h

theorem g_ob (X) : ∀ᶠ i in l, (F i).g.ob X = (G i).g.ob X := by
  filter_upwards [h.g_arr X.id] with i e
  simpa using congrArg src e

theorem g_cut (U) : ∀ᶠ i in l, (F i).g.cut U = (G i).g.cut U := by
  induction U using Cut.induction_sup with
  | single X U u =>
    filter_upwards [h.g_arr (X.incl U)] with i e
    rwₒ [← im_incl u, Map.cut_im, Map.cut_im, e]
  | sup _ _ a b =>
    filter_upwards [a,b] with i p q
    rw [Map.cut_sup, Map.cut_sup, p, q]

theorem bun {A} (a : W.Bundle A) : ∀ᶠ i in l, (F i).c.ob A = (G i).c.ob A := by
  obtain ⟨B, f, hf, k, p⟩ := h.anchors A a
  have b := (W.bundle_iso hf k).mpr a
  filter_upwards [p, h.g_arr (W.η.arr f)] with i e g
  have j := W.isom_eta b hf k
  have z := (F i).isom j
  rw [e, g] at z
  exact z.tgt_unique ((G i).isom j)

theorem bun_arr {f : W.C.Arr} (a : W.Bundle f.src) (b : W.Bundle f.tgt) :
    ∀ᶠ i in l, (F i).c.arr f = (G i).c.arr f := by
  filter_upwards [h.bun a, h.bun b, h.g_arr (W.η.arr f)] with i s t e
  apply ((G i).bundle b).ext (A := (G i).c.ob f.src) (by wt) (by wt)
  rw [Coh.Map.eta_arr, Coh.Map.eta_arr, e]

theorem bun_cut {A U} (a : W.Bundle A) (u : U ≤ A.full) :
    ∀ᶠ i in l, (F i).c.cut U = (G i).c.cut U := by
  filter_upwards [h.bun_arr (f := A.incl U) (by wt) (by wt)] with i e
  rwₒ [← im_incl u, Map.cut_im, Map.cut_im, e]

theorem c_ob (A) : ∀ᶠ i in l, (F i).c.ob A = (G i).c.ob A := by
  filter_upwards [h.bun (W.roof_src A), h.bun_cut (W.roof_src A) (W.roof A).ker_le_full,
    h.g_arr (W.η.arr (W.roof A))] with i s k e
  apply V.roof_detect
  · rw [← (F i).roof, ← (G i).roof, Map.src_arr, Map.src_arr, s]
  · rwₒ [← (F i).roof, ← (G i).roof, ← Map.cut_ker, ← Map.cut_ker, k]
  · rw [← (F i).roof, ← (G i).roof, (F i).eta_arr, (G i).eta_arr, e]

theorem c_cut (U) : ∀ᶠ i in l, (F i).c.cut U = (G i).c.cut U := by
  induction U using Cut.induction_sup with
  | single A U u =>
    filter_upwards [h.bun_cut (W.roof_src A) ((W.roof A).comap_le_full U),
      h.c_ob A] with i p e
    have : (W.roof A).map ((W.roof A).comap U) = U := by rwₒ [Epi.map_comap]
    rwₒ [← this, Map.cut_map, Map.cut_map, p, Coh.Map.roof, Coh.Map.roof, e]
  | sup _ _ a b =>
    filter_upwards [a,b] with i p q
    rw [Map.cut_sup, Map.cut_sup, p, q]

theorem c_arr (f) : ∀ᶠ i in l, (F i).c.arr f = (G i).c.arr f := by
  filter_upwards [h.c_ob f.src, h.c_ob f.tgt, h.c_cut f.graph] with i s t g
  rwₒ [Map.cut_graph, Map.cut_graph, graph_inj] at g
  exact g

omit h in
theorem fix {F : I → Strong W W} (h : Agreement l F (fun _ => Strong.id W)) (p : W.Pin) :
    ∀ᶠ i in l, W.Fix (F i) p := by
  cases p
  · exact h.g_ob _
  · exact h.g_arr _
  · exact h.g_cut _
  · exact h.c_ob _
  · exact h.c_arr _
  · exact h.c_cut _

end Agreement

theorem strong_ext {F G : Strong W V} (g : ∀ f, F.g.arr f = G.g.arr f)
    (b : ∀ A, W.Bundle A → ∃ B f, (f :ₒ B ⟶ A) ∧ f.Iso ∧ F.c.ob B = G.c.ob B) :
    F = G := by
  have h : Agreement (pure ()) (fun _ => F) (fun _ => G) := ⟨g, b⟩
  exact Strong.ext h.c_arr h.g_arr

theorem strong_ext_bun {F G : Strong W V} (g : ∀ f, F.g.arr f = G.g.arr f)
    (b : ∀ A, W.Bundle A → F.c.ob A = G.c.ob A) :
    F = G :=
  strong_ext g (fun A a => ⟨A, A.id, by wt, by wt, b A a⟩)

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
