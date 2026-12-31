module

public import OAI.NumberTheory.Langlands.AG.Higher.Dial
public import OAI.NumberTheory.Langlands.AG.Higher.Chains
public import OAI.NumberTheory.Langlands.AG.Higher.Panel
public import OAI.NumberTheory.Langlands.AG.Higher.Hat
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Pages

Basic operations of the higher Chow complex. Proper push, smooth pull,
and admissibility for all vertex maps. Derived from relative draw.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

variable (k) in
/-- Assumptions for higher Chow proofs; collects interfaces used together.
Instance activation scoped (RatTopology). -/
class Desk : Prop where
  flat : FlatAPI k
  cycles : FlatCyclesAPI k
  total : TotalChowAPI k
  model : ChowModelAPI k
  qp : QPFlatAPI k
  plot : PlotAPI k
  shape : Shapes k

namespace RatTopology
attribute [scoped instance low] Desk.flat Desk.cycles Desk.total Desk.model Desk.qp
  Desk.plot Desk.shape
end RatTopology

open scoped RatTopology

variable {n m l : ℕ} {X Y : Space k} {i : ℤ}

abbrev shelf (X : Space k) (n : ℕ) : pad X n ⟶ X := prod.fst

def page (X : Space k) (e : Fin m → Fin n) : block X n →ₗ[ℚ] block X m :=
  draw (shelf X n) (rush X e)

variable (k) in
def folio : Book k where
  face X _ j := page X j.succAbove
  send f n := Cy.push (along f n)

abbrev script (X : Space k) (i) := (folio k).tape X i

variable [Desk k] [Good X]


lemma shelf_leg (X : Space k) (n : ℕ) : Leg (shelf X n) (n-1) := by
  refine ⟨_,(simplex_board k n).fst,?_⟩
  cases n with
  | zero => rintro ⟨x⟩; exact isEmptyElim x
  | succ => simp

section
omit [Good X]

lemma rush_smooth {e : Fin m → Fin n} (he : Function.Surjective e) :
    BSmooth (rush X e) (m-n) :=
  (arrow_smooth he).base (prod.map_snd_pb _ _)

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k]

lemma rush_comp (X : Space k) (a : Fin l → Fin m) (b : Fin m → Fin n) :
    rush X a ≫ rush X b = rush X (b ∘ a) := by
  rw [rush,rush,rush,← simplex.comp]; rfl

lemma rush_id (X : Space k) (n : ℕ) : rush X (@id (Fin n)) = 𝟙 _ := by
  rw [rush,simplex.id_arrow]; rfl

private lemma factor (e : Fin m → Fin n) :
    ∃ l, ∃ (b : Fin l → Fin n) (a : Fin m → Fin l),
      Function.Injective b ∧ Function.Surjective a ∧ e = b ∘ a := by
  classical
  let q := Fintype.equivFin (Set.range e)
  refine ⟨_,Subtype.val ∘ q.symm, q ∘ Set.rangeFactorization e,
    Subtype.val_injective.comp q.symm.injective,
    q.surjective.comp Set.rangeFactorization_surjective, funext fun x => ?_⟩
  simp [Function.comp_def]

end

variable {s : Set (pad X n).Pt}

lemma Clean.any (h : Clean i s) (e : Fin m → Fin n) :
    ptMap (rush X e) ⁻¹' s ⊆ dimLE _ (i+m-1) := by
  obtain ⟨l,b,a,hb,ha,rfl⟩ := factor e
  have lm : l ≤ m := by simpa using Fintype.card_le_of_surjective a ha
  rw [← rush_comp, ptMap_comp', Set.preimage_comp,
    show i+m-1 = i+l-1 - -(↑(m-l) : ℤ) by omega]
  exact (rush_smooth ha).flat.dimLE_pre (h b hb)

lemma Clean.pre (h : Clean i s) (e : Fin m → Fin n) :
    Clean i (ptMap (rush X e) ⁻¹' s) := by
  intro l a _
  rw [← Set.preimage_comp, ← ptMap_comp', rush_comp]
  exact h.any _

variable {z : block X n}

lemma page_chain (h : z ∈ chain X i n) (e : Fin m → Fin n) :
    page X e z ∈ chain X i m := by
  obtain ⟨g,c⟩ := mem_chain.mp h
  exact mem_chain.mpr ⟨draw_graded (shelf_leg X n) (shelf_leg X m) g (by omega),
    (c.pre e).sub (draw_carrier _ _ _)⟩

lemma page_page (h : z ∈ chain X i n) (b : Fin m → Fin n) (a : Fin l → Fin m) :
    page X a (page X b z) = page X (b ∘ a) z :=
  draw_comp (shelf_leg X n) (shelf_leg X m) rfl (shelf_leg X l)
    (rush_comp X a b) (mem_chain.mp h).1 (by omega) ((mem_chain.mp h).2.any _)

lemma page_id (z : block X n) : page X id z = z := by
  rw [page, rush_id, draw_id (shelf_leg X n)]

def edge (X : Space k) : block X (n+1) →ₗ[ℚ] block X n :=
  alt fun j => page X j.succAbove

omit [Good X] [Desk k] in
lemma edge_alt (z : block X (n+1)) :
    edge X z = alt (fun j => page X j.succAbove z) := alt_apply _ _

omit [Good X] [Desk k] in
lemma script_d (X : Space k) (i) : (script X i).d (n:=n) = edge X := rfl

lemma edge_chain {z : block X (n+1)} (h : z ∈ chain X i (n+1)) :
    edge X z ∈ chain X i n := by
  rw [edge_alt]
  exact alt_mem fun _ => page_chain h _

lemma edge_edge {z : block X (n+2)} (h : z ∈ chain X i (n+2)) :
    edge X (edge X z) = 0 := by
  rw [edge_alt z,alt_map]
  simp only [edge_alt]
  apply alt_alt
  intro i j
  rw [page_page h,page_page h, skip_swap]

lemma script_laws (X : Space k) [Good X] (i) : (script X i).Laws where
  bottom := by
    refine eq_bot_iff.mpr fun x _ => ?_
    change x = 0
    ext y
    exact isEmptyElim y
  next := edge_chain
  sq := edge_edge

section Horizontal

variable {Z : Space k}

abbrev send (f : X ⟶ Y) (n) : block X n →ₗ[ℚ] block Y n := Cy.push (along f n)
abbrev back (f : X ⟶ Y) (n) : block Y n →ₗ[ℚ] block X n := Cy.pull (along f n)

section
omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X]

lemma along_pb (f : X ⟶ Y) (n) :
    IsPullback (along f n) (shelf X n) (shelf Y n) f :=
  (prod.map_fst_pb f _).flip

lemma rush_pb (f : X ⟶ Y) (e : Fin m → Fin n) :
    IsPullback (along f m) (rush X e) (rush Y e) (along f n) :=
  prod.map_pb (.id_vert f) (.id_horiz _)

lemma along_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n) :
    along f n ≫ along g n = along (f ≫ g) n := rfl

lemma along_id (X : Space k) (n) : along (𝟙 X) n = 𝟙 _ := rfl

end

variable [Good Y] {f : X ⟶ Y}
open CycleAPI Cy

lemma Clean.image (h : Clean i s) (f : X ⟶ Y) :
    Clean i (ptMap (along f n) '' s) := by
  intro m e he
  rw [← (rush_pb f e).pt_image_preimage]
  rintro _ ⟨x,hx,rfl⟩
  exact (CycleAPI.ptMap_le _ _).trans (h e he hx)

lemma send_chain (hf : BProper f) (h : z ∈ chain X i n) :
    send f n z ∈ chain Y i n := by
  obtain ⟨g,c⟩ := mem_chain.mp h
  have p := hf.base (along_pb f n).flip
  exact mem_chain.mpr ⟨push_graded p g, (c.image f).sub (carrier_push p _)⟩

lemma page_send (hf : BProper f) (h : z ∈ chain X i n) (e : Fin m → Fin n) :
    page Y e (send f n z) = send f m (page X e z) := by
  obtain ⟨g,c⟩ := mem_chain.mp h
  have p := hf.base (along_pb f n).flip
  exact draw_push (shelf_leg Y n) (shelf_leg Y m)
    (along_pb f n) (rush_pb f e) p g (CycleAPI.closedMap p _ (closed_carrier z))
    (fun x hx => ⟨x, supported_carrier z hx, rfl⟩)
    (by omega) ((c.image f).any e)

lemma send_map (hf : BProper f) (i) : (script X i).Map (script Y i) (send f) where
  mem := send_chain hf
  comm h := by simp only [script_d,edge_alt,alt_map,page_send hf h]

lemma send_send [Good Z] {g : Y ⟶ Z} (hf : BProper f) (hg : BProper g)
    {a} (e : f ≫ g = a) (z : block X n) :
    send g n (send f n z) = send a n z := by
  subst a
  exact (Cy.push_comp (hf.base (along_pb _ n).flip) (hg.base (along_pb _ n).flip) _).symm

lemma send_id (z : block X n) : send (𝟙 _) n z = z := Cy.push_id _

variable {d : ℕ} {j : ℤ} {w : block Y n}

omit [Good X] [Good Y] in
lemma along_smooth (hf : BSmooth f d) (n) :
    BSmooth (along f n) d := hf.base (along_pb _ _).flip

lemma Clean.back (hf : BSmooth f d)
    {t : Set (pad Y n).Pt} (h : Clean i t) (he : i+d = j) :
    Clean j (ptMap (along f n) ⁻¹' t) := by
  intro m e hi
  rw [← Set.preimage_comp, ← ptMap_comp', ← (rush_pb f e).w, ptMap_comp', Set.preimage_comp,
    show j+m-1 = i+m-1 - -(d:ℤ) by omega]
  exact (along_smooth hf m).flat.dimLE_pre (h e hi)

lemma back_chain (hf : BSmooth f d) (he : i+d = j) (h : w ∈ chain Y i n) :
    back f n w ∈ chain X j n := by
  obtain ⟨g,c⟩ := mem_chain.mp h
  rw [mem_chain]
  have p := (along_smooth hf n).flat
  exact ⟨by convert pull_graded p g using 1; congr 1; omega,
    (c.back hf he).sub (carrier_pull p _).subset⟩

lemma page_back (hf : BSmooth f d)
    (h : w ∈ chain Y i n) (e : Fin m → Fin n) :
    page X e (back f n w) = back f m (page Y e w) := by
  obtain ⟨g,c⟩ := mem_chain.mp h
  have ok : ptMap (rush X e ≫ along f n) ⁻¹' carrier w ⊆ dimLE _ (i+d+m-1) := by
    rw [ptMap_comp', Set.preimage_comp]
    exact (c.back hf rfl).any e
  rw [back,← draw_flat (shelf_leg Y n) (along_smooth hf n).flat,
    back,← draw_flat (shelf_leg Y m) (along_smooth hf m).flat,
    page, draw_post (shelf_leg X n) (shelf_leg X m) (leg hf)]
  exact (draw_comp (shelf_leg Y n) ((shelf_leg X n).comp (leg hf)) rfl
    ((shelf_leg X m).comp (leg hf)) rfl g (by omega) ok).trans
    (draw_comp (shelf_leg Y n) (shelf_leg Y m) rfl
      ((shelf_leg X m).comp (leg hf)) (rush_pb f e).w g (by omega) ok).symm

lemma back_map (hf : BSmooth f d) (he : i+d = j) :
    (script Y i).Map (script X j) (back f) where
  mem := back_chain hf he
  comm h := by simp only [script_d,edge_alt,alt_map,page_back hf h]

lemma back_back [Good Z] {g : Y ⟶ Z} (hf : BSmooth f d) (hg : BSmooth g m)
    {a} (e : f ≫ g = a) (x : block Z n) :
    back f n (back g n x) = back a n x := by
  subst a
  exact (Cy.pull_comp (along_smooth hg n).flat (along_smooth hf n).flat x).symm

lemma back_id (z : block X n) : back (𝟙 _) n z = z := Cy.pull_id _

lemma back_send [Good Z] {U : Space k} [Good U]
    {a : Z ⟶ Y} {b : U ⟶ X} {p : U ⟶ Z}
    (sq : IsPullback b p f a) (ha : BProper a) (hf : BSmooth f d)
    (z : block Z n) :
    back f n (send a n z) = send b n (back p n z) :=
  Cy.pull_push (prod.map_pb sq (.id_vert _)) (ha.base (along_pb _ _).flip)
    (along_smooth hf n).flat z

end Horizontal
