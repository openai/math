module

public import OAI.NumberTheory.Langlands.AG.Higher.Weft

/-!
# Casting

Evaluation generalizing the vertical page map, for relative substitutions
between padded spaces. The condition Aim collects the hypotheses for
pulling back as an admissible chain and composing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology Cy
open scoped RatTopology
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k]

variable {X Y Z B E : Space k} {n m l : ℕ} {i j d : ℤ}
    {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}
    {f : pad Y m ⟶ pad X n}

def castAt (p : X ⟶ B) (f : pad Y m ⟶ pad X n) :
    block X n →ₗ[ℚ] block Y m :=
  draw (shelf _ _ ≫ p) f

def shadow (z : block X n) := tr (carrier z)

/-- Expected chain pullback. Legs with shift i and j (base index d). -/
structure Aim (d i j : ℤ) (p : X ⟶ B) (q : Y ⟶ B)
    (f : pad Y m ⟶ pad X n) (z : block X n) : Prop where
  left : Leg p (i-d)
  right : Leg q (j-d)
  over : f ≫ shelf _ _ ≫ p = shelf _ _ ≫ q
  hz : z ∈ chain X i n
  clean : Weft j (f.app ⁻¹' shadow z)

variable [Good X] [Good Y] [Good Z] {z : block X n}

lemma c_shadow (z : block X n) : IsConstructible (shadow z) :=
  tc (closed_carrier z).cstr

lemma shadow_weft (h : z ∈ chain X i n) : Weft i (shadow z) :=
  (weft_tr (closed_carrier z).cstr).mpr (mem_chain.mp h).2

lemma leg_id (X : Space k) (d : ℤ) : Leg (𝟙 X) (d-d) := by
  simpa using leg (BSmooth.iso (𝟙 X))

lemma page_cast_eq (hp : Leg p d) (a : Fin m → Fin n) :
    page X a = castAt p (rush X a) :=
  draw_post (shelf_leg X n) (shelf_leg X m) hp

lemma back_cast_eq (hp : Leg p d) {g : Y ⟶ X} {r} (h : BSmooth g r) (n) :
    back g n = castAt p (along g n) :=
  (draw_flat ((shelf_leg X n).comp hp) (along_smooth h n).flat).symm

lemma cast_id (hp : Leg p d) (z : block X n) :
    castAt p (𝟙 _) z = z := draw_id ((shelf_leg X n).comp hp) z

namespace Aim

variable (h : Aim d i j p q f z)
include h

omit [Good X] [Good Y] in
lemma leg : Leg (f ≫ shelf _ _ ≫ p) (m-1 + (j-d)) := by
  rw [h.over]; exact (shelf_leg Y m).comp h.right

lemma pre : Clean j (ptMap f ⁻¹' carrier z) :=
  (weft_tr ((closed_carrier z).cstr.pre_noeth (continuous_ptMap f))).mp h.clean

lemma chain : castAt p f z ∈ chain Y j m :=
  mem_chain.mpr
    ⟨draw_graded ((shelf_leg X n).comp h.left) h.leg (mem_chain.mp h.hz).1 (by omega),
      h.pre.sub (draw_carrier _ _ _)⟩

lemma split {g : pad Z l ⟶ pad X n} {u : pad Y m ⟶ pad Z l} {b}
    (hr : Leg r b) (over : g ≫ shelf _ _ ≫ p = shelf _ _ ≫ r) (e : u ≫ g = f) :
    castAt r u (castAt p g z) = castAt p f z :=
  draw_comp ((shelf_leg X n).comp h.left) ((shelf_leg Z l).comp hr) over
    h.leg e (mem_chain.mp h.hz).1 (by omega) h.pre.dim

lemma via (a : Fin l → Fin n) {u : pad Y m ⟶ pad X l} (e : u ≫ rush X a = f) :
    castAt p u (page X a z) = castAt p f z := by
  rw [page_cast_eq h.left]
  exact h.split h.left rfl e

omit [Good X] in
lemma rush (a : Fin l → Fin m) :
    Aim d i j p q (rush Y a ≫ f) z :=
  ⟨h.left,h.right,by rw [Category.assoc,h.over]; rfl,h.hz,h.clean.pre a⟩

lemma at_page (a : Fin l → Fin m) :
    page Y a (castAt p f z) = castAt p (Higher.rush Y a ≫ f) z := by
  rw [page_cast_eq h.right]
  exact (h.rush a).split h.right h.over rfl

omit h in
lemma along_page {g : Y ⟶ X} (h : Aim d i j p q (along g n) z)
    (a : Fin m → Fin n) :
    page Y a (castAt p (along g n) z) = castAt p (along g m) (page X a z) :=
  (h.at_page a).trans ((h.rush a).via a rfl).symm

omit h in
lemma along_edge {g : Y ⟶ X} {z : block X (n+1)} (h : Aim d i j p q (along g (n+1)) z) :
    edge Y (castAt p (along g _) z) = castAt p (along g n) (edge X z) := by
  simp only [edge_alt,alt_map,h.along_page]

omit h in
lemma along_z {g : Y ⟶ X} {z : block X (n+1)} (h : Aim d i j p q (along g (n+1)) z)
    (hz : z ∈ (script X i).z n) :
    castAt p (along g _) z ∈ (script Y j).z n :=
  Tape.mem_z.mpr ⟨h.chain,by
    have t := (Tape.mem_z.mp hz).2
    rw [script_d] at t ⊢
    rw [h.along_edge,t,map_zero]⟩

end Aim

lemma Weft.smooth {g : Y ⟶ X} {a} (hg : BSmooth g a)
    {s : Set (pad X n).BasePts} (h : Weft i s) (e : i+a=j) :
    Weft j ((along g n).app ⁻¹' s) :=
  fun _ _ he => ((h _ he).flat (along_smooth hg _).flat).mono (by omega)

lemma aim_id (hp : Leg p (i-d)) (hz : z ∈ chain X i n) :
    Aim d i i p p (𝟙 _) z :=
  ⟨hp,hp,rfl,hz,shadow_weft hz⟩

omit [Good X] in
lemma Aim.smooth {g : Z ⟶ Y} {a j'} (hg : BSmooth g a)
    (h : Aim d i j p q f z) (e : j+a=j') :
    Aim d i j' p (g ≫ q) (along g m ≫ f) z := by
  refine ⟨h.left,?_,by rw [Category.assoc,h.over]; rfl,h.hz,h.clean.smooth hg e⟩
  rw [show j'-d=↑a+(j-d) by omega]; exact (Higher.leg hg).comp h.right

lemma Aim.smooth_cast {g : Z ⟶ Y} {a} (hg : BSmooth g a)
    (h : Aim d i j p q f z) :
    back g m (castAt p f z) = castAt p (along g m ≫ f) z := by
  rw [back_cast_eq h.right hg]
  exact (h.smooth hg rfl).split h.right h.over rfl

lemma Aim.alt {f : pad Y (m+2) ⟶ pad X n} (h : Aim d i j p q f z) :
    alt (fun a => castAt p (Higher.rush Y a.succAbove ≫ f) z) ∈ (script Y j).b m :=
  Tape.mem_b.mpr ⟨_,h.chain,by simp only [script_d,edge_alt,h.at_page]⟩

lemma Aim.post {r : B ⟶ E} {a} (h : Aim d i j p q f z) (l : Leg r a) :
    castAt p f = castAt (p ≫ r) f :=
  draw_post ((shelf_leg X n).comp h.left) h.leg l
