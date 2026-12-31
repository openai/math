module

public import OAI.NumberTheory.Langlands.AG.FlatCycles

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open CategoryTheory Space

/-!
# Relative draw

If smooth of relative dimension d over B call that a Leg over B
of signed dimension d (empty allowed any signed dimension).
For f:Y→X between two legs, a relative Gysin draw by dividing
orientations in bivariant theory. Using signed dimensions lets us
uniformly include simplex on zero vertices.
-/

variable {k : Type} [Field k] {X Y Z B C : Space k}
  [ChowBM k] [Biv (Space k)] [Orientation k]
  {p : X ⟶ B} {f : Y ⟶ X} {g : Z ⟶ Y} {q : Y ⟶ B}
  {d e r : ℤ} {n : ℕ}

def Leg (p : X ⟶ B) (d : ℤ) : Prop :=
  ∃ n : ℕ, BSmooth p n ∧ (Nonempty X.Pt → d = n)

lemma leg (h : BSmooth p n) : Leg p n :=
  ⟨_,h,fun _ => rfl⟩

def dial (p : X ⟶ B) (f : Y ⟶ X) : Op f :=
  (flatOp p).divide rfl (flatOp (f ≫ p))

def draw (p : X ⟶ B) (f : Y ⟶ X) : Cy X →ₗ[ℚ] Cy Y := Cy.cut (dial p f)

section
variable [FlatBasic k]

lemma Leg.comp (hf : Leg f d) (hp : Leg p e) : Leg (f ≫ p) (d+e) := by
  obtain ⟨_,hf,j⟩ := hf
  obtain ⟨_,hp,l⟩ := hp
  exact ⟨_,hf.comp hp,fun h => by rw [j h,l (h.map (ptMap f)),Nat.cast_add]⟩

lemma Leg.base {s : C ⟶ B} {v : Y ⟶ X} {p' : Y ⟶ C} (hp : Leg p d)
    (sq : IsPullback v p' p s) : Leg p' d := by
  obtain ⟨_,hp,j⟩ := hp
  exact ⟨_,hp.base sq,fun h => j (h.map (ptMap v))⟩

lemma Leg.rep (hp : Leg p d) : BRep p := by
  obtain ⟨_,hp,_⟩ := hp; exact hp.rep

end

variable [FlatAPI k] [Good X] [Good Y]

lemma Leg.then (hp : Leg p d) (f : Y ⟶ X) :
    (flatOp p).thenAs (dial p f) rfl = flatOp (f ≫ p) := by
  obtain ⟨_,hp,_⟩ := hp
  exact hp.strong.then_divide (.of_good _) rfl _

lemma Leg.cancel (hp : Leg p d) {α : Op f}
    (h : (flatOp p).thenAs α rfl = flatOp (f ≫ p)) :
    α = dial p f := by
  have := h.trans (hp.then f).symm
  obtain ⟨_,hp,_⟩ := hp
  exact hp.strong.cancel (.of_good _) rfl this

lemma dial_comp [Good Z] (hp : Leg p d) (hq : Leg (f ≫ p) e) :
    (dial p f).thenAs (dial (f ≫ p) g) rfl = dial p (g ≫ f) := by
  apply hp.cancel
  -- comp is definitionally associative
  exact (Op.assoc _ _ _ hp.rep (.of_good _) (.of_good _) rfl rfl rfl rfl).symm.trans
    (by rw [hp.then,hq.then]; rfl)

lemma dial_flat (hp : Leg p d) (hf : BFlat f n) : dial p f = flatOp f := by
  symm; apply hp.cancel
  obtain ⟨_,hp,_⟩ := hp; exact flatOp_thenAs hp.flat hf _

lemma dial_post (hp : Leg p d) (hq : Leg (f ≫ p) e) {t : B ⟶ C}
    (ht : Leg t r) : dial p f = dial (p ≫ t) f := by
  apply (hp.comp ht).cancel
  obtain ⟨_,bp,_⟩ := hp
  obtain ⟨_,bt,_⟩ := ht
  obtain ⟨_,bq,_⟩ := hq
  rw [← flatOp_thenAs bt.flat bp.flat rfl, Op.assoc _ _ _ bt.rep bp.rep (.of_good _) _ _ rfl rfl,
    (leg bp).then]
  exact flatOp_thenAs bt.flat bq.flat rfl

lemma dial_base {X' Y' : Space k} {p' : X' ⟶ C}
    {a : X' ⟶ X} {b : Y' ⟶ Y} {t : C ⟶ B} {f' : Y' ⟶ X'}
    (hp : Leg p d) (hq : Leg (f ≫ p) e)
    (sq : IsPullback a p' p t) (s : IsPullback b f' f a) :
    (dial p f).base s = dial p' f' := by
  obtain ⟨_,bp,_⟩ := hp
  obtain ⟨_,bq,_⟩ := hq
  rw [dial, bp.strong.divide_base (.of_good _) rfl sq s rfl (s.paste_vert sq),
    flatOp_base bp.flat, flatOp_base bq.flat]
  rfl

lemma draw_flat (hp : Leg p d) (hf : BFlat f n) : draw p f = Cy.pull f := by
  rw [draw,dial_flat hp hf]; rfl

lemma draw_post (hp : Leg p d) (hq : Leg (f ≫ p) e) {t : B ⟶ C}
    (ht : Leg t r) : draw p f = draw (p ≫ t) f := by
  rw [draw,dial_post hp hq ht]; rfl

variable [CycleAPI k]

omit [Orientation k] [FlatAPI k] [Good X] [Good Y] in
lemma op_empty (rf : BRep f) (α : Op f) (e : IsEmpty Y.Pt) (d : ℤ) :
    α.HasDegree d := by
  intro T U _ _ a _ s _ _ _
  have := rf s
  have z (w : CH U) : w = 0 := by
    obtain ⟨z,rfl⟩ := Cy.classMap_surjective U w
    have : z = 0 := by ext x; exact (e.false (ptMap a x)).elim
    rw [this,map_zero]
  rw [z (α.act s _)]; exact Submodule.zero_mem _

lemma dial_degree (hp : Leg p d) (hq : Leg (f ≫ p) e) :
    (dial p f).HasDegree (d-e) := by
  rcases isEmpty_or_nonempty Y.Pt with h|h
  · exact op_empty (.of_good _) _ h _
  obtain ⟨_,hp,a⟩ := hp
  obtain ⟨_,hq,b⟩ := hq
  rw [a (h.map (ptMap f)),b h, ← neg_sub_neg]
  exact hp.strong.divide_degree (.of_good _) rfl hq.strong.degree

open Cy (graded carrier supported)

variable {z : Cy X} {i j : ℤ}

lemma draw_graded (hp : Leg p d) (hq : Leg (f ≫ p) e)
    (hz : z ∈ graded X i) (h : i-d+e = j) :
    draw p f z ∈ graded Y j := by
  subst j; rw [show i - d + e = i - (d-e) by omega]
  exact Cy.cut_graded (dial_degree hp hq) hz

omit [FlatAPI k] [Good X] in
lemma draw_carrier (p : X ⟶ B) (f : Y ⟶ X) (z) :
    carrier (draw p f z) ⊆ ptMap f ⁻¹' carrier z :=
  Cy.carrier_cut _ _

lemma draw_comp [Good Z] {a : Z ⟶ X}
    (hp : Leg p d) (hq : Leg q e) (hf : f ≫ p = q)
    (h : Leg (a ≫ p) r) (he : g ≫ f = a)
    (hz : z ∈ graded X i) (goal : i-d+r = j)
    (ok : ptMap a ⁻¹' carrier z ⊆ dimLE _ j) :
    draw q g (draw p f z) = draw p a z := by
  subst q a j
  rw [draw, draw, Cy.cut_cut rfl (dial_degree hp hq) (dial_degree hq h) hz,
    dial_comp hp hq]
  · rfl
  · simpa only [show i - (d-e+(e-r)) = i-d+r by omega]

lemma draw_push {X' Y' : Space k} [Good X'] [Good Y'] {p' : X' ⟶ C}
    {a : X' ⟶ X} {b : Y' ⟶ Y} {t : C ⟶ B} {f' : Y' ⟶ X'}
    (hp : Leg p d) (hq : Leg (f ≫ p) e)
    (sq : IsPullback a p' p t) (s : IsPullback b f' f a)
    (ha : BProper a) {w : Cy X'} (hw : w ∈ graded X' i)
    {u} (c : IsClosed u) (hu : w ∈ supported (ptMap a ⁻¹' u)) (goal : i-d+e = j)
    (ok : ptMap f ⁻¹' u ⊆ dimLE _ j) :
    draw p f (Cy.push a w) = Cy.push b (draw p' f' w) := by
  rw [draw, Cy.cut_push s ha (dial_degree hp hq) hw c hu,
    dial_base hp hq sq]
  · rfl
  · simpa only [show i - (d-e) = j by omega]

omit [Good Y] in
lemma draw_id (hp : Leg p d) (z : Cy X) : draw p (𝟙 X) z = z := by
  rw [draw_flat hp (BSmooth.iso (𝟙 X)).flat, Cy.pull, flatOp_id, Cy.cut_unit]
