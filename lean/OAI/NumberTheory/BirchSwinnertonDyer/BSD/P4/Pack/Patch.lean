module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlRaw

/-!
# Packing: patches

One `Patch` records that a sequence of local objects packs to one object.
It is the data of morphisms `enc`, `dec` inducing an isomorphism between
corners for each trial. This makes it easy to express packing of morphisms
and to prove identities for packed morphisms.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
open Log CategoryTheory

variable {R S : Type*} [Ring R] [Ring S]
variable {l m n : Type*}

/-- Packing identification of a global object from local data. -/
@[ext] structure Patch (W : Window R) (x : ℕ → Raw R) (X : Raw R) where
  tint : X.shape → Tint
  enc (i : ℕ) : x i ⟶ X
  dec (i : ℕ) : X ⟶ x i
  loc (i) : Slide (W.loc i) (x i).proj (W.loc i)
  glob (i) : Slide (W.e tint i) X.proj (W.e tint i)
  enc_slide (i) : Slide (W.e tint i) (enc i).matrix (W.loc i)
  dec_slide (i) : Slide (W.loc i) (dec i).matrix (W.e tint i)
  enc_dec (i) :
    rs (W.e tint i) ((enc i).matrix * (dec i).matrix) = rs (W.e tint i) X.proj
  dec_enc (i) :
    rs (W.loc i) ((dec i).matrix * (enc i).matrix) = rs (W.loc i) (x i).proj

namespace Patch

variable {W : Window R} {x y z : ℕ → Raw R} {X Y Z : Raw R}
variable (p : Patch W x X) (q : Patch W y Y) (r : Patch W z Z)

/-- Packing on arrows. -/
structure Has (f : ∀ i, x i ⟶ y i) (F : X ⟶ Y) : Prop where
  loc (i) : Slide (W.loc i) (f i).matrix (W.loc i)
  glob (i) : Slide (W.e q.tint i) F.matrix (W.e p.tint i)
  square (i) :
    rs (W.e q.tint i) (F.matrix * (p.enc i).matrix) =
    rs (W.e q.tint i) ((q.enc i).matrix * (f i).matrix)

/-- Supportedness. -/
def over (s : Subring R) : Prop :=
  (∀ i, (p.enc i).over s) ∧ (∀ i, (p.dec i).over s)

/-- Transport to global coordinates. -/
def send (f : ∀ i, x i ⟶ y i) (i : ℕ) : X ⟶ Y :=
  p.dec i ≫ f i ≫ q.enc i

lemma send_slide {f : ∀ i, x i ⟶ y i} (i : ℕ)
    (h : Slide (W.loc i) (f i).matrix (W.loc i)) :
    Slide (W.e q.tint i) (p.send q f i).matrix (W.e p.tint i) :=
  ((q.enc_slide i).mul h).mul (p.dec_slide i)

namespace Has
variable {p q r} {f g : ∀ i, x i ⟶ y i} {F G : X ⟶ Y}

lemma id (p : Patch W x X) : p.Has p (fun _ => 𝟙 _) (𝟙 _) where
  loc := p.loc
  glob := p.glob
  square i := by simp

lemma comp {g : ∀ i, y i ⟶ z i} {G : Y ⟶ Z}
    (hf : p.Has q f F) (hg : q.Has r g G) :
    p.Has r (fun i => f i ≫ g i) (F ≫ G) where
  loc i := (hg.loc i).mul (hf.loc i)
  glob i := (hg.glob i).mul (hf.glob i)
  square i := by
    rw [Proj.Hom.matrix_comp, Proj.Hom.matrix_comp, Matrix.mul_assoc, (hg.glob i).through,
      hf.square, ← (hg.glob i).through, ← Matrix.mul_assoc,
      ← rs_mul, hg.square, rs_mul, Matrix.mul_assoc]

lemma zero : p.Has q (fun _ => 0) 0 where
  loc _ := Slide.zero
  glob _ := Slide.zero
  square i := by simp

lemma add (hf : p.Has q f F) (hg : p.Has q g G) :
    p.Has q (fun i => f i + g i) (F + G) where
  loc i := (hf.loc i).add (hg.loc i)
  glob i := (hf.glob i).add (hg.glob i)
  square i := by
    rw [Proj.Hom.matrix_add, Proj.Hom.matrix_add, Matrix.add_mul, Matrix.mul_add,
      rs_add, rs_add, hf.square, hg.square]

lemma neg (hf : p.Has q f F) :
    p.Has q (fun i => -f i) (-F) where
  loc i := (hf.loc i).neg
  glob i := (hf.glob i).neg
  square i := by
    rw [Proj.Hom.matrix_neg, Proj.Hom.matrix_neg, Matrix.neg_mul, Matrix.mul_neg,
      rs_neg, rs_neg, hf.square]

lemma sub (hf : p.Has q f F) (hg : p.Has q g G) :
    p.Has q (fun i => f i - g i) (F - G) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type*} {f : ι → ∀ i, x i ⟶ y i} {F : ι → (X ⟶ Y)}
    (s : Finset ι) (h : ∀ j ∈ s, p.Has q (f j) (F j)) :
    p.Has q (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma mat (h : p.Has q f F) :
    W.Mat q.tint p.tint (fun i => (p.send q f i).matrix) F.matrix := by
  refine ⟨h.glob, fun i => ?_⟩
  rw [send, Proj.Hom.matrix_comp, Proj.Hom.matrix_comp, ← rs_mul,
    ← h.square, rs_mul, Matrix.mul_assoc,
    (h.glob i).through, p.enc_dec, ← (h.glob i).through]
  simp

lemma of_mat (h : ∀ i, Slide (W.loc i) (f i).matrix (W.loc i))
    (m : W.Mat q.tint p.tint (fun i => (p.send q f i).matrix) F.matrix) :
    p.Has q f F where
  loc := h
  glob := m.slide
  square i := by
    rw [← rs_mul, m.piece,
      send, Proj.Hom.matrix_comp, Proj.Hom.matrix_comp, rs_mul, Matrix.mul_assoc]
    have s := (q.enc_slide i).mul (h i)
    rw [s.through, p.dec_enc, ← s.through, Matrix.mul_assoc, Proj.Hom.right_matrix]

lemma dec_square (h : p.Has q f F) (i) :
    rs (W.loc i) ((q.dec i).matrix * F.matrix) =
    rs (W.loc i) ((f i).matrix * (p.dec i).matrix) := by
  rw [(q.dec_slide i).through, h.mat.piece, ← (q.dec_slide i).through,
    send, Proj.Hom.matrix_comp, Proj.Hom.matrix_comp, Matrix.mul_assoc (q.enc i).matrix,
    ← Matrix.mul_assoc, ← rs_mul, q.dec_enc, rs_mul,
    ← Matrix.mul_assoc, Proj.Hom.left_matrix]

lemma congr (hf : p.Has q f F) (h : ∀ i, f i = g i) :
    p.Has q g F :=
  funext h ▸ hf

lemma eq_of_same (hf : p.Has q f F) (sep : W.Separates) (hg : p.Has q f G) :
    F = G :=
  Proj.Hom.ext_matrix (hf.mat.eq_of_same sep hg.mat)

lemma eq_of_eq (hf : p.Has q f F) (sep : W.Separates) (hg : p.Has q g G)
    (h : ∀ i, f i = g i) :
    F = G :=
  (hf.congr h).eq_of_same sep hg

lemma over (hf : p.Has q f F) {s : Subring R} (c : ∀ t, (W.cut t).Closed s) (he : ∀ t i, (W.cut t).e i ∈ s)
    (hp : p.over s) (hq : q.over s) (h : ∀ i, (f i).over s) :
    F.over s :=
  fun j k => c _ (he _) (hf.mat.entry j k) fun i => (hp.2 i).comp ((h i).comp (hq.1 i)) j k

end Has

open Classical in
/-- The packed arrow, if it exists. -/
def pack (f : ∀ i, x i ⟶ y i) : X ⟶ Y :=
  if h : ∃ F, p.Has q f F then h.choose else 0

variable {p q} {f : ∀ i, x i ⟶ y i} {F : X ⟶ Y}

lemma Has.to_pack (hf : p.Has q f F) :
    p.Has q f (p.pack q f) := by
  unfold Patch.pack
  split
  · exact Exists.choose_spec _
  · rename_i h; exact (h ⟨F,hf⟩).elim

lemma Has.eq (hf : p.Has q f F) (sep : W.Separates) :
    p.pack q f = F :=
  hf.to_pack.eq_of_same sep hf

lemma exists_of_mat (sep : W.Separates)
    (h : ∀ i, Slide (W.loc i) (f i).matrix (W.loc i))
    (M : Matrix Y.shape X.shape R)
    (hM : W.Mat q.tint p.tint (fun i => (p.send q f i).matrix) M) :
    ∃ F, p.Has q f F ∧ F.matrix = M := by
  have rx := Window.Mat.const (W := W) p.glob
  have ry := Window.Mat.const (W := W) q.glob
  have hr := (hM.mul rx).eq_of_eq sep hM fun i => (p.send q f i).right_matrix
  have hl := (ry.mul hM).eq_of_eq sep hM fun i => (p.send q f i).left_matrix
  exact ⟨Raw.hom M hr hl, Has.of_mat h hM, rfl⟩

end Patch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
