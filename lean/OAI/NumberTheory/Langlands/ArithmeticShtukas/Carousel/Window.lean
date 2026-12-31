module

import OAI.NumberTheory.Langlands.DG.Graph.QuiverTight
public import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.VertexQuiver
import OAI.NumberTheory.Langlands.Price.PairBound
import OAI.NumberTheory.Langlands.Show
import OAI.NumberTheory.Langlands.Cuts.LayerCut
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Track
public import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.DG.Control

/-!
# Faithfulness on phase overlap; negative ranges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open LatticeModifications

open _root_.CategoryTheory DG DG.Brand

section

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {t : ℝ}

lemma high_monic {X Y Z U : C} {a : X ⟶ Y} {b : Y ⟶ Z} (h : C.tri a b)
    (lo : P.Low (t+1) Z) (hi : P.High t U)
    {i j : U ⟶ X} (e : i ≫ a = j ≫ a) : i = j := by
  obtain ⟨V,v⟩ := C.exists_loop Z
  obtain ⟨g,p⟩ := h.rot' v
  exact p.lift_ext (P.orth hi ((P.low_susp v).mp lo)) e

lemma high_through {X Y A B Z : C}
    {w : A ⟶ Z} {v : Z ⟶ B} (cut : C.tri w v)
    (hi : P.High t A) (lo : P.Low t B)
    {a : Z ⟶ X} (zero : C.tri a (0 : X ⟶ Y))
    (x : P.High t X) (y : P.Low (t+1) Y) : IsIso (w ≫ a) := by
  obtain ⟨b,h⟩ := zero.lift (k := 𝟙 X) (by simp)
  obtain ⟨c,e⟩ := cut.lift (P.orth x lo (b ≫ v))
  have j : c ≫ w ≫ a = 𝟙 X := by rw [←Category.assoc,e,h]
  refine ⟨c, high_monic cut (P.low_mono lo (by linarith)) hi ?_, j⟩
  apply high_monic zero y hi
  simp only [Category.assoc,j,Category.comp_id,Category.id_comp]

variable {F : C ⥤ D} {X Y : C}

lemma display_faithful_zero (d : P.Display Q F)
    (x : P.High t X) (y : P.Low (t+1) Y) {f : X ⟶ Y} (e : F.map f = 0) :
    f = 0 := by
  obtain ⟨Z,a,h⟩ := C.fiber f
  obtain ⟨A,B,hi,lo,w,v,p⟩ := P.exists_cut t Z
  have h' := d.exact h
  rw [e] at h'
  have := d.reflectsIsomorphisms
  have iso : IsIso (F.map (w ≫ a)) := by
    rw [F.map_comp]
    exact high_through (d.exact p) (d.high hi) (d.low lo) h' (d.high x) (d.low y)
  have := isIso_of_reflects_iso (w ≫ a) F
  rw [←cancel_epi (w ≫ a),Category.assoc,h.comp]
  simp

lemma display_faithful [F.Additive] (d : P.Display Q F)
    (x : P.High t X) (y : P.Low (t+1) Y) :
    Function.Injective (F.map (X := X) (Y := Y)) :=
  fun _ _ e => sub_eq_zero.mp (display_faithful_zero d x y (by rw [F.map_sub,e,sub_self]))

end

variable {B : SealBase} {s : Seal B} {m : Seal.Mode}
    {C D : DGCat.{0}} [Stable C] [Stable D]
    {A : Set (Price C.triCat)} {H : Set (Price D.triCat)}
    {p : Enh C D} {F G : Enh s.S C}

def Overlap (A : Set (Price C.triCat)) (X Y : C.Obj) : Prop :=
  ∃ P ∈ A, ∃ t, P.High t X ∧ P.Low (t+1) Y

lemma Overlap.noNeg {X Y} (h : Overlap A X Y) : C.NoNeg X Y := by
  obtain ⟨P,-,t,x,y⟩ := h
  exact P.noNeg x y

lemma Overlap.injective {X Y} (h : Overlap A X Y) (d : Displays A H p) :
    Function.Injective (fun f : X ⟶ Y => p.h.map f) := by
  obtain ⟨P,m,t,x,y⟩ := h
  obtain ⟨Q,-,t⟩ := d P m
  exact display_faithful t x y

lemma Gap.overlap {δ} (gap : Gap s A F G δ)
    {i : B.I} {t u : ℝ} {x y}
    (hi : (s.price i).High t x) (lo : (s.price i).Low u y)
    (h : u + δ ≤ t + 1) :
    Overlap A (F.ob x) (G.ob y) := by
  obtain ⟨P,m,a,b,e,f,g⟩ := gap i
  exact ⟨P,m,t-a,f hi,P.low_mono (g lo) (by linarith)⟩

lemma ClosePair.cut (c : ClosePair s A F G)
    {i : B.I} {t : ℝ} {x y}
    (hi : (s.price i).High t x) (lo : (s.price i).Low t y) :
    Overlap A (F.ob x) (G.ob y) := by
  obtain ⟨δ,l,h⟩ := c.gap
  exact h.overlap hi lo (by linarith)

lemma ClosePair.seed (c : ClosePair s A F G) (tr : Track s m) (a b : B.K.Obj) :
    Overlap A (F.ob (s.gen.ob a)) (G.ob (s.gen.ob b)) := by
  obtain ⟨δ,l,h⟩ := c.gap
  obtain ⟨i,t,x,y⟩ := tr.narrow a b (1-δ) (by linarith)
  exact h.overlap x y (by linarith)

/-! ## Endpoints -/

lemma Gap.pairBound {δ} (gap : Gap s A F G δ) (i : B.I) :
    (s.price i).PairBound (s.price i) F.h G.h δ := by
  obtain ⟨P,-,a,b,e,f,g⟩ := gap i
  intro t x y hi lo
  exact P.orth (f hi) (P.low_mono (g lo) (by linarith))

lemma Poised.echo (h : Poised s A F) (fin : Finish A) : s.Echo m F := by
  choose Q q bd using h.bounded
  exact Seal.echo_of_bounded
    (fun i => ⟨fun _ => (fin.complete (q i)).direct,
      fun _ => (fin.complete (q i)).inverse⟩) bd

lemma Poised.orth (h : Poised s A F) (tr : Track s m) (fin : Finish A) :
    s.Orth F F := by
  intro i t x y hi lo
  obtain ⟨P,q,b⟩ := h.bounded i
  have n := (fin.complete q).pairNull.pre b b
  rw [CategoryTheory.Functor.comp_id] at n
  have e := n.bound (tr.regular i) (DGCat.Obj.exact F) (d := 0) (fun _ l => (h.gap l).pairBound i)
  exact e hi (by rw [sub_zero]; exact lo)

/-! ## Detecting diagram maps -/

set_option backward.isDefEq.lazyProjDelta false

lemma unique_shift {x y y' : C.Obj} (h : C.NoNeg x y) {n : ℤ} (hn : n < 0)
    (e : Nonempty (y' ≅ C.triCat.shift y n)) : Subsingleton (x ⟶ y') := by
  obtain ⟨e⟩ := e
  exact ⟨fun _ _ => (cancel_mono e.hom).mp
    (((C.noNeg_shift.mp h) n hn).allEq _ _)⟩

lemma neg_shift {x y y' : C.Obj} (h : C.NoNeg x y) {n : ℤ} (hn : n < 0)
    (e : Nonempty (y' ≅ C.triCat.shift y n)) : C.NoNeg x y' :=
  C.noNeg_shift.mpr fun m hm => unique_shift h (add_neg hn hm)
    ⟨(TriCat.shift_iso e.some m).some ≪≫ (C.triCat.shift_add y n m).some.symm⟩

variable {K : Shape} {X Y : Diag K C}

omit [Stable C] in
lemma vertices_ext
    (graph : ∃ G : Graph, K = G.shape)
    (neg : ∀ i j, C.NoNeg (X.ob i) (Y.ob j))
    {f g : X ⟶ Y} (e : ∀ i, atV f i = atV g i) :
    f = g := by
  obtain ⟨G,rfl⟩ := graph
  exact G.ext_of_neg (fun {i j} _ => neg i j (-1) (by decide)) e

lemma diagram_neg
    (graph : ∃ G : Graph, K = G.shape)
    (neg : ∀ i j, C.NoNeg (X.ob i) (Y.ob j)) :
    (K ⤇ C).NoNeg X Y := by
  rw [DGCat.noNeg_shift]
  intro n hn
  let Z : Diag K C := (K ⤇ C).triCat.shift Y n
  have e (i) : Nonempty (Z.ob i ≅ C.triCat.shift (Y.ob i) n) :=
    (vert C i).exact.shift Y n
  exact ⟨fun _ _ => vertices_ext (Y := Z) graph
    (fun i j => neg_shift (neg i j) hn (e j))
    fun i => (unique_shift (neg i i) hn (e i)).allEq _ _⟩

lemma ClosePair.gen_neg (c : ClosePair s A F G) (t : Track s m) :
    (B.K ⤇ C).NoNeg (F.comp s.gen) (G.comp s.gen) :=
  diagram_neg t.graph (fun i j => (c.seed t i j).noNeg)

lemma ClosePair.gen_ext (c : ClosePair s A F G) (t : Track s m)
    {f g : F.comp s.gen ⟶ G.comp s.gen}
    (e : ∀ i, atV f i = atV g i) : f = g :=
  vertices_ext (X := F.comp s.gen) (Y := G.comp s.gen) t.graph (fun i j => (c.seed t i j).noNeg) e

omit [Stable C] in
lemma vertices_full
    (graph : ∃ G : Graph, K = G.shape)
    (u : ∀ i, X.ob i ⟶ Y.ob i)
    (nat : ∀ {i j} {a : K.edge i j} (ha : K.Arrow a),
       X.arm ha ≫ u j = u i ≫ Y.arm ha) :
    ∃ f : X ⟶ Y, ∀ i, atV f i = u i := by
  obtain ⟨G,rfl⟩ := graph
  exact G.full u (fun _ => nat _)

lemma lift_vertices (c : ClosePair s A F G) (t : Track s m) (d : Displays A H p)
    (v : p.comp F ⟶ p.comp G)
    (u : ∀ i, F.ob (s.gen.ob i) ⟶ G.ob (s.gen.ob i))
    (ok : ∀ i, p.h.map (u i) = atV v (s.gen.ob i)) :
    ∃ f : F.comp s.gen ⟶ G.comp s.gen, ∀ i, atV f i = u i := by
  apply vertices_full t.graph
  intro i j a ha
  rw [DGCat.Obj.comp_arm, DGCat.Obj.comp_arm]
  apply (c.seed t i j).injective d
  dsimp only
  rw [Functor.map_comp,Functor.map_comp,ok,ok]
  have h := atV_nat v (s.gen.arm ha)
  rwa [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map] at h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
