module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CxColim
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Augment

/-! # Exactness of filtered colimits -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {I : Type*} [Category* I]

namespace Colim

variable {A B : I → Ab} {X Y : Ab}
variable {a : Ab.Transitions A} {u : ∀ i, A i →+ X}
variable {b : Ab.Transitions B} {v : ∀ i, B i →+ Y}

lemma surjective (k : Colim b v)
    (g : X →+ Y) (f : ∀ i, A i →+ B i) (h : ∀ i x, g (u i x) = v i (f i x))
    (hf : ∀ i, Surjective (f i)) : Surjective g := by
  intro y
  obtain ⟨i, y, rfl⟩ := k.rep y
  obtain ⟨x, rfl⟩ := hf i y
  exact ⟨_, h i x⟩

lemma injective (h : Colim a u) (k : Colim b v)
    (g : X →+ Y) (f : ∀ i, A i →+ B i)
    (hn : ∀ ⦃i j⦄ (e : i ⟶ j) x, b e (f i x) = f j (a e x))
    (hg : ∀ i x, g (u i x) = v i (f i x))
    (hf : ∀ i, Injective (f i)) : Injective g := by
  apply (injective_iff_map_eq_zero g).mpr
  intro x hx
  obtain ⟨i, y, rfl⟩ := h.rep x
  rw [hg] at hx
  obtain ⟨j, e, he⟩ := k.kill _ hx
  have he : a e y = 0 := hf j (by rw [← hn, he, map_zero])
  rw [← h.w e, he, map_zero]

lemma exact {C : I → Ab} {Z : Ab} {c : Ab.Transitions C} {w : ∀ i, C i →+ Z}
    (h : Colim a u) (k : Colim b v) (l : Colim c w)
    (s : X →+ Y) (t : Y →+ Z) (f : ∀ i, A i →+ B i) (g : ∀ i, B i →+ C i)
    (hn : ∀ ⦃i j⦄ (e : i ⟶ j) x, c e (g i x) = g j (b e x))
    (hs : ∀ i x, s (u i x) = v i (f i x))
    (ht : ∀ i y, t (v i y) = w i (g i y))
    (he : ∀ i, Exact (f i) (g i)) : Exact s t := by
  intro y
  constructor
  · intro hy
    obtain ⟨i, x, rfl⟩ := k.rep y
    rw [ht] at hy
    obtain ⟨j, e, d⟩ := l.kill _ hy
    rw [hn] at d
    obtain ⟨z, hz⟩ := (he j _).mp d
    exact ⟨u j z, by rw [hs, hz, k.w]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨i, x, rfl⟩ := h.rep x
    rw [hs, ht, (he i).apply_apply_eq_zero, map_zero]

/-! ## Finite products -/

variable {J : Type*}

variable {D : J → I → Ab} {d : ∀ j, Ab.Transitions (D j)}
  {Z : J → Ab} {s : ∀ j i, D j i →+ Z j}

lemma rep_pi [IsFiltered I] [Finite J] (h : ∀ j, Colim (d j) (s j))
    (z : ∀ j, Z j) : ∃ (i : I) (x : ∀ j, D j i), ∀ j, s j i (x j) = z j := by
  classical
  let := Fintype.ofFinite J
  have H (p : Finset J) : ∃ (i : I) (x : ∀ j, D j i), ∀ j ∈ p, s j i (x j) = z j := by
    induction p using Finset.induction with
    | empty => exact ⟨IsFiltered.nonempty.some, 0, by simp⟩
    | @insert j p hj ih =>
      obtain ⟨i,x,hx⟩ := ih
      obtain ⟨k,y,hy⟩ := (h j).rep (z j)
      obtain ⟨l,f,g,_⟩ := IsFilteredOrEmpty.cocone_objs i k
      refine ⟨l, update (fun j => d j f (x j)) j (d j g y), ?_⟩
      intro m hm
      obtain rfl | hm := Finset.mem_insert.mp hm
      · rw [update_self, (h m).w, hy]
      · rw [update_of_ne (show m ≠ j by rintro rfl; contradiction), (h m).w, hx m hm]
  simpa using H Finset.univ

lemma kill_pi [Finite J] (h : ∀ j, Colim (d j) (s j))
    {i} (x : ∀ j, D j i) (hx : ∀ j, s j i (x j) = 0) :
    ∃ (k : I) (f : i ⟶ k), ∀ j, d j f (x j) = 0 := by
  classical
  let := Fintype.ofFinite J
  have H (p : Finset J) : ∃ (k : I) (f : i ⟶ k), ∀ j ∈ p, d j f (x j) = 0 := by
    induction p using Finset.induction with
    | empty => exact ⟨i, 𝟙 i, by simp⟩
    | @insert j p _ ih =>
      obtain ⟨k,f,hf⟩ := ih
      obtain ⟨l,g,hg⟩ := (h j).kill (d j f (x j)) (by rw [(h j).w, hx])
      refine ⟨l, f ≫ g, ?_⟩
      intro m hm
      rw [(h m).comp]
      obtain rfl | hm := Finset.mem_insert.mp hm
      · exact hg
      · rw [hf m hm, map_zero]
  simpa using H Finset.univ

lemma pi [IsFiltered I] {J : Type} [Finite J]
    {D : J → I → Ab} {d : ∀ j, Ab.Transitions (D j)}
    {Z : J → Ab} {s : ∀ j i, D j i →+ Z j}
    (h : ∀ j, Colim (d j) (s j)) :
    Colim (A := fun i => .of (∀ j, D j i)) (X := .of (∀ j, Z j))
      (fun f => AddMonoidHom.piMap (fun j => d j f))
      (fun i => AddMonoidHom.piMap (fun j => s j i)) where
  id i x := funext (fun j => (h j).id i (x j))
  comp f g x := funext (fun j => (h j).comp f g (x j))
  w f x := funext (fun j => (h j).w f (x j))
  rep z := by
    obtain ⟨i,x,hx⟩ := rep_pi h z
    exact ⟨i, x, funext hx⟩
  kill x hx := by
    obtain ⟨k,f,hf⟩ := kill_pi h x (congrFun hx)
    exact ⟨k, f, funext hf⟩

end Colim

abbrev Cx.Transitions (A : I → Cx) := ∀ {i j : I}, (i ⟶ j) → (A i).Hom (A j)

def CColim {A : I → Cx} (a : Cx.Transitions A) {X : Cx}
    (u : ∀ i, (A i).Hom X) : Prop :=
  ∀ n, Colim (fun f => (a f).f n) (fun i => (u i).f n)

namespace CColim

variable {A B : I → Cx} {a : Cx.Transitions A} {b : Cx.Transitions B}
variable {X Y : Cx} {u : ∀ i, (A i).Hom X} {v : ∀ i, (B i).Hom Y}

lemma w (h : CColim a u) ⦃i j⦄ (f : i ⟶ j) (n) (x) :
    (u j).f n ((a f).f n x) = (u i).f n x :=
  (h n).w f x

variable [IsFiltered I]

lemma H (h : CColim a u) (n) :
    Colim (fun f => (a f).H n) (fun i => (u i).H n) where
  id i x := by
    induction x using Cx.induction
    rw [Cx.Hom.H_cls]
    exact (A i).cls_congr ((h n).id ..)
  comp f g x := by
    induction x using Cx.induction
    simp only [Cx.Hom.H_cls]
    exact (A _).cls_congr ((h n).comp ..)
  w f x := by
    induction x using Cx.induction
    simp only [Cx.Hom.H_cls]
    exact X.cls_congr (h.w f n _)
  rep z := by
    induction z using Cx.induction with
    | cls x hx =>
      obtain ⟨i, y, rfl⟩ := (h n).rep x
      rw [Cx.Hom.comm] at hx
      obtain ⟨j,f,hf⟩ := (h _).kill _ hx
      rw [← Cx.Hom.comm] at hf
      exact ⟨j, (A j).cls _ hf, X.cls_congr (h.w f n _)⟩
  kill {i} c hc := by
    induction c using Cx.induction with
    | cls x hx =>
      rw [Cx.Hom.H_cls] at hc
      cases n with
      | zero =>
        obtain ⟨j,f,hf⟩ := (h 0).kill _ (X.eq_zero_of_cls hc)
        exact ⟨j, f, ((A j).cls_congr hf).trans (A j).cls_zero⟩
      | succ n =>
        obtain ⟨y, hy⟩ := X.exact_of_cls hc
        obtain ⟨j, y, rfl⟩ := (h n).rep y
        rw [Cx.Hom.comm] at hy
        obtain ⟨k,f,g,e⟩ := (h _).eventual hy.symm
        rw [← Cx.Hom.comm] at e
        exact ⟨k, f, ((A k).cls_congr e).trans ((A k).cls_d _)⟩

lemma qi (h : CColim a u) (k : CColim b v)
    (g : X.Hom Y) (f : ∀ i, (A i).Hom (B i))
    (hn : ∀ ⦃i j⦄ (e : i ⟶ j) n x, (b e).f n ((f i).f n x) = (f j).f n ((a e).f n x))
    (hg : ∀ i n x, g.f n ((u i).f n x) = (v i).f n ((f i).f n x))
    (hf : ∀ i, (f i).QI) : g.QI := fun n =>
  ⟨(h.H n).injective (k.H n) (g.H n) (fun i => (f i).H n)
      (fun _ _ e => Cx.comm_H (hn e) n) (fun i => Cx.comm_H (hg i) n)
      (fun i => (hf i n).1),
   (k.H n).surjective (g.H n) (fun i => (f i).H n)
      (fun i => Cx.comm_H (hg i) n) (fun i => (hf i n).2)⟩

def lift (h : CColim a u) (l : ∀ i, (A i).Hom Y)
    (hl : ∀ ⦃i j⦄ (f : i ⟶ j) n x, (l j).f n ((a f).f n x) = (l i).f n x) : X.Hom Y where
  f n := (h n).lift (fun i => (l i).f n) (fun _ _ f => hl f n)
  comm n x := by
    obtain ⟨i,x,rfl⟩ := (h n).rep x
    rw [Colim.lift_apply, Cx.Hom.comm, Cx.Hom.comm, Colim.lift_apply]

lemma lift_apply (h : CColim a u) (l : ∀ i, (A i).Hom Y) (hl) (i) (n) (x) :
    (h.lift l hl).f n ((u i).f n x) = (l i).f n x :=
  (h n).lift_apply (fun i => (l i).f n) (fun _ _ f => hl f n) i x

lemma compare (h : CColim a u) {v : ∀ i, (A i).Hom Y} (k : CColim a v) :
    ∃ f : X.Hom Y, (∀ n, Bijective (f.f n)) ∧ ∀ i n x, f.f n ((u i).f n x) = (v i).f n x :=
  ⟨h.lift v k.w, fun n => (h n).unique (k n) _ (fun i => h.lift_apply v k.w i n),
    h.lift_apply v k.w⟩

lemma total {D : I → Bix} (d : ∀ {i j : I}, (i ⟶ j) → (D i).Hom (D j))
    {E : Bix} (v : ∀ i, (D i).Hom E)
    (h : ∀ p, CColim (fun f => (d f).col p) (fun i => (v i).col p)) :
    CColim (fun f => (d f).total) (fun i => (v i).total) :=
  fun n => Colim.pi (fun k : ↥(Finset.antidiagonal n) => h k.val.1 k.val.2)

end CColim

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
