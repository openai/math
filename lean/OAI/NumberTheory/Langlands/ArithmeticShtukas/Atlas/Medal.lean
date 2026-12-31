module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Trip

/-!
Coefficient venue (the flat case, d=id). The hub and book on this venue.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open DGCat.Obj
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type}

lemma taut {A B : Type} [SmallCategory A] [SmallCategory B]
    (F : I → (A ⥤ B)) (p : A ⥤ A) (G : B ⥤ B) (hp : p = 𝟭 A) (hg : G = 𝟭 B)
    (e : ∀ i x, (F i).obj (p.obj x) = G.obj ((F i).obj x)) :
    IsHub F (fun _ => G) p F (fun i x => eqToIso (e i x)) := by
  subst p G
  refine ⟨?_,?_,?_,fun _ h _ => h⟩
  · intros; simp
  · intro x y j
    exact ⟨x,Iso.refl _,j,by intro i; simp⟩
  · intro x y a b comm
    exact ⟨a,rfl,fun i => by simpa using comm i⟩

namespace Taut

lemma ties {A : Type} [SmallCategory A] {x y z w : A} (p : x = y) (q : z = w)
    (s : x = z) : Aligned (eqToHom p) (eqToHom q) := by subst y z w; exact .refl

variable {C O : DGCat.{0}}

/- keep reduction of eqToIso fields out of helper proofs -/
def eqBox {A : Type} [SmallCategory A] {x y : A} (p : x = y) :
    { i : x ≅ y // i = eqToIso p } := Classical.choice ⟨⟨_,rfl⟩⟩

lemma clear {A : Type} [SmallCategory A] {x y : A} (p : x = y) :
    (eqBox p).val = eqToIso p := (eqBox p).property

def link (f : Enh C O) {K : Shape} (X : Diag K C) :
    f.comp (C.eta.comp X) ≅ O.eta.comp (f.comp X) :=
  (eqBox (by rw [eta_comp,eta_comp])).val

@[instance_reducible] def hub [Stable C] (u : I → Enh C O) : Stage u O.eta where
  cat := C
  p := C.eta
  q := u
  glue _ _ := eqToIso rfl
  root := taut (fun i => (u i).h) _ _ (DGCat.eta_h _) (DGCat.eta_h _) (fun _ _ => rfl)
  link _ i X := link (u i) X
  post K := by
    simp only [link,clear]
    exact taut (fun i => ((u i).post K).h) (C.eta.post K).h (O.eta.post K).h
      (by rw [eta_post,DGCat.eta_h]) (by rw [eta_post,DGCat.eta_h]) (by
        intro i x; rw [eta_post, eta_post]; rfl)
  vertex K i X j := by
    simp only [link,clear,atV,eqToIso,eqToHom_map]
  pull r i X := by
    simp only [link,clear,eqToIso, eqToHom_map]
    apply ties
    change (u i).comp (C.eta.comp ((r.pull C).obj X)) = (r.pull O).obj ((u i).comp (C.eta.comp X))
    rw [DGCat.Obj.pull_comp,DGCat.Obj.pull_comp]

variable [Stable C]

lemma bonded (u : I → Enh C O) (i) : bond (hub u) i = 1 := by
  change sig (link (u i) C.eta) = 1
  rw [link,clear,sig_eqToIso]

end Taut

structure Medal (I : Type) extends Pier where
  C : DGCat.{0}
  j : Enh A C
  u : I → Enh C O
  bond : I → Brand (Enh A O)

namespace Medal

variable (M : Medal I)

@[instance_reducible] def venue : Venue I where
  toPier := M.toPier
  C := M.C
  P := M.O
  j := M.j
  u := M.u
  d := M.O.eta
  bond := M.bond

variable [Stable M.C]

@[instance_reducible] def book : Book M.venue where
  H := Taut.hub M.u
  m := M.j
  left := 1
  right := M.bond

lemma book_fits (h : M.venue.Fits) : M.book.Fits where
  venue := h
  left := by
    change Fits 1 (M.C.eta.comp M.j) M.j
    rw [eta_comp]
    exact .refl _
  right i := by
    have j : (M.bond i).Fits ((M.u i).comp M.j) (M.O.eta.comp M.η) := h i
    rw [eta_comp] at j
    exact j
  square i := by
    change post (M.u i) 1 * M.bond i =
      pre M.j (Carousel.bond (Taut.hub M.u) i) * post M.O.eta (M.bond i)
    rw [Taut.bonded,map_one,map_one,post_eta]

variable {M} {V : Venue I} {L : Passport V M.venue} {x : Book V}

/-- Reading from the stage. -/
def read (L : Passport V M.venue) (x : Book V) : Enh x.cat M.book.cat :=
  L.c.comp x.p

lemma trip (h : L.Fits) :
    L.Trip x M.book (read L x) 1 (L.path x) where
  left := by
    change Fits 1 (M.C.eta.comp (L.c.comp x.p)) (L.c.comp x.p)
    rw [eta_comp]
    exact .refl _
  right i := by
    have t := (h.ladder x M.book).path i
    rw [Passport.path_eq] at t
    change (L.path x i).Fits ((M.u i).comp (L.c.comp x.p)) (M.O.eta.comp (L.o.comp (x.q i))) at t
    rw [eta_comp] at t
    exact t
  square i := by
    change post (M.u i) 1 * L.path x i =
      pre (L.c.comp x.p) (Carousel.bond (Taut.hub M.u) i) * post M.O.eta (L.path x i)
    rw [Taut.bonded,map_one,map_one,post_eta]

def solo (L : Passport V M.venue) (x : Book V) : Brand (Enh V.A M.book.cat) :=
  L.blue * (post L.c x.left)⁻¹

lemma stanza (h : L.Fits) (hx : x.Fits) (hm : M.venue.Fits) :
    L.Stanza x M.book (read L x) 1 (L.path x) (solo L x) := by
  obtain ⟨w,t⟩ := (trip h).stanza h hx (M.book_fits hm)
  have c := t.color
  change post M.C.eta w * pre x.m 1 * post L.c x.left = pre L.a 1 * L.blue at c
  rw [post_eta,map_one,map_one,mul_one,one_mul] at c
  rw [solo,← eq_mul_inv_iff_mul_eq.mpr c]
  exact t

end Medal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
