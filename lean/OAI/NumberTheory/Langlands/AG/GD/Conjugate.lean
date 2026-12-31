module

public import OAI.NumberTheory.Langlands.AG.GD.Vertical
public import OAI.NumberTheory.Langlands.AG.GD.FF

/-!
# Transporting a functor by specified arrows
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace GD

variable {k : Type} [CommRing k] {X Y Z : Space k}
variable {G : GD X} {H : GD Y} {I : GD Z}
variable {A B : CommAlgCat.{0} k}

private def Square (G : GD X) (u a b v : G.arr A) : Prop :=
  ∃ h j, G.comp u b h = G.comp a v j

private lemma Square.map {u a b v : G.arr A} (s : G.Square u a b v) (φ : A ⟶ B) :
    G.Square (G.arr.map φ u) (G.arr.map φ a) (G.arr.map φ b) (G.arr.map φ v) := by
  obtain ⟨_,_,e⟩ := s
  have h := congrArg (G.arr.map φ) e
  rw [G.map_comp,G.map_comp] at h
  exact ⟨_,_,h⟩

private lemma Square.comp {u a b v c d w : G.arr A} (s : G.Square u a b v)
    (t : G.Square v c d w) (h j) :
    G.Square u (G.comp a c h) (G.comp b d j) w := by
  obtain ⟨h₁,_,e⟩ := s
  obtain ⟨_,h₂,f⟩ := t
  exact ⟨by rwa [G.src_comp], by rwa [G.tgt_comp], (compose_squares e.symm f.symm).symm⟩

private lemma Square.uniq {u a a' b v : G.arr A} (s : G.Square u a b v)
    (t : G.Square u a' b v) : a = a' := by
  obtain ⟨_,_,e⟩ := s
  obtain ⟨_,_,f⟩ := t
  exact G.cancel_right (e.symm.trans f)

private lemma Square.exists {u b v : G.arr A} {x y w z}
    (e : G.Edge u x y) (h : G.Edge b y w) (f : G.Edge v z w) :
    ∃ a, G.Edge a x z ∧ G.Square u a b v := by
  have t := (e.comp h).comp f.inv
  refine ⟨_, t, e.link h, t.link f, ?_⟩
  rw [G.assoc]
  simp

lemma Map.conjugate {q : Z ⟶ Y} (M : Map I H q) (p : Z ⟶ Y) (a : Z ⟶ H.arr)
    (h : ∀ {A} (x : Z A), H.Edge (a.app x) (p.app x) (q.app x)) :
    ∃ (N : Map I H p) (t : Transform N M), t.obj = a := by
  choose b e s using fun A (d : I.arr A) =>
    Square.exists (h (I.src.app d)) (b := M.arr.app d) ⟨M.src d,M.tgt d⟩ (h (I.tgt.app d))
  have nat {A B} (φ : A ⟶ B) (d : I.arr A) :
      b B (I.arr.map φ d) = H.arr.map φ (b A d) :=
    (s B _).uniq (by simpa using (s A d).map φ)
  have mul {A} (d c : I.arr A) (r u) :
      b A (I.comp d c r) = H.comp (b A d) (b A c) u := by
    apply (s A _).uniq
    rw [I.src_comp,I.tgt_comp,M.comp]
    exact (s A d).comp (by rw [r]; exact s A c) _ _
  let N : Map I H p := ⟨⟨b _,nat⟩,fun d => (e _ d).src,fun d => (e _ d).tgt,
    fun d c r => mul d c r _⟩
  refine ⟨N, ⟨a,h,?_⟩, rfl⟩
  intro A d
  obtain ⟨_,_,he⟩ := s A d
  exact he

namespace Map.FF

variable {f : X ⟶ Y} {F : Map G H f} {q : Z ⟶ Y}

lemma lift_conjugate (hf : F.FF) (M : Map I H q) (p : Z ⟶ X) (a : Z ⟶ H.arr)
    (h : ∀ {A} (x : Z A), H.Edge (a.app x) (f.app (p.app x)) (q.app x)) :
    ∃ (N : Map I G p) (t : Transform (N.trans F) M), t.obj = a := by
  obtain ⟨L,t,e⟩ := M.conjugate (p ≫ f) a h
  obtain ⟨N,he⟩ := hf.exists_lift L p rfl
  have eq : N.trans F = L := by
    cases L
    simpa [Map.trans] using he
  exact ⟨N, by rw [eq]; exact ⟨t,e⟩⟩

lemma transform_unique (hf : F.FF) {p : Z ⟶ X} {N N' : Map I G p} {M : Map I H q}
    (s : Transform (N.trans F) M) (t : Transform (N'.trans F) M)
    (e : s.obj = t.obj) : N.arr = N'.arr := by
  ext A d
  apply hf.inj ⟨N.src d,N.tgt d⟩ ⟨N'.src d,N'.tgt d⟩
  cases s; cases t; cases e
  rename_i first _ natural
  exact H.cancel_right ((first d).symm.trans (natural d))

end Map.FF
end GD
end OAI.NumberTheory.Langlands.AG

