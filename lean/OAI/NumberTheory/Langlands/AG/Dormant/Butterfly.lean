module

public import OAI.NumberTheory.Langlands.AG.Dormant.Quotient
public import OAI.NumberTheory.Langlands.AG.Dormant.CladAPI

/-! # Squeezing two short exact sequences -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

variable {X : Room k} {L M N : EQC X.gd}

lemma onto_of_flat [CladAPI k] (f : L ⟶ M)
    (h : ∀ {A} (x : X.space A), Flat (ofPoint x) → Function.Surjective (atApp f x)) :
    Onto f := by
  obtain ⟨_,g,e⟩ := quotient f
  have z := X.tailor.eq_of_flat g 0 fun _ x a v =>
    (e.exact x v).mpr (h x a v)
  exact fun _ x v => (e.exact x v).mp (by rw [z]; rfl)

lemma Last.atExact {f : L ⟶ M} {g : M ⟶ N}
    (h : Last f g) {A} (x : X.space A) :
    Function.Exact (atApp f x) (atApp g x) := h.exact x

variable [CladAPI k]

lemma emerge {M N D Q : EQC X.gd} {a : M ⟶ N} {g : N ⟶ Q} {d : D ⟶ N}
    (z : Last a g) (e : Short d g) :
    ∃ l : M ⟶ D, l ≫ d = a ∧ Onto l := by
  obtain ⟨l,rfl⟩ := X.tailor.liftKer e z.w
  refine ⟨l,rfl,onto_of_flat l ?_⟩
  intro R x h v
  obtain ⟨w,k⟩ := (z.exact x _).mp ((e.exact x _).mpr ⟨v,rfl⟩)
  exact ⟨w,e.inj x h k⟩

def Thread (L M N : EQC X.gd) := ∃ (f : L ⟶ M) (g : M ⟶ N), Short f g

lemma thread_kernel {A B D Q T K P : EQC X.gd}
    {a : A ⟶ M} {b : M ⟶ B} (e : Short a b)
    {d : D ⟶ N} {q : N ⟶ Q} (z : Short d q)
    {t : T ⟶ A} {l : A ⟶ D} (s : Short t l)
    {k : K ⟶ M} {n : M ⟶ N} (f : Short k n)
    {p : P ⟶ B} {r : B ⟶ Q} (g : Short p r)
    (c : l ≫ d = a ≫ n) (j : b ≫ r = n ≫ q) :
    Thread T K P := by
  obtain ⟨i,h⟩ := X.tailor.liftKer f (show (t ≫ a) ≫ n = 0 by
    rw [Category.assoc,← c,← Category.assoc,s.w,Limits.zero_comp])

  obtain ⟨m,u⟩ := X.tailor.liftKer g (show (k ≫ b) ≫ r = 0 by
    rw [Category.assoc,j,← Category.assoc,f.w,Limits.zero_comp])
  refine ⟨i,m,X.tailor.last_of_flat i m ?_,?_⟩
  · intro R x w
    have c (v) : atApp d x (atApp l x v) = atApp n x (atApp a x v) := eval_at x c v
    have h (v) : atApp k x (atApp i x v) = atApp a x (atApp t x v) := eval_at x h v
    have u (v) : atApp p x (atApp m x v) = atApp b x (atApp k x v) := eval_at x u v
    refine ⟨fun v => ?_,fun v => ?_⟩
    · have inj : Function.Injective (atApp p x) := g.inj x w
      change atApp m x v = 0 ↔ _
      rw [← inj.eq_iff,map_zero,u,e.atExact]
      constructor
      · rintro ⟨y,r⟩
        have : atApp l x y = 0 := by
          apply (show Function.Injective (atApp d x) from z.inj x w)
          rw [map_zero,c,r]
          exact (f.exact x _).mpr ⟨_,rfl⟩
        obtain ⟨y',rfl⟩ := (s.atExact x _).mp this
        exact ⟨y',f.inj x w ((h y').trans r)⟩
      · rintro ⟨y,rfl⟩
        exact ⟨_,(h y).symm⟩

    · obtain ⟨y,ey⟩ := e.onto x (atApp p x v)
      change atApp b x y = _ at ey
      have : atApp q x (atApp n x y) = 0 := by
        have j : atApp r x (atApp b x y) = _ := eval_at x j y
        exact j.symm.trans ((g.exact x _).mpr ⟨v,ey.symm⟩)
      obtain ⟨o,eo⟩ := (z.atExact x _).mp this
      obtain ⟨o,rfl⟩ := s.onto x o
      obtain ⟨w',ew⟩ := (f.atExact x (y - atApp a x o)).mp (by
        rw [map_sub,sub_eq_zero, ← c]; exact eo.symm)
      have eq : atApp p x (atApp m x w') = atApp p x v := by
        rw [u,ew,map_sub,ey,(e.atExact x _).mpr ⟨o,rfl⟩,sub_zero]
      exact ⟨_,g.inj x w eq⟩
  · intro R x w v v' r
    exact s.inj x w (e.inj x w ((eval_at x h v).symm.trans <|
      (congrArg (atApp k x) r).trans (eval_at x h v')))

lemma butterfly {A B Q K : EQC X.gd}
    {a : A ⟶ M} {b : M ⟶ B} (e : Short a b)
    {k : K ⟶ M} {n : M ⟶ N} (f : Short k n)
    {q : N ⟶ Q} (z : Last (a ≫ n) q) :
    ∃ D T P, Thread D N Q ∧ Thread T A D ∧ Thread P B Q ∧ Thread T K P := by
  obtain ⟨r,j⟩ := e.descend (show a ≫ n ≫ q = 0 by rw [← Category.assoc,z.w])
  have onto : Onto r := Onto.second (f:=b) (by rw [j]; exact f.onto.comp z.onto)
  obtain ⟨_,_,g⟩ := X.tailor.mkKer onto
  obtain ⟨_,_,q'⟩ := X.tailor.mkKer z.onto
  obtain ⟨_,c,o⟩ := emerge z q'
  obtain ⟨_,_,s⟩ := X.tailor.mkKer o
  exact ⟨_,_,_,⟨_,_,q'⟩,⟨_,_,s⟩,⟨_,_,g⟩,thread_kernel e q' s f g c j⟩

lemma Thread.clad (h : Thread L M N) (m : Clad X M) (n : Clad X N) : Clad X L :=
  let ⟨_,_,e⟩ := h; X.tailor.kernel e m n

lemma Thread.pull {Y} (u : Arrow Y X) (h : Thread L M N) (n : Clad X N) :
    Thread (u.pull.obj L) (u.pull.obj M) (u.pull.obj N) :=
  let ⟨_,_,e⟩ := h; ⟨_,_,e.pull u n⟩

end OAI.NumberTheory.Langlands.AG.Dormant
