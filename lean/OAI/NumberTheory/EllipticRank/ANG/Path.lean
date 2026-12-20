module

public import OAI.NumberTheory.EllipticRank.ANG.Hull
public import OAI.NumberTheory.EllipticRank.ANG.Typed
public import OAI.NumberTheory.EllipticRank.ANG.Realm

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

/-- Signal supported on one side. -/
def Half [Zero A] (f : Face ι) (x : E.Ω → A) : Prop :=
  x = 0 ∨ ∃ k, Typed k x ∧ k.carrier ⊆ side f

variable [AddCommGroup A] [AddCommGroup B]
    {x y z : E.Ω → A} {f : Face ι}
    {b : Realm E} {p : Temp ι}

namespace Half

lemma add (h : Half f x) (j : Half f y) : Half f (x+y) := by
  rcases h with rfl|⟨k,h,m⟩
  · simpa
  rcases j with rfl|⟨l,j,n⟩
  · rw [add_zero]; exact .inr ⟨_,h,m⟩
  exact .inr ⟨hull k l,(h.mono (hull_left ..)).add (j.mono (hull_right ..)),
    hull_side m n⟩

lemma neg (h : Half f x) : Half f (-x) := by
  rcases h with rfl|⟨k,h,m⟩
  · exact .inl (neg_zero)
  exact .inr ⟨_,h.neg,m⟩

lemma map (h : Half f x) (g : A →+ B) : Half f (fun u => g (x u)) := by
  rcases h with rfl|⟨k,h,m⟩
  · exact .inl (funext fun _ => map_zero g)
  exact .inr ⟨_,h.map g,m⟩

end Half

/-- Characterization of one binary angular projection by support.
Retained sum agrees with input minus discarded term. -/
def Piece (f : Face ι) (x y : E.Ω → A) : Prop :=
  Half f y ∧ ∃ z, Half (-f) z ∧ (f = 0 → z = 0) ∧ Agree x (y+z)

namespace Piece

lemma low (h : Half f x) : Piece f x x :=
  ⟨h,0,.inl rfl,fun _ => rfl, by simp⟩

lemma high (h : Half (-f) x) (ne : f ≠ 0) : Piece f x 0 :=
  ⟨.inl rfl,x,h,fun e => (ne e).elim, by simp⟩

lemma add {w : E.Ω → A} (h : Piece f x y) (j : Piece f z w) :
    Piece f (x+z) (y+w) := by
  obtain ⟨hy,u,hu,du,au⟩ := h
  obtain ⟨hw,v,hv,dv,av⟩ := j
  exact ⟨hy.add hw,u+v,hu.add hv,fun e => by rw [du e,dv e,add_zero],
    (au.add av).trans (.of_eq (add_add_add_comm ..))⟩

lemma neg (h : Piece f x y) : Piece f (-x) (-y) := by
  obtain ⟨hy,u,hu,du,au⟩ := h
  exact ⟨hy.neg,-u,hu.neg,fun e => by rw [du e,neg_zero],
    au.neg.trans (.of_eq (neg_add ..))⟩

lemma map (h : Piece f x y) (g : A →+ B) : Piece f (fun u => g (x u)) (fun u => g (y u)) := by
  obtain ⟨hy,u,hu,du,au⟩ := h
  exact ⟨hy.map g,_,hu.map g,fun e => by rw [du e]; exact funext fun _ => map_zero g,
    (au.map g).trans (.of_eq (funext fun _ => map_add g _ _))⟩

lemma holds (h : Piece f x y) (j : b.Holds x p) : b.Holds y p := by
  obtain ⟨hy,z,hz,t,a⟩ := h
  have m := a.holds j
  by_cases e : f = 0
  · simpa [t e] using m
  rcases hy with rfl|⟨k,hy,hk⟩
  · exact .zero
  rcases hz with rfl|⟨l,hz,hl⟩
  · simpa using m
  exact b.pivot f e hy hz (fun _ s => hk s)
    (fun _ s => by simpa [side] using hl s) m

end Piece

/-- Path taking low side at each cut. -/
def Path : List (Face ι) → (E.Ω → A) → (E.Ω → A) → Prop
  | [], x, y => Agree x y
  | f :: t, x, y => ∃ z, Piece f x z ∧ Path t z y

namespace Path
variable {t : List (Face ι)}

lemma holds (h : Path t x y) (j : b.Holds x p) : b.Holds y p := by
  induction t generalizing x with
  | nil => exact Agree.holds h j
  | cons _ _ ih =>
    obtain ⟨_,a,h⟩ := h
    exact ih h (a.holds j)

lemma add {w : E.Ω → A} (h : Path t x y) (j : Path t z w) :
    Path t (x+z) (y+w) := by
  induction t generalizing x z with
  | nil => exact Agree.add h j
  | cons _ _ ih =>
    obtain ⟨_,a,h⟩ := h
    obtain ⟨_,b,j⟩ := j
    exact ⟨_,a.add b,ih h j⟩

lemma neg (h : Path t x y) : Path t (-x) (-y) := by
  induction t generalizing x with
  | nil => exact Agree.neg h
  | cons _ _ ih =>
    obtain ⟨_,a,h⟩ := h
    exact ⟨_,a.neg,ih h⟩

lemma agree {w : E.Ω → A} (h : Path t x y) (j : Path t z w) (e : Agree x z) :
    Agree y w := by
  intro b p
  have n := e b p
  rw [sub_eq_add_neg] at n ⊢
  exact (h.add j.neg).holds n

lemma map (h : Path t x y) (g : A →+ B) : Path t (fun u => g (x u)) (fun u => g (y u)) := by
  induction t generalizing x with
  | nil => exact Agree.map h g
  | cons _ _ ih =>
    obtain ⟨_,a,h⟩ := h
    exact ⟨_,a.map g,ih h⟩

lemma low (h : ∀ f ∈ t, Half f x) : Path t x x := by
  induction t with
  | nil => exact Agree.refl x
  | cons f _ ih =>
    exact ⟨x,.low (h f List.mem_cons_self),ih fun _ m => h _ (List.mem_cons_of_mem _ m)⟩

end Path
end OAI.NumberTheory.EllipticRank.ANG
