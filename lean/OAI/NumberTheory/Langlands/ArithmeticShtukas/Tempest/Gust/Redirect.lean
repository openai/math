module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cabin

/-!
# Redirecting a gust along a new index family
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
open Filter WireSys
open scoped Ac

namespace Gust

variable {K : Ac.{0}} [Tensor K] {R I J : Type} {S : I → Type}
  {A : Cabin K R} {B : ∀ i, Cabin K (S i)}
  (g : Gust A B) (V : UFrame J) (a : J → I)

def raw : A.sys.Junction (fun j => (B (a j)).sys) where
  rel p y := ∃ x, g.rel p x ∧ y = fun j => x (a j)

@[instance_reducible]
def redirect : Gust A (fun j => B (a j)) :=
  ⟨(g.raw a).saturate V⟩

theorem redirect_rel {X} {p : A.sys.pred X} {x} (h : g.rel p x) :
    (g.redirect V a).rel p (fun j => x (a j)) :=
  Junction.saturate_rel (g := g.raw a) ⟨x,h,rfl⟩

variable {V a} {U : UFrame I} (ha : Tendsto a V.f U.f)
include ha

theorem valid_redirect (h : g.Valid U) : (g.redirect V a).Valid V := by
  apply Junction.Raw.saturate
  exact {
    lifts := by
      intro X p
      obtain ⟨x,hx⟩ := h.lifts p
      exact ⟨_,x,hx,rfl⟩
    top := ⟨_,h.top,rfl⟩
    bot := ⟨_,h.bot,rfl⟩
    sup := by
      rintro _ _ _ _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨_,h.sup hx hy,rfl⟩
    inf := by
      rintro _ _ _ _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨_,h.inf hx hy,rfl⟩
    map := by
      rintro _ _ f _ _ ⟨x,hx,rfl⟩
      exact ⟨_,h.map f hx,rfl⟩
    pre := by
      rintro _ _ f _ _ ⟨x,hx,rfl⟩
      exact ⟨_,h.pre f hx,rfl⟩
    cyl := by
      rintro Y _ _ _ ⟨x,hx,rfl⟩
      exact ⟨_,h.cyl Y hx,rfl⟩
    rank := by
      rintro _ _ _ ⟨x,hx,rfl⟩
      exact (h.rank hx).comp ha
  }

theorem guards_redirect {r s} (h : g.Guards U r s) :
    (g.redirect V a).Guards V r (fun j => s (a j)) := by
  intro X p hp
  obtain ⟨x,hx,hs⟩ := h _ hp
  exact ⟨_,g.redirect_rel _ _ hx,ha.eventually hs⟩

end Gust

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
