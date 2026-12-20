module
public import OAI.NumberTheory.EllipticRank.SAM.Trace
public import OAI.NumberTheory.EllipticRank.SAM.Deck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

variable {I J : NSA.Obj.{0}}
variable {n : ℕˢ}
open scoped Clock
open Deck

abbrev Policy (n : ℕˢ) (I J : NSA.Obj.{0}) :=
  fixed ℕ ⟶ᵢ Deck n J ⟶ᵢ J ⟶ᵢ I ⟶ᵢ I

/-- Midpoint run indexed by random history deck. Step rule allows
refreshing the current slot, policy given previous history and fresh value. -/
structure Cast (c : Clock G) (j₀ : J)
    (a b : ℕˢ → Deck n J → J → I → I)
    (X : I → V.Flag) (Y : ℕˢ → Deck n J → I → V.Flag) : Prop where
  lic : Legal Y
  within (t x i) : (Y t x i).Within 0 1
  holds {g} : (∀ i, Holds g (X i)) → ∀ t x i, Holds g (Y t x i)
  zero (x i) : (Y 0 x i).d (X i) ^ 2 ≺ₐ[c.d] 1
  sharp (x i) : n = c.L → (Y 0 x i).d (X i) ^ 2 ≺ₐ[G.res c.S] 1
  base (x y) : Y 0 x = Y 0 y
  step (t) : t < n → ∀ x j i,
    Y (t+1) (write x t j) i =
      (Y t x (a t (cap j₀ x t) j i)).mid (Y t x (b t (cap j₀ x t) j i))

namespace Cast

@[internal] def link (j₀ : J) (a : Policy n I J) : Trace.Link (Deck n J ×ᵢ I) :=
  ★(fun t p =>
    let x := fun i : Fin n => if i.val < t then p.1 i else j₀
    (x, a t x (if h : t < n then p.1 ⟨t,h⟩ else j₀) p.2))

theorem run (c : Clock G) [c.Fast] (w : (n : ℝˢ) ≼ c.t)
    (j₀ : J) (a b : Policy n I J) (X : I → V.Flag)
    (lX : Legal X) (bX : ∀ i, (X i).Within 0 1) (vol : V.dim ≼ₐ[c.d] 1) :
    ∃ Y, Cast c j₀ (fun t x j i => a t x j i) (fun t x j i => b t x j i) X Y := by
  obtain ⟨y,h⟩ := Trace.run c n w (link j₀ a) (link j₀ b) (fun p => X (isnd p))
    (by legal) (fun _ => bX _) vol
  have := h.lic
  refine ⟨fun t x i => y t (ipair (cap j₀ x t) i), by legal, fun _ _ _ => h.within ..,
    fun {g} hx _ _ _ => h.holds (fun p => hx _) _ _, fun x i => ?_, fun x i => ?_, ?_, ?_⟩
  · simpa using (h.zero (ipair (cap j₀ x 0) i)).1
  · simpa using (h.zero (ipair (cap j₀ x 0) i)).2
  · intro x z; funext i
    have e : cap j₀ x 0 = cap j₀ z 0 := by standardize; simp
    rw [e]
  intro t tn x j i
  have e (p : Policy n I J) z : link j₀ p t (ipair z i) =
      ipair (cap j₀ z t) (p t (cap j₀ z t) (get j₀ z t) i) := by standardize; rfl
  have l : t < t+1 := by standardize; omega
  rw [h.step t tn,e,e,cap_cap _ _ l.le,get_cap _ _ l,cap_write,get_write _ _ tn]

end Cast
end OAI.NumberTheory.EllipticRank.SAM
