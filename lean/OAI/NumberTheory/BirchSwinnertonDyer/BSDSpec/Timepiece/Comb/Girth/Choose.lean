module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Girth.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Weft.Lens
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Force

/-!
# Choosing the path
Tie the path injectivity and gap arguments to the motion theorem.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat
open scoped Classical

universe v u

namespace Girth

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
  {X : C} {G : Grid (End X)} {W : Weft G} {I : Type} {p : Nat.Primes} {B : ℝ}

/-- Motion at a prescribed phase. In the tuned case one pair
among these vertices carries the invertibility tests; in the
transitive case the phase is prescribed directly. -/
lemma found (F : G.Frame (V p)) (pos : 0 < len X)
    (hk : ((p : ℕ) : End X) = 0)
    (e : Bool ↪ V p) (q : Phase p)
    (seek : (Nonempty (Tuning p W) ∧ Approves p W (F.along e) q) ∨ W.TransitiveAt p q) :
    Found (W.net F) q := by
  refine ⟨pos, fun t => ?_⟩
  have ne : Nonempty G.Kind := ⟨F.kind 0⟩
  rcases seek with ⟨tune,approve⟩ | trans
  · obtain ⟨D,c,a,l,Y,N,q',w,_,h⟩ :=
      W.focus pos hk ne (mode := none) tune F t
    have eq : q' = q := w.eq_of_approves approve
    subst q'
    exact ⟨D,c,a,l,Y,N,w,h⟩
  · obtain ⟨D,c,a,l,Y,N,q',w,hq,h⟩ :=
      W.focus pos hk ne (mode := some q) trans F t
    have eq : q = q' := Option.some.inj (hq (by simp))
    subst q'
    exact ⟨D,c,a,l,Y,N,w,h⟩

variable {F : G.Frame I} (K : Colors p W F B)

/-- Restrict to chosen vertices. -/
private def along {J : Type} (s : J ↪ I) : Colors p W (F.along s) B where
  pos := K.pos
  paint e r := K.paint (e.trans s) r
  cost e r := K.cost (e.trans s) r
  add t r b := K.add (t.trans s) r b
  shrink e := K.shrink (e.trans s)

/-- Embedding with prescribed endpoints. -/
private lemma choose_path (big : V p ↪ I) (e : Bool ↪ I) :
    ∃ s : V p ↪ I, e = (ends p).emb.trans s := by
  let j := big.trans (Equiv.swap (big (first p)) (e false)).toEmbedding
  have hj : j (first p) = e false := Equiv.swap_apply_left ..
  refine ⟨j.trans (Equiv.swap (j 0) (e true)).toEmbedding, ?_⟩
  symm
  ext (_|_)
  · exact (Equiv.swap_apply_of_ne_of_ne (j.injective.ne (first_ne p))
      (by rw [hj]; exact e.injective.ne (by decide))).trans hj
  · exact Equiv.swap_apply_left ..

theorem precise
    (hk : ((p : ℕ) : End X) = 0) (large : V p ↪ I)
    (e : Bool ↪ I) (q : Phase p)
    (seek : (Nonempty (Tuning p W) ∧ Approves p W (F.along e) q) ∨ W.TransitiveAt p q)
    {r : ℝ} (hr : 0 < r) (he : phase p r = q) :
    Loss (F.along e) (K.paint e r).mask (B * (r / (p : ℝ))) := by
  rcases (len_nonneg X).eq_or_lt with z|pos
  · have hz : Limits.IsZero X := Length.faithful z.symm
    intro t
    exact LM.ext (fun _ _ => hz.eq_of_src ..)
  obtain ⟨s, rfl⟩ := choose_path large e
  have hf : Found (W.net (F.along s)) (phase p (r / (p : ℝ))) := by
    rw [phase_div_prime p hr, he]
    exact found _ pos hk (ends p).emb q seek
  have h := endpoint_loss (along K s) (div_pos hr (prime_pos p)) hf
  rw [mul_div_cancel₀ _ (prime_pos p).ne'] at h
  exact h

end Girth
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
