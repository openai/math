module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Concert

/-!
# Recovery for a single actor; recovering intertwining from a duet
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {u : Pitch}

namespace Actor
open Sun

variable {cap : ℝ} {m n : ℕ}

/-- Full recovery (events and scalars). -/
theorem Concert.full {ι : Type*} [Finite ι] {V : ι → C} {A : ∀ i, Actor p (V i)}
    {R : Subring (Log V)} (h : Concert A R cap True)
    (hp : ∀ i, (p : End (V i))^n = 0) (hc : IsClosed (R : Set (Log V))) (a) :
    (fun i => (A i).eval a) ∈ R := by
  cases a with
  | inl B => exact h.time hp hc B
  | inr a => exact h.scalar hp hc trivial a

variable {A : Actor p X}

/-- Wide resonant consoles lying in R. -/
def Solo (A : Actor p X) (R : Subring (End X)) (cap) :=
  ∀ b : ℝ, ∃ (u : Pitch) (k : Console (Cp p) (End X) u),
    b ≤ u.aperture ∧ A.Resonates k cap ∧ k.ring ≤ R

theorem Solo.recover {R : Subring (End X)} (h : Solo A R cap)
    (hp : (p : End X)^n = 0) (hc : IsClosed (R : Set (End X))) (a) :
    A.eval a ∈ R := by
  let V := fun _ : Unit => X
  have g : Concert (fun _ => A)
      (R.comap (Pi.evalRingHom (fun i => End (V i)) ())) cap True := by
    intro b
    obtain ⟨u,k,hu,h,hs⟩ := h b
    exact ⟨u,fun _ => k,hu,{
      low := fun d => hs (k.low_mem d)
      shift := fun _ => hs (k.shift_mem _)
      resonates := fun _ => h
      tay := fun c _ => hs (k.tay_mem c 1)
    }⟩
  exact g.full (fun _ => hp) (hc.preimage (continuous_apply ())) a

variable {Y : C} {B : Actor p Y}

section
variable {ι : Type*} (V : ι → C) {i j : ι} (f : V i ⟶ V j)

def relations : Subring (Log V) where
  carrier := {z | Links f (z i) (z j)}
  zero_mem' := .zero
  one_mem' := .one
  add_mem' hx hy := Links.add hx hy
  mul_mem' hx hy := Links.mul hx hy
  neg_mem' {x} hx := by
    rw [← zero_sub x]
    exact Links.zero.sub hx

lemma closed_relations : IsClosed (relations V f : Set (Log V)) := by
  change IsClosed {z : Log V | Links f (z i) (z j)}
  simp_rw [links_square]
  apply isClosed_eq
  · exact (RankMetric.continuous_comp.comp (Continuous.prodMk (continuous_apply i) continuous_const))
  · exact (RankMetric.continuous_comp.comp (Continuous.prodMk continuous_const (continuous_apply j)))

end

/-- Wide resonant consoles interlinked along f. -/
def Duet (A : Actor p X) (B : Actor p Y) (f : X ⟶ Y) (cap) :=
  ∀ b : ℝ, ∃ (u : Pitch) (k : Console (Cp p) (End X) u) (l : Console (Cp p) (End Y) u),
    b ≤ u.aperture ∧ A.Resonates k cap ∧ B.Resonates l cap ∧ k.Matches l f

theorem Duet.links {f} (h : Duet A B f cap) (hp : (p : End X)^n = 0) (hq : (p : End Y)^m = 0)
    (a) : Links f (A.eval a) (B.eval a) := by
  let V : Bool → C := fun i => cond i Y X
  let G : ∀ i, Actor p (V i) := fun i => Bool.rec A B i
  have g : Concert G (relations V (i := false) (j := true) f) cap True := by
    intro b
    obtain ⟨u,k,l,hu,hk,hl,hm⟩ := h b
    let z : Keys p V u := Bool.rec k l
    exact ⟨u,z,hu,{
      low := fun d => hm.low d
      shift := fun _ => hm.shift _
      resonates := by rintro (_|_); exact hk; exact hl
      tay := fun c _ => hm.tay c 1
    }⟩
  have hp : ∀ i, (p : End (V i))^(max n m) = 0 := by
    rintro (_|_)
    · exact pow_eq_zero_of_le (le_max_left n m) hp
    · exact pow_eq_zero_of_le (le_max_right n m) hq
  exact g.full hp (closed_relations ..) a

end Actor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
