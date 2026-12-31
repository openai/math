module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Drift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Badge

/-!
Mix stacks along the ghost index. Price/badge data comes from index zero; behind uses all
indices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk Filter Topology
open scoped Classical
set_option autoImplicit false

namespace Intake

variable {lens : Unit} [Observer lens] [VerticalSystem]
  {V : Venue} {L J : Type} [Finite L] (g : ℕ → J)

def splice (a : J → Pad V L) : Pad V L :=
  fun p i ↦ a (g i.2.2) p i

lemma arc {t} {a b c : J → Pad V L} (h : ∀ j, Pad.Arc t (a j) (b j) (c j)) :
    Pad.Arc t (splice g a) (splice g b) (splice g c) := by
  intro ht p i
  convert! h (g i.2.2) ht p i using 1
  funext k
  cases k <;> rfl

def stitch (A : J → Stack V L) : Stack V L :=
  fun s r ↦ splice g (fun j ↦ A j s r)

private lemma splice_rate (a : J → Pad V L) :
    (splice g a).rate = (a (g 0)).rate := rfl

private lemma splice_sup_rate (a : J → Pad V L) (b : Pad V L) :
    (splice g a ⊔ b).rate = (a (g 0) ⊔ b).rate := by
  have h : splice g a ⊔ b = splice g (fun j ↦ a j ⊔ b) := rfl
  exact (congrArg Pad.rate h).trans (splice_rate ..)

variable [Finite J] {A : J → Stack V L}

lemma sound (h : ∀ j, Sound (A j)) : Sound (stitch g A) where
  sparse := by
    have e : ∀ᶠ n in atTop, ∀ j, Scale.Uses n (A j) :=
      eventually_all.mpr fun j ↦ (h j).sparse
    filter_upwards [e] with n hn s t hst
    funext r
    simp only [stitch, fun j ↦ hn j hst]
  shape := ⟨(h (g 0)).shape.dil, fun t x y ↦ arc g (fun j ↦ (h j).shape.arc t x y)⟩
  arc s t x y := arc g (fun j ↦ (h j).arc s t x y)
  ok := (h (g 0)).ok
  nice s t ht :=
    let n := (h (g 0)).nice s t ht
    ⟨n.ok, n.nonneg⟩

lemma badge {d : J → ℝ} {H k : ℝ} (h : ∀ j, Badge (A j) (d j) H k) :
    Badge (stitch g A) (d (g 0)) H k where
  toSound := sound g fun j ↦ (h j).toSound
  drop := (h (g 0)).drop
  comparison := (h (g 0)).comparison
  paid := (h (g 0)).paid

lemma ready {R : Cast L} (h : ∀ j, Ready (A j) R) : Ready (stitch g A) R := by
  choose C hc using h
  refine ⟨stitch g C, sound g (fun j ↦ (hc j).core), ?_, ?_, ?_⟩
  · have e : (fun j ↦ home (C j) R) = A := funext fun j ↦ (hc j).assembled
    rw [← e]
    rfl
  · intro D he r
    refine ((hc (g 0)).tends _ he r).congr (fun s ↦ Eq.symm ?_)
    unfold walk stitch
    exact congrArg₂ (· - ·) (splice_sup_rate ..) (splice_rate ..)
  · intro D he r a d x ha hx
    have k : ∀ᶠ s in through, ∀ j, a.b.send a.x s x ≤ walk (C j) D s r :=
      eventually_all.mpr fun j ↦ (hc j).behind D he r ha hx
    filter_upwards [k] with s hs p i
    exact hs (g i.2.2) p i

end Intake
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
