module

public import OAI.NumberTheory.EllipticRank.ANG.Raw.Offer

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open Flow (Test)
open Filter
open scoped Topology

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B D : Type}

open Wind
variable {ι : Type} [Fintype ι]

variable {a : Chart S ι} {p q : Face ι} {f : α → A} {g : α → B}
variable {x : Station C α} {b : Booth C α} {u : Config S K α}
variable {k l : Sector ι}

/-- Ordinary station typing. -/
def Hue (a : Chart S ι) (x : Station C α) (k : Sector ι) (f : α → A) : Prop :=
  ∀ p : Face ι, (∀ s ∈ k, p (dir s) ≤ 0) → solo x a f p = 0

def cold (x : Station C α) : Booth C α :=
  ⟨x,none,simpleLab C _,0⟩

lemma cold_q (x : Station C α) (h : u.Good) :
    (cold x).q u = x.reel.price .cold u := by
  have e := (cold x).plain h (map_zero _)
  rw [show (cold x).t = 0 from rfl, map_zero, add_zero] at e
  exact e

lemma Offer.cold {c : ℝ} (h : Offer (cold x) 0 u c) :
    x.reel.price .cold u ≤ c := by
  have t := h.cost good_zero
  rwa [zero_add,cold_q _ h.good,cold_q _ good_zero,x.ready.roll.cold_zero,zero_add] at t

lemma Offer.move {c : ℝ} (h : Offer b u (tap a f p) c) (hf : Hue a b.x k f)
    (hle : ∀ s ∈ k, q (dir s) ≤ p (dir s)) : Offer b u (tap a f q) c := by
  have z := hf (q-p) (fun s m => sub_nonpos.mpr (hle s m))
  simpa [z] using h.copy q

namespace Hue

lemma mono (h : Hue a x k f) (hle : k ≤ l) : Hue a x l f :=
  fun p hp => h p fun s m => hp s (hle m)

lemma knows (h : Hue a b.x k f) (hle : ∀ s ∈ k, p (dir s) ≤ 0) : Knows b u a f p :=
  Offer.base.move h hle

lemma knowsCold (h : Hue a x k f) (hle : ∀ s ∈ k, p (dir s) ≤ 0) :
    Knows (cold x) u a f p :=
  h.knows hle

lemma make (h : ∀ p : Face ι, (∀ s ∈ k, p (dir s) ≤ 0) → Knows (cold x) 0 a f p) :
    Hue a x k f := fun p hp => le_antisymm (h p hp).cold (solo_nonneg ..)

lemma const (h : ∀ y z, f y = f z) : Hue a x k f :=
  make fun _ _ => Offer.read fun y z _ => h y z

lemma by_eq (h : Hue a x k f) (e : ∀ y z, f y = f z → g y = g z) :
    Hue a x k g :=
  make fun _ r => (h.knowsCold r).by_eq e

lemma by_pair {d : α → D} (h : Hue a x k f) (j : Hue a x k g)
    (e : ∀ y z, f y = f z → g y = g z → d y = d z) : Hue a x k d :=
  make fun _ r => ((h.knowsCold r).fetch₂ (j.knowsCold r) e).weaken (by simp)

lemma add [Add A] {g : α → A} (h : Hue a x k f) (j : Hue a x k g) :
    Hue a x k (f + g) :=
  h.by_pair j (fun _ _ => congrArg₂ (·+·))

lemma sub [Sub A] {g : α → A} (h : Hue a x k f) (j : Hue a x k g) :
    Hue a x k (f - g) :=
  h.by_pair j (fun _ _ => congrArg₂ (·-·))

lemma by_pi {I : Type} [Finite I] {V : I → Type} (z : ∀ i, α → V i)
    (h : ∀ i, Hue a x k (z i)) (e : ∀ y y', (∀ i, z i y = z i y') → f y = f y') :
    Hue a x k f := by
  refine make fun p hp => ?_
  let := Fintype.ofFinite I
  have t := Offer.sum Finset.univ (fun i => tap a (z i) p) (fun _ => 0)
    (fun i _ => (h i).knowsCold (u := 0) hp)
  simp only [Finset.sum_const_zero] at t
  exact t.fetch fun y y' hloc => e y y' fun i =>
    holds_sum (Finset.mem_univ i) holds_record hloc

lemma pi {I : Type} [Finite I] {V : I → Type} {z : α → ∀ i, V i}
    (h : ∀ i, Hue a x k (fun y => z y i)) : Hue a x k z :=
  by_pi _ h fun _ _ => funext

end Hue
end OAI.NumberTheory.EllipticRank.ANG
