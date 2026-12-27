module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Fuzzy

/-!
# Tame lifting of sensor masks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open _root_.CategoryTheory CategoryTheory Category P2 P3 Log BSD.Bound

variable {R : Realization} {p : Nat.Primes}
    {I J : Type} {u : I → ℝ} {v : J → ℝ}
    {S : I → Set ℝ} {W : I → Loom R p} {n : I → ℕ}

structure Stage (u : I → ℝ) (S : I → Set ℝ) (W : I → Loom R p) (n : I → ℕ) : Prop
    extends Loom.Nice (.basic u) S W where
  spare : ∀ i, ∃ y ∈ S i, (W i).x ≠ y
  pos : ∀ i, 1 ≤ n i
  poly : Poly u (fun i => n i)


namespace Stage

variable (h : Stage u S W n)

include h

lemma reindex (r : J → I) (le : Poly v (u ∘ r)) :
    Stage v (S ∘ r) (W ∘ r) (n ∘ r) :=
  let a := h.toNice.pull r
  let l : ((Budget.basic u).comp r).Le (.basic v) := .of_same_scale le rfl
  ⟨⟨ScaledModerate.mono a.ok l.rel l.scaleRatio,a.mem⟩,
    fun _ => h.spare _,fun _ => h.pos _,le.trans (h.poly.comp r)⟩

lemma pull (r : J → I) :
    Stage (u ∘ r) (S ∘ r) (W ∘ r) (n ∘ r) :=
  h.reindex r (.refl _)

end Stage


def Shown (R : Realization) (p : Nat.Primes) (n : I → ℕ) (u : I → ℝ) (S : I → Set ℝ)
    {X Y : I → Raw R.A}
    (f : ∀ i, (R.eye p (n i)).obj (X i) ⟶ (R.eye p (n i)).obj (Y i)) : Prop :=
  ∃ g : ∀ i, X i ⟶ Y i, Tight R (.basic u) S g ∧
    ∀ i, (R.eye p (n i)).map (g i) = f i

namespace Shown

variable {X Y Z : I → Raw R.A}
  {f g : ∀ i, (R.eye p (n i)).obj (X i) ⟶ (R.eye p (n i)).obj (Y i)}


lemma congr (h : Shown R p n u S f) (eq : ∀ i, f i = g i) :
    Shown R p n u S g := funext eq ▸ h


lemma id (h : Tight R (.basic u) S (fun i => 𝟙 (X i))) :
    Shown R p n u S (fun i => 𝟙 ((R.eye p (n i)).obj (X i))) :=
  ⟨_,h,fun _ => CategoryTheory.Functor.map_id ..⟩

lemma comp {a : ∀ i, (R.eye p (n i)).obj (Y i) ⟶ (R.eye p (n i)).obj (Z i)}
    (hf : Shown R p n u S f) (ha : Shown R p n u S a) :
    Shown R p n u S (fun i => f i ≫ a i) := by
  obtain ⟨_,h,x⟩ := hf
  obtain ⟨_,k,y⟩ := ha
  exact ⟨_,h.comp k,fun _ => by rw [Functor.map_comp,x,y]⟩

lemma sub (hf : Shown R p n u S f) (hg : Shown R p n u S g) :
    Shown R p n u S (fun i => f i - g i) := by
  obtain ⟨_,h,x⟩ := hf
  obtain ⟨_,k,y⟩ := hg
  exact ⟨_,h.sub k,fun _ => by rw [Functor.map_sub,x,y]⟩


end Shown

variable [R.World]

abbrev TicketShown (u : I → ℝ) (S : I → Set ℝ) (W : I → Loom R p) (n : I → ℕ)
    (K : I → Skin p) : Prop :=
  ∀ s : I → ℝ, Moderate u s → Shown R p n u S (fun i => (W i).ticket (n i) (s i) (K i))

lemma TicketShown.inf {K L : I → Skin p}
    (h : TicketShown u S W n K) (k : TicketShown u S W n L) :
    TicketShown u S W n (fun i => K i ⊓ L i) :=
  fun s l => ((h s l).comp (k s l)).congr (fun _ => (Loom.ticket_inf ..).symm)

lemma TicketShown.compl {K : I → Skin p} (h : TicketShown u S W n K)
    (g : Stage u S W n) :
    TicketShown u S W n (fun i => (K i)ᶜ) :=
  fun s l => ((Shown.id (g.toNice.clean s)).sub (h s l)).congr
    (fun _ => (Loom.ticket_compl ..).symm)

def Clear (R : Realization) [R.World] (p : Nat.Primes) : Prop :=
  ∀ {I : Type} {u S W n}, Stage (R := R) (p := p) u S W n →
    ∀ t : I → Stamp p, TicketShown u S W n (fun i => cap p (t i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
