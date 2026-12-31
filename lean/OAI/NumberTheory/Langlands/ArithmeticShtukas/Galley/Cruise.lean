module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Stereo
public import OAI.NumberTheory.Langlands.Reef

/-!
# Assembling crossing issuances
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications PIT Emission Filter
open scoped Ac

variable {K : Ac} [Tensor K] {I J : Type} [Serre.Available.{0}]
    {x : Cruise K I} {y : Cruise K J} {b : x.U.Branch y.U} {H : Helm x y b}

namespace Console

variable {α : Slat} (D : Console H α)
    (T : ∀ i, α (x.day i) → Type) (V : ∀ j, α (y.day j) → Type)
    (P : ∀ i u, T i u → Prop) (Q : ∀ j u, V j u → Prop)
    (R : ∀ i h, T i (D.near i h) → (∀ j, V j (D.far i h j)) → Prop)

omit [Serre.Available] in
private lemma move {A : Type} {B : A → Type} {s : ∀ u, B u → Prop}
    {a a' : A} (e : a=a') (t : B a) (ht : s a t) :
    ∃ t', s a' t' ∧ t ≍ t' := by
  subst e
  exact ⟨t, ht, .refl _⟩

theorem cruise (zero : ∀ j, ∃ v, Q j (D.right j) v)
    (h : ∀ᶠ i in x.U.f, ∀ h t, P i _ t →
      ∃ v, R i h t v ∧ ∀ j, Q j _ (v j))
    (t : ∀ i, T i (D.left i)) (ht : ∀ᶠ i in x.U.f, P i _ (t i)) :
    ∃ v : ∀ j, V j (D.right j),
      (∀ j, Q j _ (v j)) ∧
      ∀ᶠ i in x.U.f, ∀ h, ∃ t₀ v₀, R i h t₀ v₀ ∧ t₀ ≍ t i ∧ ∀ᶠ j in (b.over i).f, v₀ j ≍ v j := by
  let X j := {v // Q j (D.right j) v}
  let : ∀ j, Nonempty (X j) := fun j => ⟨⟨_, (zero j).choose_spec⟩⟩
  let S i (v : ∀ j, X j) := ∀ h, ∃ t₀ v₀, R i h t₀ v₀ ∧ t₀ ≍ t i ∧
    ∀ᶠ j in (b.over i).f, v₀ j ≍ (v j).1
  have tr : ∀ᶠ i in x.U.f, S i (Classical.epsilon (S i)) := by
    filter_upwards [h, H.fair, D.hit, ht] with i ih z hit it
    apply Classical.epsilon_spec
    obtain ⟨t₀, p, l⟩ := move (hit z).1.symm _ it
    obtain ⟨v, r, q⟩ := ih z t₀ p
    refine ⟨fun j => Classical.epsilon (fun w : X j => v j ≍ w.1),
      fun _ => ⟨_, _, r, l.symm, ?_⟩⟩
    filter_upwards [(hit z).2] with j e
    obtain ⟨w, a, c⟩ := move e _ (q j)
    exact Classical.epsilon_spec (p := fun w : X j => v j ≍ w.1) ⟨⟨w, a⟩, c⟩
  let v i := Classical.epsilon (S i)
  refine ⟨fun j => (v (b.base j) j).1, fun j => (v _ j).2, ?_⟩
  filter_upwards [tr] with i s
  intro z
  obtain ⟨a, g, r, l, n⟩ := s z
  refine ⟨_, _, r, l, ?_⟩
  filter_upwards [n, b.back i] with j nj e
  rw [e]
  exact nj

end Console

variable {r : Region x.M} {r' : Region y.M}

abbrev Cruise.Uses (x : Cruise K I) (r : Region x.M) {X Y} (f : x.Active X Y) :=
  ∀ᶠ i in x.U.f, (x.M.bench i).s.Supports (r i) (f i)

def Helm.Issues (H : Helm x y b) (r : Region x.M) (r' : Region y.M) :=
  ∀ᶠ i in x.U.f, ∀ h, (H.foot i h).lens.Issues (r i) r'

def Helm.Clears (H : Helm x y b) (r : Region x.M) (r' : Region y.M) :=
  ∀ᶠ i in x.U.f, ∀ h, (H.foot i h).lens.Clears (r i) r'

theorem Palm.clears {X Y X' Y'} (p : Palm H X X') (q : Palm H Y Y')
    (h : H.Clears r r') (f : x.Active X Y) (hf : x.Uses r f) :
    ∃ g, p.Rel q f g ∧ y.Uses r' g := by
  let c := p.channel q
  obtain ⟨g, u, n⟩ := (p.console.zip q.console).cruise
    (fun _ => c.tone _) (fun _ => c.tone _)
    (fun i _ => (x.M.bench i).s.Supports (r i))
    (fun j _ => (y.M.bench j).s.Supports (r' j))
    c.rel (fun j => ⟨_, (y.M.bench j).s.supports_zero ..⟩)
    (h.mono fun _ a z => a z _ _) f hf
  exact ⟨g, n, .of_forall u⟩

namespace Day
variable (d : Day)

abbrev pair := Atom d.N Grade × Atom d.N Grade

abbrev entry (u : d.pair) := Ent d.R d.bench.A u.1 u.2
abbrev peg (u : d.pair) := d.bench.Arr u.1.aux u.1.aux
abbrev coin (u : d.pair) := d.peg u × d.entry u

abbrev used (r : d.bench.S.Region) (u : d.pair) (f : d.entry u) :=
  d.bench.s.Supports r f.arr

abbrev spent (r : d.bench.S.Region) (u : d.pair) (f : d.coin u) :=
  d.bench.s.Supports r f.1 ∧ d.used r u f.2

omit [Serre.Available] in
lemma coin_diff {u v : d.pair} (e : u=v) {f : d.coin u} {g : d.coin v} (h : f ≍ g) :
    f.1 ≍ g.1 ∧ f.2 ≍ g.2 := by subst e h; exact ⟨.refl _, .refl _⟩
end Day

namespace Bud

variable {a c : Grain x.M.N} {a' c' : Grain y.M.N}
    (p : Bud H a a') (q : Bud H c c')

theorem clears (h : H.Clears r r') (f : Shoot x.M a c) (hf : f.tape.Uses x.U r) :
    ∃ g, p.Trades q f g ∧ g.tape.Uses y.U r' := by
  obtain ⟨g, u, n⟩ := (p.console.zip q.console).cruise
    (fun i => (x.day i).entry) (fun j => (y.day j).entry)
    (fun i => (x.day i).used (r i)) (fun j => (y.day j).used (r' j))
    (p.channel q).rel (fun j => ⟨0, (y.day j).bench.s.supports_zero ..⟩)
    (h.mono fun i t z => t z (p.row i z).cross
      ((H.foot i z).lens.tensor (q.row i z).cross ((H.foot i z).grade.v _)))
    f.val (hf.mono fun _ w => w () ())
  exact ⟨g, n, .of_forall fun j _ _ => u j⟩

theorem issues (h : H.Issues r r') (f : Shoot x.M a c) (hf : f.tape.Uses x.U r) :
    ∃ k g, p.Sail q f k g ∧ y.Uses r' k ∧ g.tape.Uses y.U r' := by
  obtain ⟨v, u, n⟩ := (p.console.zip q.console).cruise
    (fun i => (x.day i).entry) (fun j => (y.day j).coin)
    (fun i => (x.day i).used (r i)) (fun j => (y.day j).spent (r' j))
    (fun i z f v => (H.foot i z).grade.EntSail (p.row i z) (q.row i z) f
      (fun j => (v j).1) (fun j => (v j).2))
    (fun j => ⟨(0, 0), (y.day j).bench.s.supports_zero .., (y.day j).bench.s.supports_zero ..⟩)
    (h.mono fun i t z f hf => by
      obtain ⟨k, g, s, u⟩ := t z (p.row i z).cross
        ((H.foot i z).lens.tensor (q.row i z).cross ((H.foot i z).grade.v _)) f hf
      exact ⟨fun j => (k j, g j), s, u⟩)
    f.val (hf.mono fun _ w => w () ())
  refine ⟨fun j => (v j).1, fun j => (v j).2, ?_,
    .of_forall (fun j => (u j).1), .of_forall fun j _ _ => (u j).2⟩
  filter_upwards [n, (p.console.zip q.console).hit] with i s t
  intro z
  obtain ⟨_, _, e, l, m⟩ := s z
  refine ⟨_, _, _, e, l, ?_⟩
  filter_upwards [(t z).2, m] with j a
  exact (y.day j).coin_diff a

end Bud
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

