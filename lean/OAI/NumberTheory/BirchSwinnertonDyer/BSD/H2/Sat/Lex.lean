module

public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Order.Extension.Well

/-!
# A small-universe saturation principle

Solve a W-type of potentially infinitary optimization requests
on a family of models closed under ultralimits.

In the entropy lift, `OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Sat.dispatch`
uses this principle to select states. Each request follows its children
in the well-order, so earlier objectives have priority in the lexicographic minimization.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter

@[expose] public section

namespace BSD.H2.Sat

universe u


/-- Lexicographically minimize a well-ordered family of objectives,
assuming the simultaneous upper set of attainable values is closed
under countably incomplete ultralimits. -/
theorem lex_min {K : Type} [LinearOrder K] [WellFoundedLT K]
    {A : Type u} [Nonempty A] (f : A → K → EReal)
    (compact : ∀ (I : Type) (l : Ultrafilter I),
      (∃ d : I → ℕ, Tendsto d (l : Filter I) atTop) →
      ∀ g : I → A, ∃ a : A, ∀ k x, (∀ᶠ i in l, f (g i) k ≤ x) → f a k ≤ x) :
    ∃ a, ∀ b k, (∀ j < k, f b j ≤ f a j) → f a k ≤ f b k := by
  let step (k : K) (r : ∀ j : K, j < k → EReal) :=
    sInf {x | ∃ a : A, (∀ j hj, f a j ≤ r j hj) ∧ f a k = x}
  let v : K → EReal := wellFounded_lt.fix step
  have eq (k) : v k = step k (fun j _ ↦ v j) := wellFounded_lt.fix_eq step k
  suffices ∃ a, ∀ k, f a k ≤ v k by
    obtain ⟨a,ha⟩ := this
    refine ⟨a, fun b k hb ↦ (ha k).trans ?_⟩
    rw [eq k]
    exact sInf_le (show _ from ⟨b, fun j h ↦ (hb j h).trans (ha j), rfl⟩)
  let T := {k : K ×ₗ ERealᵒᵈ // v (ofLex k).1 < OrderDual.ofDual (ofLex k).2}

  by_cases hT : Nonempty T
  swap
  · refine ⟨Classical.ofNonempty, fun k ↦ le_of_not_gt fun h ↦ hT ?_⟩
    exact ⟨⟨toLex (k,OrderDual.toDual _),h⟩⟩
  let k (t : T) : K := (ofLex t.val).1
  let x (t : T) : EReal := OrderDual.ofDual (ofLex t.val).2
  have h (t : T) : v (k t) < x t := t.property
  have w (u : T) : ∃ a, ∀ t ≤ u, f a (k t) ≤ x t := by
    have := h u
    rw [eq] at this
    obtain ⟨z,⟨a,ha,rfl⟩,hz⟩ := sInf_lt_iff.mp this
    refine ⟨a, fun t htu ↦ ?_⟩
    rcases (show k t < k u ∨ (k t = k u ∧ x u ≤ x t) from Prod.Lex.le_iff.mp htu)
      with hlt | ⟨he,hx⟩
    · exact (ha _ hlt).trans (h t).le
    rw [he]
    exact hz.le.trans hx
  choose p hp using w
  let l := Ultrafilter.of ((atTop : Filter T) ×ˢ (atTop : Filter ℕ))
  obtain ⟨a,ha⟩ := compact _ l ⟨_, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩
    (fun i ↦ p i.1)
  have hit (t : T) : f a (k t) ≤ x t := by
    apply ha
    filter_upwards [(tendsto_fst.mono_left (Ultrafilter.of_le _)).eventually (eventually_ge_atTop t)]
    exact fun i ↦ hp i.1 t
  exact ⟨a, fun j ↦ le_of_forall_gt_imp_ge_of_dense fun z hz ↦
    hit ⟨toLex (j,_),hz⟩⟩

/-- Shape of a tuple for sorts in `S`. -/
structure Shape (S : Type) where
  I : Type
  sort : I → S

/-- Infinitary optimization signature. -/
structure Profile where
  sort : Type
  op : Type
  args : op → Shape sort
  outs : op → Shape sort

/-- Models with (typically metric) bounds on points in each sort,
and objectives per operation. -/
structure Game (P : Profile) (M : Type u) where
  X : M → P.sort → Type
  small : ∀ {m s}, X m s → ℕ → Prop
  seed : ∀ m s n, ∃ x : X m s, small x n
  cost : ∀ {m : M} (t : P.op),
    (∀ j, X m ((P.args t).sort j)) →
    (∀ j, X m ((P.outs t).sort j)) → EReal

variable {P : Profile} {M : Type u} (G : Game P M)

namespace Game

abbrev In (m : M) (t : P.op) := ∀ j, G.X m ((P.args t).sort j)
abbrev Out (m : M) (t : P.op) := ∀ j, G.X m ((P.outs t).sort j)

/-- Comparison of models preserving bounds and nonincreasing objectives. -/
structure Map (m m' : M) where
  send : ∀ {s}, G.X m s → G.X m' s
  small : ∀ {s n} {x : G.X m s}, G.small x n → G.small (send x) n
  cost_le : ∀ t (a : G.In m t) (b : G.Out m t),
    G.cost t (fun j ↦ send (a j)) (fun j ↦ send (b j)) ≤ G.cost t a b

variable {G} {m m' m'' : M}


def Map.trans (f : G.Map m m') (g : G.Map m' m'') : G.Map m m'' where
  send x := g.send (f.send x)
  small h := g.small (f.small h)
  cost_le t a b := (g.cost_le t _ _).trans (f.cost_le t a b)

variable (G)

def Map.id (m) : G.Map m m where
  send x := x
  small h := h
  cost_le _ _ _ := le_rfl

def Bd {I : Type} {ms : I → M} {s} (x : ∀ i, G.X (ms i) s) :=
  ∃ n, ∀ i, G.small (x i) n

/-- Pointed ultralimit with lsc costs. Only acts on bounded sequences.
We totalize the function arbitrarily. -/
structure Limit {I : Type} (l : Ultrafilter I) (ms : I → M) where
  target : M
  lim : ∀ {s}, (∀ i, G.X (ms i) s) → G.X target s
  small : ∀ {s n} (x : ∀ i, G.X (ms i) s), (∀ i, G.small (x i) n) → G.small (lim x) n
  cost_le : ∀ t (a : ∀ i, G.In (ms i) t) (b : ∀ i, G.Out (ms i) t),
    (∀ j, G.Bd (fun i ↦ a i j)) → (∀ j, G.Bd (fun i ↦ b i j)) →
    ∀ r, (∀ᶠ i in l, G.cost t (a i) (b i) ≤ r) →
      G.cost t (fun j ↦ lim (fun i ↦ a i j)) (fun j ↦ lim (fun i ↦ b i j)) ≤ r

/-- Typical conclusion: selected subspaces closed under optimal solutions,
which remain optimal after every further comparison. -/
def Robust (Y : ∀ s, Set (G.X m s)) : Prop :=
  ∀ t (a : G.In m t), (∀ j, a j ∈ Y _) →
  ∀ n, ∃ b : G.Out m t,
    (∀ j, b j ∈ Y _ ∧ G.small (b j) n) ∧
    ∀ (m') (f : G.Map m m') (c : G.Out m' t), (∀ j, G.small (c j) n) →
      G.cost t a b ≤ G.cost t (fun j ↦ f.send (a j)) c

variable {G}

lemma Robust.image {Y} (h : G.Robust Y) (f : G.Map m m') :
    G.Robust (fun s ↦ f.send '' Y s) := by
  intro t a ha n
  choose a' ha' e using ha
  obtain ⟨b,hb,h⟩ := h t a' ha' n
  refine ⟨fun j ↦ f.send (b j), fun j ↦ ⟨⟨_,(hb j).1,rfl⟩,f.small (hb j).2⟩,
    fun m'' g c hc ↦ ?_⟩
  rw [← funext e]
  exact (f.cost_le t a' b).trans (h m'' (f.trans g) c hc)

end Game
end BSD.H2.Sat
end
/-! ## Syntax and ballots -/
namespace BSD.H2.Sat

universe u

private structure Socket (P : Profile) (s : P.sort) where
  t : P.op
  j : (P.outs t).I
  matches_sort : (P.outs t).sort j = s

private inductive Tree (P : Profile) : P.op → Type where
  | mk {t} (n : ℕ) (w : ∀ j, Socket P ((P.args t).sort j))
       (pred : ∀ j, Tree P (w j).t) : Tree P t

variable {P : Profile}
private abbrev Name (P : Profile) := Σ t, Tree P t


private structure Pin (P : Profile) (s : P.sort) where
  e : Socket P s
  p : Tree P e.t

private def Pin.name {s} (x : Pin P s) : Name P := ⟨_,x.p⟩

private def rad (k : Name P) : ℕ := match k.2 with
  | .mk n _ _ => n

private def input (k : Name P) : ∀ j, Pin P ((P.args k.1).sort j) :=
  match k.2 with
  | .mk _ w pred => fun j ↦ ⟨w j, pred j⟩

private lemma wf (P : Profile) :
    WellFounded (fun p k : Name P ↦ ∃ j, (input k j).name = p) := by
  constructor
  rintro ⟨k,t⟩
  induction t with
  | mk n w pred ih =>
    constructor
    rintro _ ⟨j,rfl⟩
    exact ih j

namespace Game

variable {M : Type u} (G : Game P M)

private structure Ballot where
  model : M
  out : ∀ k : Name P, G.Out model k.1
  small : ∀ k j, G.small (out k j) (rad k)

private instance [Nonempty M] : Nonempty (Ballot G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  choose f hf using G.seed m
  exact ⟨⟨m,fun k j ↦ f _ (rad k), fun k j ↦ hf _ _⟩⟩

variable {G}

namespace Ballot

private def read (b : Ballot G) {s} (x : Pin P s) : G.X b.model s :=
  x.e.matches_sort ▸ b.out x.name x.e.j

private lemma small_read (b : Ballot G) {s} (x : Pin P s) :
    G.small (b.read x) (rad x.name) := by
  rcases x with ⟨⟨_,_,rfl⟩,_⟩
  exact b.small _ _

private def args (b : Ballot G) (k : Name P) : G.In b.model k.1 :=
  fun j ↦ b.read (input k j)

private def score (b : Ballot G) (k : Name P) :=
  G.cost k.1 (b.args k) (b.out k)

private theorem compact {I : Type} (l : Ultrafilter I)
    (bs : I → Ballot G)
    (L : G.Limit l (fun i ↦ (bs i).model)) :
    ∃ b : Ballot G, ∀ k x, (∀ᶠ i in l, score (bs i) k ≤ x) → b.score k ≤ x := by
  let b : Ballot G :=
    { model := L.target
      out := fun k j ↦ L.lim (fun i ↦ (bs i).out k j)
      small := fun k j ↦ L.small _ (fun i ↦ (bs i).small k j) }
  have E {s} (p : Pin P s) : b.read p = L.lim (fun i ↦ (bs i).read p) := by
    rcases p with ⟨⟨_,_,rfl⟩,_⟩
    rfl
  refine ⟨b, fun k x h ↦ ?_⟩
  unfold score args
  simp only [E]
  exact L.cost_le k.1 (fun i ↦ (bs i).args k) (fun i ↦ (bs i).out k)
    (fun j ↦ ⟨_,fun i ↦ (bs i).small_read (input k j)⟩)
    (fun j ↦ ⟨_,fun i ↦ (bs i).small k j⟩)
    x h

/- At a lex winner, the output at each name is optimal conditioned on
its input. To prove it, push all names through comparison except one,
replacing that output. -/


private theorem optimal [LinearOrder (Name P)]
    (leaves : ∀ (k : Name P) j, (input k j).name < k)
    (b : Ballot G)
    (win : ∀ b' : Ballot G, ∀ k, (∀ z < k, b'.score z ≤ b.score z) → b.score k ≤ b'.score k)
    (k : Name P) (m') (f : G.Map b.model m') (c : G.Out m' k.1)
    (hc : ∀ j, G.small (c j) (rad k)) :
    b.score k ≤ G.cost k.1 (fun j ↦ f.send (b.args k j)) c := by
  let b' : Ballot G :=
    { model := m'
      out := Function.update (fun z : Name P ↦ fun j ↦ f.send (b.out z j)) k c
      small := by
        intro z j
        by_cases h : z = k
        · subst z
          rw [Function.update_self]
          exact hc j
        rw [Function.update_of_ne h]
        exact f.small (b.small _ _) }
  have out₀ : b'.out k = c := by simp [b']
  have out₁ (z : Name P) (hz : z < k) : b'.out z = fun j ↦ f.send (b.out z j) :=
    by simp [b',hz.ne]
  have read₁ {s} (x : Pin P s) (hx : x.name < k) : b'.read x = f.send (b.read x) := by
    rcases x with ⟨⟨t,j,rfl⟩,p⟩
    exact congrFun (out₁ _ hx) j
  have args₁ (z : Name P) (hz : z ≤ k) : b'.args z = fun j ↦ f.send (b.args z j) :=
    funext fun j ↦ read₁ _ ((leaves z j).trans_le hz)

  have old (z) (hz : z < k) : b'.score z ≤ b.score z := by
    rw [score,args₁ z hz.le,out₁ z hz]
    exact f.cost_le _ _ _
  have := win b' k old
  unfold score at this
  rw [args₁ k le_rfl,out₀] at this
  exact this

private theorem robust [LinearOrder (Name P)]
    (leaves : ∀ (k : Name P) j, (input k j).name < k)
    (b : Ballot G)
    (win : ∀ b' : Ballot G, ∀ k, (∀ z < k, b'.score z ≤ b.score z) → b.score k ≤ b'.score k) :
    ∃ Y : ∀ s, Set (G.X b.model s), G.Robust Y := by
  refine ⟨fun _ ↦ Set.range b.read, ?_⟩
  intro t a ha n
  choose x hx using ha
  let k : Name P := ⟨t, .mk n (fun j ↦ (x j).e) (fun j ↦ (x j).p)⟩
  have ea : b.args k = a := funext hx
  refine ⟨b.out k, fun j ↦ ⟨⟨⟨⟨t,j,rfl⟩,k.2⟩,rfl⟩,b.small k j⟩,
    fun m' f c hc ↦ ?_⟩
  rw [← ea]
  exact optimal leaves b win k m' f c hc

end Ballot


variable (G)

/-- **Skolem optimum principle.** For a nonempty class of models closed under
countably incomplete ultralimits (lsc objectives), there is a model with a
selected subset in each sort, closed under solutions to bounded optimization
problems over selected inputs. These solutions remain optimal after every
comparison preserving bounds and not increasing costs. -/
public theorem exists_robust [Nonempty M]
    (h : ∀ (I : Type) (l : Ultrafilter I), (∃ d : I → ℕ, Tendsto d (l : Filter I) atTop) →
      ∀ ms : I → M, Nonempty (G.Limit l ms)) :
    ∃ (m : M) (Y : ∀ s, Set (G.X m s)), G.Robust Y := by
  let r (p k : Name P) := ∃ j, (input k j).name = p
  have : WellFounded r := wf P
  obtain ⟨s,hs,hw⟩ := WellFounded.exists_well_order_ge r
  let := IsWellOrder.linearOrder s
  have : WellFoundedLT (Name P) := show WellFounded s from inferInstance
  obtain ⟨b,hb⟩ := lex_min (A := Ballot G) Ballot.score (by
    intro I l d bs
    obtain ⟨L⟩ := h I l d (fun i ↦ (bs i).model)
    exact Ballot.compact l bs L)
  exact ⟨_,Ballot.robust (fun k j ↦ hs _ _ ⟨j,rfl⟩) b hb⟩

end Game
end BSD.H2.Sat

end OAI.NumberTheory.BirchSwinnertonDyer
