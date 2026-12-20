module
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Copy
public import OAI.NumberTheory.RankCircuits.DeskTheory.Grading

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Flow DeskTheory DeskTheory.Proof Kit

/-- Cf. OAI.NumberTheory.RankCircuits/Flow/Rebate. -/
lemma deck_family {F : Flow} {I : Type} [Fintype I]
    {A : I → Type} [∀ i, AddCommGroup (A i)] (d : I → F.Desk)
    (f : ∀ i, F.Sym (d i) → A i) :
    Deck.mk (.ofFamily d) 0 (fun w i => f i (w i)) =
      Deck.pi (fun i => Deck.mk (.single (d i)) 0 (f i)) := by
  rw [Deck.pi_mk]
  let e : I ≃ (Σ _ : I, Unit) := ⟨fun i => ⟨i,()⟩, Sigma.fst, fun _ => rfl, fun _ => rfl⟩
  exact Deck.reindex _ _ e (.refl _) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Config.Costs S K} {k : Kit C}

scoped instance laws (k : Kit C) : Laws k.setup.flow := k.flow_laws

lemma joint_ht (c : Ctx k.setup.flow) :
    (jointDesk c).ht ≤ ∑ i, (c.desk i).2.ht := by
  simpa [Desk.ht] using! Kit.joint_liquid c (fun _ => 0)

lemma joint_pair {A : Type} [AddCommGroup A] (c : Ctx k.setup.flow) (f : c.Ω → A) :
    Deck.mk (jointDesk c).ctx 0 f ≤ Deck.mk c 0 f ∧
    Deck.mk c 0 f ≤ Deck.mk (jointDesk c).ctx 0 f := by
  have eq {B : Type} (d : Ctx k.setup.flow) (g : A → d.Ω → B) :
      ((jointDesk c).ctx.prod d).ent (fun x => g (f x.1) x.2) =
        (c.prod d).ent (fun x => g (f x.1) x.2) :=
    (k.desk_joint _ _ _).trans (ent_prod ..).symm
  constructor
  · apply Deck.mk_le
    refine ⟨subset_rfl, ?_⟩
    intro d B g
    exact (eq d g).le
  · apply Deck.mk_le
    refine ⟨subset_rfl, ?_⟩
    intro d B g
    exact (eq d g).ge

lemma joint_rank {A : Type} (c : Ctx k.setup.flow) (f : c.Ω → A) (q) :
    (Deck.mk (jointDesk c).ctx 0 f).rank none q = (Deck.mk c 0 f).rank none q := by
  rw [Deck.rank_mk, Deck.rank_mk]
  exact (k.desk_cold _ _).trans (Q_cold ..).symm

variable {I : Type} [Fintype I]
variable {A : I → Type} (x : ∀ i, Packet k.setup.flow (A i))

abbrev company := Ctx.ofFamily (fun i => (x i).desk)

/-- Joint packet. -/
abbrev together : Packet k.setup.flow (∀ i, A i) where
  desk := (jointDesk (company x)).bundle
  signal z i := (x i).signal (z i)
  inj _ _ e := funext fun i => (x i).inj (congrFun e i)

lemma together_ht :
    k.setup.flow.ht (together x).desk ≤ ∑ i, k.setup.flow.ht (x i).desk :=
  joint_ht (company x)

lemma together_carry (tr : k.Traffic) (i) :
    (x i).desk.2.Carries id (together x).desk.2 (fun z => z i) :=
  (tr.merge (company x)).carry i

variable [∀ i, AddCommGroup (A i)]

lemma together_family :
    Deck.mk (company x) 0 (together x).signal = Deck.pi fun i => (x i).deck :=
  deck_family _ _

lemma together_deck :
    (together x).deck ≤ Deck.pi (fun i => (x i).deck) ∧
    Deck.pi (fun i => (x i).deck) ≤ (together x).deck := by
  rw [← together_family]
  exact joint_pair (company x) _

lemma together_rank (q) :
    (together x).deck.rank none q = (Deck.pi (fun i => (x i).deck)).rank none q := by
  rw [← together_family]
  exact joint_rank (company x) _ q
