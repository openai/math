module

public import OAI.NumberTheory.BSD.C09.Mask.Padding

/-!
# Pressure for a realized dye

Through the two-mesh comparison. Variables on the leaf side and targets
may follow the selection of dye. We never lift these as data boundedly or
uniformly over all choices.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Mask

open HeckeWeil.AR ShaFiniteness Stage Obj Filter Topology

variable {A B C : AC} [A.Tensor] [B.Tensor] [C.Tensor] {G : PhaseGroup}
  {p : Path A B C} {T : Kernel A G} {S : Kernel C G} {ι : Type} [Finite ι]

/-- Coupling all standard arenas at bundle/pair level. -/
structure Layout (f : Frame p T S) where
  pair {κ : Type} [Finite κ] (v : κ → ℝ) :
    Pair p (fun _ => (Arena.std T v).X) (Arena.std S v).X
  cyl {κ : Type} [Finite κ] (v : κ → ℝ) (j : κ)
    {U : Index → (T.tape (v j)).Cut} {u : (S.tape (v j)).Cut} :
    (f.tape (v j)).Match U u →
      (pair v).Match (fun i => (Arena.std T v).cyl j (U i)) ((Arena.std S v).cyl j u)

def Layout.table {f : Frame p T S} (l : Layout f) (v : ι → ℝ) :
    Table p (Arena.std T v) (Arena.std S v) :=
  ⟨l.pair v, fun j k => l.cyl v j (f.K _ k)⟩

structure Ready (T : Kernel A G) : Prop extends StarData T where
  valid {κ : Type} [Finite κ] (a : Arena T κ) (X : A.Bundle)
    (k : κ → Profile G) (M : (a.X ⊗ᵦ X).Cut) (P : Tags (a.X ⊗ᵦ X).Cut)
    (now : Prop) (h : now → X.Neutral) (hr : ∀ j, T.cost.Regular (k j))
    (hM : Nice now (a.X ⊗ᵦ X) M)
    (hP : ∀ u ∈ P, Nice now (a.X ⊗ᵦ X) u.2)
    (ha : P.Apart) :
    (arenaTest a X k M P).Valid now

lemma arenaTest_now (a : Arena T ι) (X : A.Bundle)
    (k : ι → Profile G) (M : (a.X ⊗ᵦ X).Cut) (P : Tags (a.X ⊗ᵦ X).Cut) (w) :
    (arenaTest a X k M P).value 1 w =
      (a.X ⊗ᵦ X).D.pressureBetween ⊥ (a.target X k M) w P.penalty := by
  rw [Test.value_now]
  simp only [Test.opp, Spokes.opp, arenaTest, Profile.tr_one, Arena.target,
    Arena.slots, tens_left_iInf]

lemma Pair.lift_clear {X x} (r : Pair p X x) :
    ∃ lift : (i : Index) → x.Cut → (X i).Cut, ∀ u, x.Clear u →
      r.Match (fun i => lift i u) u ∧ ∀ i, Nice False (X i) (lift i u) := by
  choose! U h k using fun u (h : x.Clear u) => r.lift_good h.good
  exact ⟨fun i u => U u i, fun u hu => ⟨h u hu, fun i => ⟨k u hu i, False.elim⟩⟩⟩

variable [A.Ambient] [C.Ambient] [Hardening.API]

lemma Table.rule {f : Frame p T S} {a : Arena T ι} {b : Arena S ι} (l : Table p a b)
    (hT : Ready T) (hS : Ready S)
    {s} (hs : Stamp T.cost s)
    {e} (m : Realizes f (varying T s) e) : e.Rule b := by
  intro x w k M P hx hk hM hP ha
  obtain ⟨X, ⟨r⟩⟩ := p.of_post x
  obtain ⟨lift,h⟩ := (l.pair.tens r).lift_clear
  have hr : ∀ j, T.cost.Regular (k j) := by rw [f.cost]; exact hk
  have hp u (hu : u ∈ P) := h _ (hP u hu)
  have hs' : Stamp S.cost s := by rw [← f.cost]; exact hs
  rw [← arenaTest_now]
  refine two_mesh hT.toStarData hS.toStarData hs hs'
    (hS.valid _ _ _ _ _ _ (fun _ => hx) hk ⟨hM.good, fun _ => hM⟩
      (fun u hu => ⟨(hP u hu).good, fun _ => hP u hu⟩) ha)
    (fun i => arenaTest a (X i) k (lift i M) (P.on (lift i))) ?_ ?_
    (l.pair.tens r).tendsto_rank
    (l.read f _ r m w lift M P (h M hM).1 (fun _ hu => (hp _ hu).1)) ?_
  · intro i
    refine hT.valid _ _ _ _ _ _ False.elim hr ((h M hM).2 i) ?_ (ha.on _)
    intro u hu
    obtain ⟨v,hv,rfl⟩ := (Tags.mem_on ..).mp hu
    exact (hp v hv).2 i
  · exact fun _ he i => he.on (lift i)
  · intro j
    obtain ⟨m'⟩ := f.realize_mesh s (plan j).cells
    exact l.read f _ r m' w lift M P (h M hM).1 (fun _ hu => (hp _ hu).1)

lemma Frame.exists_done [SectionAPI] [T.Sound] [A.Ntensor]
    (f : Frame p T S) (l : Layout f) (g : Carries p)
    (hT : Ready T) (hS : Ready S) : ∃ e : Dye S, e.Done := by
  obtain ⟨s,hs⟩ := exists_stamp hT.cost
  obtain ⟨e,h,⟨m⟩⟩ := f.realize_bright g (varying T s) fun i => Dye.mesh_bright s _
  exact ⟨e,h.neutral,h.rank,h.pattern,h.clear,fun v => (l.table v).rule hT hS hs m⟩

end OAI.NumberTheory.BSD.C09.Mask
