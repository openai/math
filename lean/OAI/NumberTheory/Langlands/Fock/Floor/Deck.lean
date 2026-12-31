module

public import OAI.NumberTheory.Langlands.Fock.Floor.Loft
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Window action and display
-/

namespace OAI.NumberTheory.Langlands.Fock.Floor

open scoped Ac

variable {V : Ac.{0}} {P : Grade → Ac.{0}} {M : Grade → ℕ → Ac.{0}}
  [∀ u, Abel (P u)] [∀ u b, Abel (M u b)]
  (w : Grade) (T : Trunk P M)

private structure Both (u : Grade) (s : Spot) (f : BiAF (P u) (spotted M s) (Deck w M)) :
    Prop where
  exact : f.Exact
  fits {z} (p : PCut u s.u z) :
    Nonempty (BiAI f ((T.act p s.mem).post (dock w M (s.add p))))
  pos {X Y} : ¬ IsZeroA (f X Y) → openP w (some u) ∧ openM w s ∧ ∃ z, PCut u s.u z

variable (e : ∀ {u} {s : Spot} {z} (p : PCut u s.u z), (T.act p s.mem).Exact)

include e

private lemma both (u s) : ∃ f, Both w T u s f := by
  by_cases h : ∃ z, PCut u s.u z
  · obtain ⟨z,p⟩ := h
    refine ⟨_, post_exact_bi (e p) (dock_exact w M (s.add p)), ?_, ?_⟩
    · intro z' p'
      cases p.unique p'.toCut; exact ⟨.refl _⟩
    · intro X Y h
      have k : openM w (s.add p) := mark.live h
      exact ⟨⟨p.fst, p.left.trans k⟩, p.right.trans k, _, p⟩
  · exact ⟨blankBi .., blankBi_exact .., fun p => (h ⟨_,p⟩).elim,
      fun k => (k (.zero _)).elim⟩

public lemma action [Abel V] [QLinear V] [∀ u b, QLinear (M u b)]
    (S : Scalars V) (es : ∀ s : Spot, (T.see s.mem).Exact) :
    ∃ (n : BiAF (Loft w V P) (Deck w M) (Deck w M)) (F : AF (Deck w M) (Loft w V P)),
      n.Exact ∧ F.Exact ∧ Nonempty (Dressing T n F (post w V P) (dock w M)) ∧
      Nonempty (AI (n.left (point w P S)) (.id _)) := by
  obtain ⟨F,eF,see⟩ := mark.glue (h := openM w) (fun s => (T.see s.mem).seq (post w V P s.u))
    (fun s => (es s).seq (post_exact ..)) (fun h => (mark.live h).2)
  choose f hf using both w T e
  let unit (s) := (S.act (spotted M s)).post (dock w M s)
  let G : ∀ i s, BiAF (payload V P i) (spotted M s) (Deck w M)
    | none => unit
    | some u => f u
  obtain ⟨n,en,h⟩ := mark.glueBi (h := openP w) (k := openM w) G (by
      rintro (_ | u) s
      · exact post_exact_bi (S.exact _) (dock_exact ..)
      · exact (hf _ _).exact)
    (by
      rintro (_ | u) s
      · exact fun n => ⟨trivial, mark.live n⟩
      · exact fun n => ⟨((hf _ _).pos n).1, ((hf _ _).pos n).2.1⟩)
  refine ⟨n,F,en,eF,?_,?_⟩
  · refine ⟨⟨fun s => (see s).some, fun {u s z} p =>
      (h (some u) s).some.trans ((hf u s).fits p).some, ?_⟩⟩
    intro u s X Y l
    exact ((hf u s).pos (liveIso ((h (some u) s).some.app X Y) l)).2.2
  · let a (s) : AI ((dock w M s).seq (n.left (point w P S))) (dock w M s) :=
      (at_left n (loftV w V P) (dock w M s) (unit s) (h none s).some S.one).some.trans
        ((S.erase _).post _)
    obtain ⟨l,_⟩ := (dock_basis w M).lift (n.left (point w P S)) (.id _)
      (fun x => (a x.1).app x.2) (by rintro _ _ _ ⟨f⟩; exact (a _).natural f)
    exact ⟨l⟩

end OAI.NumberTheory.Langlands.Fock.Floor
