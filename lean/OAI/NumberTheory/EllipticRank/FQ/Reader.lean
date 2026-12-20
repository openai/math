module
public import OAI.NumberTheory.EllipticRank.FQ.Digest

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Reader
open _root_.OAI.NumberTheory.EllipticRank.Inv Palette OAI.NumberTheory.RankCircuits NSA
set_option synthInstance.maxSize 4096

variable {P : Palette} {E : P.Extra}

/-- The ordinary compilation for master oracle exists. -/
theorem exists_reader [Countable P.C.Key] (a : Space 6 P.C.Aux)
    {b : Book P.K} (s : Spines b) (c : Contract E) : Nonempty (Reader P E b) := by
  classical
  let screen (t : P.Ticket) : Set (Data s) := digest E s '' {x | wins E x t}
  obtain ⟨enc⟩ : Nonempty (Set (Data s) ↪ ShelfModel.Alphabet 32) :=
    (space s a).set.mono (by decide)
  let post (t : P.Ticket) : Oracle.Ticket := ⟨enc (screen t)⟩
  have : Nonempty P.Ticket := ⟨.menu ⟨∅,by simp,by simp⟩⟩
  let pre := Function.invFun post
  have obtain_state (w : Oracle.World) :
      ∃ x : State P, w.card ≤ P.s.M → ∀ i ∈ w, wins E x (pre i) := by
    by_cases h : w.card ≤ P.s.M
    · obtain ⟨p,f,u,v,g⟩ := c (w.image pre) (Finset.card_image_le.trans h)
      exact ⟨⟨p,f,u,v⟩,fun _ _ hi => g _ (Finset.mem_image_of_mem _ hi)⟩
    · obtain ⟨p,f,u,v,_⟩ := c ∅ (by simp)
      exact ⟨⟨p,f,u,v⟩,fun h' => (h h').elim⟩
  choose x wx using obtain_state
  refine ⟨⟨_,_,fun w => (x w).blanket,fun w => (x w).cap,fun t u => ⟨post t,fun w h m => ?_⟩⟩⟩
  have show_mem : digest E s (x w) ∈ screen t := by
    have eq : post (pre (post t)) = post t := Function.invFun_eq ⟨t,rfl⟩
    have eq' : screen (pre (post t)) = screen t :=
      enc.injective (congrArg Oracle.Ticket.code eq)
    rw [← eq']
    exact ⟨_,wx w h _ m,rfl⟩
  obtain ⟨y,hy,g⟩ := show_mem
  exact Same.winning g t u hy
