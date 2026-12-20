module

public import OAI.NumberTheory.BSD.C10.Sec.Engine
public import OAI.NumberTheory.BSD.C10.Sec.Raw
public import OAI.NumberTheory.BSD.Cat.Neutral.Tensor
public import OAI.NumberTheory.BSD.Cat.Nary
public import OAI.NumberTheory.BSD.C09.Vol.Player
public import OAI.NumberTheory.BSD.C09.Vol.Section
public import OAI.NumberTheory.BSD.C09.Vol.Profile

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.C09.Player

open C10

variable {G : PhaseGroup} {D : Deck G} (p : Player D)

theorem neutralTape (t : ℝ) : (p.T.tape t).Neutral :=
  (p.M.clear t ⟨0,0⟩).1

/-- The tape in the neutral category. -/
@[implicit_reducible] def tapeObj (t : ℝ) : D.A.N.Obj :=
  (p.T.tape t).nobj (p.neutralTape t)

variable {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ]

/-- Carrier: tensor of tapes. -/
abbrev cabin (w : ι → ℝ) : D.A.N.Obj :=
  tensor (fun j => p.tapeObj (w j))

/-- Associated arena. -/
abbrev arena (w : ι → ℝ) : Arena p.T ι :=
  .std p.T w

/-- The section cut in the generic category. -/
def stamp (w : ι → ℝ) (B : WGraph ι) : (D.A.nG.obj (p.cabin w)).Cut :=
  (p.arena w).sec (B.profile G)

/-- Join of mask cylinders. -/
def curtains (w : ι → ℝ) (q : ι → Portion) : (D.A.nG.obj (p.cabin w)).Cut :=
  ⨆ j : ι, (p.arena w).cyl j (p.M.mask (w j) (q j))

/-- Reorder along a width-preserving bijection. -/
def reorder {w : ι → ℝ} {w' : κ → ℝ}
    (e : κ ≃ ι) (h : ∀ j, w (e j) = w' j) :
    p.cabin w ≅ₒ p.cabin w' :=
  (funext h : (fun j => w (e j)) = w') ▸
    (tensorEquiv e (fun i => p.tapeObj (w i))).symm

theorem reorder_def (w : ι → ℝ) (e : κ ≃ ι) :
    p.reorder (w := w) (w' := fun j => w (e j)) e (fun _ => rfl) =
      (tensorEquiv e (fun i => p.tapeObj (w i))).symm := rfl

/-- Split along a width-preserving partition. -/
def splice {w : ι → ℝ} {u : κ → ℝ} {v : τ → ℝ}
    {f : κ ↪ ι} {g : τ ↪ ι} (b : Partition f g)
    (h : ∀ j, w (f j) = u j) (k : ∀ j, w (g j) = v j) :
    p.cabin w ≅ₒ p.cabin u ⊗ₒ p.cabin v :=
  (p.reorder (w' := Sum.elim u v) b.equiv (Sum.rec h k)).trans
    (tensorSum (fun i => p.tapeObj (Sum.elim u v i)))

variable {c d z : Cfg} {P : Pack palette}

abbrev secCabin (c : Cfg) (i : Ind) :=
  p.cabin (c.widthAll p.N.a i)

abbrev outCabin (P : Pack palette) (i : Ind) :=
  p.cabin (P.width p.N.a i)

abbrev secArena (c : Cfg) (i : Ind) :=
  p.arena (c.widthAll p.N.a i)

abbrev outArena (P : Pack palette) (i : Ind) :=
  p.arena (P.width p.N.a i)

def relabel (f : c.Iso d) (i : Ind) :
    p.secCabin c i ≅ₒ p.secCabin d i :=
  (p.reorder (Equiv.ofBijective f.nodeAll ⟨f.nodeAll.injective, f.nodeAll_surj _⟩)
    (f.widthAll_nodeAll p.N.a i)).symm

def block (b : Block c d z) (i : Ind) :
    p.secCabin d i ≅ₒ p.secCabin c i ⊗ₒ p.secCabin z i :=
  p.splice (b.nodePartition _) (b.widthAll_nodeAll _ _) (b.rest.widthAll_nodeAll _ _)

def face (f : Face c d P) (i : Ind) :
    p.secCabin d i ≅ₒ p.secCabin c i ⊗ₒ p.outCabin P i :=
  p.splice (f.nodePartition _) (f.widthAll_nodeAll _ _) (f.widthAll_detached _ _)

theorem empty_blank (n : ℕ) :
    IsEmpty ((Config.blank palette .empty).NodeAll n) := by
  constructor
  rintro (v | ⟨b | j, _⟩)
  · exact Empty.elim v.1
  · exact Empty.elim b
  · exact Empty.elim j

def blank (i : Ind) :
    p.secCabin (.blank palette .empty) i ≅ₒ D.A.N.unit :=
  letI := empty_blank (spanN i)
  tensorEmpty _

end OAI.NumberTheory.BSD.C09.Player

namespace OAI.NumberTheory.BSD.C10

/-- A player and a rank-ultraproduct of its neutral category. -/
structure Setup {G : PhaseGroup} (D : Deck G) where
  player : C09.Player D
  L : Stage
  [fullL : L.Full]
  [boundedL : L.Bounded]
  [tensorL : L.Tensor]
  [tvL : L.TensorVol]
  [flatL : L.TensorFlat]
  P : Transport (fun _ : Ind => D.A.N) L
  [exactP : P.Exact]
  [monoidalP : P.Monoidal]
  ultra : P.Ultra indFilter

variable {G : PhaseGroup} {D : Deck G}

namespace Setup
attribute [instance] fullL boundedL tensorL tvL flatL exactP monoidalP

abbrev base (s : Setup D) : EngineBase where
  N := s.player.N
  C := D.A.N
  L := s.L
  P := s.P
  ultra := s.ultra

end Setup

/-- A section engine on top of actual tapes. -/
structure Representation (s : Setup D) where
  data : EngineData s.base
  embed (c : Cfg) (i : Ind) :
    (data.sec c).fin i ⟶ₒ s.player.secCabin c i
  take {p : Pack palette} (x : Exit p) (i : Ind) :
    s.player.outCabin p i ⟶ₒ (data.out x).fin i

structure Actual (D : Deck G) extends Setup D where
  rep : Representation toSetup

namespace Actual

/-- Its section engine. -/
abbrev engine (A : Actual D) : Engine := ⟨A.base, A.rep.data⟩

/-- Representation of a section by embedding in its carrier. -/
def embed (A : Actual D) (c : Cfg) (i : Ind) :
    (A.engine.sec c).fin i ⟶ₒ A.player.secCabin c i :=
  A.rep.embed c i

/-- Quotient map onto an output. -/
def take (A : Actual D) {p : Pack palette} (x : Exit p) (i : Ind) :
    A.player.outCabin p i ⟶ₒ (A.engine.out x).fin i :=
  A.rep.take x i

/-- Laws for the embedding of sections into carriers, etc. -/
class Genuine (A : Actual D) : Prop where
  embed_injective (A) (c : Cfg) (i : Ind) :
    Injective (A.embed c i)
  range_embed (A) (c : Cfg) (i : Ind) :
    (D.A.nG.map (A.embed c i)).range =
      A.player.stamp (c.widthAll A.player.N.a i) (c.graph A.player.N.a i)
  take_surjective (A) {p : Pack palette} (x : Exit p) (i : Ind) :
    Surjective (A.take x i)
  ker_take (A) {p : Pack palette} (x : Exit p) (i : Ind) :
    (D.A.nG.map (A.take x i)).ker =
      A.player.curtains (p.width A.player.N.a i) (x.portion A.player.N.a)
  embed_rename (A) {c d : Cfg} (f : c.Iso d) (i : Ind) :
    A.embed d i ∘ₒ (A.engine.rename f).hom.fin i =
      (A.player.relabel f i).hom ∘ₒ A.embed c i
  embed_split (A) {c d z : Cfg} (b : Block c d z) (i : Ind) :
    (A.embed c i ⊗ₕ A.embed z i) ∘ₒ (A.engine.split b).hom.fin i =
      (A.player.block b i).hom ∘ₒ A.embed d i
  embed_nil (A) (i : Ind) :
    A.engine.nil.hom.fin i =
      (A.player.blank i).hom ∘ₒ A.embed (.blank palette .empty) i
  embed_exit (A) {c d : Cfg} {p : Pack palette} (f : Face c d p) (x : Exit p) (i : Ind) :
    (A.embed c i ⊗ₕ ((A.engine.out x).fin i).id) ∘ₒ (A.engine.exit f x).fin i =
      ((A.player.secCabin c i).id ⊗ₕ A.take x i) ∘ₒ (A.player.face f i).hom ∘ₒ A.embed d i
  π_take (A) {p : Pack palette} {x y : Exit p} (h : x ≤ y) (i : Ind) :
    (A.engine.π h).fin i ∘ₒ A.take y i = A.take x i

export Genuine (embed_injective range_embed take_surjective ker_take
  embed_rename embed_split embed_nil embed_exit π_take)

end Actual
end OAI.NumberTheory.BSD.C10
