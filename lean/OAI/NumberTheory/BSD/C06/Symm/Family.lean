module

public import OAI.NumberTheory.BSD.C06.Symm.Action
public import OAI.NumberTheory.BSD.C06.Symm.SymPacket

/-!
# Families of packets with actions

We aim at such families valid on all arities, with bijective action.
At finite stages this may hold through some finite arity.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.RankCircuits.EC OrderDual

namespace OAI.NumberTheory.BSD.C06.Symm

variable [RFClosed] {S : ArithSys} {E : Geo} {K : ℝ}

abbrev Packets (X : Objects (S.R E)) :=
  ∀ (ι : Type) [Finite ι] (A : Herm ι ℚ), PacketData (Col ι) (X ι A).rf

def Action.Preserves {X : Objects (S.R E)} (s : Action X) (Y : Packets X) : Prop :=
  ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Move ι κ)
    {A : Herm ι ℚ} {A' : Herm κ ℚ} (h : A.padI f.e = A') (B w v g d),
    ((s.map f h).rf.slot B w).fiber.map (ofDual (Y ι A B w v g d)) ≤
      ofDual (Y κ A' B w (v.pad f.e) g d)

structure Family (S : ArithSys) (E : Geo) where
  X (ι : Type) [Finite ι] : PacketSys S E ι
  s : Action (fun i _ => (X i).W)
  commutes : s.Commutes (fun i _ => (X i).D)
  preserves : s.Preserves (fun i _ => (X i).Y)

namespace Family

def Valid (F : Family S E) (K : ℝ) (ι : Type) [Finite ι] : Prop :=
  (F.X ι).Valid .full 1 K ∧ F.s.BijAt ι

def sym (F : Family S E) (h : ∀ (ι : Type) [Finite ι], F.Valid K ι) : SymPacket S E K where
  toSymWall := Action.sym (fun i _ => (h i).1.toBase.wall.sys)
    F.s F.commutes (fun i _ => (h i).2)
  dummy := Action.dummy _ _ _ _
  Y := (F.X _).Y
  valid_def ι := (h ι).1
  reindex_packet e _ _ h := F.preserves (.perm e) (perm_pad h)

end Family

namespace Sum

variable {n : ℕ} (X : PacketSys S E (Fin n))

theorem cast_packet {A A' : Herm (Fin n) ℚ} (e : A = A') (B w)
    {v v' : Col (Fin n)} (hv : v = v') (g d) :
    ((castIso X.W e).hom.rf.slot B w).fiber.map (ofDual (X.Y A B w v g d)) ≤
      ofDual (X.Y A' B w v' g d) := by
  subst A' v'
  simp [castIso]

/-- Packet data on sums. -/
def packets : Packets (objects X.W) :=
  fun _ _ A B w v g d => toDual (Cut.pi fun i =>
    ofDual (X.Y (A.padI (emb i)) B w (v.pad (emb i)) g d))

theorem preserves : (action X.W).Preserves (packets X) := by
  intro ι κ _ _ f A A' h B w v g d
  apply Hom.map_le.mpr
  intro x hx
  apply Cut.mem_pi.mpr
  intro j
  have m := congrArg Hom.rf (map_eval X.W f h j)
  rw [Hom.rf_comp, Hom.rf_comp, rf_eval, rf_eval] at m
  have y := congrArg (fun a => (a.slot B w).fiber x) m
  refine Set.mem_of_eq_of_mem y ?_
  exact Hom.map_le.mp
    (cast_packet X (f.match_width h j) B w (f.match_col v j) g d)
    (Cut.mem_pi.mp hx (f.pull j))

end Sum
end OAI.NumberTheory.BSD.C06.Symm
