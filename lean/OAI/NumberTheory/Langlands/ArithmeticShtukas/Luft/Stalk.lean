module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Pattern
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.PowerRetract

/-!
# Preparing coins and payouts at one bench

A fund issues many coins at once before trimming.
Use passive cable projections from a single rotor exposure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

open LatticeModifications Supply PIT Insert
open scoped Ac

variable {B : Bench}

theorem payouts {n : ℕ} {X Z : B.N} {r : B.S.Region}
    (hr : B.S.Bank r) (h : n * B.rank X ≤ B.rank Z) :
    ∃ p : Fin n → B.Arr Z X, (∀ l, B.s.Supports r (p l)) ∧ Scattered p := by
  let x (_ : Fin n) := X
  have k : B.rank (bipro x) ≤ B.rank Z := by simpa [Bench.Box.rank_bipro,x]
  obtain ⟨i,q,e,_,m⟩ := B.box_retract hr k
  refine ⟨fun l => q ≫ₐ B.F.map (bipro.proj x l), fun _ => m.seq (B.s.supports_passive ..),
    fun l => B.F.map (bipro.incl x l) ≫ₐ i, fun _ => ?_,fun l k ne => ?_⟩
  all_goals rw [Mor.seq_assoc, ← Mor.seq_assoc i,e,Mor.aid_seq,← AF.map_seq]
  · rw [bipro.incl_proj]; exact AF.map_aid ..
  · rw [bipro.incl_proj_ne _ ne]; exact AF.map_zero ..

variable {J : Type} [Fintype J]

def Fund {X : J → B.N} (c : ∀ j, Coin B (X j)) :=
  ∃ (Q : B.N) (a : Cable X Q) (v : Spigot Q) (g : Coin B Q),
    v.Rotor B.rank ∧ Exposes g v.val ∧ ∀ j, c j = g ≫ₐ B.F.map (a.proj j)

theorem fund (s : Spigot.Supply B.rank) {r : B.S.Region}
    (hr : B.S.Bank r) (X : J → B.N) :
    ∃ c : ∀ j, Coin B (X j), (∀ j, B.s.Supports r (c j)) ∧ Fund c := by
  obtain ⟨v,m⟩ := s (bipro X)
  obtain ⟨g,e,h⟩ := exposes_bank hr v.val m.rank m.rank
  exact ⟨_,fun _ => h.seq (B.s.supports_passive ..),_,.bp _,_,_,m,e,fun _ => rfl⟩

variable {X Y : J → B.N} {k : J → ℕ}

theorem Fund.financed {c : ∀ jl : (j : J) × Fin (k j), Coin B (X jl.1)} (h : Fund c)
    {p : ∀ j, Mor (X j) (Y j)} (hp : ∀ j, ∃ q, q ≫ₐ p j = aid _) :
    Financed (k := k) Y (fun jl => c jl ≫ₐ B.F.map (p jl.1)) := by
  obtain ⟨_,a,_,_,m,e,h⟩ := h
  exact ⟨_,_,_,_,_,a,hp,m,e,fun jl => by dsimp; rw [h,Mor.seq_assoc,AF.map_seq]⟩

abbrev One := (_j : Unit) × Fin 1

/-- The raw ink for an arm; `T` and `P` are ambient wires
for the stamp-tip and bank-tab increments respectively. -/
structure Ink (B : Bench) {n : ℕ} (k : Fin n → ℕ)
    (T : B.N) (P : Fin n → B.N) (X : B.N) (Z : Fin n → B.N) where
  point (j : One) : Coin B T
  dabs (jl : Bill k) : Coin B (P jl.1)
  payout (jl : Bill k) : B.Arr (Z jl.1) X

namespace Ink

section

variable {n : ℕ} {k : Fin n → ℕ}
  {T : B.N} {P : Fin n → B.N} {X : B.N} {Z : Fin n → B.N}

instance : Nonempty (Ink B k T P X Z) := ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0⟩⟩

structure Rich (u : Ink B k T P X Z) (r : B.S.Region) : Prop where
  point j : B.s.Supports r (u.point j)
  dabs jl : B.s.Supports r (u.dabs jl)
  payout jl : B.s.Supports r (u.payout jl)
  point_fund : Fund u.point
  dabs_fund : Fund u.dabs
  scattered j : Scattered (X := B.F (Z j)) (Y := B.F X) (fun l => u.payout ⟨j,l⟩)

variable (k T P X Z)

theorem rich (s : Spigot.Supply B.rank) {r : B.S.Region} (hr : B.S.Bank r)
    (rank : ∀ j, k j * B.rank X ≤ B.rank (Z j)) :
    ∃ u : Ink B k T P X Z, u.Rich r := by
  choose p hp q using fun j => payouts hr (rank j)
  obtain ⟨t,ht,m⟩ := fund s hr (fun _ : One => T)
  obtain ⟨d,hd,e⟩ := fund s hr (fun jl : Bill k => P jl.1)
  exact ⟨⟨t,d,fun jl => p jl.1 jl.2⟩,ht,hd,fun _ => hp _ _,m,e,q⟩

end

open Kite.Draw
variable {b : Bank} {m : Marker}
  {k : Fin b.n → ℕ} {T : B.N} {P : Fin b.n → B.N}
  {X : B.N} {Z : Fin b.n → B.N} (u : Ink B k T P X Z)
  {R : Graded B.N Grade}
  (t : Mor T (R.v (deg (tip b m))))
  (p : ∀ j, Mor (P j) (R.v (deg (tab b m j))))

def trim : Pattern B R b m k X Z where
  tipCoin := u.point ⟨(),0⟩ ≫ₐ B.F.map t
  coins jl := u.dabs jl ≫ₐ B.F.map (p jl.1)
  payout := u.payout

variable {u t p} {r : B.S.Region}

theorem Rich.sound (h : u.Rich r)
    (ht : ∃ q, q ≫ₐ t = aid _) (hp : ∀ j, ∃ q, q ≫ₐ p j = aid _) :
    (u.trim t p).Sound r := by
  refine ⟨(h.point _).seq (B.s.supports_passive ..),
    fun jl => (h.dabs jl).seq (B.s.supports_passive ..),h.payout,?_,
    h.dabs_fund.financed hp,h.scattered⟩
  unfold Endowed
  convert (h.point_fund.financed (p := fun _ : Unit => t) fun _ => ht) using 1
  funext ⟨_,j⟩
  rw [show j = 0 from Subsingleton.elim ..]; rfl

end Ink
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft
