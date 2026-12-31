module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Drum.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.CrateJacket
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Trim through a coat

When the coat is wide open at the increment, the trimmed pen has
the untrimmed ambient pen as representative. On plain increments
the jacket is indeed wide open.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

open LatticeModifications PIT Supply Insert
open scoped Ac

variable {B : Bench} {R : Graded B.N Grade} (c : Coat R)

def hem : Trim c.B.v R where
  send g := c.π.app g ≫ₐ c.ρ g
  split g := ⟨c.i.app g ≫ₐ c.σ g,by rw [Mor.seq_assoc,← Mor.seq_assoc (c.σ g),c.σπ,Mor.aid_seq,c.iρ]⟩

def OpenAt (g) := c.ρ g ≫ₐ c.i.app g = aid _

def Airy (K : Kit) :=
  ∀ {W : Tokens}, W.Plain → W ⊆ K.tokens → OpenAt c (deg W)

theorem rep_pay {g} (w : OpenAt c g) (X) (a : Coin B (c.B.v g)) :
    c.Rep (pay X (a ≫ₐ B.F.map ((hem c).send _))) (pay X a) := by
  unfold Coat.Rep
  have e : (hem c).send g ≫ₐ c.i.app g = c.π.app g := by
    dsimp only [hem]
    rw [Mor.seq_assoc,w,Mor.seq_aid]
  unfold Car.push
  congr 1
  simp only [pay,Car.arr_mk,Active.wl_seq,Active.wl_passive,Mor.seq_assoc]
  rw [← AF.map_seq, ← wl_seq,e]

variable {N : Ac.{0}} [Tensor N] {E : Costumer N} {S : Script} {x : Costume E S}
  {a : S.Record} {T : Tray}

private theorem pull {C : Ac.{0}} {X Y : C} {f : Mor X X} {g : Mor Y Y}
    (h : ArrowEq f g) : g = aid _ → f = aid _ := by
  have e := h.src
  subst Y
  rw [h.eq]; exact id

theorem airy (j : x.Jacket a T)
    (r : x.Ready) (h : a.Sound) (e : a.tray = T) :
    Airy j.coat T.kit := by
  subst T
  intro W p s
  apply pull ((j.ρ_deg s).seq (j.i_deg s))
  rw [Tray.cell,p.dust]
  exact (r.valid _ h).signed.plain (h.names.base_sub s)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft
