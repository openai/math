module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Salt
public import OAI.NumberTheory.Langlands.Stock.Rectangle
public import OAI.NumberTheory.Langlands.Dial

/-!
# Dials on thread
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open LatticeModifications Galley
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    (x : Brine K S U)

theorem cast_dial (X : x.Spool)
    (f : Bench.Thread.Arr (tUnit x.Spool) (tUnit x.Spool)) :
    x.cast X X (fun i => (x.B i).A.dial _ (f i)) =
      x.Ws.A.dial X (x.cast (tUnit _) (tUnit _) f) := by
  rw [Active.dial, ← x.cast_wire, ← x.cast_wire, ← x.cast_wl, ← x.cast_seq, ← x.cast_seq]
  rfl

theorem free_dial (X : x.Spool) (p : Sb (x.Ws.F X))
    (hp : ∀ f : Bench.Thread.Arr (tUnit x.Spool) (tUnit x.Spool),
      (x.cast X X (fun i => (x.B i).A.dial _ (f i))).push p ≤ p) :
    x.Ws.ctrl.Supports ⊥ p := by
  apply x.Ws.ctrl.supports_dial
  intro f
  obtain ⟨g,rfl⟩ := x.cast_surj _ _ f
  rw [← cast_dial]
  exact hp g

def dip (X : x.Spool)
    (p : ∀ i, Sb ((x.salt i).Ws.F (X.1 i))) : Sb (x.Ws.F X) :=
  x.deck.sub _ p

theorem dip_ker (X Y : x.Spool) (f : ∀ i, (x.salt i).Ws.arr (X.1 i) (Y.1 i)) :
    dip x X (fun i => (f i).ker) = (x.cast X Y f).ker :=
  x.deck.sub_ker (x.Ws.F X) (x.Ws.F Y) f

private theorem avail (X : x.Spool)
    (p : ∀ i, Sb ((x.salt i).Ws.F (X.1 i))) :
    ∃ f : ∀ i, (x.salt i).Ws.arr (X.1 i) (X.1 i), (fun i => (f i).ker) = p := by
  have h (i) : ∃ f : (x.salt i).Ws.arr (X.1 i) (X.1 i), f.ker = p i := by
    obtain ⟨f,hf⟩ := Stock.Sound.split (W := (x.salt i).Ws)
      (p i).proj (p i).proj_epic
    have hm : f.Monic := .of_seq (g := (p i).proj) (by rw [hf, Mor.monic_iff_ker, Mor.ker_aid])
    exact ⟨(p i).proj ≫ₐ f, by erw [Mor.ker_seq, hm.ker, Mor.pull_bot, Sb.ker_proj]⟩
  choose f hf using h
  exact ⟨f,funext hf⟩

theorem dip_cage (X Y : x.Spool) (p) :
    dip x (X ⊗ₒ Y) (fun i => (x.salt i).Ws.cage (Y.1 i) (p i)) =
      x.Ws.cage Y (dip x X p) := by
  obtain ⟨f, rfl⟩ := avail x X p
  simp only [Stock.cage_ker]
  erw [dip_ker x X X, dip_ker x (X ⊗ₒ Y) (X ⊗ₒ Y), Stock.cage_ker, x.cast_wr]

theorem dip_cell (X Y : x.Spool) (p) :
    dip x (X ⊗ₒ Y) (fun i => (x.salt i).Ws.cell (X.1 i) (p i)) =
      x.Ws.cell X (dip x Y p) := by
  obtain ⟨f, rfl⟩ := avail x Y p
  simp only [Stock.cell_ker]
  erw [dip_ker x Y Y, dip_ker x (X ⊗ₒ Y) (X ⊗ₒ Y), Stock.cell_ker, x.cast_wl]

theorem dip_rect (X Y : x.Spool) (p q) :
    dip x (X ⊗ₒ Y) (fun i => (x.salt i).Ws.rect (p i) (q i)) =
      x.Ws.rect (dip x X p) (dip x Y q) := by
  rw [Stock.rect, ← dip_cage, ← dip_cell]
  exact x.deck.sub_sup (x.Ws.F (X ⊗ₒ Y))
    (fun i => (x.salt i).Ws.cage (Y.1 i) (p i)) (fun i => (x.salt i).Ws.cell (X.1 i) (q i))
