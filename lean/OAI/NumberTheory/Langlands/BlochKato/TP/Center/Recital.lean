module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Center.Nest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Path
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Environment.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Secure
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Sound.RawPanelValid
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Panel.BoardTensorMatches
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.BoardTensorValid
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.Coded.CodingBoardLeft
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.BoardPeel

/-!
# Ready: coherent joint witnessed boards
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Center

open ArithmeticGeometry.Langlands

open TP.Script ED ArithmeticGeometry.Langlands.Script
open scoped Ac

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable {I : Type} {U : UFrame I} {C : StageCat}
variable [Serre.Available.{0}]
variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]
open Join

variable {A : I → Raw C.cat P}
variable (ha : Raw.Sound U (fun p => max (Poles.width p) 0) A)
variable (γ : ∀ i, ℕ → Pigment V (A i).Y)
variable {h : V → ℝ}
variable (law : ∀ n, Raw.PigmentLaw U.f Poles.width h A (fun i => γ i n))
variable (gs : GS U A γ)

include law

private theorem panels_valid (m : Menu) (ℓ : m.α ↪ ℕ) (k : m.α) :
    (panels ha γ m ℓ k).Valid h :=
  ha.panel_valid _ (law _)

include gs

/-- On a length-one twist we obtain a witnessed board matching each pair. -/
private theorem recital (m : Menu) (ℓ : m.α ↪ ℕ) :
    ∃ d : Board (StageCat.rank U (fun _ => C)).cat m.α P V,
      d.Valid h ∧ d.Witnessed ∧ d.Peel (panels ha γ m ℓ) ∧
        ∀ e : Bool ↪ m.α, ((env ha γ).pair (e.trans ℓ)).Matches d e := by
  obtain ⟨Z, hz, sec⟩ := gs m ℓ
  have hv := panels_valid ha γ law m ℓ
  have hd := Panel.left_valid m.s m.e _ hv hz
  refine ⟨(board ha γ m ℓ).left Z, hd, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (coded ha γ m ℓ).left Z
    exact sec _ hd c (fun _ _ _ => hc _ _ _)
  · exact (Panel.board_peel m.s m.e _).left Z
  · intro e
    exact Panel.left_matches Menu.pair.s Menu.pair.e (panels ha γ .pair (e.trans ℓ))
      m.s m.e _ hv e (fun _ => rfl) hz

variable (complete : LengthComplete (StageCat.rank U (fun _ => C)).cat)
include complete

private theorem coherent : (env ha γ).Coherent h where
  complete := complete
  pair e := Panel.board_valid Menu.pair.s Menu.pair.e _ (panels_valid ha γ law .pair e)
  witness e := by
    obtain ⟨d, hv, hw, _, hm⟩ := recital ha γ law gs .pair e
    exact ⟨_, d, complete, hv, hw, hm (.refl _)⟩

variable [IsOrderedAddMonoid P]

theorem ready (path : PathAPI) (b : Piers P) (hb : ∀ p, b.mass p = Poles.width p)
    (cache : Cached U.f b A)
    (L : LAND.Region) (cl : L.Closed) (inL : L C.cat) (all : AllLengths C.cat) :
    (env ha γ).Ready L b h where
  toCoherent := coherent ha γ law gs complete
  stage n hn := by
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨d, hd, hw, hp, hm⟩ := recital ha γ law gs (.pref n) Fin.valEmbedding
      refine ⟨_, d, complete, hd, hw, ?_, hm⟩
      have bs : b.size = fun p => max (Poles.width p) 0 := by
        ext; rw [Piers.size, hb]
      have snd : Raw.Sound U b.size A := bs.symm ▸ ha
      refine path b L cl U (fun _ => C) (fun _ => inL) (fun _ => all)
        A snd cache d.grid hd.rect.meet ?_ ?_
      · intro p
        rw [hd.rect.length, Yvol, bs]
        rfl
      · intro i p
        obtain ⟨S, v, _⟩ := hp i p
        exact ⟨S, ⟨v⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Center
