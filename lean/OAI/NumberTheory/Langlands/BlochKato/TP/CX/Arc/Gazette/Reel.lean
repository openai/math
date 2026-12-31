module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.View
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.Desk

/-!
# Subdued signals propagate

This lets single-column negative erasure serve all Kit projections.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

namespace Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ} [Fact p.Prime]
  (g : Gazette K E p) (T : Zoom E)
  {J : Finset ℕ} {x y z : ℕ} {k : Set (Paint K)}

variable {I I' : Type} [Fintype I] [Fintype I']

def tone (k : Set (Paint K)) (i : I) (m : ℕ) :=
  (((g.W.F m).powSpokes I).inl k i).whisper hush

def listen (k : Set (Paint K)) (i : I) (m : ℕ) :=
  (((g.W.F m).powSpokes I).pr k i).whisper hush

def tune (k : Set (Paint K)) (i : I) (j : I') (m : ℕ) :=
  (g.tone k i m).comp (g.listen k j m)

section
omit [Fact p.Prime]

theorem tune_cut (i : I) (j : I') {l} (e : k ⊆ l) (m) :
    (g.tune k i j m).cut e = g.tune l i j m := by
  unfold tune tone listen Spokes.inl Spokes.pr
  rw [Ghost.cut_comp, ← Ghost.whisper_cut, ← Ghost.whisper_cut,Op.cut_cut,Op.cut_cut]

theorem tune_tone (i : I) (j : I') (m) :
    (g.tune k i j m).comp (g.tone k j m) = g.tone k i m := by
  unfold tune tone listen
  rw [Ghost.assoc, ← hush_putL, Spokes.pr_inl,Ghost.whisper_id,Ghost.comp_id]

theorem emit_chirp (x : ℕ) (k) (i : I) (n) :
    Chirp (Subset.refl _) (emit g.F I k (g.base x) i n) (g.tone k i _) :=
  .diag ..

end

variable {g T} {b : g.Room I' x} {c : g.Room I x}
  {t : g.Medium MonoT}

theorem Seating.reel (h : g.Seating T t z b k)
    (hp : (rat p).toPlace ∈ g.S) (tr : Tree J k) (hx : x ∈ J) (hc : c.Lit)
    (feed : ∀ i : I, ∃ (j : I') (a : b.Y.CoOp c.Y ∅ 0),
      ∀ m, View b c (a.op m) (g.tune ∅ i j m)) :
    g.Seating T t z c k := by
  refine ⟨hc,?_⟩
  intro w faint i d e
  obtain ⟨j,a,v⟩ := feed i
  rw [← map_zero (send T (tap p a g.S x k d e)), ← h.2 w faint j d e, ← send_comp T
    (tap p a g.S x k d e)]
  apply send_square
  filter_upwards [h.1.chirp hp k d e, hc.chirp hp k d e] with n f g'
  refine (g'.post (g.emit_chirp ..)).eq
    (((Chirp.diag ((a.op _).cut (empty_subset k)) _).post f).post (g.emit_chirp ..))
    ((hc.climate J hx).silent tr _) ?_
  rw [((v _).cut (empty_subset k)).hides h.1 hc,tune_cut,Ghost.assoc,tune_tone]

end Gazette

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
