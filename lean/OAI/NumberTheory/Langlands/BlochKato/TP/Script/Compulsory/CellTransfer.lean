module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.CellCert
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Ambient
import OAI.NumberTheory.Langlands.AFBasic

/-!
# An ambient certificate solves all cell tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Generic
open scoped Ac

namespace Compulsory

variable {P : Type} [AddSemigroup P] [SemilatticeSup P] [Nonempty P]
variable {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]
variable {C : Ac.{0}} [Abel C] [Scalar C]
variable {g : Grid C P} (b : ∀ p, Pal ar (g.obj p))
variable {D : Ac.{0}} [Abel D] [Scalar D] {F : AF C D} {Y : D}
variable (e : g.Ambient F Y) (G : Pal ar Y)

/-- Joint inclusion of tuples from a cell into the ambient object. -/
def envelope (p : P) (J : Type) [Finite J] : Mor (F (Vec J (g.obj p))) (Vec J Y) :=
  (F.biproIso _).hom ≫ₐ bipro.map (fun _ => e.out p)

omit [AddSemigroup P] [Scalar C] [Scalar D] in
private theorem envelope_proj (p : P) {J : Type} [Finite J] (x : J) :
    envelope e p J ≫ₐ proj Y x = F.map (proj _ x) ≫ₐ e.out p := by
  rw [envelope, Mor.seq_assoc, proj, bipro.map_proj, ← Mor.seq_assoc, AF.biproIso_hom_proj]

/-- All numbered requests match between cells and ambient object. -/
def Compare : Prop :=
  ∀ (j : Job ar P) (u p : P) (h : ∀ x, shift j u x ≤ p),
    F.sub (cell b j h) =
      (envelope e p _).pull (j.R.sol G (e.w ∘ shift j u))

variable (cmp : Compare b e G)
include cmp
private theorem nonzero (j : Job ar P) (u : P) (h : Live b j u) :
    output e.w G j u ≠ ⊥ := by
  obtain ⟨p, hp, z, hz, ne⟩ := h
  intro bad
  have hz' : j.R.sol G (e.w ∘ shift j u) ≤ (proj Y j.sel).ker := by
    rw [← Mor.pull_bot]
    exact Mor.push_le_iff.mp bad.le
  have hi : cell b j hp ≤ (proj (g.obj p) j.sel).ker := by
    rw [← e.faithful.sub_le_sub, cmp, e.exactF.sub_ker,
      ← (e.monic p).ker_seq, ← envelope_proj, Mor.ker_seq]
    exact Mor.pull_mono _ hz'
  exact ne (hi hz)

theorem harvest (valid : L → Prop) (pad : ℕ → P)
    (cert : Certificate valid pad e.w G) :
    Harvest b valid pad := by
  obtain ⟨S, hS, hs⟩ := cert
  refine ⟨{a | ∃ f ∈ S, e.Tracks a f}, ?_, ?_⟩
  · rintro _ ⟨f, hf, ha⟩ _ ⟨k, hk, hd⟩
    exact ha.commute hd (hS _ hf _ hk)
  intro j hj live
  obtain ⟨M, mem, mono, sol⟩ := hs j hj
    (fun n => nonzero b e G cmp j _ (live n))
  have sends x u : (M x).Sends (e.w u) (e.w (u + j.p x)) := by
    intro z hz
    have hx := (j.R.mem_sol.mp (sol u hz)).1 x
    rwa [← Mor.seq_apply, proj, bipro.lift_proj] at hx

  choose a ha sh using fun x => e.tracks_exists (M x) _ (sends x)
  refine ⟨a, fun x => ⟨_, mem x, ha x⟩, (ha _).injective mono, sh, ?_⟩
  intro u p h
  have eq :
      F.map (bipro.lift fun x => ((sh x u).mono (h x)).mor) ≫ₐ envelope e p _ =
        e.out u ≫ₐ bipro.lift M := by
    apply bipro.ext_in
    intro x
    rw [Mor.seq_assoc, Mor.seq_assoc, bipro.lift_proj]
    rw [envelope_proj, ← Mor.seq_assoc, ← F.map_seq, proj, bipro.lift_proj, ha x]
  rw [← e.faithful.sub_le_sub, cmp, e.exactF.sub_range,
    ← Mor.push_le_iff, ← Mor.range_seq, eq, Mor.range_seq]
  exact Mor.sends_iff_push.mp (sol u)

end Compulsory

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
