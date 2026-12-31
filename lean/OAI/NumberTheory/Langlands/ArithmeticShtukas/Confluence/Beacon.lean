module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Filament
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Quartz
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Slip

/-! Horizontal shuttles and supported horizontal rows. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
open scoped Ac
open Filter Topology Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S}
variable {C : Ac.{0}} [Abel C] [Measured C] {H : AF K C}
  {b : s.Floor H} {A : Active H} {D : Stored S A} (ok : b.Laws D)


theorem Level.row (R : S.Region) (bank : S.Bank R)
    {X Y : s.D.N} {f : s.D.W.Mat X Y}
    (l : Level b f) (h : Held s R f) (valid : b.Laws D) :
    ∃ u, b.hmat X Y u = f ∧ ∀ i, D.Supports R (u i) := by
  obtain ⟨u, e⟩ := l
  obtain ⟨T, tiny, le, k⟩ := h.shrink
  obtain ⟨m, a, z⟩ := slip bank tiny le
  exact ⟨_, (valid.move X Y u m).trans (by rw [e, k.fix z]),
    fun i => (D.supports_move _ _).mono (a i)⟩

variable {T : s.D.N}

structure Shuttle.Flat (w : Shuttle s.D T) (b : s.Floor H) : Prop where
  hom : Level b w.u.hom
  inv : Level b w.u.inv

include ok

theorem Level.carry {w : Shuttle s.D T} (fw : w.Flat b)
    {X Y : s.D.N} {f : s.D.W.Mat (X ⊗ₒ T) (Y ⊗ₒ T)}
    (l : Level b f) : Level b (w.carry f) :=
  Level.seq ok (Level.seq ok (level_wire ok _) (Level.wl ok fw.inv X))
    (Level.seq ok l (Level.seq ok (Level.wl ok fw.hom Y) (level_wire ok _)))

variable {t d : ℝ} {j : s.Day t} {X Y : K} {R : S.Region}

theorem Crack.levelR (laws : j.Laws d) (hor : j.Horizontal b) (c : Crack j d R X Y)
    {w : Shuttle s.D j.big} (fw : w.Flat b) : Level b (c.liveR w) :=
  Level.carry ok fw (hor.big (c.sun laws))

theorem flat_shuttle (laws : j.Laws d) (cmp : Splits C)
    {r : s.D.S.Region} (bank : s.D.S.Bank r) :
    ∃ w : Shuttle s.D j.big, w.Flat b ∧ w.Held r := by
  obtain ⟨u, f, g, h⟩ := level_iso_bank ok cmp (laws.rank_big.trans s.D.R.rank_unit.symm) bank
  exact ⟨⟨u⟩, ⟨f, g⟩, h⟩

omit ok in
theorem berth_bank (s : Stage σ S) (bank : S.Bank R) : s.D.S.Bank (berth s R) :=
  (s.U.store_bank _ _).mpr (.of_forall fun _ => bank)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
