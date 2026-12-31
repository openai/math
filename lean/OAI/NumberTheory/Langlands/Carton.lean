module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cablecut
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-!
# Packet cuts on cables

Turn pullback by a coat packet mount into termwise pullbacks. This
and wash compatibility are used in specializing EP prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open LatticeModifications.PIT

variable {C : Ac.{0}} {J : Type} [Fintype J] {X : J → C} {x : C}

/-- From a biproduct with chosen underlying object to a cable.
(Same inclusions and projections.) -/
def BiproData.lace (p : BiproData X) : Cable X p.obj where
  incl := p.incl
  proj := p.proj
  diag := p.diag
  off := p.off
  total := p.total

namespace LatticeModifications

variable [Abel C]

namespace PIT.Cable

variable (c : Cable X x)

theorem cut_finite (s : ∀ j, Sb (X j)) :
    c.cut s = Finset.univ.sup fun j => (c.incl j).push (s j) := by
  apply le_antisymm
  · exact c.cut_le.mpr fun j => Finset.le_sup (f := fun j => (c.incl j).push (s j))
      (Finset.mem_univ j)
  · exact Finset.sup_le fun j _ => c.incl_push s j

theorem cut_full : c.cut (fun _ => ⊤) = ⊤ :=
  top_unique (c.le_cut.mpr fun _ => le_top)

theorem cut_empty : c.cut (fun _ => ⊥) = ⊥ :=
  bot_unique (c.cut_le.mpr fun _ => (Mor.push_bot _).le)

end PIT.Cable

theorem curtain_pull (p : BiproData X) {Y : J → C} (q : BiproData Y)
    (z : ∀ j, Sq (X j) (Y j)) (s : ∀ j, Sb (Y j)) :
    (bundle p q z).pull (q.lace.cut s) =
      p.lace.cut fun j => (z j).pull (s j) := by
  symm
  refine p.lace.cut_eq.mpr ⟨fun j => ?_, fun j => ?_⟩
  · exact (bundle_incl p q z j).push_le_iff.mp (q.lace.incl_push s j)
  · exact (bundle_proj p q z j).push_le_iff.mp (q.lace.proj_push s j).le

theorem curtain_wash {D : Ac.{0}} [Abel D] [Measured C] [Measured D]
    {Y : J → D} {y : D} (c : Cable X x) (d : Cable Y y)
    (w : ∀ j, Wash (X j) (Y j)) (v : Wash x y)
    (inc : ∀ j, (w j).Follows v (c.incl j) (d.incl j))
    (pr : ∀ j, v.Follows (w j) (c.proj j) (d.proj j))
    (s : ∀ j, Sb (X j)) :
    v (c.cut s) = d.cut (fun j => w j (s j)) :=
  (d.cut_eq.mpr ⟨fun j => (inc j).inc (c.incl_push s j),
    fun j => (pr j).inc (c.proj_push s j).le⟩).symm

namespace Coat.Ink.Adder

variable {b : Bench} {G : Type} [AddCommGroup G] {H : Heart}
  (e : b.Eye H)
  {R : Graded b.N G} {c : Coat R} {d : c.Ink b.A}
  (v : d.Adder)
  (p : Pkt b.N G)

/-- Chosen ambient biproduct in the underlying wire category. -/
abbrev beams := v.sum p.idx (fun j => (p.term j).val c.B)

/-- Annual payload cable (in the aperture). -/
abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt.targetCable (R : Graded b.N G) (e : b.Eye H) (p : Pkt b.N G) :=
  (p.sum R e.eval).lace

/-- Annual ambient cable (in the aperture). -/
abbrev porch (v : d.Adder) (e : b.Eye H) (p : Pkt b.N G) :=
  (e.eval.mapBipro (v.beams p)).lace

theorem packet_pull (s : ∀ j, Sb (e.eval ((p.term j).val R))) :
    (v.packet e p).q.pull ((p.targetCable R e).cut s) =
      (v.porch e p).cut fun j =>
        (c.plate e (p.term j).aux (p.term j).g).q.pull (s j) :=
  curtain_pull (e.eval.mapBipro (v.beams p)) (p.sum R e.eval)
    (fun j => (c.plate e (p.term j).aux (p.term j).g).q) s

variable {e p} {D : Heart} (w : Film e d.toMedium D)

/-- Specializing an ambient packet cut. Enough to identify a cable
by its inclusions and projections. -/
theorem porch_wash
    (k : Cable (fun j => w.v ((p.term j).val c.B)) (w.v (v.beams p).obj))
    (inc : ∀ j, w.sp (b.F.map ((v.beams p).incl j)) = k.incl j)
    (pr : ∀ j, w.sp (b.F.map ((v.beams p).proj j)) = k.proj j)
    (s : ∀ j, Sb (e.eval ((p.term j).val c.B))) :
    w.wash _ ((v.porch e p).cut s) =
      k.cut (fun j => w.wash _ (s j)) := by
  refine curtain_wash (v.porch e p) k (fun j => w.wash _) (w.wash _) ?_ ?_ s
  · intro j
    rw [← inc]
    exact w.follows (v.incl ..)
  · intro j
    rw [← pr]
    exact w.follows (v.proj ..)

end Coat.Ink.Adder

theorem PIT.Plate.packet_target {I : Type} {M : Machine I} {q : Lamps M}
    (P : Plate q) {i : I} (p : Pkt (M.N i) Grade) (r) :
    P.packet i p r =
      (p.targetCable (M.R i) (q i).eye).cut
        (fun j => P.atom i (p.term j) (r j)) := by
  rw [Cable.cut_finite]
  rfl
