module

public import OAI.NumberTheory.Langlands.GenerationCutMap
public import OAI.NumberTheory.Langlands.LawDetect
import OAI.CategoryTheory.Langlands.TensorScaling
import Mathlib.Topology.Sequences

/-!
Families of amplifications and stable approximation, a closed subsystem.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AF.Amp

open CategoryTheory.Langlands
open scoped Ac

variable {K P A : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  {i : AF P K} {w : AF A K}

instance : Preorder (Amp w i) where
  le m n := ∀ ⦃X⦄ ⦃p : Sb (w X)⦄, m.Separates p → n.Separates p
  le_refl _ _ _ := fun x => x
  le_trans _ _ _ h k _ _ := fun x => k (h x)

variable [TensorMeasured K] (m : Amp w i)

@[expose] def map : CutMap w i :=
  ⟨m.proxy,tRight m.b,m.iso,_,tRight_scales _⟩

/-- To bound one battery by another, factor the amplification through a square. -/
theorem le_of_factor (n : Amp w i) (c : CutMap i i)
    (a : AI ((tRight m.b).seq c.amb) (tRight n.b))
    (e : ∀ X, Mor (c.wire (m.proxy X)) (n.proxy X))
    (h : ∀ X, ((m.map.seq c).iso.app X).hom ≫ₐ i.map (e X) =
      (a.app (w X)).hom ≫ₐ (n.iso.app X).hom) :
    m ≤ n := by
  intro X p hp
  change i.Approximable (n.map.cut p)
  rw [← (m.map.seq c).iso_cut n.map a (e X) (h X), CutMap.seq_cut]
  exact (c.approx hp).push _

def closed : w.pp.Closed := m.map.preimage i.approxClosed

theorem mem_closed {X} (p : Sb (w X)) :
    m.closed.mem (X := X) p ↔ m.Separates p :=
  (m.map.mem_preimage _ p).trans (i.mem_approxClosed _)

theorem isClosed_separates (X) : IsClosed {p : Sb (w X) | m.Separates p} :=
  (i.isClosed_approximable (m.proxy X)).preimage (m.map.continuous X)

end OAI.NumberTheory.Langlands.AF.Amp

namespace OAI.NumberTheory.Langlands.AF.Amp

open Filter Topology

variable {K P A : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  {i : AF P K} {w : AF A K}
  {I : Type} (f : I → Amp w i)

/-- Countably directed. -/
@[expose] def DirectedFamily : Prop :=
  ∀ ⦃α : Type⦄ [Countable α] (g : α → I), ∃ a, ∀ j, f (g j) ≤ f a

@[expose] def Stable {X} (p : Sb (w X)) : Prop := ∃ a, (f a).Separates p

variable {f} (h : DirectedFamily f)
include h
namespace DirectedFamily

theorem separates {α : Type} [Countable α] {X : α → A} {p : ∀ j, Sb (w (X j))}
    (h' : ∀ j, Stable f (p j)) : ∃ a, ∀ j, (f a).Separates (p j) := by
  obtain ⟨g,hg⟩ := Classical.axiom_of_choice h'
  obtain ⟨a,ha⟩ := h g
  exact ⟨a, fun j => ha j (hg j)⟩

theorem nonempty : Nonempty I := by
  obtain ⟨a,-⟩ := h (fun e : Empty => nomatch e)
  exact ⟨a⟩


variable [TensorMeasured K]

theorem isClosed_stable (X) : IsClosed {p : Sb (w X) | Stable f p} := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  obtain ⟨a,ha⟩ := h.separates (p := u) hu
  exact ⟨a, ((f a).isClosed_separates X).isSeqClosed ha hx⟩

omit h in
theorem one {X} {p : Sb (w X)} (hp : Stable f p) :
    ∃ a, (f a).closed.mem (X := X) p :=
  hp.imp fun _ => (mem_closed _ p).mpr

theorem two {X} {p q : Sb (w X)} (hp : Stable f p) (hq : Stable f q) :
    ∃ a, (f a).closed.mem (X := X) p ∧ (f a).closed.mem (X := X) q := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  obtain ⟨a,ha⟩ := h (fun b : Bool => if b then v else u)
  exact ⟨a, (mem_closed _ _).mpr (ha false hu), (mem_closed _ _).mpr (ha true hv)⟩


def stableClosed : w.pp.Closed where
  mem {X} := Stable f (X := X)
  top {X} := h.nonempty.elim fun a => ⟨a, (mem_closed _ _).mp (closed _).top⟩
  bot {X} := h.nonempty.elim fun a => ⟨a, (mem_closed _ _).mp (closed _).bot⟩
  sup hp hq := by
    obtain ⟨a,hp',hq'⟩ := h.two hp hq
    exact ⟨a,(mem_closed _ _).mp ((closed _).sup hp' hq')⟩
  inf hp hq := by
    obtain ⟨a,hp',hq'⟩ := h.two hp hq
    exact ⟨a,(mem_closed _ _).mp ((closed _).inf hp' hq')⟩
  map g _ hp := by
    obtain ⟨a,hp'⟩ := one hp
    exact ⟨a,(mem_closed _ _).mp ((closed _).map g hp')⟩
  pre g _ hp := by
    obtain ⟨a,hp'⟩ := one hp
    exact ⟨a,(mem_closed _ _).mp ((closed _).pre g hp')⟩

theorem mem_stableClosed {X} (p : Sb (w X)) :
    h.stableClosed.mem (X := X) p ↔ Stable f p := by rfl

end DirectedFamily

end OAI.NumberTheory.Langlands.AF.Amp
