module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Sounding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Spoke
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Pier.Live.Tradewind
import OAI.NumberTheory.Langlands.AcBasic

/-! # Compare port tests up to spokes -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Double Confluence Filter Bench
open scoped Ac

variable {x : Plan s} {d : Duration} {z : Chart x} {a : x.Flag}

variable {X Y V : s.D.N}

namespace Skitter
variable (w : Skitter x V)

abbrev tow (g : s.D.W.Mat (X ⊗ₒ V) (Y ⊗ₒ V)) : Bay x X Y :=
  fun i => (w i).carry g

end Skitter

namespace Chart.Live
variable (l : z.Live a) (wind : (z.port d).Wind)
include wind

theorem skip (w : Skitter x V) (X) (h) :
    IsIso (l.cross d (w.drift X) h) :=
  (l.port d).map_iso wind (x.bollard d (X ⊗ₒ V)) (x.bollard d X)
    (w.drift X) h fun i => ((w i).atX X).hom_isIso

theorem tow_square (w : Skitter x V) (g : s.D.W.Mat (X ⊗ₒ V) (Y ⊗ₒ V)) (hg hy hx hr) :
    l.cross d (fun _ => g) hg ≫ l.cross d (w.drift Y) hy =
      l.cross d (w.drift X) hx ≫ l.cross d (w.tow g) hr := by
  have e (i) : g ≫ₐ w.drift Y i = w.drift X i ≫ₐ w.tow g i := by
    unfold Skitter.tow Skitter.drift Shuttle.carry
    rw [← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]
  exact (l.port d).ply_square (Years.portOpen ..) wind
    (x.bollard d _) (x.bollard d _) (x.bollard d _) (x.bollard d _)
    _ _ _ _ hg hy hx hr (.of_forall e)

end Chart.Live

namespace Sounding

variable {l : z.Live a}
  {r} {le : Basin x r} (u : Sounding l d le)
  {Z : (z.port d).C.Obj} (t : l.island d Y ⟶ Z)

abbrev pose := (u.seat Y).hom ≫ t

theorem firm (f : s.D.W.Mat X Y) (h : s.D.R.stored.Supports r f) :
    Spoke (u.frame.act f ≫ u.pose t)
      (l.cross d (fun _ => f) (const_safe le _ h) ≫ t) := by
  refine ⟨u.seat X, Iso.refl _, ?_⟩
  rw [Iso.refl_hom, Category.comp_id, pose, ← Category.assoc, u.step f h, Category.assoc]

theorem glint (wind : (z.port d).Wind)
    (g : s.D.W.Mat (X ⊗ₒ V) (Y ⊗ₒ V)) (h : s.D.R.stored.Supports r g) :
    ∃ tiny : x.Y → s.D.S.Region, (∀ i, s.D.S.Tiny (tiny i)) ∧
      ∀ w : Skitter x V, w.Fresh r tiny → ∀ hr,
        Spoke (u.frame.act g ≫ u.frame.boost V (u.pose t))
          (l.cross d (w.tow g) hr ≫ t) := by
  obtain ⟨tiny, ht, a⟩ := u.current Y V t
  refine ⟨tiny, ht, ?_⟩
  intro w hw hr
  obtain ⟨e, eq⟩ := a w hw
  have hx := w.drift_safe le hw X
  have hi := l.skip wind w X hx
  refine ⟨u.seat _ ≪≫ asIso (l.cross d _ hx), e, ?_⟩
  have sq := l.tow_square wind w g (const_safe le _ h) (w.drift_safe le hw Y) hx hr
  rw [Category.assoc, pose, eq, ← Category.assoc, u.step _ h, Category.assoc,
    ← Category.assoc (l.cross _ (fun _ => g) _), sq, Iso.trans_hom, asIso_hom]
  simp only [Category.assoc]

end Sounding
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
