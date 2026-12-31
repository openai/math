module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Easel
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Enhancement of players
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications Fock Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {W : Stock K S} [W.Sound]
  {Y : Type} {P : Plate K Y}
  {σ : Type} [Fintype σ] {d : σ → ℕ}
  {A T : DGCat.{0}} [Stable A] [Stable T] {J : Type}
  {p : J → Price A.triCat} {q : J → Price (Probe.cat ℚ d T).triCat}
  {v : P.graph.Rep A.Obj} {F : Enh A (Probe.cat ℚ d T)}
  {R : Tincture W T}

section

variable (a : Reel W.wired A.triCat)

structure Playbill where
  showman : W.wired → Enh A A
  e : ∀ X, (showman X).h ≅ a.left X

namespace Playbill

variable {a} (s : Playbill a)

def Taped : Prop :=
  ∀ ⦃X Y⦄ (f : Mor X Y), ∃ u : s.showman X ⟶ s.showman Y,
    ∀ Z, atV u Z ≫ (s.e Y).hom.app Z = (s.e X).hom.app Z ≫ a.map f (𝟙 _)

omit [W.Sound] in
lemma make (h : a.Lifts) : ∃ s : Playbill a, s.Taped :=
  let ⟨F,e,z⟩ := h; ⟨⟨F,e⟩,z⟩

lemma speed (h : ∀ i, a.Projects (p i) (len _)) (X) :
    Speed p p (len _ X) (s.showman X) :=
  fun i => ⟨(len _).nonneg _,
    fun _ _ w => (p i).high_iso ((h i).high X w) ((s.e X).symm.app _),
    fun _ _ w => (p i).low_iso ((h i).low X w) ((s.e X).symm.app _),
    fun Z => ((p i).Z_iso ((s.e X).app Z)).trans ((h i).charge X Z),
    fun Z => ((p i).mass_iso ((s.e X).app Z)).trans ((h i).mass X Z)⟩

end Playbill
end

namespace Easel.Spins

variable {e : Easel R v F} {m : Stock.Tandem S}
  {a : Reel W.wired A.triCat} (w : e.Spins m a)
include w


omit [W.Sound] [Fintype σ] in
lemma bill (s : Playbill a) (X : K) :
    Nonempty (v.post (s.showman (W.on X)).h ≅ v.pre (e.staff.pairWith e.chain m X)) := by
  obtain ⟨h,u⟩ := w.wire
  exact ⟨v.postIso (s.e _) ≪≫ Graph.Rep.isoMk (h _) (fun g => u (aid _) g)⟩

end Easel.Spins

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
