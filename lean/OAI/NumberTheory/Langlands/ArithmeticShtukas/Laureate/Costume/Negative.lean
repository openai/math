module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Costume.Walking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Plot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Fiat

/-!
# Pre-film
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
set_option backward.isDefEq.lazyProjDelta false
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

open Camera Replay DG.Brand ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {G : Sweep.Grid} {L' : Layout S} {b : Dock z F L'} {ap : Aperture z F d}
variable {p}

variable {c : Crown p r d}

namespace Costume

variable {t : Take c b} {s : Snapshot G b ap} (q : Costume t s)
variable (m : S.Move) (k : Stroke S)

variable {B : Stand c.cup.C.triCat} {A : RatSlot}
  {E : Edge G A B.slot 0} {left : A.Coef ⥤ (Db p.Z.C).Obj}
  (i : E.L ≅ left ⋙ t.actor)
local notation "reel" => c.reel k
local notation "tint" => c.tint k
local notation "wear" => Stock.wearing (rainbow p)
local notation:max "eye" u:max => c.see m (s.pixel u)

variable {f : ℝ} (fee : (B.P UpperHalfPlane.I).Ioc f (f+1) t.center)
  (ready : c.lyre.Ready B k)

variable (t E)

structure Negative where
  set : Coals₀ A → (rainbow p).wired
  fly (n : DyeIndex) (W : Coals₀ A) : reel (set W) t.center ≅ (tint n).obj (E.L.obj W.val)

variable {t E}

def Repeats (N : Negative t k E) : Prop :=
  ∀ (n : DyeIndex) (W : Coals₀ A) (X : x.Spool) (u : Brand (Db p.Z.C).Obj),
    Fits u (left.obj W.val) (wear X) →
    ∃ a : Mor (N.set W) (q.pack X),
      Plot (sig (N.fly n W) * q.walk k i n W.val X u)
         ((reel).map a (𝟙 t.center))

variable {k}

abbrev Negative.film (N : Negative t k E) :
    Film E (c.lyre.play B k f ready) (c.lyre.colors B k) :=
  ⟨⟨_,fee⟩,fun _ => N.set,N.fly⟩


variable {q m}

lemma Tailored.negative (h : q.Tailored m k)
    (pure : ∀ W : Coals₀ A, (gold p).Icc 0 0 (left.obj W.val)) :
    ∃ N : Negative t k E, (N.film fee ready).Local ∧ q.Repeats k i N := by
  choose x u hit using fun W => wire_hit (rainbow p) (pure W)
  let N : Negative t k E :=
    ⟨fun W => q.pack (x W),fun n W => (h.walkFits i n (hit W)).iso.symm⟩
  refine ⟨N, ?_, ?_⟩
  · intro n W W' g
    obtain ⟨a,e⟩ := h.walking i n (hit W) (hit W') g
    refine ⟨a, Eq.symm ((across (N.fly n W) (N.fly n W')).mp ?_)⟩
    simp only [N, sig_symm, Fits.sig_iso]
    exact e.symm
  intro n W X v r
  obtain ⟨a,e⟩ := h.walking i n (hit W) r (𝟙 _)
  rw [E.L.map_id,(tint n).map_id] at e
  refine ⟨a,?_⟩
  change Plot (sig (h.walkFits i n (hit W)).iso.symm * _) _
  rw [sig_symm, Fits.sig_iso]
  exact Plot.of_cross e

end Costume

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
